module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianfeng Feng, Tianqi Xiao, Yu Wang,
   Shengshi Pang, Farhan Hanif, Xiaoqi Zhou, Qi Zhao, M. S. Kim, Jinzhao Sun, "Two measurement
   bases are asymptotically informationally complete for any pure state tomography",
   arXiv:2501.17061 (v1), https://arxiv.org/abs/2501.17061v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17061.QuditTomography
public import Papers.arxiv_2501_17061.LocalTomography
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Mixed-State Tomography with Known Noise and Finite-Precision Normalization Bounds

This module formalizes Supplementary Information Section 5 (extension to mixed states with known
noise) and the finite-precision normalization and three-basis results of Methods and Supplementary
Information Section 6 from Feng et al. (`arXiv:2501.17061v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) using `TauCeti.linearIndependent_exp`:

1. **Projective measurements and density-operator Born probabilities**: defines `basisEffect`,
   `basisProjectiveMeasurement` (proved to satisfy `QuantumInformation.IsProjectiveMeasurement`),
   `basisDensityProb`, and `SameDensityMeasurementOutcomes`.
2. **Known-noise mixed states and Werner depolarizing states**: defines `noisyMixedState`,
   `maximallyMixedOp`, and `wernerState`, proves density-operator validity
   (`isDensityOperator_noisyMixedState`, `isDensityOperator_wernerState`), Born-rule and amplitude
   recovery formulas (`basisDensityProb_wernerState`, `wernerState_amplitude_eq`), general POVM
   informational completeness (`noisyMixedState_eq_of_isInfoCompleteOn`,
   `noisyMixedState_isPOVMInfoCompleteOn`), and specializations to `quditTwoBases`,
   `qubitTwoBases`, and `localTwoBases` on W-like and GHZ-like algebraic states.
3. **Finite-precision truncation and three-basis extensions**: formalizes approximate amplitude and
   phase normalization (`IsApproxAmplitudeNormalized`, `IsApproxPhaseNormalized`), the
   exponential-in-$n$ truncation bound `abs_norm_sq_sub_one_le_of_truncation`, decimal rational
   approximation `exists_rat_decimal_approx`, and three-basis extensions (`addThirdBasis`).

## Main declarations

- `Papers.arxiv_2501_17061.basisEffect`,
  `Papers.arxiv_2501_17061.basisProjectiveMeasurement`,
  `Papers.arxiv_2501_17061.basisDensityProb`,
  `Papers.arxiv_2501_17061.SameDensityMeasurementOutcomes`: projective measurement effects and
  density-operator Born probabilities.
- `Papers.arxiv_2501_17061.noisyMixedState`,
  `Papers.arxiv_2501_17061.maximallyMixedOp`,
  `Papers.arxiv_2501_17061.wernerState`,
  `Papers.arxiv_2501_17061.isDensityOperator_noisyMixedState`,
  `Papers.arxiv_2501_17061.isDensityOperator_wernerState`,
  `Papers.arxiv_2501_17061.noisyMixedState_eq_of_isInfoCompleteOn`,
  `Papers.arxiv_2501_17061.noisyMixedState_isPOVMInfoCompleteOn`,
  `Papers.arxiv_2501_17061.wernerState_eq_of_quditTwoBases`,
  `Papers.arxiv_2501_17061.wernerState_eq_of_qubitTwoBases`,
  `Papers.arxiv_2501_17061.wernerState_eq_of_localTwoBases_wLike`,
  `Papers.arxiv_2501_17061.wernerState_eq_of_localTwoBases_ghzLike`: mixed-state uniqueness
  under known noise and depolarizing noise.
- `Papers.arxiv_2501_17061.IsApproxAmplitudeNormalized`,
  `Papers.arxiv_2501_17061.IsApproxPhaseNormalized`,
  `Papers.arxiv_2501_17061.abs_norm_sq_sub_one_le_of_truncation`,
  `Papers.arxiv_2501_17061.exists_rat_decimal_approx`,
  `Papers.arxiv_2501_17061.addThirdBasis`,
  `Papers.arxiv_2501_17061.addThirdBasis_isInfoCompleteOn`: finite-precision bounds and
  three-basis extensions.

## Source correspondence

- `main_arxiv_r1.tex` (`arXiv:2501.17061v1`):
  - Supplementary Information §5 (`\label{eq:mix1}`,
    lines 2401–2496): `basisEffect`, `basisProjectiveMeasurement`, `basisDensityProb`,
    `noisyMixedState`, `wernerState`, `noisyMixedState_eq_of_isInfoCompleteOn`,
    `noisyMixedState_isPOVMInfoCompleteOn`, `wernerState_eq_of_quditTwoBases`,
    `wernerState_eq_of_qubitTwoBases`.
  - Methods & Supplementary Information §6 (`\label{eq:52}`, lines 1214–1315,
    2574–2598): `IsApproxAmplitudeNormalized`, `IsApproxPhaseNormalized`,
    `abs_norm_sq_sub_one_le_of_truncation`, `exists_rat_decimal_approx`, `addThirdBasis`,
    `addThirdBasis_isInfoCompleteOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_17061

open scoped BigOperators InnerProductSpace ComplexOrder

section MixedStatesWithKnownNoise

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rank-one projective measurement effect $|b_j\rangle\langle b_j|$ associated with the $j$-th
element of an orthonormal basis `B`. -/
noncomputable def basisEffect (B : OrthonormalBasis ι ℂ H) (j : ι) : H →ₗ[ℂ] H :=
  (InnerProductSpace.rankOne ℂ (B j) (B j) : H →ₗ[ℂ] H)

/-- Definitional unfolding of `basisEffect`. -/
lemma basisEffect_def (B : OrthonormalBasis ι ℂ H) (j : ι) :
    basisEffect B j = (InnerProductSpace.rankOne ℂ (B j) (B j) : H →ₗ[ℂ] H) := rfl

/-- Evaluation of `basisEffect B j` on a vector $v \in H$. -/
@[simp, grind =]
lemma basisEffect_apply (B : OrthonormalBasis ι ℂ H) (j : ι) (v : H) :
    basisEffect B j v = ⟪B j, v⟫_ℂ • B j := rfl

private lemma isStarProjection_basisEffect [FiniteDimensional ℂ H]
    (B : OrthonormalBasis ι ℂ H) (j : ι) :
    IsStarProjection (basisEffect B j) := by
  classical
  rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
  refine ⟨?_, ?_⟩
  · ext v
    change (basisEffect B j) (basisEffect B j v) = (basisEffect B j) v
    rw [basisEffect_apply, basisEffect_apply, inner_smul_right,
      orthonormal_iff_ite.mp B.orthonormal j j]
    simp
  · intro u v
    simp only [basisEffect_apply, inner_smul_left, inner_smul_right]
    rw [inner_conj_symm u (B j)]
    ring

/-- Finitely supported projective measurement $\{|b_j\rangle\langle b_j|\}_{j \in \iota}$
associated with an orthonormal basis `B`. -/
noncomputable def basisProjectiveMeasurement (B : OrthonormalBasis ι ℂ H) : ι →₀ (H →ₗ[ℂ] H) := by
  classical
  exact Finsupp.onFinset Finset.univ (basisEffect B) (fun _ _ ↦ Finset.mem_univ _)

/-- Pointwise evaluation of `basisProjectiveMeasurement B`. -/
@[simp, grind =]
lemma basisProjectiveMeasurement_apply (B : OrthonormalBasis ι ℂ H) (j : ι) :
    basisProjectiveMeasurement B j = basisEffect B j := rfl

/-- `basisProjectiveMeasurement B` satisfies `QuantumInformation.IsProjectiveMeasurement`. -/
theorem isProjectiveMeasurement_basisProjectiveMeasurement [FiniteDimensional ℂ H]
    (B : OrthonormalBasis ι ℂ H) :
    QuantumInformation.IsProjectiveMeasurement (basisProjectiveMeasurement B) := by
  refine ⟨fun j ↦ isStarProjection_basisEffect B j, fun j k hjk ↦ ?_, ?_⟩
  · ext v
    change basisEffect B j (basisEffect B k v) = 0
    rw [basisEffect_apply, basisEffect_apply, inner_smul_right,
      B.orthonormal.inner_eq_zero hjk, mul_zero, zero_smul]
  · rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)]
    ext v
    simp only [LinearMap.sum_apply, basisProjectiveMeasurement_apply, basisEffect_apply,
      one_apply_eq_self]
    exact B.sum_repr' v

/-- Born-rule probability $\mathrm{Re}\,\mathrm{Tr}(\rho |b_j\rangle\langle b_j|)$ of obtaining
outcome $j$ when measuring a density operator $\rho$ in the orthonormal basis `B`. -/
noncomputable def basisDensityProb (B : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (j : ι) : ℝ :=
  (LinearMap.trace ℂ H (ρ * basisEffect B j)).re

/-- Definitional unfolding of `basisDensityProb`. -/
lemma basisDensityProb_def (B : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (j : ι) :
    basisDensityProb B ρ j = (LinearMap.trace ℂ H (ρ * basisEffect B j)).re := rfl

/-- Bridge connecting `basisDensityProb` to `QuantumInformation.bornFinsupp`. -/
lemma basisDensityProb_eq_bornFinsupp (B : OrthonormalBasis ι ℂ H) (ρ : H →ₗ[ℂ] H) (j : ι) :
    basisDensityProb B ρ j =
      QuantumInformation.bornFinsupp ρ (basisProjectiveMeasurement B) j := rfl

/-- On a pure state $\rho = |\psi\rangle\langle\psi|$, `basisDensityProb` coincides with
`basisProb B ψ j`. -/
@[simp, grind =]
lemma basisDensityProb_rankOne [FiniteDimensional ℂ H] (B : OrthonormalBasis ι ℂ H) (ψ : H)
    (j : ι) :
    basisDensityProb B (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) j =
      basisProb B ψ j := by
  rw [basisDensityProb_def, basisEffect_def, QuantumInformation.trace_mul_rankOne_self]
  change (⟪B j, ⟪ψ, B j⟫_ℂ • ψ⟫_ℂ).re = ‖⟪B j, ψ⟫_ℂ‖ ^ 2
  rw [inner_smul_right, ← inner_conj_symm (B j) ψ, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Complex.norm_conj]

/-- Two density operators $\rho_1, \rho_2$ produce identical measurement distributions across a
family of orthonormal bases `Bs : κ → OrthonormalBasis ι ℂ H`. -/
def SameDensityMeasurementOutcomes {κ : Type*} (Bs : κ → OrthonormalBasis ι ℂ H)
    (ρ₁ ρ₂ : H →ₗ[ℂ] H) : Prop :=
  ∀ k j, basisDensityProb (Bs k) ρ₁ j = basisDensityProb (Bs k) ρ₂ j

/-- Unfolding characterization of `SameDensityMeasurementOutcomes`. -/
@[simp, grind =]
lemma sameDensityMeasurementOutcomes_iff {κ : Type*} (Bs : κ → OrthonormalBasis ι ℂ H)
    (ρ₁ ρ₂ : H →ₗ[ℂ] H) :
    SameDensityMeasurementOutcomes Bs ρ₁ ρ₂ ↔
      ∀ k j, basisDensityProb (Bs k) ρ₁ j = basisDensityProb (Bs k) ρ₂ j := Iff.rfl

/-- Mixed state $\rho = p |\psi\rangle\langle\psi| + (1 - p)\sigma$ with pure signal state $\psi$,
signal weight $p \in [0, 1]$, and known noise density operator $\sigma$. -/
noncomputable def noisyMixedState (p : ℝ) (ψ : H) (σ : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  (p : ℂ) • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) + ((1 - p : ℝ) : ℂ) • σ

/-- Definitional unfolding of `noisyMixedState`. -/
lemma noisyMixedState_def (p : ℝ) (ψ : H) (σ : H →ₗ[ℂ] H) :
    noisyMixedState p ψ σ =
      (p : ℂ) • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) + ((1 - p : ℝ) : ℂ) • σ := rfl

end MixedStatesWithKnownNoise

/-- Maximally mixed density operator $I / |\iota|$ on `EuclideanSpace ℂ ι`. -/
noncomputable def maximallyMixedOp (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
  (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • LinearMap.id

/-- Definitional unfolding of `maximallyMixedOp`. -/
lemma maximallyMixedOp_def (ι : Type*) [Fintype ι] :
    maximallyMixedOp ι = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • LinearMap.id := rfl

section WernerAndNoisyUniqueness

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Werner-like depolarizing mixed state $\rho = p|\psi\rangle\langle\psi| + (1 - p)\frac{I}{d}$
on `EuclideanSpace ℂ ι`. -/
noncomputable def wernerState (p : ℝ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
  noisyMixedState p ψ (maximallyMixedOp ι)

/-- Definitional unfolding of `wernerState`. -/
lemma wernerState_def (p : ℝ) (ψ : EuclideanSpace ℂ ι) :
    wernerState p ψ = noisyMixedState p ψ (maximallyMixedOp ι) := rfl

/-- When $p = 0$, the Werner state collapses to the maximally mixed state $I/d$ and loses all
information about $\psi$. -/
lemma wernerState_zero_eq_maximallyMixedOp (ψ : EuclideanSpace ℂ ι) :
    wernerState 0 ψ = maximallyMixedOp ι := by
  simp [wernerState_def, noisyMixedState_def]

/-- Whenever $0 \le p \le 1$, $\psi$ is a pure state, and $\sigma$ is a density operator,
`noisyMixedState p ψ σ` is a valid density operator. -/
theorem isDensityOperator_noisyMixedState [FiniteDimensional ℂ H] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {ψ : H} (hψ : IsPureState ψ) {σ : H →ₗ[ℂ] H}
    (hσ : QuantumInformation.IsDensityOperator σ) :
    QuantumInformation.IsDensityOperator (noisyMixedState p ψ σ) := by
  rw [QuantumInformation.isDensityOperator_iff, noisyMixedState_def]
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpos_rank : (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H).IsPositive :=
    (QuantumInformation.isDensityOperator_rankOne hψ.norm_eq_one).isPositive
  have hpos_p : ((p : ℂ) • (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)).IsPositive := by
    refine ⟨hpos_rank.isSymmetric.smul (by simp), fun x ↦ ?_⟩
    rw [LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
    have hx := (Complex.nonneg_iff.mp (hpos_rank.inner_nonneg_left x)).1
    exact mul_nonneg hp0 hx
  have hpos_q : (((1 - p : ℝ) : ℂ) • σ).IsPositive := by
    refine ⟨hσ.isPositive.isSymmetric.smul (by simp), fun x ↦ ?_⟩
    rw [LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
    have hx := (Complex.nonneg_iff.mp (hσ.isPositive.inner_nonneg_left x)).1
    exact mul_nonneg h1 hx
  refine ⟨hpos_p.add hpos_q, ?_⟩
  rw [map_add, map_smul, map_smul,
    (QuantumInformation.isDensityOperator_rankOne hψ.norm_eq_one).trace_eq_one,
    hσ.trace_eq_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  push_cast; ring

/-- Whenever `[Nonempty ι]`, `maximallyMixedOp ι` is a density operator. -/
theorem isDensityOperator_maximallyMixedOp [Nonempty ι] :
    QuantumInformation.IsDensityOperator (maximallyMixedOp ι) := by
  rw [QuantumInformation.isDensityOperator_iff, maximallyMixedOp_def]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨⟨fun u v ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · simp [inner_smul_left, inner_smul_right]
  · rw [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, Complex.conj_ofReal,
      RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex]
    exact mul_nonneg (inv_nonneg.mpr hcard.le) inner_self_nonneg
  · rw [map_smul, LinearMap.trace_id, smul_eq_mul, finrank_euclideanSpace]
    have hcardC : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    exact inv_mul_cancel₀ hcardC

/-- Whenever `[Nonempty ι]`, $0 \le p \le 1$, and $\psi$ is pure, `wernerState p ψ` is a density
operator. -/
theorem isDensityOperator_wernerState [Nonempty ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ψ : EuclideanSpace ℂ ι} (hψ : IsPureState ψ) :
    QuantumInformation.IsDensityOperator (wernerState p ψ) :=
  isDensityOperator_noisyMixedState hp0 hp1 hψ isDensityOperator_maximallyMixedOp

/-- Born-rule probability of `noisyMixedState p ψ σ` under orthonormal basis `B`. -/
@[simp, grind =]
lemma basisDensityProb_noisyMixedState [FiniteDimensional ℂ H] (B : OrthonormalBasis ι ℂ H)
    (p : ℝ) (ψ : H) (σ : H →ₗ[ℂ] H) (j : ι) :
    basisDensityProb B (noisyMixedState p ψ σ) j =
      p * basisProb B ψ j + (1 - p) * basisDensityProb B σ j := by
  rw [basisDensityProb_def, noisyMixedState_def, add_mul, map_add, smul_mul_assoc,
    smul_mul_assoc, map_smul, map_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← basisDensityProb_def,
    basisDensityProb_rankOne, ← basisDensityProb_def]

/-- Born-rule probability of `maximallyMixedOp ι` under any orthonormal basis `B` equals
`1 / |ι|`. -/
@[simp, grind =]
lemma basisDensityProb_maximallyMixedOp (B : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (j : ι) :
    basisDensityProb B (maximallyMixedOp ι) j = 1 / (Fintype.card ι : ℝ) := by
  rw [basisDensityProb_def, maximallyMixedOp_def, smul_mul_assoc]
  change (LinearMap.trace ℂ (EuclideanSpace ℂ ι)
      ((((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) •
        ((1 : Module.End ℂ (EuclideanSpace ℂ ι)) * basisEffect B j))).re =
    1 / (Fintype.card ι : ℝ)
  rw [one_mul, map_smul, smul_eq_mul, Complex.re_ofReal_mul, basisEffect_def,
    QuantumInformation.trace_rankOne_self_eq_norm_sq, B.orthonormal.norm_eq_one,
    Complex.ofReal_one, one_pow, Complex.one_re, mul_one, one_div]

/-- Born-rule probability of `wernerState p ψ` under orthonormal basis `B` (Eqs. `\label{eq:rj}`
and `\label{eq:mixedpro}`). -/
@[simp, grind =]
lemma basisDensityProb_wernerState (B : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (p : ℝ)
    (ψ : EuclideanSpace ℂ ι) (j : ι) :
    basisDensityProb B (wernerState p ψ) j =
      p * basisProb B ψ j + (1 - p) / (Fintype.card ι : ℝ) := by
  rw [wernerState_def, basisDensityProb_noisyMixedState, basisDensityProb_maximallyMixedOp]
  ring

/-- Computational-basis amplitude recovery identity $p r_j^2 = P_j - (1 - p)/|\iota|$ for Werner
states. -/
lemma wernerState_amplitude_eq (p : ℝ) (ψ : EuclideanSpace ℂ ι) (j : ι) :
    p * ‖ψ.ofLp j‖ ^ 2 =
      basisDensityProb (stdBasis ι) (wernerState p ψ) j - (1 - p) / (Fintype.card ι : ℝ) := by
  rw [basisDensityProb_wernerState, basisProb_apply, stdBasis_def, EuclideanSpace.basisFun_inner]
  ring

/-- **General Known-Noise Mixed-State Uniqueness Theorem (Section IV)**: if `Bs` is
informationally complete on `(Λ₁, Λ₂)` and $p \ne 0$, then any two known-noise mixed states
$\rho_1 = p|\psi_1\rangle\langle\psi_1| + (1-p)\sigma$ ($\psi_1 \in \Lambda_1$) and
$\rho_2 = p|\psi_2\rangle\langle\psi_2| + (1-p)\sigma$ ($\psi_2 \in \Lambda_2$) with identical
measurement outcomes under `Bs` have `GlobalPhaseEquiv ψ₁ ψ₂` and equal density operators
$\rho_1 = \rho_2$. -/
theorem noisyMixedState_eq_of_isInfoCompleteOn [FiniteDimensional ℂ H] {κ : Type*}
    {Bs : κ → OrthonormalBasis ι ℂ H} {Λ₁ Λ₂ : Set H}
    (hIC : IsInfoCompleteOn Bs Λ₁ Λ₂) {p : ℝ} (hp : p ≠ 0) (σ : H →ₗ[ℂ] H)
    {ψ₁ ψ₂ : H} (h₁ : ψ₁ ∈ Λ₁) (h₂ : ψ₂ ∈ Λ₂)
    (hsame : SameDensityMeasurementOutcomes Bs (noisyMixedState p ψ₁ σ) (noisyMixedState p ψ₂ σ)) :
    GlobalPhaseEquiv ψ₁ ψ₂ ∧ noisyMixedState p ψ₁ σ = noisyMixedState p ψ₂ σ := by
  have hsame_pure : SameMeasurementOutcomes Bs ψ₁ ψ₂ := fun k j ↦ by
    have hk := hsame k j
    simp only [basisDensityProb_noisyMixedState] at hk
    exact mul_left_cancel₀ hp (add_right_cancel hk)
  have heq_phase : GlobalPhaseEquiv ψ₁ ψ₂ := hIC ψ₁ h₁ ψ₂ h₂ hsame_pure
  refine ⟨heq_phase, ?_⟩
  rw [noisyMixedState_def, noisyMixedState_def, rankOne_eq_of_globalPhaseEquiv heq_phase]

/-- **POVM Informational Completeness on Known-Noise Mixed States**: the projective measurement
family `fun k ↦ basisProjectiveMeasurement (Bs k)` is POVM-informationally complete (in the sense
of Eq. `\label{eq:mix1}`) on the set of known-noise mixed states $\{p|\psi\rangle\langle\psi| +
(1-p)\sigma \mid \psi \in \Lambda\}$ whenever `IsInfoCompleteWrt Bs Λ` and $p \ne 0$. -/
theorem noisyMixedState_isPOVMInfoCompleteOn [FiniteDimensional ℂ H] {κ : Type*}
    {Bs : κ → OrthonormalBasis ι ℂ H} {Λ : Set H}
    (hIC : IsInfoCompleteWrt Bs Λ) {p : ℝ} (hp : p ≠ 0) (σ : H →ₗ[ℂ] H)
    {ρ₁ ρ₂ : H →ₗ[ℂ] H}
    (h₁ : ∃ ψ₁ ∈ Λ, ρ₁ = noisyMixedState p ψ₁ σ)
    (h₂ : ∃ ψ₂ ∈ Λ, ρ₂ = noisyMixedState p ψ₂ σ)
    (hsame : SameDensityMeasurementOutcomes Bs ρ₁ ρ₂) :
    ρ₁ = ρ₂ := by
  obtain ⟨ψ₁, hψ₁, rfl⟩ := h₁
  obtain ⟨ψ₂, hψ₂, rfl⟩ := h₂
  exact (noisyMixedState_eq_of_isInfoCompleteOn hIC hp σ hψ₁ hψ₂ hsame).2

/-- Known-noise mixed-state uniqueness for `quditTwoBases d θ` on `algebraicPureStates (Fin d)`. -/
theorem noisyMixedState_eq_of_quditTwoBases (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (hθ : NonDegenerateAngles θ) {p : ℝ} (hp : p ≠ 0)
    (σ : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
    {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin d)} (h₁ : ψ₁ ∈ algebraicPureStates (Fin d))
    (h₂ : ψ₂ ∈ algebraicPureStates (Fin d))
    (hsame : SameDensityMeasurementOutcomes (quditTwoBases d θ)
      (noisyMixedState p ψ₁ σ) (noisyMixedState p ψ₂ σ)) :
    noisyMixedState p ψ₁ σ = noisyMixedState p ψ₂ σ :=
  (noisyMixedState_eq_of_isInfoCompleteOn
    (quditTwoBases_isInfoCompleteWrt_algebraicPureStates d θ hθ) hp σ h₁ h₂ hsame).2

/-- Werner-state uniqueness for `quditTwoBases d θ` on `algebraicPureStates (Fin d)` when
$p \ne 0$. -/
theorem wernerState_eq_of_quditTwoBases (d : ℕ) [NeZero d] (θ : Fin d → ℝ)
    (hθ : NonDegenerateAngles θ) {p : ℝ} (hp : p ≠ 0)
    {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin d)} (h₁ : ψ₁ ∈ algebraicPureStates (Fin d))
    (h₂ : ψ₂ ∈ algebraicPureStates (Fin d))
    (hsame : SameDensityMeasurementOutcomes (quditTwoBases d θ)
      (wernerState p ψ₁) (wernerState p ψ₂)) :
    wernerState p ψ₁ = wernerState p ψ₂ :=
  noisyMixedState_eq_of_quditTwoBases d θ hθ hp (maximallyMixedOp (Fin d)) h₁ h₂ hsame

/-- Known-noise mixed-state uniqueness for `qubitTwoBases n θ` on
`algebraicPureStates (Fin n → Bool)`. -/
theorem noisyMixedState_eq_of_qubitTwoBases (n : ℕ) (θ : (Fin n → Bool) → ℝ)
    (hθ : NonDegeneratePairwiseAngles θ) {p : ℝ} (hp : p ≠ 0)
    (σ : QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n)
    {ψ₁ ψ₂ : QuantumInformation.QubitSpace n}
    (h₁ : ψ₁ ∈ algebraicPureStates (Fin n → Bool))
    (h₂ : ψ₂ ∈ algebraicPureStates (Fin n → Bool))
    (hsame : SameDensityMeasurementOutcomes (qubitTwoBases n θ)
      (noisyMixedState p ψ₁ σ) (noisyMixedState p ψ₂ σ)) :
    noisyMixedState p ψ₁ σ = noisyMixedState p ψ₂ σ :=
  (noisyMixedState_eq_of_isInfoCompleteOn
    (qubitTwoBases_isInfoCompleteWrt_algebraicPureStates n θ hθ) hp σ h₁ h₂ hsame).2

/-- Werner-state uniqueness for `qubitTwoBases n θ` on `algebraicPureStates (Fin n → Bool)`. -/
theorem wernerState_eq_of_qubitTwoBases (n : ℕ) (θ : (Fin n → Bool) → ℝ)
    (hθ : NonDegeneratePairwiseAngles θ) {p : ℝ} (hp : p ≠ 0)
    {ψ₁ ψ₂ : QuantumInformation.QubitSpace n}
    (h₁ : ψ₁ ∈ algebraicPureStates (Fin n → Bool))
    (h₂ : ψ₂ ∈ algebraicPureStates (Fin n → Bool))
    (hsame : SameDensityMeasurementOutcomes (qubitTwoBases n θ)
      (wernerState p ψ₁) (wernerState p ψ₂)) :
    wernerState p ψ₁ = wernerState p ψ₂ :=
  noisyMixedState_eq_of_qubitTwoBases n θ hθ hp (maximallyMixedOp (Fin n → Bool)) h₁ h₂ hsame

/-- Werner-state uniqueness for two local measurement bases `localTwoBases n α` on W-like algebraic
states (`wLikeAlgebraicStates n`). -/
theorem wernerState_eq_of_localTwoBases_wLike (n : ℕ) (α : Fin n → ℝ)
    (hα : NonDegenerateAngles α) {p : ℝ} (hp : p ≠ 0)
    {ψ₁ ψ₂ : QuantumInformation.QubitSpace n}
    (h₁ : ψ₁ ∈ wLikeAlgebraicStates n) (h₂ : ψ₂ ∈ wLikeAlgebraicStates n)
    (hsame : SameDensityMeasurementOutcomes (localTwoBases n α)
      (wernerState p ψ₁) (wernerState p ψ₂)) :
    wernerState p ψ₁ = wernerState p ψ₂ :=
  (noisyMixedState_eq_of_isInfoCompleteOn
    (localTwoBases_isInfoCompleteWrt_wLikeAlgebraicStates n α hα) hp
    (maximallyMixedOp (Fin n → Bool)) h₁ h₂ hsame).2

/-- Werner-state uniqueness for two local measurement bases `localTwoBases n α` on GHZ-like
algebraic states (`ghzLikeAlgebraicStates n`). -/
theorem wernerState_eq_of_localTwoBases_ghzLike (n : ℕ) (α : Fin n → ℝ)
    (hα_alg : IsAlgebraic ℚ (∑ j : Fin n, α j)) (hα_ne : ∑ j : Fin n, α j ≠ 0)
    {p : ℝ} (hp : p ≠ 0) {ψ₁ ψ₂ : QuantumInformation.QubitSpace n}
    (h₁ : ψ₁ ∈ ghzLikeAlgebraicStates n) (h₂ : ψ₂ ∈ ghzLikeAlgebraicStates n)
    (hsame : SameDensityMeasurementOutcomes (localTwoBases n α)
      (wernerState p ψ₁) (wernerState p ψ₂)) :
    wernerState p ψ₁ = wernerState p ψ₂ :=
  (noisyMixedState_eq_of_isInfoCompleteOn
    (localTwoBases_isInfoCompleteWrt_ghzLikeAlgebraicStates n α hα_alg hα_ne) hp
    (maximallyMixedOp (Fin n → Bool)) h₁ h₂ hsame).2

end WernerAndNoisyUniqueness

section FinitePrecisionAndMultiBasis

/-- Approximate amplitude normalization condition $|\sum_k r_k^2 - 1| < \frac{1}{2} 10^{-N}$
(Eq. `\label{eq:52}`). -/
def IsApproxAmplitudeNormalized {ι : Type*} [Fintype ι] (r : ι → ℝ) (N : ℕ) : Prop :=
  |∑ k : ι, r k ^ 2 - 1| < (1 / 2 : ℝ) * (10 : ℝ) ^ (-(N : ℤ))

/-- Definitional unfolding of `IsApproxAmplitudeNormalized`. -/
lemma isApproxAmplitudeNormalized_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (N : ℕ) :
    IsApproxAmplitudeNormalized r N ↔
      |∑ k : ι, r k ^ 2 - 1| < (1 / 2 : ℝ) * (10 : ℝ) ^ (-(N : ℤ)) := Iff.rfl

/-- Characterization of `IsApproxAmplitudeNormalized`. -/
@[simp, grind =]
lemma isApproxAmplitudeNormalized_iff {ι : Type*} [Fintype ι] (r : ι → ℝ) (N : ℕ) :
    IsApproxAmplitudeNormalized r N ↔
      |∑ k : ι, r k ^ 2 - 1| < (1 / 2 : ℝ) * (10 : ℝ) ^ (-(N : ℤ)) := Iff.rfl

/-- Approximate phase normalization condition $|\cos^2\varphi_k + \sin^2\varphi_k - 1| <
\frac{1}{2} 10^{-N}$ for every basis index $k$ (Eq. `\label{eq:53}`). -/
def IsApproxPhaseNormalized {ι : Type*} (c s : ι → ℝ) (N : ℕ) : Prop :=
  ∀ k : ι, |c k ^ 2 + s k ^ 2 - 1| < (1 / 2 : ℝ) * (10 : ℝ) ^ (-(N : ℤ))

/-- Definitional unfolding of `IsApproxPhaseNormalized`. -/
lemma isApproxPhaseNormalized_def {ι : Type*} (c s : ι → ℝ) (N : ℕ) :
    IsApproxPhaseNormalized c s N ↔
      ∀ k : ι, |c k ^ 2 + s k ^ 2 - 1| < (1 / 2 : ℝ) * (10 : ℝ) ^ (-(N : ℤ)) := Iff.rfl

/-- Characterization of `IsApproxPhaseNormalized`. -/
@[simp, grind =]
lemma isApproxPhaseNormalized_iff {ι : Type*} (c s : ι → ℝ) (N : ℕ) :
    IsApproxPhaseNormalized c s N ↔
      ∀ k : ι, |c k ^ 2 + s k ^ 2 - 1| < (1 / 2 : ℝ) * (10 : ℝ) ^ (-(N : ℤ)) := Iff.rfl

/-- Every normalized state has exact amplitude and phase normalization
(`IsApproxAmplitudeNormalized` and `IsApproxPhaseNormalized` for every precision $N$). -/
lemma isApproxNormalized_of_isPureState {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : IsPureState ψ) (N : ℕ) :
    IsApproxAmplitudeNormalized (fun k ↦ ‖ψ.ofLp k‖) N ∧
      IsApproxPhaseNormalized (fun k ↦ Real.cos (Complex.arg (ψ.ofLp k)))
        (fun k ↦ Real.sin (Complex.arg (ψ.ofLp k))) N := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [isApproxAmplitudeNormalized_iff, ← EuclideanSpace.norm_sq_eq, hψ.norm_eq_one, one_pow,
      sub_self, abs_zero]
    positivity
  · rw [Real.cos_sq_add_sin_sq, sub_self, abs_zero]
    positivity

/-- **Decimal Truncation Normalization Bound (Section III.C, line 1220)**: if an $n$-qubit unit
state $\psi$ is truncated coordinatewise to $M$ decimal places so that
$\|\varphi_k - \psi_k\| \le 10^{-M}$ for every $k$, then the total squared-norm discrepancy
satisfies $|\|\varphi\|^2 - 1| \le 3 \cdot 2^n \cdot 10^{-M} = O(2^n 10^{-M})$. -/
theorem abs_norm_sq_sub_one_le_of_truncation (n M : ℕ)
    {ψ φ : QuantumInformation.QubitSpace n} (hψ : IsPureState ψ)
    (hcoord : ∀ k : Fin n → Bool, ‖φ.ofLp k - ψ.ofLp k‖ ≤ (10 : ℝ) ^ (-(M : ℤ))) :
    |‖φ‖ ^ 2 - 1| ≤ 3 * (2 ^ n : ℝ) * (10 : ℝ) ^ (-(M : ℤ)) := by
  let δ : ℝ := (10 : ℝ) ^ (-(M : ℤ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := by
    dsimp [δ]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
  have hδ_sq_le : δ ^ 2 ≤ δ := by nlinarith
  have hψ_le : ∀ k : Fin n → Bool, ‖ψ.ofLp k‖ ≤ 1 := fun k ↦ by
    have hsq : ‖ψ.ofLp k‖ ^ 2 ≤ 1 := by
      calc ‖ψ.ofLp k‖ ^ 2
        _ ≤ ∑ j : Fin n → Bool, ‖ψ.ofLp j‖ ^ 2 :=
            Finset.single_le_sum (f := fun j ↦ ‖ψ.ofLp j‖ ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
        _ = ‖ψ‖ ^ 2 := (EuclideanSpace.norm_sq_eq ψ).symm
        _ = 1 := by rw [hψ.norm_eq_one, one_pow]
    nlinarith [norm_nonneg (ψ.ofLp k)]
  have hterm : ∀ k : Fin n → Bool, |‖φ.ofLp k‖ ^ 2 - ‖ψ.ofLp k‖ ^ 2| ≤ 3 * δ := fun k ↦ by
    have hdiff : |‖φ.ofLp k‖ - ‖ψ.ofLp k‖| ≤ δ :=
      (abs_norm_sub_norm_le _ _).trans (hcoord k)
    have hsum_le : ‖φ.ofLp k‖ + ‖ψ.ofLp k‖ ≤ 2 + δ := by
      have h1 : ‖φ.ofLp k‖ - ‖ψ.ofLp k‖ ≤ δ := (le_abs_self _).trans hdiff
      linarith [hψ_le k]
    have hfact : |‖φ.ofLp k‖ ^ 2 - ‖ψ.ofLp k‖ ^ 2| =
        |‖φ.ofLp k‖ - ‖ψ.ofLp k‖| * (‖φ.ofLp k‖ + ‖ψ.ofLp k‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
        mul_comm]
    rw [hfact]
    have hmul : |‖φ.ofLp k‖ - ‖ψ.ofLp k‖| * (‖φ.ofLp k‖ + ‖ψ.ofLp k‖) ≤ δ * (2 + δ) :=
      mul_le_mul hdiff hsum_le (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ_pos.le
    linarith [hδ_sq_le]
  calc |‖φ‖ ^ 2 - 1|
    _ = |∑ k : Fin n → Bool, ‖φ.ofLp k‖ ^ 2 - ∑ k : Fin n → Bool, ‖ψ.ofLp k‖ ^ 2| := by
        rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, hψ.norm_eq_one, one_pow]
    _ = |∑ k : Fin n → Bool, (‖φ.ofLp k‖ ^ 2 - ‖ψ.ofLp k‖ ^ 2)| := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ k : Fin n → Bool, |‖φ.ofLp k‖ ^ 2 - ‖ψ.ofLp k‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n → Bool, (3 * δ) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 3 * (2 ^ n : ℝ) * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast; ring

/-- Every real number $x \in \mathbb{R}$ admits a decimal rational approximation $q \in \mathbb{Q}$
within $\frac{1}{2} \cdot 10^{-M}$ (used to generate truncated rational/algebraic coordinates in
Section V.A). -/
lemma exists_rat_decimal_approx (x : ℝ) (M : ℕ) :
    ∃ q : ℚ, |(q : ℝ) - x| ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ (-(M : ℤ)) := by
  let scale : ℝ := (10 : ℝ) ^ M
  have hscale_pos : 0 < scale := by positivity
  let k : ℤ := round (x * scale)
  refine ⟨(k : ℚ) / ((10 ^ M : ℕ) : ℚ), ?_⟩
  have hround : |(k : ℝ) - x * scale| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round (x * scale)
  have hq : (((k : ℚ) / ((10 ^ M : ℕ) : ℚ) : ℚ) : ℝ) - x =
      ((k : ℝ) - x * scale) * (10 : ℝ) ^ (-(M : ℤ)) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    change (k : ℝ) / scale - x = ((k : ℝ) - x * scale) * (10 : ℝ) ^ (-(M : ℤ))
    rw [zpow_neg, zpow_natCast]
    change (k : ℝ) / scale - x = ((k : ℝ) - x * scale) * scale⁻¹
    field_simp [hscale_pos.ne']
  rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ (-(M : ℤ)))]
  exact mul_le_mul_of_nonneg_right hround (by positivity)

/-- Extension of a two-basis family `Bs : Fin 2 → OrthonormalBasis ι ℂ H` by appending a third
orthonormal measurement basis `B₃` (Section `Adding more measurement bases`, lines 1295–1315). -/
def addThirdBasis {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Bs : Fin 2 → OrthonormalBasis ι ℂ H) (B₃ : OrthonormalBasis ι ℂ H) :
    Fin 3 → OrthonormalBasis ι ℂ H
  | 0 => Bs 0
  | 1 => Bs 1
  | 2 => B₃

/-- Definitional expansion of `addThirdBasis`. -/
lemma addThirdBasis_def {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Bs : Fin 2 → OrthonormalBasis ι ℂ H) (B₃ : OrthonormalBasis ι ℂ H) :
    addThirdBasis Bs B₃ = ![Bs 0, Bs 1, B₃] := by
  ext k; fin_cases k <;> rfl

/-- Appending a third measurement basis preserves informational completeness. -/
theorem addThirdBasis_isInfoCompleteOn {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι]
    {Bs : Fin 2 → OrthonormalBasis ι ℂ H} (B₃ : OrthonormalBasis ι ℂ H) {Λ₁ Λ₂ : Set H}
    (hIC : IsInfoCompleteOn Bs Λ₁ Λ₂) :
    IsInfoCompleteOn (addThirdBasis Bs B₃) Λ₁ Λ₂ := by
  intro ψ₁ h₁ ψ₂ h₂ hsame
  refine hIC ψ₁ h₁ ψ₂ h₂ fun k j ↦ ?_
  fin_cases k
  · exact hsame 0 j
  · exact hsame 1 j

/-- Adding a third measurement basis cannot decrease the cumulative probability-distribution
discrepancy `probDistError`. -/
lemma probDistError_addThirdBasis_ge {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι]
    (Bs : Fin 2 → OrthonormalBasis ι ℂ H) (B₃ : OrthonormalBasis ι ℂ H) (ψ₁ ψ₂ : H) :
    probDistError Bs ψ₁ ψ₂ ≤ probDistError (addThirdBasis Bs B₃) ψ₁ ψ₂ := by
  simp only [probDistError_def, Fin.sum_univ_two, Fin.sum_univ_three, addThirdBasis]
  have hnonneg : 0 ≤ Real.sqrt (∑ j : ι, (basisProb B₃ ψ₁ j - basisProb B₃ ψ₂ j) ^ 2) :=
    Real.sqrt_nonneg _
  linarith

end FinitePrecisionAndMultiBasis

end Papers.arxiv_2501_17061
