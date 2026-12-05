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

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.LinearAlgebra.Trace

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Foundations of Pure-State Informational Completeness and Tomography Metrics

This module formalizes the foundational definitions and structural bridges for pure-state
quantum state tomography from orthonormal-basis projective measurements, following Feng et al.
(`arXiv:2501.17061v1`):
1. Normalized pure states (`IsPureState`, `pureStates`) and computational-basis ket witnesses
   (`isPureState_ket`, `exists_isPureState_fin_two`, `exists_not_isPureState_fin_two`).
2. Global phase equivalence (`GlobalPhaseEquiv`) on complex inner product spaces and its
   exact correspondence with equality of rank-one density operators
   `InnerProductSpace.rankOne ℂ ψ ψ` (`rankOne_eq_of_globalPhaseEquiv`,
   `globalPhaseEquiv_of_rankOne_eq`, `globalPhaseEquiv_iff_rankOne_eq`).
3. Coordinate support indices (`supportIndices`) and canonical phase-fixing at the smallest
   nonzero computational-basis amplitude (`IsPhaseFixed`, `exists_globalPhaseEquiv_isPhaseFixed`,
   `eq_of_globalPhaseEquiv_of_isPhaseFixed`).
4. Orthonormal-basis Born-rule measurement distributions (`basisProb`), the computational basis
   (`stdBasis`), and unitarily rotated measurement bases (`unitaryBasis`).
5. Informational completeness (`SameMeasurementOutcomes`, `IsInfoCompleteOn`,
   `IsInfoCompleteWrt`, `IsStrictlyInfoCompleteWrt`, `IsSubsetInfoCompleteWrt`), phase-fixed
   informational completeness (`IsPhaseFixedInfoCompleteOn`), POVM informational completeness
   (`IsPOVMInfoCompleteOn`, `IsPOVMInfoCompleteWrt`), and the equivalence between projective-basis
   informational completeness on pure states and rank-one POVM informational completeness
   (`isInfoCompleteOn_iff_rankOne_povm`, `isInfoCompleteWrt_iff_rankOne_povm`).
6. Probability-distribution $\ell^2$ error (`probDistError`), pure-state fidelity
   (`pureStateFidelity`), and pure-state infidelity (`pureStateInfidelity`), together with their
   exact zero/unit characterization in terms of measurement agreement and global phase.

## Main declarations

- `IsPureState`, `isPureState_def`, `isPureState_iff`, `pureStates`, `mem_pureStates_iff`,
  `isPureState_ket`, `exists_isPureState_fin_two`, `exists_not_isPureState_fin_two`: normalized
  pure states and unit-vector witnesses.
- `GlobalPhaseEquiv`, `globalPhaseEquiv_def`, `globalPhaseEquiv_iff`, `globalPhaseEquiv_refl`,
  `globalPhaseEquiv_symm`, `globalPhaseEquiv_trans`, `globalPhaseEquiv_equivalence`,
  `rankOne_eq_of_globalPhaseEquiv`, `globalPhaseEquiv_of_rankOne_eq`,
  `globalPhaseEquiv_iff_rankOne_eq`: global phase equivalence and rank-one density operators.
- `supportIndices`, `mem_supportIndices_iff`, `supportIndices_nonempty_of_isPureState`,
  `IsPhaseFixed`, `isPhaseFixed_def`, `isPhaseFixed_iff`, `IsPhaseFixed.ofLp_min_eq_norm`,
  `exists_globalPhaseEquiv_isPhaseFixed`, `eq_of_globalPhaseEquiv_of_isPhaseFixed`: coordinate
  support indices and canonical first-nonzero-amplitude phase fixing.
- `basisProb`, `basisProb_def`, `basisProb_apply`, `stdBasis`, `stdBasis_apply`,
  `basisProb_stdBasis_eq_bornProb`, `unitaryBasis`, `unitaryBasis_apply`,
  `basisProb_unitaryBasis`: orthonormal-basis Born probabilities, computational basis, and
  unitarily rotated bases.
- `SameMeasurementOutcomes`, `sameMeasurementOutcomes_def`, `sameMeasurementOutcomes_iff`,
  `IsInfoCompleteOn`, `isInfoCompleteOn_def`, `isInfoCompleteOn_iff`, `IsInfoCompleteWrt`,
  `IsStrictlyInfoCompleteWrt`, `IsSubsetInfoCompleteWrt`, `IsPhaseFixedInfoCompleteOn`,
  `isPhaseFixedInfoCompleteOn_of_isInfoCompleteOn`, `IsPOVMInfoCompleteOn`,
  `IsPOVMInfoCompleteWrt`, `isInfoCompleteOn_iff_rankOne_povm`,
  `isInfoCompleteWrt_iff_rankOne_povm`: projective-basis and POVM informational completeness.
- `probDistError`, `probDistError_def`, `probDistError_eq_zero_iff`, `pureStateFidelity`,
  `pureStateFidelity_def`, `pureStateFidelity_eq_one_iff_globalPhaseEquiv`,
  `pureStateInfidelity`, `pureStateInfidelity_def`,
  `pureStateInfidelity_eq_zero_iff_globalPhaseEquiv`: probability-distribution error and
  pure-state fidelity/infidelity metrics.

## Source correspondence

- `main_arxiv_r1.tex` (`arXiv:2501.17061v1`):
  - Eq.: `IsPureState`, `pureStates`, `GlobalPhaseEquiv`,
    `supportIndices`
  - Eq.: `IsPhaseFixed`, `exists_globalPhaseEquiv_isPhaseFixed`,
    `eq_of_globalPhaseEquiv_of_isPhaseFixed`
  - Definition: `SameMeasurementOutcomes`,
    `IsInfoCompleteOn`, `IsInfoCompleteWrt`, `IsStrictlyInfoCompleteWrt`,
    `IsSubsetInfoCompleteWrt`, `IsPhaseFixedInfoCompleteOn`
  - POVM informational completeness equations (Section "Understanding Previous works within our
    framework"): `IsPOVMInfoCompleteOn`, `IsPOVMInfoCompleteWrt`,
    `isInfoCompleteOn_iff_rankOne_povm`
  - Numerical tomography accuracy and infidelity equations: `probDistError`,
    `pureStateFidelity`, `pureStateInfidelity`
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2501_17061

section PureStates

variable {H : Type*} [SeminormedAddCommGroup H]

/-- A vector $\psi$ in a seminormed complex state space $H$ is a pure quantum state if it has
unit norm ($\|\psi\| = 1$). -/
def IsPureState (ψ : H) : Prop := QuantumInformation.IsNormalizedState ψ

/-- Definitional equivalence between `IsPureState` and `QuantumInformation.IsNormalizedState`. -/
lemma isPureState_def (ψ : H) : IsPureState ψ ↔ QuantumInformation.IsNormalizedState ψ :=
  Iff.rfl

/-- Norm characterization of `IsPureState`: $\psi$ is a pure state if and only if $\|\psi\| = 1$. -/
@[simp, grind =]
lemma isPureState_iff (ψ : H) : IsPureState ψ ↔ ‖ψ‖ = 1 :=
  QuantumInformation.isNormalizedState_iff ψ

/-- Every pure quantum state has unit norm. -/
lemma IsPureState.norm_eq_one {ψ : H} (hψ : IsPureState ψ) : ‖ψ‖ = 1 :=
  (isPureState_iff ψ).mp hψ

/-- Every pure quantum state is nonzero. -/
lemma IsPureState.ne_zero {ψ : H} (hψ : IsPureState ψ) : ψ ≠ 0 :=
  ((isPureState_def ψ).mp hψ).ne_zero

/-- Every computational-basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ is a pure state. -/
lemma isPureState_ket {n : ℕ} (x : Fin n → Bool) :
    IsPureState (QuantumInformation.ket x) := by
  rw [isPureState_iff, QuantumInformation.ket_def]
  simp

/-- Positive witness: there exists a pure state in `EuclideanSpace ℂ (Fin 2)`. -/
lemma exists_isPureState_fin_two : ∃ ψ : EuclideanSpace ℂ (Fin 2), IsPureState ψ := by
  obtain ⟨ψ, hψ⟩ := QuantumInformation.exists_isNormalizedState_fin_two
  exact ⟨ψ, (isPureState_def ψ).mpr hψ⟩

/-- Negative witness: there exists a vector in `EuclideanSpace ℂ (Fin 2)` that is not a pure
state. -/
lemma exists_not_isPureState_fin_two : ∃ ψ : EuclideanSpace ℂ (Fin 2), ¬ IsPureState ψ := by
  obtain ⟨ψ, hψ⟩ := QuantumInformation.exists_not_isNormalizedState_fin_two
  exact ⟨ψ, fun h ↦ hψ ((isPureState_def ψ).mp h)⟩

/-- The set $\mathbb{P}$ of all pure quantum states in `EuclideanSpace ℂ ι`. -/
def pureStates (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℂ ι) := {ψ | IsPureState ψ}

/-- Definitional expansion of `pureStates ι`. -/
lemma pureStates_def (ι : Type*) [Fintype ι] : pureStates ι = {ψ | IsPureState ψ} := rfl

/-- Membership characterization for `pureStates ι`. -/
@[simp, grind =]
lemma mem_pureStates_iff (ι : Type*) [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ pureStates ι ↔ IsPureState ψ := Iff.rfl

end PureStates

section GlobalPhase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_exp_I_mul_real (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

/-- Two vectors $\psi_1, \psi_2$ in a complex inner product space $H$ are equivalent up to a
global phase if $\psi_2 = e^{i\theta} \psi_1$ for some $\theta \in \mathbb{R}$. -/
def GlobalPhaseEquiv (ψ₁ ψ₂ : H) : Prop :=
  ∃ θ : ℝ, ψ₂ = Complex.exp (Complex.I * (θ : ℂ)) • ψ₁

/-- Definitional expansion of `GlobalPhaseEquiv`. -/
lemma globalPhaseEquiv_def (ψ₁ ψ₂ : H) :
    GlobalPhaseEquiv ψ₁ ψ₂ ↔ ∃ θ : ℝ, ψ₂ = Complex.exp (Complex.I * (θ : ℂ)) • ψ₁ :=
  Iff.rfl

/-- Unit-scalar characterization of `GlobalPhaseEquiv`: $\psi_1$ and $\psi_2$ agree up to a
global phase if and only if $\psi_2 = z \psi_1$ for some $z \in \mathbb{C}$ with $\|z\| = 1$. -/
lemma globalPhaseEquiv_iff (ψ₁ ψ₂ : H) :
    GlobalPhaseEquiv ψ₁ ψ₂ ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ ψ₂ = z • ψ₁ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨Complex.exp (Complex.I * (θ : ℂ)), norm_exp_I_mul_real θ, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
    exact ⟨θ, by rw [mul_comm]⟩

/-- Reflexivity of `GlobalPhaseEquiv`. -/
lemma globalPhaseEquiv_refl (ψ : H) : GlobalPhaseEquiv ψ ψ := ⟨0, by simp⟩

/-- Symmetry of `GlobalPhaseEquiv`. -/
lemma globalPhaseEquiv_symm {ψ₁ ψ₂ : H} (h : GlobalPhaseEquiv ψ₁ ψ₂) :
    GlobalPhaseEquiv ψ₂ ψ₁ := by
  obtain ⟨θ, rfl⟩ := (globalPhaseEquiv_def ψ₁ ψ₂).mp h
  refine ⟨-θ, ?_⟩
  rw [smul_smul, ← Complex.exp_add]
  have hzero : Complex.I * ((-θ : ℝ) : ℂ) + Complex.I * (θ : ℂ) = 0 := by push_cast; ring
  rw [hzero, Complex.exp_zero, one_smul]

/-- Transitivity of `GlobalPhaseEquiv`. -/
lemma globalPhaseEquiv_trans {ψ₁ ψ₂ ψ₃ : H} (h₁₂ : GlobalPhaseEquiv ψ₁ ψ₂)
    (h₂₃ : GlobalPhaseEquiv ψ₂ ψ₃) : GlobalPhaseEquiv ψ₁ ψ₃ := by
  obtain ⟨θ₁, h₁₂'⟩ := (globalPhaseEquiv_def ψ₁ ψ₂).mp h₁₂
  obtain ⟨θ₂, h₂₃'⟩ := (globalPhaseEquiv_def ψ₂ ψ₃).mp h₂₃
  refine ⟨θ₂ + θ₁, ?_⟩
  rw [h₂₃', h₁₂', smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Vectors related by a global phase have the same norm. -/
lemma GlobalPhaseEquiv.norm_eq {ψ₁ ψ₂ : H} (h : GlobalPhaseEquiv ψ₁ ψ₂) : ‖ψ₁‖ = ‖ψ₂‖ := by
  obtain ⟨θ, rfl⟩ := (globalPhaseEquiv_def ψ₁ ψ₂).mp h
  rw [norm_smul, norm_exp_I_mul_real, one_mul]

/-- Global phase equivalence preserves and reflects `IsPureState`. -/
lemma GlobalPhaseEquiv.isPureState_iff {ψ₁ ψ₂ : H} (h : GlobalPhaseEquiv ψ₁ ψ₂) :
    IsPureState ψ₁ ↔ IsPureState ψ₂ := by
  simp only [Papers.arxiv_2501_17061.isPureState_iff, h.norm_eq]

/-- Vectors differing by a global phase define the same rank-one density operator
$|\psi_1\rangle\langle\psi_1| = |\psi_2\rangle\langle\psi_2|$. -/
theorem rankOne_eq_of_globalPhaseEquiv {ψ₁ ψ₂ : H} (h : GlobalPhaseEquiv ψ₁ ψ₂) :
    (InnerProductSpace.rankOne ℂ ψ₁ ψ₁ : H →ₗ[ℂ] H) = InnerProductSpace.rankOne ℂ ψ₂ ψ₂ := by
  obtain ⟨θ, rfl⟩ := (globalPhaseEquiv_def ψ₁ ψ₂).mp h
  refine congrArg ContinuousLinearMap.toLinearMap ?_
  ext v
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul]
  have hunit :
      Complex.exp (Complex.I * (θ : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_I_mul_real]; simp
  rw [mul_right_comm, mul_comm (starRingEnd _ _), hunit, one_mul]

/-- Pure states with identical rank-one density operators
$|\psi_1\rangle\langle\psi_1| = |\psi_2\rangle\langle\psi_2|$ are equivalent up to a global
phase. -/
theorem globalPhaseEquiv_of_rankOne_eq {ψ₁ ψ₂ : H} (h₁ : IsPureState ψ₁) (h₂ : IsPureState ψ₂)
    (h : (InnerProductSpace.rankOne ℂ ψ₁ ψ₁ : H →ₗ[ℂ] H) =
      InnerProductSpace.rankOne ℂ ψ₂ ψ₂) :
    GlobalPhaseEquiv ψ₁ ψ₂ := by
  have hv := DFunLike.congr_fun h ψ₁
  change InnerProductSpace.rankOne ℂ ψ₁ ψ₁ ψ₁ = InnerProductSpace.rankOne ℂ ψ₂ ψ₂ ψ₁ at hv
  simp only [InnerProductSpace.rankOne_apply,
    ((isPureState_def ψ₁).mp h₁).inner_self_eq_one, one_smul] at hv
  have hnorm : ‖⟪ψ₂, ψ₁⟫_ℂ‖ = 1 := by
    have hn := congrArg norm hv
    rw [h₁.norm_eq_one, norm_smul, h₂.norm_eq_one, mul_one] at hn
    exact hn.symm
  have hne : ⟪ψ₂, ψ₁⟫_ℂ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  refine (globalPhaseEquiv_iff ψ₁ ψ₂).mpr ⟨(⟪ψ₂, ψ₁⟫_ℂ)⁻¹, ?_, ?_⟩
  · rw [norm_inv, hnorm, inv_one]
  · calc
      ψ₂ = ((⟪ψ₂, ψ₁⟫_ℂ)⁻¹ * ⟪ψ₂, ψ₁⟫_ℂ) • ψ₂ := by rw [inv_mul_cancel₀ hne, one_smul]
      _ = (⟪ψ₂, ψ₁⟫_ℂ)⁻¹ • (⟪ψ₂, ψ₁⟫_ℂ • ψ₂) := mul_smul _ _ _
      _ = (⟪ψ₂, ψ₁⟫_ℂ)⁻¹ • ψ₁ := by rw [← hv]

/-- For pure states $\psi_1, \psi_2$, global phase equivalence is equivalent to equality of their
rank-one density operators $|\psi_1\rangle\langle\psi_1| = |\psi_2\rangle\langle\psi_2|$. -/
theorem globalPhaseEquiv_iff_rankOne_eq {ψ₁ ψ₂ : H} (h₁ : IsPureState ψ₁) (h₂ : IsPureState ψ₂) :
    GlobalPhaseEquiv ψ₁ ψ₂ ↔
      (InnerProductSpace.rankOne ℂ ψ₁ ψ₁ : H →ₗ[ℂ] H) = InnerProductSpace.rankOne ℂ ψ₂ ψ₂ :=
  ⟨rankOne_eq_of_globalPhaseEquiv, globalPhaseEquiv_of_rankOne_eq h₁ h₂⟩

end GlobalPhase

section GlobalPhaseEquivalence

/-- `GlobalPhaseEquiv` is an equivalence relation on $H$. -/
lemma globalPhaseEquiv_equivalence (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Equivalence (GlobalPhaseEquiv (H := H)) where
  refl := globalPhaseEquiv_refl
  symm := globalPhaseEquiv_symm
  trans := globalPhaseEquiv_trans

end GlobalPhaseEquivalence

section PhaseFixing

variable {ι : Type*} [Fintype ι]

/-- The finite set $V = \{k \mid \psi_k \ne 0\}$ of computational-basis support indices of a
state vector $\psi \in \ell^2(\iota, \mathbb{C})$. -/
noncomputable def supportIndices (ψ : EuclideanSpace ℂ ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun k ↦ ψ.ofLp k ≠ 0)

/-- Membership in `supportIndices ψ` characterizes nonzero computational-basis amplitudes. -/
@[simp, grind =]
lemma mem_supportIndices_iff (ψ : EuclideanSpace ℂ ι) (k : ι) :
    k ∈ supportIndices ψ ↔ ψ.ofLp k ≠ 0 := by
  classical
  simp [supportIndices]

/-- Every pure state in `EuclideanSpace ℂ ι` has nonempty computational-basis support. -/
lemma supportIndices_nonempty_of_isPureState {ψ : EuclideanSpace ℂ ι} (hψ : IsPureState ψ) :
    (supportIndices ψ).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  apply hψ.ne_zero
  ext k
  have hk : k ∉ supportIndices ψ := by rw [hemp]; exact Finset.notMem_empty k
  rw [mem_supportIndices_iff, not_not] at hk
  exact hk

/-- Canonical global-phase gauge fixing on `EuclideanSpace ℂ ι`: the amplitude $\psi_g$ at the
smallest support index $g = \min V$ has vanishing imaginary part and strictly positive real
part (corresponding to setting $\varphi_g = 0$). -/
def IsPhaseFixed [LinearOrder ι] (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∀ k ∈ supportIndices ψ, (∀ j ∈ supportIndices ψ, k ≤ j) →
    (ψ.ofLp k).im = 0 ∧ 0 < (ψ.ofLp k).re

/-- Definitional expansion of `IsPhaseFixed`. -/
lemma isPhaseFixed_def [LinearOrder ι] (ψ : EuclideanSpace ℂ ι) :
    IsPhaseFixed ψ ↔
      ∀ k ∈ supportIndices ψ, (∀ j ∈ supportIndices ψ, k ≤ j) →
        (ψ.ofLp k).im = 0 ∧ 0 < (ψ.ofLp k).re :=
  Iff.rfl

/-- Coordinate characterization of `IsPhaseFixed` in terms of nonzero amplitudes $\psi_k \ne 0$. -/
lemma isPhaseFixed_iff [LinearOrder ι] (ψ : EuclideanSpace ℂ ι) :
    IsPhaseFixed ψ ↔
      ∀ k, ψ.ofLp k ≠ 0 → (∀ j, ψ.ofLp j ≠ 0 → k ≤ j) →
        (ψ.ofLp k).im = 0 ∧ 0 < (ψ.ofLp k).re := by
  simp only [isPhaseFixed_def, mem_supportIndices_iff]

/-- At the smallest support index $k$ of a phase-fixed vector $\psi$, the complex amplitude
$\psi_k$ equals its nonnegative real modulus $\|\psi_k\|$. -/
lemma IsPhaseFixed.ofLp_min_eq_norm [LinearOrder ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : IsPhaseFixed ψ) {k : ι} (hk : k ∈ supportIndices ψ)
    (hmin : ∀ j ∈ supportIndices ψ, k ≤ j) : ψ.ofLp k = (‖ψ.ofLp k‖ : ℂ) := by
  obtain ⟨him, hre⟩ := hψ k hk hmin
  have hz : ψ.ofLp k = ((ψ.ofLp k).re : ℂ) := Complex.ext rfl him
  rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre]

/-- Every vector $\psi \in \ell^2(\iota, \mathbb{C})$ is equivalent up to a global phase to a
phase-fixed vector $\psi_0$. -/
theorem exists_globalPhaseEquiv_isPhaseFixed [LinearOrder ι] (ψ : EuclideanSpace ℂ ι) :
    ∃ ψ₀ : EuclideanSpace ℂ ι, GlobalPhaseEquiv ψ ψ₀ ∧ IsPhaseFixed ψ₀ := by
  by_cases hne : (supportIndices ψ).Nonempty
  · set g := (supportIndices ψ).min' hne
    have hg_mem : g ∈ supportIndices ψ := Finset.min'_mem _ hne
    have hg_ne : ψ.ofLp g ≠ 0 := (mem_supportIndices_iff ψ g).mp hg_mem
    set θ : ℝ := -(ψ.ofLp g).arg
    set ψ₀ : EuclideanSpace ℂ ι := Complex.exp (Complex.I * (θ : ℂ)) • ψ
    refine ⟨ψ₀, ⟨θ, rfl⟩, ?_⟩
    have hsupp : ∀ j, j ∈ supportIndices ψ₀ ↔ j ∈ supportIndices ψ := fun j ↦ by
      rw [mem_supportIndices_iff, mem_supportIndices_iff]
      simp [ψ₀, Complex.exp_ne_zero]
    intro k hk hmin
    have hk_psi : k ∈ supportIndices ψ := (hsupp k).mp hk
    have hkg : k = g :=
      le_antisymm (hmin g ((hsupp g).mpr hg_mem)) (Finset.min'_le _ k hk_psi)
    subst hkg
    have hval : ψ₀.ofLp g = (‖ψ.ofLp g‖ : ℂ) := by
      have hexp : Complex.I * (θ : ℂ) + (ψ.ofLp g).arg * Complex.I = 0 := by
        simp only [θ, Complex.ofReal_neg]; ring
      change Complex.exp (Complex.I * (θ : ℂ)) * ψ.ofLp g = (‖ψ.ofLp g‖ : ℂ)
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (ψ.ofLp g)]
      rw [mul_left_comm, ← Complex.exp_add, hexp, Complex.exp_zero, mul_one]
    rw [hval, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, norm_pos_iff.mpr hg_ne⟩
  · refine ⟨ψ, globalPhaseEquiv_refl ψ, fun k hk _ ↦ ?_⟩
    exact False.elim (hne ⟨k, hk⟩)

/-- Canonical phase-fixing selects a unique representative in each global-phase equivalence
class: if $\psi_1$ and $\psi_2$ are both phase-fixed and $\psi_1 \sim \psi_2$, then
$\psi_1 = \psi_2$. -/
theorem eq_of_globalPhaseEquiv_of_isPhaseFixed [LinearOrder ι] {ψ₁ ψ₂ : EuclideanSpace ℂ ι}
    (h₁ : IsPhaseFixed ψ₁) (h₂ : IsPhaseFixed ψ₂) (heq : GlobalPhaseEquiv ψ₁ ψ₂) :
    ψ₁ = ψ₂ := by
  obtain ⟨θ, rfl⟩ := (globalPhaseEquiv_def ψ₁ ψ₂).mp heq
  by_cases hne : (supportIndices ψ₁).Nonempty
  · set g := (supportIndices ψ₁).min' hne
    have hg₁ : g ∈ supportIndices ψ₁ := Finset.min'_mem _ hne
    have hmin₁ : ∀ j ∈ supportIndices ψ₁, g ≤ j := fun j hj ↦ Finset.min'_le _ j hj
    have hsupp : ∀ j, j ∈ supportIndices (Complex.exp (Complex.I * (θ : ℂ)) • ψ₁) ↔
        j ∈ supportIndices ψ₁ := fun j ↦ by
      rw [mem_supportIndices_iff, mem_supportIndices_iff]
      simp [Complex.exp_ne_zero]
    have hg₂ : g ∈ supportIndices (Complex.exp (Complex.I * (θ : ℂ)) • ψ₁) :=
      (hsupp g).mpr hg₁
    have hmin₂ : ∀ j ∈ supportIndices (Complex.exp (Complex.I * (θ : ℂ)) • ψ₁), g ≤ j :=
      fun j hj ↦ hmin₁ j ((hsupp j).mp hj)
    have hv₁ := h₁.ofLp_min_eq_norm hg₁ hmin₁
    have hv₂ := h₂.ofLp_min_eq_norm hg₂ hmin₂
    have hnorm :
        ‖(Complex.exp (Complex.I * (θ : ℂ)) • ψ₁).ofLp g‖ = ‖ψ₁.ofLp g‖ := by
      simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, norm_exp_I_mul_real, one_mul]
    rw [hnorm, ← hv₁] at hv₂
    change Complex.exp (Complex.I * (θ : ℂ)) * ψ₁.ofLp g = ψ₁.ofLp g at hv₂
    have hg_ne : ψ₁.ofLp g ≠ 0 := (mem_supportIndices_iff ψ₁ g).mp hg₁
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) = 1 :=
      mul_right_cancel₀ hg_ne (hv₂.trans (one_mul _).symm)
    rw [hexp, one_smul]
  · have hzero : ψ₁ = 0 := by
      ext k
      have hk : k ∉ supportIndices ψ₁ := fun hm ↦ hne ⟨k, hm⟩
      exact not_not.mp ((mem_supportIndices_iff ψ₁ k).not.mp hk)
    rw [hzero, smul_zero]

end PhaseFixing

section OrthonormalBasisMeasurements

/-- The standard computational orthonormal basis $\{|j\rangle\}_{j \in \iota}$ of
`EuclideanSpace ℂ ι`. -/
noncomputable def stdBasis (ι : Type*) [Fintype ι] :
    OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := EuclideanSpace.basisFun ι ℂ

/-- Definitional expansion of `stdBasis`. -/
lemma stdBasis_def (ι : Type*) [Fintype ι] : stdBasis ι = EuclideanSpace.basisFun ι ℂ := rfl

/-- Evaluating the $j$-th vector of `stdBasis ι` gives `EuclideanSpace.single j 1`. -/
@[simp, grind =]
lemma stdBasis_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (j : ι) :
    stdBasis ι j = EuclideanSpace.single j 1 := EuclideanSpace.basisFun_apply ι ℂ j

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Born-rule measurement probability $P_B(\psi, j) = |\langle b_j, \psi \rangle|^2$ of a state
vector $\psi \in H$ at outcome $j \in \iota$ with respect to an orthonormal basis
$B = \{b_j\}_{j \in \iota}$. -/
noncomputable def basisProb (B : OrthonormalBasis ι ℂ H) (ψ : H) (j : ι) : ℝ :=
  ‖⟪B j, ψ⟫_ℂ‖ ^ 2

/-- Function-level definitional expansion of `basisProb`. -/
lemma basisProb_def (B : OrthonormalBasis ι ℂ H) (ψ : H) :
    basisProb B ψ = fun j ↦ ‖⟪B j, ψ⟫_ℂ‖ ^ 2 := rfl

/-- Pointwise evaluation of `basisProb`. -/
@[simp, grind =]
lemma basisProb_apply (B : OrthonormalBasis ι ℂ H) (ψ : H) (j : ι) :
    basisProb B ψ j = ‖⟪B j, ψ⟫_ℂ‖ ^ 2 := rfl

/-- Every Born-rule orthonormal-basis measurement probability is nonnegative. -/
lemma basisProb_nonneg (B : OrthonormalBasis ι ℂ H) (ψ : H) (j : ι) :
    0 ≤ basisProb B ψ j := sq_nonneg _

/-- Orthonormal-basis measurement probabilities are invariant under global phase. -/
lemma basisProb_eq_of_globalPhaseEquiv (B : OrthonormalBasis ι ℂ H) {ψ₁ ψ₂ : H}
    (h : GlobalPhaseEquiv ψ₁ ψ₂) (j : ι) : basisProb B ψ₁ j = basisProb B ψ₂ j := by
  obtain ⟨θ, rfl⟩ := (globalPhaseEquiv_def ψ₁ ψ₂).mp h
  rw [basisProb_apply, basisProb_apply, inner_smul_right, norm_mul,
    norm_exp_I_mul_real, one_mul]

/-- The Born-rule measurement probabilities across a finite orthonormal basis sum to
$\|\psi\|^2$. -/
lemma sum_basisProb_eq_norm_sq (B : OrthonormalBasis ι ℂ H) (ψ : H) :
    ∑ j, basisProb B ψ j = ‖ψ‖ ^ 2 := by
  have hnorm : ‖B.repr ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by rw [B.repr.norm_map]
  rw [← hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [basisProb_apply, B.repr_apply_apply]

/-- For a pure state $\psi$, the measurement probabilities in any finite orthonormal basis sum to
$1$. -/
lemma IsPureState.sum_basisProb_eq_one (B : OrthonormalBasis ι ℂ H) {ψ : H} (hψ : IsPureState ψ) :
    ∑ j, basisProb B ψ j = 1 := by
  rw [sum_basisProb_eq_norm_sq, hψ.norm_eq_one, one_pow]

/-- Measuring in the computational basis `stdBasis ι` yields the computational-basis Born
probability `QuantumInformation.bornProb`. -/
lemma basisProb_stdBasis_eq_bornProb (ψ : EuclideanSpace ℂ ι) (j : ι) :
    basisProb (stdBasis ι) ψ j = QuantumInformation.bornProb ψ j := by
  rw [basisProb_apply, stdBasis_def, EuclideanSpace.basisFun_inner,
    QuantumInformation.bornProb_apply]

/-- Image of an orthonormal basis $B$ under a unitary operator (linear isometric equivalence)
$U : H \simeq_{\mathbb{C}} H$. -/
noncomputable def unitaryBasis (B : OrthonormalBasis ι ℂ H) (U : H ≃ₗᵢ[ℂ] H) :
    OrthonormalBasis ι ℂ H := B.map U

/-- Definitional expansion of `unitaryBasis`. -/
lemma unitaryBasis_def (B : OrthonormalBasis ι ℂ H) (U : H ≃ₗᵢ[ℂ] H) :
    unitaryBasis B U = B.map U := rfl

/-- Evaluating the $j$-th vector of `unitaryBasis B U` gives $U(B_j)$. -/
@[simp, grind =]
lemma unitaryBasis_apply (B : OrthonormalBasis ι ℂ H) (U : H ≃ₗᵢ[ℂ] H) (j : ι) :
    unitaryBasis B U j = U (B j) := rfl

/-- Measuring $\psi$ in the unitarily rotated basis $\{U(b_j)\}$ yields the Born probability
$|\langle b_j, U^\dagger \psi \rangle|^2$. -/
lemma basisProb_unitaryBasis (B : OrthonormalBasis ι ℂ H) (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (j : ι) :
    basisProb (unitaryBasis B U) ψ j = ‖⟪B j, U.symm ψ⟫_ℂ‖ ^ 2 := by
  rw [basisProb_apply, unitaryBasis_apply]
  have hinner : ⟪U (B j), ψ⟫_ℂ = ⟪B j, U.symm ψ⟫_ℂ := by
    calc
      ⟪U (B j), ψ⟫_ℂ = ⟪U (B j), U (U.symm ψ)⟫_ℂ := by rw [U.apply_symm_apply]
      _ = ⟪B j, U.symm ψ⟫_ℂ := U.inner_map_map (B j) (U.symm ψ)
  rw [hinner]

/-- Measuring $\psi$ in `unitaryBasis B U` coincides with measuring $U^\dagger \psi$ in $B$. -/
lemma basisProb_unitaryBasis_eq (B : OrthonormalBasis ι ℂ H) (U : H ≃ₗᵢ[ℂ] H) (ψ : H) (j : ι) :
    basisProb (unitaryBasis B U) ψ j = basisProb B (U.symm ψ) j := by
  rw [basisProb_unitaryBasis, basisProb_apply]

/-- Measuring $\psi$ in the unitarily rotated computational basis `unitaryBasis (stdBasis ι) U`
yields `QuantumInformation.bornProb (U.symm ψ) j`. -/
lemma basisProb_unitaryBasis_stdBasis (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (ψ : EuclideanSpace ℂ ι) (j : ι) :
    basisProb (unitaryBasis (stdBasis ι) U) ψ j = QuantumInformation.bornProb (U.symm ψ) j := by
  rw [basisProb_unitaryBasis_eq, basisProb_stdBasis_eq_bornProb]

end OrthonormalBasisMeasurements

section InformationalCompleteness

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Two vectors $\psi_1, \psi_2 \in H$ produce identical measurement outcome distributions
across an indexed family of orthonormal bases $\{B_k\}_{k \in \kappa}$. -/
def SameMeasurementOutcomes (Bs : κ → OrthonormalBasis ι ℂ H) (ψ₁ ψ₂ : H) : Prop :=
  ∀ k j, basisProb (Bs k) ψ₁ j = basisProb (Bs k) ψ₂ j

/-- Definitional expansion of `SameMeasurementOutcomes`. -/
lemma sameMeasurementOutcomes_def (Bs : κ → OrthonormalBasis ι ℂ H) (ψ₁ ψ₂ : H) :
    SameMeasurementOutcomes Bs ψ₁ ψ₂ ↔ ∀ k j, basisProb (Bs k) ψ₁ j = basisProb (Bs k) ψ₂ j :=
  Iff.rfl

/-- Unfolding characterization of `SameMeasurementOutcomes`. -/
@[simp, grind =]
lemma sameMeasurementOutcomes_iff (Bs : κ → OrthonormalBasis ι ℂ H) (ψ₁ ψ₂ : H) :
    SameMeasurementOutcomes Bs ψ₁ ψ₂ ↔ ∀ k j, basisProb (Bs k) ψ₁ j = basisProb (Bs k) ψ₂ j :=
  Iff.rfl

/-- Reflexivity of `SameMeasurementOutcomes`. -/
lemma sameMeasurementOutcomes_refl (Bs : κ → OrthonormalBasis ι ℂ H) (ψ : H) :
    SameMeasurementOutcomes Bs ψ ψ := fun _ _ ↦ rfl

/-- Symmetry of `SameMeasurementOutcomes`. -/
lemma sameMeasurementOutcomes_symm {Bs : κ → OrthonormalBasis ι ℂ H} {ψ₁ ψ₂ : H}
    (h : SameMeasurementOutcomes Bs ψ₁ ψ₂) : SameMeasurementOutcomes Bs ψ₂ ψ₁ :=
  fun k j ↦ (h k j).symm

/-- Transitivity of `SameMeasurementOutcomes`. -/
lemma sameMeasurementOutcomes_trans {Bs : κ → OrthonormalBasis ι ℂ H} {ψ₁ ψ₂ ψ₃ : H}
    (h₁₂ : SameMeasurementOutcomes Bs ψ₁ ψ₂) (h₂₃ : SameMeasurementOutcomes Bs ψ₂ ψ₃) :
    SameMeasurementOutcomes Bs ψ₁ ψ₃ :=
  fun k j ↦ (h₁₂ k j).trans (h₂₃ k j)

/-- States differing by a global phase have identical measurement outcomes in every basis
family. -/
lemma sameMeasurementOutcomes_of_globalPhaseEquiv (Bs : κ → OrthonormalBasis ι ℂ H) {ψ₁ ψ₂ : H}
    (h : GlobalPhaseEquiv ψ₁ ψ₂) : SameMeasurementOutcomes Bs ψ₁ ψ₂ :=
  fun k j ↦ basisProb_eq_of_globalPhaseEquiv (Bs k) h j

/-- Asymmetric informational completeness of a family of orthonormal bases $\{B_k\}$ on a pair
of state sets $(\Lambda_1, \Lambda_2)$: any $\psi_1 \in \Lambda_1$ and $\psi_2 \in \Lambda_2$
with identical measurement distributions agree up to a global phase. -/
def IsInfoCompleteOn (Bs : κ → OrthonormalBasis ι ℂ H) (Λ₁ Λ₂ : Set H) : Prop :=
  ∀ ψ₁ ∈ Λ₁, ∀ ψ₂ ∈ Λ₂, SameMeasurementOutcomes Bs ψ₁ ψ₂ → GlobalPhaseEquiv ψ₁ ψ₂

/-- Definitional expansion of `IsInfoCompleteOn`. -/
lemma isInfoCompleteOn_def (Bs : κ → OrthonormalBasis ι ℂ H) (Λ₁ Λ₂ : Set H) :
    IsInfoCompleteOn Bs Λ₁ Λ₂ ↔
      ∀ ψ₁ ∈ Λ₁, ∀ ψ₂ ∈ Λ₂, SameMeasurementOutcomes Bs ψ₁ ψ₂ → GlobalPhaseEquiv ψ₁ ψ₂ :=
  Iff.rfl

/-- Unfolding characterization of `IsInfoCompleteOn`. -/
@[simp, grind =]
lemma isInfoCompleteOn_iff (Bs : κ → OrthonormalBasis ι ℂ H) (Λ₁ Λ₂ : Set H) :
    IsInfoCompleteOn Bs Λ₁ Λ₂ ↔
      ∀ ψ₁ ∈ Λ₁, ∀ ψ₂ ∈ Λ₂, SameMeasurementOutcomes Bs ψ₁ ψ₂ → GlobalPhaseEquiv ψ₁ ψ₂ :=
  Iff.rfl

/-- Informational completeness of $\{B_k\}$ with respect to a state set $\Lambda$: any two
states in $\Lambda$ with identical measurement outcomes agree up to a global phase. -/
def IsInfoCompleteWrt (Bs : κ → OrthonormalBasis ι ℂ H) (Λ : Set H) : Prop :=
  IsInfoCompleteOn Bs Λ Λ

/-- Definitional expansion of `IsInfoCompleteWrt`. -/
lemma isInfoCompleteWrt_def (Bs : κ → OrthonormalBasis ι ℂ H) (Λ : Set H) :
    IsInfoCompleteWrt Bs Λ ↔ IsInfoCompleteOn Bs Λ Λ := Iff.rfl

/-- Unfolding characterization of `IsInfoCompleteWrt`. -/
@[simp, grind =]
lemma isInfoCompleteWrt_iff (Bs : κ → OrthonormalBasis ι ℂ H) (Λ : Set H) :
    IsInfoCompleteWrt Bs Λ ↔
      ∀ ψ₁ ∈ Λ, ∀ ψ₂ ∈ Λ, SameMeasurementOutcomes Bs ψ₁ ψ₂ → GlobalPhaseEquiv ψ₁ ψ₂ :=
  Iff.rfl

/-- Strict informational completeness of $\{B_k\}$ with respect to a subset $\Lambda_A$ of a
state space $\Lambda$: any $\psi_1 \in \Lambda_A$ and $\psi_2 \in \Lambda$ with identical
measurement outcomes agree up to a global phase. -/
def IsStrictlyInfoCompleteWrt (Bs : κ → OrthonormalBasis ι ℂ H) (Λ_A Λ : Set H) : Prop :=
  IsInfoCompleteOn Bs Λ_A Λ

/-- Definitional expansion of `IsStrictlyInfoCompleteWrt`. -/
lemma isStrictlyInfoCompleteWrt_def (Bs : κ → OrthonormalBasis ι ℂ H) (Λ_A Λ : Set H) :
    IsStrictlyInfoCompleteWrt Bs Λ_A Λ ↔ IsInfoCompleteOn Bs Λ_A Λ := Iff.rfl

/-- Unfolding characterization of `IsStrictlyInfoCompleteWrt`. -/
@[simp, grind =]
lemma isStrictlyInfoCompleteWrt_iff (Bs : κ → OrthonormalBasis ι ℂ H) (Λ_A Λ : Set H) :
    IsStrictlyInfoCompleteWrt Bs Λ_A Λ ↔
      ∀ ψ₁ ∈ Λ_A, ∀ ψ₂ ∈ Λ, SameMeasurementOutcomes Bs ψ₁ ψ₂ → GlobalPhaseEquiv ψ₁ ψ₂ :=
  Iff.rfl

/-- Subset informational completeness of $\{B_k\}$ with respect to $\Lambda_A \subseteq \Lambda$:
$\Lambda_A \subseteq \Lambda$ and $\{B_k\}$ is informationally complete on $\Lambda_A \times
\Lambda_A$. -/
def IsSubsetInfoCompleteWrt (Bs : κ → OrthonormalBasis ι ℂ H) (Λ_A Λ : Set H) : Prop :=
  Λ_A ⊆ Λ ∧ IsInfoCompleteOn Bs Λ_A Λ_A

/-- Definitional expansion of `IsSubsetInfoCompleteWrt`. -/
lemma isSubsetInfoCompleteWrt_def (Bs : κ → OrthonormalBasis ι ℂ H) (Λ_A Λ : Set H) :
    IsSubsetInfoCompleteWrt Bs Λ_A Λ ↔ Λ_A ⊆ Λ ∧ IsInfoCompleteOn Bs Λ_A Λ_A := Iff.rfl

/-- Unfolding characterization of `IsSubsetInfoCompleteWrt`. -/
@[simp, grind =]
lemma isSubsetInfoCompleteWrt_iff (Bs : κ → OrthonormalBasis ι ℂ H) (Λ_A Λ : Set H) :
    IsSubsetInfoCompleteWrt Bs Λ_A Λ ↔
      Λ_A ⊆ Λ ∧
        ∀ ψ₁ ∈ Λ_A, ∀ ψ₂ ∈ Λ_A, SameMeasurementOutcomes Bs ψ₁ ψ₂ → GlobalPhaseEquiv ψ₁ ψ₂ :=
  Iff.rfl

/-- Monotonicity of `IsInfoCompleteOn` under shrinking the state sets. -/
lemma IsInfoCompleteOn.mono {Bs : κ → OrthonormalBasis ι ℂ H} {Λ₁ Λ₂ Λ₁' Λ₂' : Set H}
    (h₁ : Λ₁' ⊆ Λ₁) (h₂ : Λ₂' ⊆ Λ₂) (h : IsInfoCompleteOn Bs Λ₁ Λ₂) :
    IsInfoCompleteOn Bs Λ₁' Λ₂' :=
  fun ψ₁ hψ₁ ψ₂ hψ₂ hsame ↦ h ψ₁ (h₁ hψ₁) ψ₂ (h₂ hψ₂) hsame

/-- Strict informational completeness with respect to $\Lambda_A \subseteq \Lambda$ implies
informational completeness with respect to $\Lambda_A$. -/
lemma IsStrictlyInfoCompleteWrt.isInfoCompleteWrt {Bs : κ → OrthonormalBasis ι ℂ H}
    {Λ_A Λ : Set H} (hsub : Λ_A ⊆ Λ) (h : IsStrictlyInfoCompleteWrt Bs Λ_A Λ) :
    IsInfoCompleteWrt Bs Λ_A :=
  h.mono Set.Subset.rfl hsub

/-- Informational completeness on phase-fixed representatives: any two phase-fixed states
$\psi_1 \in \Lambda_1$ and $\psi_2 \in \Lambda_2$ with identical measurement distributions are
equal as vectors. -/
def IsPhaseFixedInfoCompleteOn [LinearOrder ι]
    (Bs : κ → OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (Λ₁ Λ₂ : Set (EuclideanSpace ℂ ι)) : Prop :=
  ∀ ψ₁ ∈ Λ₁, ∀ ψ₂ ∈ Λ₂, IsPhaseFixed ψ₁ → IsPhaseFixed ψ₂ →
    SameMeasurementOutcomes Bs ψ₁ ψ₂ → ψ₁ = ψ₂

/-- Definitional expansion of `IsPhaseFixedInfoCompleteOn`. -/
lemma isPhaseFixedInfoCompleteOn_def [LinearOrder ι]
    (Bs : κ → OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (Λ₁ Λ₂ : Set (EuclideanSpace ℂ ι)) :
    IsPhaseFixedInfoCompleteOn Bs Λ₁ Λ₂ ↔
      ∀ ψ₁ ∈ Λ₁, ∀ ψ₂ ∈ Λ₂, IsPhaseFixed ψ₁ → IsPhaseFixed ψ₂ →
        SameMeasurementOutcomes Bs ψ₁ ψ₂ → ψ₁ = ψ₂ :=
  Iff.rfl

/-- Unfolding characterization of `IsPhaseFixedInfoCompleteOn`. -/
@[simp, grind =]
lemma isPhaseFixedInfoCompleteOn_iff [LinearOrder ι]
    (Bs : κ → OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (Λ₁ Λ₂ : Set (EuclideanSpace ℂ ι)) :
    IsPhaseFixedInfoCompleteOn Bs Λ₁ Λ₂ ↔
      ∀ ψ₁ ∈ Λ₁, ∀ ψ₂ ∈ Λ₂, IsPhaseFixed ψ₁ → IsPhaseFixed ψ₂ →
        SameMeasurementOutcomes Bs ψ₁ ψ₂ → ψ₁ = ψ₂ :=
  Iff.rfl

/-- Informational completeness up to global phase implies vector uniqueness on phase-fixed
representatives. -/
theorem isPhaseFixedInfoCompleteOn_of_isInfoCompleteOn [LinearOrder ι]
    {Bs : κ → OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)}
    {Λ₁ Λ₂ : Set (EuclideanSpace ℂ ι)} (h : IsInfoCompleteOn Bs Λ₁ Λ₂) :
    IsPhaseFixedInfoCompleteOn Bs Λ₁ Λ₂ := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hf₁ hf₂ hsame
  exact eq_of_globalPhaseEquiv_of_isPhaseFixed hf₁ hf₂ (h ψ₁ hψ₁ ψ₂ hψ₂ hsame)

/-- Conversely, vector uniqueness on phase-fixed representatives implies global-phase
informational completeness whenever $\Lambda_1$ and $\Lambda_2$ are closed under global
phase rotations. -/
theorem isInfoCompleteOn_of_isPhaseFixedInfoCompleteOn [LinearOrder ι]
    {Bs : κ → OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)}
    {Λ₁ Λ₂ : Set (EuclideanSpace ℂ ι)}
    (hinv₁ : ∀ ψ ∈ Λ₁, ∀ ψ', GlobalPhaseEquiv ψ ψ' → ψ' ∈ Λ₁)
    (hinv₂ : ∀ ψ ∈ Λ₂, ∀ ψ', GlobalPhaseEquiv ψ ψ' → ψ' ∈ Λ₂)
    (h : IsPhaseFixedInfoCompleteOn Bs Λ₁ Λ₂) :
    IsInfoCompleteOn Bs Λ₁ Λ₂ := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hsame
  obtain ⟨φ₁, heq₁, hf₁⟩ := exists_globalPhaseEquiv_isPhaseFixed ψ₁
  obtain ⟨φ₂, heq₂, hf₂⟩ := exists_globalPhaseEquiv_isPhaseFixed ψ₂
  have hsame' : SameMeasurementOutcomes Bs φ₁ φ₂ :=
    sameMeasurementOutcomes_trans
      (sameMeasurementOutcomes_of_globalPhaseEquiv Bs (globalPhaseEquiv_symm heq₁))
      (sameMeasurementOutcomes_trans hsame (sameMeasurementOutcomes_of_globalPhaseEquiv Bs heq₂))
  have hφ_eq : φ₁ = φ₂ :=
    h φ₁ (hinv₁ ψ₁ hψ₁ φ₁ heq₁) φ₂ (hinv₂ ψ₂ hψ₂ φ₂ heq₂) hf₁ hf₂ hsame'
  subst hφ_eq
  exact globalPhaseEquiv_trans heq₁ (globalPhaseEquiv_symm heq₂)

end InformationalCompleteness

section POVMInformationalCompleteness

variable {H κ ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- POVM informational completeness on operator sets $(S_1, S_2)$: any $\rho_1 \in S_1$ and
$\rho_2 \in S_2$ with identical Born expectation values $\mathrm{Re}\,\mathrm{Tr}(E_{k,j}\rho)$
for all $k, j$ must be equal. -/
def IsPOVMInfoCompleteOn (E : κ → ι → (H →ₗ[ℂ] H))
    (S₁ S₂ : Set (H →ₗ[ℂ] H)) : Prop :=
  ∀ ρ₁ ∈ S₁, ∀ ρ₂ ∈ S₂,
    (∀ k j, (LinearMap.trace ℂ H (E k j * ρ₁)).re = (LinearMap.trace ℂ H (E k j * ρ₂)).re) →
      ρ₁ = ρ₂

/-- Definitional expansion of `IsPOVMInfoCompleteOn`. -/
lemma isPOVMInfoCompleteOn_def (E : κ → ι → (H →ₗ[ℂ] H))
    (S₁ S₂ : Set (H →ₗ[ℂ] H)) :
    IsPOVMInfoCompleteOn E S₁ S₂ ↔
      ∀ ρ₁ ∈ S₁, ∀ ρ₂ ∈ S₂,
        (∀ k j, (LinearMap.trace ℂ H (E k j * ρ₁)).re =
          (LinearMap.trace ℂ H (E k j * ρ₂)).re) → ρ₁ = ρ₂ :=
  Iff.rfl

/-- Unfolding characterization of `IsPOVMInfoCompleteOn`. -/
@[simp, grind =]
lemma isPOVMInfoCompleteOn_iff (E : κ → ι → (H →ₗ[ℂ] H))
    (S₁ S₂ : Set (H →ₗ[ℂ] H)) :
    IsPOVMInfoCompleteOn E S₁ S₂ ↔
      ∀ ρ₁ ∈ S₁, ∀ ρ₂ ∈ S₂,
        (∀ k j, (LinearMap.trace ℂ H (E k j * ρ₁)).re =
          (LinearMap.trace ℂ H (E k j * ρ₂)).re) → ρ₁ = ρ₂ :=
  Iff.rfl

/-- POVM informational completeness with respect to an operator set $S$. -/
def IsPOVMInfoCompleteWrt (E : κ → ι → (H →ₗ[ℂ] H))
    (S : Set (H →ₗ[ℂ] H)) : Prop :=
  IsPOVMInfoCompleteOn E S S

/-- Definitional expansion of `IsPOVMInfoCompleteWrt`. -/
lemma isPOVMInfoCompleteWrt_def (E : κ → ι → (H →ₗ[ℂ] H))
    (S : Set (H →ₗ[ℂ] H)) : IsPOVMInfoCompleteWrt E S ↔ IsPOVMInfoCompleteOn E S S := Iff.rfl

/-- Unfolding characterization of `IsPOVMInfoCompleteWrt`. -/
@[simp, grind =]
lemma isPOVMInfoCompleteWrt_iff (E : κ → ι → (H →ₗ[ℂ] H))
    (S : Set (H →ₗ[ℂ] H)) :
    IsPOVMInfoCompleteWrt E S ↔
      ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S,
        (∀ k j, (LinearMap.trace ℂ H (E k j * ρ₁)).re =
          (LinearMap.trace ℂ H (E k j * ρ₂)).re) → ρ₁ = ρ₂ :=
  Iff.rfl

/-- Trace Born-rule identity for rank-one operators:
$\mathrm{Re}\,\mathrm{Tr}(|\varphi\rangle\langle\varphi| \, |\psi\rangle\langle\psi|) =
|\langle \varphi, \psi \rangle|^2$. -/
lemma re_trace_rankOne_mul_rankOne [FiniteDimensional ℂ H] (φ ψ : H) :
    (LinearMap.trace ℂ H
      ((InnerProductSpace.rankOne ℂ φ φ : H →ₗ[ℂ] H) *
        (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H))).re =
      ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by
  rw [QuantumInformation.trace_mul_rankOne_self]
  change (⟪ψ, InnerProductSpace.rankOne ℂ φ φ ψ⟫_ℂ).re = ‖⟪φ, ψ⟫_ℂ‖ ^ 2
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm ψ φ,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Projective orthonormal-basis informational completeness on pure-state sets $\Lambda_1,
\Lambda_2$ is equivalent to POVM informational completeness on their rank-one density operator
images $\{|\psi\rangle\langle\psi|\}$ with effects $E_{k,j} = |b_j^k\rangle\langle b_j^k|$. -/
theorem isInfoCompleteOn_iff_rankOne_povm [FiniteDimensional ℂ H] [Fintype ι]
    (Bs : κ → OrthonormalBasis ι ℂ H) {Λ₁ Λ₂ : Set H}
    (hΛ₁ : ∀ ψ ∈ Λ₁, IsPureState ψ) (hΛ₂ : ∀ ψ ∈ Λ₂, IsPureState ψ) :
    IsInfoCompleteOn Bs Λ₁ Λ₂ ↔
      IsPOVMInfoCompleteOn
        (fun k j ↦ (InnerProductSpace.rankOne ℂ (Bs k j) (Bs k j) : H →ₗ[ℂ] H))
        ((fun ψ : H ↦ (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) '' Λ₁)
        ((fun ψ : H ↦ (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) '' Λ₂) := by
  refine ⟨?_, ?_⟩
  · intro hIC ρ₁ hρ₁ ρ₂ hρ₂ htr
    obtain ⟨ψ₁, hψ₁, rfl⟩ := hρ₁
    obtain ⟨ψ₂, hψ₂, rfl⟩ := hρ₂
    have hsame : SameMeasurementOutcomes Bs ψ₁ ψ₂ := fun k j ↦ by
      have hk := htr k j
      rwa [re_trace_rankOne_mul_rankOne, re_trace_rankOne_mul_rankOne] at hk
    exact rankOne_eq_of_globalPhaseEquiv (hIC ψ₁ hψ₁ ψ₂ hψ₂ hsame)
  · intro hPOVM ψ₁ hψ₁ ψ₂ hψ₂ hsame
    have hrk := hPOVM _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩ fun k j ↦ by
      rw [re_trace_rankOne_mul_rankOne, re_trace_rankOne_mul_rankOne]
      exact hsame k j
    exact globalPhaseEquiv_of_rankOne_eq (hΛ₁ ψ₁ hψ₁) (hΛ₂ ψ₂ hψ₂) hrk

/-- Projective orthonormal-basis informational completeness on a pure-state set $\Lambda$ is
equivalent to POVM informational completeness on its rank-one density operator image. -/
theorem isInfoCompleteWrt_iff_rankOne_povm [FiniteDimensional ℂ H] [Fintype ι]
    (Bs : κ → OrthonormalBasis ι ℂ H) {Λ : Set H} (hΛ : ∀ ψ ∈ Λ, IsPureState ψ) :
    IsInfoCompleteWrt Bs Λ ↔
      IsPOVMInfoCompleteWrt
        (fun k j ↦ (InnerProductSpace.rankOne ℂ (Bs k j) (Bs k j) : H →ₗ[ℂ] H))
        ((fun ψ : H ↦ (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H)) '' Λ) :=
  isInfoCompleteOn_iff_rankOne_povm Bs hΛ hΛ

end POVMInformationalCompleteness

section NumericalMetrics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Sum of Euclidean ($\ell^2$) probability-distribution errors across a finite family of
orthonormal measurement bases:
$\varepsilon_{\mathrm{Prob}} = \sum_k \|\mathbf{P}_k(\psi_1) - \mathbf{P}_k(\psi_2)\|_2$. -/
noncomputable def probDistError {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Bs : κ → OrthonormalBasis ι ℂ H) (ψ₁ ψ₂ : H) : ℝ :=
  ∑ k : κ, Real.sqrt (∑ j : ι, (basisProb (Bs k) ψ₁ j - basisProb (Bs k) ψ₂ j) ^ 2)

/-- Definitional expansion of `probDistError`. -/
lemma probDistError_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Bs : κ → OrthonormalBasis ι ℂ H) (ψ₁ ψ₂ : H) :
    probDistError Bs ψ₁ ψ₂ =
      ∑ k : κ, Real.sqrt (∑ j : ι, (basisProb (Bs k) ψ₁ j - basisProb (Bs k) ψ₂ j) ^ 2) := rfl

/-- The probability-distribution error `probDistError` is always nonnegative. -/
lemma probDistError_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Bs : κ → OrthonormalBasis ι ℂ H) (ψ₁ ψ₂ : H) : 0 ≤ probDistError Bs ψ₁ ψ₂ :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Vanishing of `probDistError` characterizes exact agreement of measurement outcome
probabilities across all bases and outcomes. -/
theorem probDistError_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Bs : κ → OrthonormalBasis ι ℂ H) (ψ₁ ψ₂ : H) :
    probDistError Bs ψ₁ ψ₂ = 0 ↔ SameMeasurementOutcomes Bs ψ₁ ψ₂ := by
  rw [probDistError_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sameMeasurementOutcomes_iff]
  refine forall_congr' fun k ↦ ?_
  have hinner_nonneg :
      0 ≤ ∑ j : ι, (basisProb (Bs k) ψ₁ j - basisProb (Bs k) ψ₂ j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_eq_zero hinner_nonneg,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]

/-- Pure-state fidelity $F(\psi_1, \psi_2) = |\langle \psi_1, \psi_2 \rangle|^2$. -/
noncomputable def pureStateFidelity (ψ₁ ψ₂ : H) : ℝ := ‖⟪ψ₁, ψ₂⟫_ℂ‖ ^ 2

/-- Definitional expansion of `pureStateFidelity`. -/
lemma pureStateFidelity_def (ψ₁ ψ₂ : H) : pureStateFidelity ψ₁ ψ₂ = ‖⟪ψ₁, ψ₂⟫_ℂ‖ ^ 2 := rfl

/-- Pure-state fidelity is always nonnegative. -/
lemma pureStateFidelity_nonneg (ψ₁ ψ₂ : H) : 0 ≤ pureStateFidelity ψ₁ ψ₂ := sq_nonneg _

/-- Symmetry of pure-state fidelity: $F(\psi_1, \psi_2) = F(\psi_2, \psi_1)$. -/
lemma pureStateFidelity_comm (ψ₁ ψ₂ : H) :
    pureStateFidelity ψ₁ ψ₂ = pureStateFidelity ψ₂ ψ₁ := by
  rw [pureStateFidelity_def, pureStateFidelity_def, norm_inner_symm]

/-- By the Cauchy–Schwarz inequality, the fidelity between any two pure states is at most
$1$. -/
lemma pureStateFidelity_le_one {ψ₁ ψ₂ : H} (h₁ : IsPureState ψ₁) (h₂ : IsPureState ψ₂) :
    pureStateFidelity ψ₁ ψ₂ ≤ 1 := by
  rw [pureStateFidelity_def]
  have hcs : ‖⟪ψ₁, ψ₂⟫_ℂ‖ ≤ 1 := by
    calc
      ‖⟪ψ₁, ψ₂⟫_ℂ‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ := norm_inner_le_norm ψ₁ ψ₂
      _ = 1 := by rw [h₁.norm_eq_one, h₂.norm_eq_one, mul_one]
  nlinarith [norm_nonneg ⟪ψ₁, ψ₂⟫_ℂ]

/-- Two pure states have unit fidelity $F(\psi_1, \psi_2) = 1$ if and only if they agree up to a
global phase. -/
theorem pureStateFidelity_eq_one_iff_globalPhaseEquiv {ψ₁ ψ₂ : H} (h₁ : IsPureState ψ₁)
    (h₂ : IsPureState ψ₂) : pureStateFidelity ψ₁ ψ₂ = 1 ↔ GlobalPhaseEquiv ψ₁ ψ₂ := by
  refine ⟨?_, ?_⟩
  · intro hf
    rw [pureStateFidelity_def] at hf
    have hnorm : ‖⟪ψ₁, ψ₂⟫_ℂ‖ = 1 := by nlinarith [norm_nonneg ⟪ψ₁, ψ₂⟫_ℂ]
    have hcs : ‖⟪ψ₁, ψ₂⟫_ℂ‖ = ‖ψ₁‖ * ‖ψ₂‖ := by
      rw [hnorm, h₁.norm_eq_one, h₂.norm_eq_one, mul_one]
    obtain ⟨r, _, hr_eq⟩ := (norm_inner_eq_norm_iff h₁.ne_zero h₂.ne_zero).mp hcs
    have hr_norm : ‖r‖ = 1 := by
      have hn := congrArg norm hr_eq
      rw [h₂.norm_eq_one, norm_smul, h₁.norm_eq_one, mul_one] at hn
      exact hn.symm
    exact (globalPhaseEquiv_iff ψ₁ ψ₂).mpr ⟨r, hr_norm, hr_eq⟩
  · intro heq
    obtain ⟨θ, rfl⟩ := (globalPhaseEquiv_def ψ₁ ψ₂).mp heq
    rw [pureStateFidelity_def, inner_smul_right,
      ((isPureState_def ψ₁).mp h₁).inner_self_eq_one, mul_one, norm_exp_I_mul_real, one_pow]

/-- Pure-state infidelity $|1 - |\langle \psi_1, \psi_2 \rangle|^2|$. -/
noncomputable def pureStateInfidelity (ψ₁ ψ₂ : H) : ℝ := |1 - pureStateFidelity ψ₁ ψ₂|

/-- Definitional expansion of `pureStateInfidelity`. -/
lemma pureStateInfidelity_def (ψ₁ ψ₂ : H) :
    pureStateInfidelity ψ₁ ψ₂ = |1 - pureStateFidelity ψ₁ ψ₂| := rfl

/-- Pure-state infidelity is always nonnegative. -/
lemma pureStateInfidelity_nonneg (ψ₁ ψ₂ : H) : 0 ≤ pureStateInfidelity ψ₁ ψ₂ := abs_nonneg _

/-- For pure states $\psi_1, \psi_2$, `pureStateInfidelity ψ₁ ψ₂ = 1 - pureStateFidelity ψ₁ ψ₂`. -/
lemma pureStateInfidelity_eq_one_sub {ψ₁ ψ₂ : H} (h₁ : IsPureState ψ₁) (h₂ : IsPureState ψ₂) :
    pureStateInfidelity ψ₁ ψ₂ = 1 - pureStateFidelity ψ₁ ψ₂ := by
  rw [pureStateInfidelity_def, abs_of_nonneg (sub_nonneg.mpr (pureStateFidelity_le_one h₁ h₂))]

/-- Two pure states have zero infidelity if and only if they agree up to a global phase. -/
theorem pureStateInfidelity_eq_zero_iff_globalPhaseEquiv {ψ₁ ψ₂ : H} (h₁ : IsPureState ψ₁)
    (h₂ : IsPureState ψ₂) : pureStateInfidelity ψ₁ ψ₂ = 0 ↔ GlobalPhaseEquiv ψ₁ ψ₂ := by
  rw [pureStateInfidelity_def, abs_eq_zero, sub_eq_zero, eq_comm,
    pureStateFidelity_eq_one_iff_globalPhaseEquiv h₁ h₂]

end NumericalMetrics

end Papers.arxiv_2501_17061
