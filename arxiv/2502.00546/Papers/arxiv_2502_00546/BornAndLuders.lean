module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson Tezzin, Bárbara Amaral, Jonte R.
   Hance, "Deterministic Underlying States are incompatible with a Counterfactual account of
   Lüders' rule", arXiv:2502.00546 (v3), https://arxiv.org/abs/2502.00546, DOI:
   https://doi.org/10.1103/mrqr-sdyf. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Papers.arxiv_2502_00546.SpectralTheory

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus

/-!
# Born Probabilities, Subspace Characterizations, and Lüders' State Update Rule

This module formalizes the Born-rule probability and Lüders state-update layer of
`arXiv:2502.00546v3`:
1. Born outcome probabilities `probPure`, `probNotPure`, and `probDensity`, together with the
   bridge to `QuantumInformation.bornFinsupp` and rank-one pure states.
2. Subspace characterizations (`probPure_eq_one_iff_mem_eigenspace`,
   `probNotPure_eq_one_iff_mem_orthogonal`, `probDensity_eq_one_iff_convex_comb`), orthogonal
   direct-sum decomposition (`eq_spectralProj_add_orthogonal`), and distance minimization
   (`norm_sub_spectralProj_eq_infDist`, `eq_spectralProj_of_norm_sub_le`).
3. Lüders' state update rule on pure states (`ludersPure`) and density operators (`ludersDensity`),
   agreement on rank-one projectors (`ludersDensity_rankOne_eq`), and convex-mixture
   reweighting (`ludersDensity_convex_comb_eq`).

## Main declarations

- `Papers.arxiv_2502_00546.probPure`, `Papers.arxiv_2502_00546.probNotPure`,
  `Papers.arxiv_2502_00546.probDensity`, `Papers.arxiv_2502_00546.probNotDensity`:
  Born probabilities for pure and mixed states.
- `Papers.arxiv_2502_00546.probPure_eq_one_iff_mem_eigenspace`,
  `Papers.arxiv_2502_00546.probDensity_eq_one_iff_convex_comb`: unit-probability eigenspace and
  convex-combination characterizations.
- `Papers.arxiv_2502_00546.ludersPure`, `Papers.arxiv_2502_00546.ludersDensity`,
  `Papers.arxiv_2502_00546.ludersDensity_rankOne_eq`,
  `Papers.arxiv_2502_00546.ludersDensity_convex_comb_eq`: Lüders' rule on pure states and density
  operators.

## Source correspondence

- Compiled source `ImpossibilityTheorem.tex` (`arXiv:2502.00546v3`):
  - Quantum state update & Eqs. (1)–(7): `probPure`, `probNotPure`, `probDensity`,
    `probNotDensity`, `probPure_eq_one_iff_mem_eigenspace`,
    `probPure_lt_one_of_notMem_eigenspace`, `probDensity_eq_one_iff_convex_comb`,
    `probNotPure_eq_one_iff_mem_orthogonal`, `eq_spectralProj_add_orthogonal`,
    `existsUnique_add_orthogonal`, `norm_sub_spectralProj_eq_infDist`,
    `eq_spectralProj_of_norm_sub_le`, `ludersPure`.
  - Appendix (On the Update of Density Operators):
    `ludersDensity`, `isDensityOperator_ludersDensity`, `probDensity_ludersDensity_eq_one`,
    `ludersDensity_rankOne_eq`, `ludersDensity_convex_comb_eq`.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2502_00546

section ProbabilitiesAndSubspaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Born probability $P_\psi[\hat{A} = \alpha] =
\langle \psi, \hat{\Pi}(\hat{A}=\alpha)\psi \rangle$ for a pure state vector `ψ : H`. -/
noncomputable def probPure (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) : ℝ :=
  (⟪ψ, spectralProj A α ψ⟫_ℂ).re

/-- Definitional formula for `probPure`. -/
lemma probPure_def (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) :
    probPure ψ A α = (⟪ψ, spectralProj A α ψ⟫_ℂ).re := by
  rfl

/-- Complementary outcome probability $P_\psi[\hat{A} \ne \alpha] = 1 - P_\psi[\hat{A} = \alpha]$.
-/
noncomputable def probNotPure (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) : ℝ :=
  1 - probPure ψ A α

/-- Definitional formula for `probNotPure`. -/
lemma probNotPure_def (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) :
    probNotPure ψ A α = 1 - probPure ψ A α := by
  rfl

/-- Born probability $P_{\hat{\rho}}[\hat{A} = \alpha] =
\mathrm{Re}\,\mathrm{tr}(\hat{\rho}\,\hat{\Pi}(\hat{A}=\alpha))$ for a density operator `ρ`. -/
noncomputable def probDensity (ρ A : H →ₗ[ℂ] H) (α : ℝ) : ℝ :=
  (LinearMap.trace ℂ H (ρ * spectralProj A α)).re

/-- Definitional formula for `probDensity`. -/
lemma probDensity_def (ρ A : H →ₗ[ℂ] H) (α : ℝ) :
    probDensity ρ A α = (LinearMap.trace ℂ H (ρ * spectralProj A α)).re := by
  rfl

/-- Complementary outcome probability
$P_{\hat{\rho}}[\hat{A} \ne \alpha] = 1 - P_{\hat{\rho}}[\hat{A} = \alpha]$ for a density
operator `ρ`. -/
noncomputable def probNotDensity (ρ A : H →ₗ[ℂ] H) (α : ℝ) : ℝ :=
  1 - probDensity ρ A α

/-- Definitional formula for `probNotDensity`. -/
lemma probNotDensity_def (ρ A : H →ₗ[ℂ] H) (α : ℝ) :
    probNotDensity ρ A α = 1 - probDensity ρ A α := by
  rfl

/-- `probDensity` coincides with `QuantumInformation.bornFinsupp` on `spectralMeasurement A`. -/
lemma probDensity_eq_bornFinsupp (ρ A : H →ₗ[ℂ] H) (α : ℝ) :
    probDensity ρ A α = QuantumInformation.bornFinsupp ρ (spectralMeasurement A) α := by
  rw [probDensity_def, QuantumInformation.bornFinsupp_apply, spectralMeasurement_apply]

/-- For any vector `ψ`, `probPure ψ A α` equals `probDensity (|ψ⟩⟨ψ|) A α`. -/
lemma probPure_eq_probDensity_rankOne (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) :
    probPure ψ A α = probDensity (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) A α := by
  rw [probPure_def, probDensity_def, LinearMap.trace_mul_comm,
    QuantumInformation.trace_mul_rankOne_self]

/-- `probPure ψ A α` equals the squared norm `‖spectralProj A α ψ‖ ^ 2`. -/
lemma probPure_eq_norm_sq (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) :
    probPure ψ A α = ‖spectralProj A α ψ‖ ^ 2 := by
  rw [probPure_def, spectralProj_apply]
  have hsym := (Module.End.eigenspace A (α : ℂ)).starProjection_isSymmetric
  have hidem : (Module.End.eigenspace A (α : ℂ)).starProjection
      ((Module.End.eigenspace A (α : ℂ)).starProjection ψ) =
      (Module.End.eigenspace A (α : ℂ)).starProjection ψ :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ ψ)
  calc
    (⟪ψ, (Module.End.eigenspace A (α : ℂ)).starProjection ψ⟫_ℂ).re
        = (⟪ψ, ((Module.End.eigenspace A (α : ℂ)).starProjection : H →ₗ[ℂ] H)
            ((Module.End.eigenspace A (α : ℂ)).starProjection ψ)⟫_ℂ).re := by
          rw [ContinuousLinearMap.coe_coe, hidem]
    _ = (⟪((Module.End.eigenspace A (α : ℂ)).starProjection : H →ₗ[ℂ] H) ψ,
            (Module.End.eigenspace A (α : ℂ)).starProjection ψ⟫_ℂ).re := by
          rw [← hsym ψ _]
    _ = ‖(Module.End.eigenspace A (α : ℂ)).starProjection ψ‖ ^ 2 := by
          rw [ContinuousLinearMap.coe_coe, inner_self_eq_norm_sq_to_K]
          norm_cast

/-- `probPure ψ A α` is always nonnegative. -/
lemma probPure_nonneg (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) : 0 ≤ probPure ψ A α := by
  rw [probPure_eq_norm_sq]
  exact sq_nonneg _

/-- `probPure ψ A α` is strictly positive if and only if `spectralProj A α ψ ≠ 0`. -/
lemma probPure_pos_iff (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) :
    0 < probPure ψ A α ↔ spectralProj A α ψ ≠ 0 := by
  rw [probPure_eq_norm_sq, sq_pos_iff, norm_ne_zero_iff]

/-- For a normalized state `ψ`, `probPure ψ A α ≤ 1`. -/
lemma probPure_le_one {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    (A : H →ₗ[ℂ] H) (α : ℝ) : probPure ψ A α ≤ 1 := by
  rw [probPure_eq_norm_sq]
  have hle := (Module.End.eigenspace A (α : ℂ)).norm_starProjection_apply_le ψ
  rw [hψ.norm_eq_one] at hle
  have hsq : ‖(Module.End.eigenspace A (α : ℂ)).starProjection ψ‖ ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  simpa [spectralProj_apply] using hsq

/-- For a normalized state `ψ` and symmetric observable `A`, the Born probabilities over
`realSpectrum A` sum to `1`. -/
lemma sum_probPure_eq_one {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    ∑ α ∈ realSpectrum A, probPure ψ A α = 1 := by
  simp_rw [probPure_def]
  rw [← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, sum_spectralProj_eq_one hA,
    one_apply_eq_self, hψ.inner_self_eq_one, Complex.one_re]

/-- A pure state `ψ` assigns probability `1` to `[A = α]` if and only if `ψ` lies in the
`α`-eigenspace of `A`. -/
theorem probPure_eq_one_iff_mem_eigenspace {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    (A : H →ₗ[ℂ] H) (α : ℝ) :
    probPure ψ A α = 1 ↔ ψ ∈ Module.End.eigenspace A (α : ℂ) := by
  let U := Module.End.eigenspace A (α : ℂ)
  rw [probPure_eq_norm_sq, spectralProj_apply]
  have hpyth : ‖U.starProjection ψ‖ ^ 2 + ‖ψ - U.starProjection ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hmem := U.sub_starProjection_mem_orthogonal ψ
    have hperp : ⟪U.starProjection ψ, ψ - U.starProjection ψ⟫_ℂ = 0 :=
      hmem _ (U.starProjection_apply_mem ψ)
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (U.starProjection ψ) (ψ - U.starProjection ψ) hperp
    rw [add_sub_cancel, ← sq, ← sq, ← sq] at hadd
    exact hadd.symm
  rw [hψ.norm_sq_eq_one] at hpyth
  constructor
  · intro h
    change ‖U.starProjection ψ‖ ^ 2 = 1 at h
    have hsub0 : ‖ψ - U.starProjection ψ‖ ^ 2 = 0 := by linarith
    have heq : U.starProjection ψ = ψ :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))).symm
    exact Submodule.starProjection_eq_self_iff.mp heq
  · intro hmem
    have heq : U.starProjection ψ = ψ := Submodule.starProjection_eq_self_iff.mpr hmem
    change ‖U.starProjection ψ‖ ^ 2 = 1
    rw [heq, hψ.norm_sq_eq_one]

/-- Any pure state outside the `α`-eigenspace assigns strictly smaller than `1` probability to
`[A = α]`. -/
theorem probPure_lt_one_of_notMem_eigenspace {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    {A : H →ₗ[ℂ] H} {α : ℝ} (hnot : ψ ∉ Module.End.eigenspace A (α : ℂ)) :
    probPure ψ A α < 1 :=
  lt_of_le_of_ne (probPure_le_one hψ A α)
    (fun h ↦ hnot ((probPure_eq_one_iff_mem_eigenspace hψ A α).mp h))

/-- A pure state `ψ` assigns probability `1` to `[A ≠ α]` if and only if `ψ` lies in the
orthogonal complement of the `α`-eigenspace of `A`. -/
theorem probNotPure_eq_one_iff_mem_orthogonal (ψ : H) (A : H →ₗ[ℂ] H) (α : ℝ) :
    probNotPure ψ A α = 1 ↔ ψ ∈ (Module.End.eigenspace A (α : ℂ))ᗮ := by
  rw [probNotPure_def, sub_eq_self, probPure_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero,
    spectralProj_apply]
  exact Submodule.starProjection_apply_eq_zero_iff (K := Module.End.eigenspace A (α : ℂ))

/-- Orthogonal direct-sum decomposition $\psi = \psi_\alpha + \psi_{\neg\alpha}$ with
$\psi_\alpha \in \hat{\Pi}(\hat{A}=\alpha)(\mathcal{H})$ and
$\psi_{\neg\alpha} \in \hat{\Pi}(\hat{A}=\alpha)(\mathcal{H})^\perp$. -/
theorem eq_spectralProj_add_orthogonal (A : H →ₗ[ℂ] H) (α : ℝ) (ψ : H) :
    ∃ ψ₁ ∈ Module.End.eigenspace A (α : ℂ),
      ∃ ψ₂ ∈ (Module.End.eigenspace A (α : ℂ))ᗮ,
        ψ = ψ₁ + ψ₂ ∧ ψ₁ = spectralProj A α ψ := by
  refine ⟨spectralProj A α ψ, ?_, ψ - spectralProj A α ψ, ?_, (add_sub_cancel _ _).symm, rfl⟩
  · rw [spectralProj_apply]
    exact Submodule.starProjection_apply_mem _ ψ
  · rw [spectralProj_apply]
    exact Submodule.sub_starProjection_mem_orthogonal (K := Module.End.eigenspace A (α : ℂ)) ψ

/-- Uniqueness of the orthogonal direct-sum decomposition into the `α`-eigenspace and its
orthogonal complement. -/
theorem existsUnique_add_orthogonal (A : H →ₗ[ℂ] H) (α : ℝ) (ψ : H) :
    ∃! p : H × H, p.1 ∈ Module.End.eigenspace A (α : ℂ) ∧
      p.2 ∈ (Module.End.eigenspace A (α : ℂ))ᗮ ∧ ψ = p.1 + p.2 := by
  refine ⟨(spectralProj A α ψ, ψ - spectralProj A α ψ), ?_, ?_⟩
  · refine ⟨?_, ?_, (add_sub_cancel _ _).symm⟩
    · rw [spectralProj_apply]
      exact Submodule.starProjection_apply_mem _ ψ
    · rw [spectralProj_apply]
      exact Submodule.sub_starProjection_mem_orthogonal (K := Module.End.eigenspace A (α : ℂ)) ψ
  · rintro ⟨φ₁, φ₂⟩ ⟨h1, h2, hsum⟩
    have hdisj := (isCompl_eigenspace_orthogonal A α).disjoint
    have hd1 : φ₁ - spectralProj A α ψ ∈ Module.End.eigenspace A (α : ℂ) := by
      refine (Module.End.eigenspace A (α : ℂ)).sub_mem h1 ?_
      rw [spectralProj_apply]
      exact Submodule.starProjection_apply_mem _ ψ
    have hd2 : φ₁ - spectralProj A α ψ ∈ (Module.End.eigenspace A (α : ℂ))ᗮ := by
      have hsub : φ₁ - spectralProj A α ψ = (ψ - spectralProj A α ψ) - φ₂ := by
        rw [hsum]; abel
      rw [hsub]
      refine (Module.End.eigenspace A (α : ℂ))ᗮ.sub_mem ?_ h2
      rw [spectralProj_apply]
      exact Submodule.sub_starProjection_mem_orthogonal (K := Module.End.eigenspace A (α : ℂ)) ψ
    have hzero : φ₁ - spectralProj A α ψ = 0 :=
      Submodule.disjoint_def.mp hdisj _ hd1 hd2
    have hfst : φ₁ = spectralProj A α ψ := sub_eq_zero.mp hzero
    have hsnd : φ₂ = ψ - spectralProj A α ψ := by
      rw [← hfst]
      exact eq_sub_of_add_eq' hsum.symm
    exact Prod.ext hfst hsnd

/-- Distance-minimization characterization of `spectralProj A α ψ`: among all vectors in the
`α`-eigenspace of `A`, `spectralProj A α ψ` uniquely minimizes distance to `ψ`. -/
theorem norm_sub_spectralProj_eq_infDist (A : H →ₗ[ℂ] H) (α : ℝ) (ψ : H) :
    ‖ψ - spectralProj A α ψ‖ =
      ⨅ φ : Module.End.eigenspace A (α : ℂ), ‖ψ - (φ : H)‖ := by
  rw [spectralProj_apply]
  exact (Module.End.eigenspace A (α : ℂ)).starProjection_minimal ψ

/-- Uniqueness of the closest point in the `α`-eigenspace to `ψ`. -/
theorem eq_spectralProj_of_norm_sub_le (A : H →ₗ[ℂ] H) (α : ℝ) (ψ : H)
    {φ : H} (hφ : φ ∈ Module.End.eigenspace A (α : ℂ))
    (hle : ‖ψ - φ‖ ≤ ‖ψ - spectralProj A α ψ‖) :
    φ = spectralProj A α ψ := by
  rw [spectralProj_apply] at hle ⊢
  let U := Module.End.eigenspace A (α : ℂ)
  have hdiff : U.starProjection ψ - φ ∈ U :=
    U.sub_mem (U.starProjection_apply_mem ψ) hφ
  have horth : ⟪ψ - U.starProjection ψ, U.starProjection ψ - φ⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((U.sub_starProjection_mem_orthogonal ψ) _ hdiff)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (ψ - U.starProjection ψ) (U.starProjection ψ - φ) horth
  have hsum : (ψ - U.starProjection ψ) + (U.starProjection ψ - φ) = ψ - φ := by abel
  rw [hsum, ← sq, ← sq, ← sq] at hpyth
  have hle' : ‖ψ - φ‖ ≤ ‖ψ - U.starProjection ψ‖ := hle
  have hsq : ‖ψ - φ‖ ^ 2 ≤ ‖ψ - U.starProjection ψ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle' 2
  have hzero : ‖U.starProjection ψ - φ‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖U.starProjection ψ - φ‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm

/-- A density operator `ρ` assigns probability `1` to `[A = α]` if and only if `ρ` is a convex
combination of rank-one projections onto normalized pure states lying in the `α`-eigenspace of `A`.
-/
theorem probDensity_eq_one_iff_convex_comb {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) (A : H →ₗ[ℂ] H) (α : ℝ) :
    probDensity ρ A α = 1 ↔
      ∃ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → H),
        (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, QuantumInformation.IsNormalizedState (ψ i) ∧
          ψ i ∈ Module.End.eigenspace A (α : ℂ)) ∧
        ρ = ∑ i, (p i : ℂ) • (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H) := by
  constructor
  · intro hprob
    have hsym : ρ.IsSymmetric := hρ.isPositive.isSymmetric
    set n := Module.finrank ℂ H
    let b := hsym.eigenvectorBasis (rfl : Module.finrank ℂ H = n)
    let lam := hsym.eigenvalues (rfl : Module.finrank ℂ H = n)
    have hdecomp : ρ = ∑ i : Fin n, (lam i : ℂ) •
        (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := by
      have hcfc := LinearMap.IsSymmetric.cfc_eq_sum hsym (rfl : Module.finrank ℂ H = n) (fun μ ↦ μ)
      rw [LinearMap.IsSymmetric.cfc_id'] at hcfc
      exact hcfc
    have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ hρ.isPositive.nonneg_eigenvalues rfl i
    have htr : ∑ i : Fin n, lam i = 1 := by
      have h1 : LinearMap.trace ℂ H ρ = 1 := hρ.trace_eq_one
      have h2 : LinearMap.trace ℂ H ρ = ∑ i : Fin n, (lam i : ℂ) := by
        rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, QuantumInformation.trace_rankOne_self_eq_norm_sq,
          b.norm_eq_one, Complex.ofReal_one, one_pow, smul_eq_mul, mul_one]
      have h3 : ((∑ i : Fin n, lam i : ℝ) : ℂ) = (1 : ℂ) := by
        simpa [Complex.ofReal_sum] using h2.symm.trans h1
      exact Complex.ofReal_inj.mp h3
    have hprob_sum : ∑ i : Fin n, lam i * probPure (b i) A α = 1 := by
      have hp1 : probDensity ρ A α = ∑ i : Fin n, lam i * probPure (b i) A α := by
        rw [probDensity_def, hdecomp, Finset.sum_mul, map_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc, map_smul, smul_eq_mul, Complex.re_ofReal_mul, ← probDensity_def,
          ← probPure_eq_probDensity_rankOne]
      linarith
    have hmem_eig : ∀ i, 0 < lam i → b i ∈ Module.End.eigenspace A (α : ℂ) := by
      intro i hi
      have hbi : QuantumInformation.IsNormalizedState (b i) :=
        (QuantumInformation.isNormalizedState_iff _).mpr (b.norm_eq_one i)
      rw [← probPure_eq_one_iff_mem_eigenspace hbi]
      have hle : ∀ j, lam j * probPure (b j) A α ≤ lam j := fun j ↦
        mul_le_of_le_one_right (hlam_nn j)
          (probPure_le_one ((QuantumInformation.isNormalizedState_iff _).mpr (b.norm_eq_one j)) A α)
      have hnot_lt : ¬ (probPure (b i) A α < 1) := by
        intro hlt
        have hstrict : lam i * probPure (b i) A α < lam i :=
          mul_lt_of_lt_one_right hi hlt
        have hsum_lt : ∑ j : Fin n, lam j * probPure (b j) A α < ∑ j : Fin n, lam j :=
          Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hstrict⟩
        linarith
      exact le_antisymm (probPure_le_one hbi A α) (not_lt.mp hnot_lt)
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < lam i
    let e := S.equivFin
    refine ⟨S.card, fun k ↦ lam (e.symm k).1, fun k ↦ b (e.symm k).1,
      fun k ↦ ?_, ?_, fun k ↦ ?_, ?_⟩
    · exact (Finset.mem_filter.mp (e.symm k).2).2
    · calc
        ∑ k : Fin S.card, lam (e.symm k).1
            = ∑ x : S, lam x.1 :=
              Fintype.sum_equiv e.symm _ (fun x : S ↦ lam x.1) (fun _ ↦ rfl)
        _ = ∑ i ∈ S, lam i := Finset.sum_coe_sort S lam
        _ = ∑ i ∈ Finset.univ, lam i := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
          have hle0 : lam i ≤ 0 := by simpa [S] using hi
          exact le_antisymm hle0 (hlam_nn i)
        _ = 1 := htr
    · exact ⟨(QuantumInformation.isNormalizedState_iff _).mpr (b.norm_eq_one _),
        hmem_eig _ (Finset.mem_filter.mp (e.symm k).2).2⟩
    · calc
        ρ = ∑ i : Fin n, (lam i : ℂ) •
            (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := hdecomp
        _ = ∑ i ∈ S, (lam i : ℂ) •
            (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
          have hle0 : lam i ≤ 0 := by simpa [S] using hi
          rw [le_antisymm hle0 (hlam_nn i), Complex.ofReal_zero, zero_smul]
        _ = ∑ x : S, (lam x.1 : ℂ) •
            (InnerProductSpace.rankOne ℂ (b x.1) (b x.1) : H →ₗ[ℂ] H) :=
          (Finset.sum_coe_sort S _).symm
        _ = ∑ k : Fin S.card, (lam (e.symm k).1 : ℂ) •
            (InnerProductSpace.rankOne ℂ (b (e.symm k).1)
              (b (e.symm k).1) : H →ₗ[ℂ] H) :=
          (Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)).symm
  · rintro ⟨m, p, ψ, _, hpsum, hψ, rfl⟩
    rw [probDensity_def, Finset.sum_mul, map_sum, Complex.re_sum]
    calc
      ∑ i : Fin m, ((LinearMap.trace ℂ H
          (((p i : ℂ) • (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H)) *
            spectralProj A α)).re)
          = ∑ i : Fin m, p i * probPure (ψ i) A α := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_mul_assoc, map_smul, smul_eq_mul, Complex.re_ofReal_mul, ← probDensity_def,
              ← probPure_eq_probDensity_rankOne]
      _ = ∑ i : Fin m, p i * 1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [(probPure_eq_one_iff_mem_eigenspace (hψ i).1 A α).mpr (hψ i).2]
      _ = 1 := by simp [hpsum]

end ProbabilitiesAndSubspaces

section LudersUpdate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Pure-state Lüders update $T_{[\hat{A}=\alpha]}(\psi) =
\frac{\hat{\Pi}(\hat{A}=\alpha)\psi}{\|\hat{\Pi}(\hat{A}=\alpha)\psi\|}$. -/
noncomputable def ludersPure (A : H →ₗ[ℂ] H) (α : ℝ) (ψ : H) : H :=
  (‖spectralProj A α ψ‖⁻¹ : ℂ) • spectralProj A α ψ

/-- Definitional formula for `ludersPure`. -/
lemma ludersPure_def (A : H →ₗ[ℂ] H) (α : ℝ) (ψ : H) :
    ludersPure A α ψ = (‖spectralProj A α ψ‖⁻¹ : ℂ) • spectralProj A α ψ := by
  rfl

/-- If $P_\psi[\hat{A}=\alpha] > 0$, then $T_{[\hat{A}=\alpha]}(\psi)$ is a normalized state. -/
theorem isNormalizedState_ludersPure {A : H →ₗ[ℂ] H} {α : ℝ} {ψ : H}
    (hpos : 0 < probPure ψ A α) :
    QuantumInformation.IsNormalizedState (ludersPure A α ψ) := by
  have hne : spectralProj A α ψ ≠ 0 := (probPure_pos_iff ψ A α).mp hpos
  have hnorm : ‖spectralProj A α ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [QuantumInformation.isNormalizedState_iff, ludersPure_def, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hnorm]

/-- The Lüders-updated pure state $T_{[\hat{A}=\alpha]}(\psi)$ lies in the $\alpha$-eigenspace of
`A`. -/
lemma ludersPure_mem_eigenspace (A : H →ₗ[ℂ] H) (α : ℝ) (ψ : H) :
    ludersPure A α ψ ∈ Module.End.eigenspace A (α : ℂ) := by
  rw [ludersPure_def, spectralProj_apply]
  exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ ψ)

/-- If $P_\psi[\hat{A}=\alpha] > 0$, then $T_{[\hat{A}=\alpha]}(\psi)$ assigns probability `1` to
`[A = α]`. -/
theorem probPure_ludersPure_eq_one {A : H →ₗ[ℂ] H} {α : ℝ} {ψ : H}
    (hpos : 0 < probPure ψ A α) :
    probPure (ludersPure A α ψ) A α = 1 :=
  (probPure_eq_one_iff_mem_eigenspace (isNormalizedState_ludersPure hpos) A α).mpr
    (ludersPure_mem_eigenspace A α ψ)

/-- Density-operator Lüders update $T_{[\hat{A}=\alpha]}(\hat{\rho}) =
\frac{\hat{\Pi}(\hat{A}=\alpha)\hat{\rho}\hat{\Pi}(\hat{A}=\alpha)}
{P_{\hat{\rho}}[\hat{A}=\alpha]}$. -/
noncomputable def ludersDensity (A : H →ₗ[ℂ] H) (α : ℝ) (ρ : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  ((probDensity ρ A α : ℂ)⁻¹) • (spectralProj A α * ρ * spectralProj A α)

/-- Definitional formula for `ludersDensity`. -/
lemma ludersDensity_def (A : H →ₗ[ℂ] H) (α : ℝ) (ρ : H →ₗ[ℂ] H) :
    ludersDensity A α ρ =
      ((probDensity ρ A α : ℂ)⁻¹) • (spectralProj A α * ρ * spectralProj A α) := by
  rfl

/-- Applying `ludersDensity` to a rank-one pure state `|ψ⟩⟨ψ|` agrees with the rank-one projection
of `ludersPure` whenever $P_\psi[\hat{A}=\alpha] > 0$. -/
theorem ludersDensity_rankOne_eq {A : H →ₗ[ℂ] H} {α : ℝ} {ψ : H}
    (hpos : 0 < probPure ψ A α) :
    ludersDensity A α (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) =
      (InnerProductSpace.rankOne ℂ (ludersPure A α ψ) (ludersPure A α ψ) : H →ₗ[ℂ] H) := by
  have hne : spectralProj A α ψ ≠ 0 := (probPure_pos_iff ψ A α).mp hpos
  have hnorm : (‖spectralProj A α ψ‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  have hprob : probDensity (InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) A α = probPure ψ A α :=
    (probPure_eq_probDensity_rankOne ψ A α).symm
  have hnorm_sq : (probPure ψ A α : ℂ) = (‖spectralProj A α ψ‖ : ℂ) ^ 2 := by
    rw [probPure_eq_norm_sq, Complex.ofReal_pow]
  have hsym := spectralProj_isSymmetric A α
  ext x
  rw [ludersDensity_def, hprob, hnorm_sq, LinearMap.smul_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, ludersPure_def, map_smul, inner_smul_left,
    map_inv₀, Complex.conj_ofReal, smul_smul, smul_smul]
  have hinner : ⟪ψ, spectralProj A α x⟫_ℂ = ⟪spectralProj A α ψ, x⟫_ℂ := (hsym ψ x).symm
  rw [hinner]
  congr 1
  field_simp [hnorm]

/-- If `ρ` is a density operator and $P_{\hat{\rho}}[\hat{A}=\alpha] > 0$, then
$T_{[\hat{A}=\alpha]}(\hat{\rho})$ is a density operator. -/
theorem isDensityOperator_ludersDensity {A : H →ₗ[ℂ] H} {α : ℝ} {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) (hpos : 0 < probDensity ρ A α) :
    QuantumInformation.IsDensityOperator (ludersDensity A α ρ) := by
  rw [QuantumInformation.isDensityOperator_iff]
  have hprob_ne : probDensity ρ A α ≠ 0 := hpos.ne'
  have hP_sym := spectralProj_isSymmetric A α
  have hP_idem := (spectralProj_isIdempotentElem A α).eq
  have hconj_pos : (spectralProj A α * ρ * spectralProj A α).IsPositive := by
    refine ⟨?_, fun x ↦ ?_⟩
    · intro x y
      calc
        ⟪(spectralProj A α * ρ * spectralProj A α) x, y⟫_ℂ
            = ⟪spectralProj A α (ρ (spectralProj A α x)), y⟫_ℂ := by
              rw [mul_apply_eq_comp, mul_apply_eq_comp]
        _ = ⟪ρ (spectralProj A α x), spectralProj A α y⟫_ℂ := hP_sym _ y
        _ = ⟪spectralProj A α x, ρ (spectralProj A α y)⟫_ℂ := hρ.isPositive.isSymmetric _ _
        _ = ⟪x, spectralProj A α (ρ (spectralProj A α y))⟫_ℂ :=
          hP_sym x (ρ (spectralProj A α y))
        _ = ⟪x, (spectralProj A α * ρ * spectralProj A α) y⟫_ℂ := by
              rw [mul_apply_eq_comp, mul_apply_eq_comp]
    · calc
        0 ≤ (⟪ρ (spectralProj A α x), spectralProj A α x⟫_ℂ).re :=
          hρ.isPositive.re_inner_nonneg_left _
        _ = (⟪spectralProj A α (ρ (spectralProj A α x)), x⟫_ℂ).re := by
          rw [hP_sym]
        _ = (⟪(spectralProj A α * ρ * spectralProj A α) x, x⟫_ℂ).re := by
          rw [mul_apply_eq_comp, mul_apply_eq_comp]
  have htrace_eq : LinearMap.trace ℂ H (spectralProj A α * ρ * spectralProj A α) =
      (probDensity ρ A α : ℂ) := by
    calc
      LinearMap.trace ℂ H (spectralProj A α * ρ * spectralProj A α)
          = LinearMap.trace ℂ H (ρ * (spectralProj A α * spectralProj A α)) := by
            rw [mul_assoc, LinearMap.trace_mul_comm]
            simp [mul_assoc]
      _ = LinearMap.trace ℂ H (ρ * spectralProj A α) := by rw [hP_idem]
      _ = (probDensity ρ A α : ℂ) := by
            have him : (LinearMap.trace ℂ H (ρ * spectralProj A α)).im = 0 :=
              QuantumInformation.im_trace_mul_eq_zero_of_isPositive hρ.isPositive
                (spectralProj_isPositive A α)
            rw [probDensity_def]
            exact Complex.ext rfl (by simp [him])
  refine ⟨?_, ?_⟩
  · exact hconj_pos.smul_of_nonneg (by positivity)
  · rw [ludersDensity_def, map_smul, htrace_eq, smul_eq_mul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hprob_ne)]

/-- If `ρ` is a density operator and $P_{\hat{\rho}}[\hat{A}=\alpha] > 0$, then
$T_{[\hat{A}=\alpha]}(\hat{\rho})$ assigns probability `1` to `[A = α]`. -/
theorem probDensity_ludersDensity_eq_one {A : H →ₗ[ℂ] H} {α : ℝ} {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ) (hpos : 0 < probDensity ρ A α) :
    probDensity (ludersDensity A α ρ) A α = 1 := by
  have hP_idem := (spectralProj_isIdempotentElem A α).eq
  have htrace_eq : LinearMap.trace ℂ H (spectralProj A α * ρ * spectralProj A α) =
      (probDensity ρ A α : ℂ) := by
    calc
      LinearMap.trace ℂ H (spectralProj A α * ρ * spectralProj A α)
          = LinearMap.trace ℂ H (ρ * (spectralProj A α * spectralProj A α)) := by
            rw [mul_assoc, LinearMap.trace_mul_comm]
            simp [mul_assoc]
      _ = LinearMap.trace ℂ H (ρ * spectralProj A α) := by rw [hP_idem]
      _ = (probDensity ρ A α : ℂ) := by
            have him : (LinearMap.trace ℂ H (ρ * spectralProj A α)).im = 0 :=
              QuantumInformation.im_trace_mul_eq_zero_of_isPositive hρ.isPositive
                (spectralProj_isPositive A α)
            rw [probDensity_def]
            exact Complex.ext rfl (by simp [him])
  rw [probDensity_def, ludersDensity_def, smul_mul_assoc, mul_assoc, hP_idem, map_smul,
    htrace_eq, smul_eq_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'),
    Complex.one_re]

/-- Convex decomposition compatibility of Lüders' rule on density operators:
if $\hat{\rho} = \sum_{i=1}^m p_i |\psi_i\rangle\langle\psi_i|$ and
$P_{\hat{\rho}}[\hat{A}=\alpha] > 0$, then $T_{[\hat{A}=\alpha]}(\hat{\rho})$ is the Bayesian
reweighted mixture of the updated pure states $T_{[\hat{A}=\alpha]}(|\psi_i\rangle\langle\psi_i|)$.
-/
theorem ludersDensity_convex_comb_eq {A : H →ₗ[ℂ] H} {α : ℝ} {ρ : H →ₗ[ℂ] H}
    {m : ℕ} {p : Fin m → ℝ} {ψ : Fin m → H}
    (hρ_eq : ρ = ∑ i, (p i : ℂ) • (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H))
    (hpos : 0 < probDensity ρ A α) :
    ludersDensity A α ρ =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < probPure (ψ i) A α),
        ((p i * probPure (ψ i) A α / probDensity ρ A α : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ (ludersPure A α (ψ i))
            (ludersPure A α (ψ i)) : H →ₗ[ℂ] H) := by
  have hprob_ne : probDensity ρ A α ≠ 0 := hpos.ne'
  have hterm : ∀ i : Fin m,
      ((probDensity ρ A α : ℂ)⁻¹ * (p i : ℂ)) •
        (spectralProj A α * (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H) *
          spectralProj A α) =
      if 0 < probPure (ψ i) A α then
        ((p i * probPure (ψ i) A α / probDensity ρ A α : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ (ludersPure A α (ψ i))
            (ludersPure A α (ψ i)) : H →ₗ[ℂ] H)
      else 0 := by
    intro i
    by_cases hi : 0 < probPure (ψ i) A α
    · simp only [hi, ite_true]
      rw [← ludersDensity_rankOne_eq hi, ludersDensity_def, smul_smul]
      have hprob_i : probDensity (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H) A α =
          probPure (ψ i) A α := (probPure_eq_probDensity_rankOne (ψ i) A α).symm
      rw [hprob_i]
      congr 1
      push_cast
      have hpi : probPure (ψ i) A α ≠ 0 := hi.ne'
      field_simp [hpi, hprob_ne]
    · simp only [hi, ite_false]
      have hz : spectralProj A α (ψ i) = 0 := by
        by_contra hne
        exact hi ((probPure_pos_iff (ψ i) A α).mpr hne)
      have hzero_op : spectralProj A α *
          (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H) * spectralProj A α = 0 := by
        ext x
        rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.coe_coe,
          InnerProductSpace.rankOne_apply, map_smul, hz, smul_zero, LinearMap.zero_apply]
      rw [hzero_op, smul_zero]
  calc
    ludersDensity A α ρ
        = ((probDensity ρ A α : ℂ)⁻¹) • (spectralProj A α *
            (∑ i, (p i : ℂ) • (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H)) *
            spectralProj A α) := by rw [ludersDensity_def, hρ_eq]
    _ = ∑ i : Fin m, ((probDensity ρ A α : ℂ)⁻¹ * (p i : ℂ)) •
          (spectralProj A α * (InnerProductSpace.rankOne ℂ (ψ i) (ψ i) : H →ₗ[ℂ] H) *
            spectralProj A α) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_smul_comm, smul_mul_assoc, smul_smul]
    _ = ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < probPure (ψ i) A α),
          ((p i * probPure (ψ i) A α / probDensity ρ A α : ℝ) : ℂ) •
            (InnerProductSpace.rankOne ℂ (ludersPure A α (ψ i))
              (ludersPure A α (ψ i)) : H →ₗ[ℂ] H) := by
          simp_rw [hterm]
          rw [← Finset.sum_filter]

end LudersUpdate

end Papers.arxiv_2502_00546
