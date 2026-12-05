

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlheinz Gröchenig, Irina Shafkulovska, "A
   Characterization of Metaplectic Time-Frequency Representations", arXiv:2505.03218,
   https://arxiv.org/abs/2505.03218. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Metaplectic.Operator

import PaperLib.Analysis.Metaplectic.Irreducibility
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# General Covariance of Time-Frequency Representations and Projective Kernels

This module formalizes the analytic reduction, general covariance consequences, projective-kernel
theory, symplectic-form rigidity, and measurability-free alternative characterizations from
Karlheinz Gröchenig and Irina Shafkulovska, *A Characterization of Metaplectic Time-Frequency
Representations* (`meta_TF_covariance.tex`, Sections 3, 4, and 5):

1. **General covariance predicates and analytic reduction (Section 3)**: operator covariance
   `Papers.arxiv_2505_03218.IsOperatorCovariant`, bilinear covariance
   `Papers.arxiv_2505_03218.IsBilinearCovariant`, sequential-topological separate weak* continuity
   equivalence, bilinear Schwartz kernel representation, and unique extension of nonzero covariant
   bilinear forms to nonzero continuous linear operators with reordered distortion `Φ = Φ_R ∘ τ⁻¹`.
2. **Consequences of general covariance and projective kernel (Section 4, Lemmas 4.1–4.4)**:
   nonvanishing of `c`, injectivity of `T` and non-degeneracy of `R`, quasi-additivity of `Φ` and
   integrality `[z, w] - [Φ z, Φ w] ∈ ℤ`, closedness and continuous eigenvalue character of
   `Papers.arxiv_2505_03218.projectiveKernel`, and injectivity of
   `Papers.arxiv_2505_03218.quotientPhiAddHom`.
3. **Symplectic automatic linearity and Schur metaplectic endgame**: automatic `ℝ`-linearity and
   symplectic matrix representation of any symplectic-form-preserving map, symplectic preservation
   under continuous `Φ`, metaplectic classification via the distributional Schur lemma, and
   uniqueness of `(c, Φ)` (`c = 1`) for metaplectic operators and bilinear representations.
4. **Alternative measurability-free characterizations (Section 5)**: additivity of `Φ` (with
   `projectiveKernel T = ⊥` and `c = 1`) from a nonzero `Lᵖ` (`1 ≤ p < ∞`) image or weak*-dense
   range for arbitrary linear operators, and full metaplectic classification from uniqueness of
   `Φ_R` alone without measurability.
5. **Non-vacuity and separation witnesses** on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* Covariance & distortion transport (`Papers.arxiv_2505_03218`): `IsOperatorCovariant`,
  `IsBilinearCovariant`, `bilinearToOperatorDistortion`,
  `measurable_bilinearToOperatorDistortion_iff`.
* Section 3 analytic consequences (`Papers.arxiv_2505_03218`):
  `separatelyContinuous_bilinear_iff_seq_tendsto`, `bilinear_schwartz_kernel_representation`,
  `isOperatorCovariant_iff_isBilinearCovariant`, `existsUnique_covariant_linearExtension`.
* Section 4 covariance & projective kernel (`Papers.arxiv_2505_03218`):
  `covariant_scalar_ne_zero`, `injective_of_isOperatorCovariant`,
  `apply_eq_zero_iff_of_isBilinearCovariant`, `tfShiftTempered_phi_add`,
  `tfShiftTempered_phi_add_of_eq_one`, `exists_int_symplecticForm_sub_eq`, `projectiveKernel`,
  `phi_zero_mem_projectiveKernel`, `phi_add_sub_mem_projectiveKernel`,
  `phi_zero_eq_zero_and_eq_one_of_projectiveKernel_eq_bot`, `additive_of_projectiveKernel_eq_bot`,
  `isClosed_projectiveKernel`, `exists_continuous_eigenvalue_projectiveKernel`,
  `eq_of_phi_sub_mem_projectiveKernel`, `injective_quotient_comp_phi`, `quotientPhiAddHom`,
  `injective_quotientPhiAddHom`.
* Symplectic rigidity & metaplectic classification (`Papers.arxiv_2505_03218`):
  `existsUnique_symplectic_matrix_of_preserves_symplecticForm`,
  `symplecticForm_eq_of_isOperatorCovariant_of_continuous`,
  `existsUnique_metaplectic_of_isOperatorCovariant_of_preserves_symplecticForm`,
  `existsUnique_metaplectic_of_isOperatorCovariant_of_continuous`,
  `isOperatorCovariant_smul_metaplecticSchwartz`,
  `eq_and_eq_one_of_isOperatorCovariant_smul_metaplecticSchwartz`,
  `isBilinearCovariant_smul_metaplecticSchwartz`,
  `eq_and_eq_one_of_isBilinearCovariant_smul_metaplecticSchwartz`.
* Section 5 measurability-free alternatives (`Papers.arxiv_2505_03218`):
  `projectiveKernel_eq_bot_and_additive_of_exists_lp_image`,
  `projectiveKernel_eq_bot_and_additive_of_dense_range`,
  `additive_of_isOperatorCovariant_of_lp_or_dense_range`,
  `exists_metaplectic_of_unique_isOperatorCovariant`,
  `exists_metaplectic_of_unique_isBilinearCovariant`.
* Witnesses (`Papers.arxiv_2505_03218`): `operatorCovariant_fin_one_witness`,
  `bilinearCovariant_fin_one_witness`.

## Source correspondence

Corresponds to `meta_TF_covariance.tex`:

* `\label{eq:vertauschung}`, `\label{eq:vertausch_Trep_extend}`, `\label{eq:defPhi}`:
  `IsBilinearCovariant`, `IsOperatorCovariant`, `bilinearToOperatorDistortion`
  (`\label{eq:rho_tensor}` is provided by `PaperLib.Analysis.Metaplectic.TimeFrequencyShift`).
* `\label{cor:rep_kernel}`: `separatelyContinuous_bilinear_iff_seq_tendsto`,
  `bilinear_schwartz_kernel_representation`.
* `\label{lem:Trep_extension}`: `isOperatorCovariant_iff_isBilinearCovariant`,
  `existsUnique_covariant_linearExtension`.
* `\label{lem:injective}`: `injective_of_isOperatorCovariant`,
  `apply_eq_zero_iff_of_isBilinearCovariant`.
* `\label{lem:Phi_of_Sum}` (`\label{eq:Phi_of_Sum}`, `\label{eq:Z_preserved}`):
  `covariant_scalar_ne_zero`, `tfShiftTempered_phi_add`, `tfShiftTempered_phi_add_of_eq_one`,
  `exists_int_symplecticForm_sub_eq`, `phi_add_sub_mem_projectiveKernel`.
* `\label{eq:def_H}`, `\label{lem:H_properties}`: `projectiveKernel`, `isClosed_projectiveKernel`,
  `exists_continuous_eigenvalue_projectiveKernel`.
* `\label{lem:Phi_almost_uniq}`: `eq_of_phi_sub_mem_projectiveKernel`,
  `injective_quotient_comp_phi`, `quotientPhiAddHom`, `injective_quotientPhiAddHom`.
* Section 5 eigendistribution & dense-range proposition (lines 789–828):
  `projectiveKernel_eq_bot_and_additive_of_exists_lp_image`,
  `projectiveKernel_eq_bot_and_additive_of_dense_range`,
  `additive_of_isOperatorCovariant_of_lp_or_dense_range`.
* `\label{thm:main_uniqueV}`: `existsUnique_symplectic_matrix_of_preserves_symplecticForm`,
  `exists_metaplectic_of_unique_isOperatorCovariant`,
  `exists_metaplectic_of_unique_isBilinearCovariant`.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metaplectic Set Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2505_03218

/-! ### General covariance predicates and distortion transport -/

section CovarianceDefs

/-- General time-frequency covariance `T (ρ(z) F) = c • ρ(Φ z) (T F)` for an operator
`T : 𝓢(EuclideanSpace ℝ κ, ℂ) → 𝓢'(EuclideanSpace ℝ κ, ℂ)`. -/
def IsOperatorCovariant {κ : Type*} [Fintype κ]
    (T : 𝓢(EuclideanSpace ℝ κ, ℂ) → 𝓢'(EuclideanSpace ℝ κ, ℂ)) (c : ℂ)
    (Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)) : Prop :=
  ∀ (z : EuclideanSpace ℝ (κ ⊕ κ)) (F : 𝓢(EuclideanSpace ℝ κ, ℂ)),
    T (tfShiftSchwartz z F) = c • tfShiftTempered (Φ z) (T F)

/-- Definitional characterization of `Papers.arxiv_2505_03218.IsOperatorCovariant`. -/
theorem isOperatorCovariant_def {κ : Type*} [Fintype κ]
    (T : 𝓢(EuclideanSpace ℝ κ, ℂ) → 𝓢'(EuclideanSpace ℝ κ, ℂ)) (c : ℂ)
    (Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)) :
    IsOperatorCovariant T c Φ = ∀ (z : EuclideanSpace ℝ (κ ⊕ κ)) (F : 𝓢(EuclideanSpace ℝ κ, ℂ)),
      T (tfShiftSchwartz z F) = c • tfShiftTempered (Φ z) (T F) := by rfl

@[simp, grind =]
theorem isOperatorCovariant_iff {κ : Type*} [Fintype κ]
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) → 𝓢'(EuclideanSpace ℝ κ, ℂ)} {c : ℂ}
    {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)} :
    IsOperatorCovariant T c Φ ↔ ∀ (z : EuclideanSpace ℝ (κ ⊕ κ)) (F : 𝓢(EuclideanSpace ℝ κ, ℂ)),
      T (tfShiftSchwartz z F) = c • tfShiftTempered (Φ z) (T F) := by rfl

/-- General time-frequency covariance `R (ρ(λ) f) (ρ(γ) g) = c • ρ(Φ_R (λ, γ)) (R f g)` for a
bilinear time-frequency representation `R : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)`. -/
def IsBilinearCovariant {ι : Type*} [Fintype ι]
    (R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (c : ℂ)
    (Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) : Prop :=
  ∀ (lam gam : EuclideanSpace ℝ (ι ⊕ ι)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
    R (tfShiftSchwartz lam f) (tfShiftSchwartz gam g) =
      c • tfShiftTempered
        (Φ_R ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)).symm (lam, gam)))
        (R f g)

/-- Definitional characterization of `Papers.arxiv_2505_03218.IsBilinearCovariant`. -/
theorem isBilinearCovariant_def {ι : Type*} [Fintype ι]
    (R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) (c : ℂ)
    (Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    IsBilinearCovariant R c Φ_R =
      ∀ (lam gam : EuclideanSpace ℝ (ι ⊕ ι)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
        R (tfShiftSchwartz lam f) (tfShiftSchwartz gam g) =
          c • tfShiftTempered
            (Φ_R ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)).symm
              (lam, gam)))
            (R f g) := by
  rfl

@[simp, grind =]
theorem isBilinearCovariant_iff {ι : Type*} [Fintype ι]
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)} {c : ℂ}
    {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))} :
    IsBilinearCovariant R c Φ_R ↔
      ∀ (lam gam : EuclideanSpace ℝ (ι ⊕ ι)) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)),
        R (tfShiftSchwartz lam f) (tfShiftSchwartz gam g) =
          c • tfShiftTempered
            (Φ_R ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)).symm
              (lam, gam)))
            (R f g) := by
  rfl

/-- Reordered distortion map `Φ(x₁, x₂, ω₁, ω₂) = Φ_R((x₁, ω₁), (x₂, ω₂))` transporting bilinear
phase-space coordinates to tensor-operator phase-space coordinates via
`(phaseSpaceTensorPerm ι ι).symm`. -/
def bilinearToOperatorDistortion {ι : Type*} [Fintype ι]
    (Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) :=
  fun w ↦ Φ_R ((phaseSpaceTensorPerm ι ι).symm w)

/-- Definitional characterization of `Papers.arxiv_2505_03218.bilinearToOperatorDistortion`. -/
theorem bilinearToOperatorDistortion_def {ι : Type*} [Fintype ι]
    (Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    bilinearToOperatorDistortion Φ_R = fun w ↦ Φ_R ((phaseSpaceTensorPerm ι ι).symm w) := by rfl

@[simp, grind =]
theorem bilinearToOperatorDistortion_apply {ι : Type*} [Fintype ι]
    (Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)))
    (w : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    bilinearToOperatorDistortion Φ_R w = Φ_R ((phaseSpaceTensorPerm ι ι).symm w) := by rfl

/-- `bilinearToOperatorDistortion Φ_R` is Borel measurable if and only if `Φ_R` is Borel
measurable. -/
@[simp, grind =]
theorem measurable_bilinearToOperatorDistortion_iff {ι : Type*} [Fintype ι]
    (Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    Measurable (bilinearToOperatorDistortion Φ_R) ↔ Measurable Φ_R := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (phaseSpaceTensorPerm ι ι).symm.continuous.measurable⟩
  have hcomp : Φ_R = bilinearToOperatorDistortion Φ_R ∘ phaseSpaceTensorPerm ι ι := by
    ext z; simp [bilinearToOperatorDistortion_apply]
  exact hcomp ▸ h.comp measurable_phaseSpaceTensorPerm

end CovarianceDefs

/-! ### Section 3: Analytic consequences of separate weak* continuity -/

section AnalyticConsequences

variable {ι : Type*} [Fintype ι]

/-- Separate topological weak* continuity of a bilinear mapping
`R : 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢(E_ι, ℂ) →ₗ[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)` is equivalent to separate sequential
convergence in the weak* topology on `𝓢'(E_{ι ⊕ ι}, ℂ)`. -/
theorem separatelyContinuous_bilinear_iff_seq_tendsto
    (R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) :
    ((∀ g, Continuous fun f ↦ R f g) ∧ (∀ f, Continuous fun g ↦ R f g)) ↔
      (∀ g H (fn : ℕ → 𝓢(EuclideanSpace ℝ ι, ℂ)) f,
          Tendsto fn atTop (𝓝 f) → Tendsto (fun n ↦ R (fn n) g H) atTop (𝓝 (R f g H))) ∧
      (∀ f H (gn : ℕ → 𝓢(EuclideanSpace ℝ ι, ℂ)) g,
          Tendsto gn atTop (𝓝 g) → Tendsto (fun n ↦ R f (gn n) H) atTop (𝓝 (R f g H))) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun g ↦ (continuous_toTemperedDistribution_iff_forall_seq_eval _).mp (h₁ g),
      fun f ↦ (continuous_toTemperedDistribution_iff_forall_seq_eval _).mp (h₂ f)⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨fun g ↦ (continuous_toTemperedDistribution_iff_forall_seq_eval _).mpr (h₁ g),
      fun f ↦ (continuous_toTemperedDistribution_iff_forall_seq_eval _).mpr (h₂ f)⟩⟩

/-- **Bilinear Schwartz kernel and operator extension representation**: every separately
weak*-continuous `ℂ`-bilinear form `R : 𝓢(E_ι, ℂ) × 𝓢(E_ι, ℂ) → 𝓢'(E_{ι ⊕ ι}, ℂ)` admits a
unique continuous linear operator `T : 𝓢(E_{ι ⊕ ι}, ℂ) →L[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)` satisfying
`⟨R(f, g), H⟩ = ⟨T(f ⊗ g), H⟩` and a unique tempered distribution kernel
`K ∈ 𝓢'(E_{(ι ⊕ ι) ⊕ (ι ⊕ ι)}, ℂ)` satisfying `⟨R(f, g), H⟩ = ⟨K, (f ⊗ g) ⊗ H⟩`. -/
theorem bilinear_schwartz_kernel_representation
    (R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ))
    (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g) :
    (∃! T : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ),
      ∀ f g H, R f g H = T (sumTensor f g) H) ∧
    (∃! K : 𝓢'(EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)), ℂ),
      ∀ f g H, R f g H = K (sumTensor (sumTensor f g) H)) := by
  obtain ⟨T, hT, hTuniq⟩ := existsUnique_linearExtension_of_bilinear R hR₁ hR₂
  refine ⟨⟨T, fun f g H ↦ by rw [hT f g], fun T' hT' ↦ hTuniq T' fun f g ↦ by
      ext H; exact (hT' f g H).symm⟩,
    existsUnique_kernel_of_bilinear R hR₁ hR₂⟩

/-- If `T : 𝓢(E_{ι ⊕ ι}, ℂ) →L[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)` extends `R` on elementary tensors
`sumTensor f g`, then `T` satisfies `IsOperatorCovariant T c (bilinearToOperatorDistortion Φ_R)`
if and only if `R` satisfies `IsBilinearCovariant R c Φ_R`. -/
theorem isOperatorCovariant_iff_isBilinearCovariant
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    {T : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hTR : ∀ f g, T (sumTensor f g) = R f g) (c : ℂ)
    (Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    IsOperatorCovariant T c (bilinearToOperatorDistortion Φ_R) ↔
      IsBilinearCovariant R c Φ_R := by
  constructor
  · intro hTcov lam gam f g
    let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)
    let w := phaseSpaceTensorPerm ι ι (e.symm (lam, gam))
    have hw : (phaseSpaceTensorPerm ι ι).symm w = e.symm (lam, gam) :=
      LinearIsometryEquiv.symm_apply_apply _ _
    calc R (tfShiftSchwartz lam f) (tfShiftSchwartz gam g)
        = T (tfShiftSchwartz w (sumTensor f g)) := by
            rw [← hTR, ← tfShiftSchwartz_phaseSpaceTensorPerm_sumTensor]
      _ = c • tfShiftTempered (Φ_R (e.symm (lam, gam))) (R f g) := by
            rw [hTcov w, bilinearToOperatorDistortion_apply, hw, hTR]
  · intro hRcov w F
    let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ ι) (κ := ι ⊕ ι)
    let L₁ := T.comp (tfShiftSchwartz w).toContinuousLinearMap
    let L₂ := (c • (tfShiftTempered (bilinearToOperatorDistortion Φ_R w)).toContinuousLinearMap)
      |>.comp T
    have hL : L₁ = L₂ := continuousLinearMap_ext_sumTensor fun f g ↦ by
      set p := e ((phaseSpaceTensorPerm ι ι).symm w)
      have hp : e.symm p = (phaseSpaceTensorPerm ι ι).symm w :=
        ContinuousLinearEquiv.symm_apply_apply _ _
      have hw : w = phaseSpaceTensorPerm ι ι (e.symm p) := by
        rw [hp, LinearIsometryEquiv.apply_symm_apply]
      change T (tfShiftSchwartz w (sumTensor f g)) =
        c • tfShiftTempered (bilinearToOperatorDistortion Φ_R w) (T (sumTensor f g))
      rw [hw, show p = (p.1, p.2) from rfl, tfShiftSchwartz_phaseSpaceTensorPerm_sumTensor,
        hTR, hTR, hRcov p.1 p.2 f g, bilinearToOperatorDistortion_apply, ← hw, Prod.mk.eta, hp]
    exact DFunLike.congr_fun hL F

/-- **Covariant linear operator extension**: every nonzero separately weak*-continuous bilinear
mapping `R` satisfying `IsBilinearCovariant R c Φ_R` extends uniquely to a continuous linear
operator `T : 𝓢(E_{ι ⊕ ι}, ℂ) →L[ℂ] 𝓢'(E_{ι ⊕ ι}, ℂ)` satisfying `T(f ⊗ g) = R(f, g)`, and `T`
is nonzero and satisfies `IsOperatorCovariant T c (bilinearToOperatorDistortion Φ_R)` with
`Measurable (bilinearToOperatorDistortion Φ_R) ↔ Measurable Φ_R`. -/
theorem existsUnique_covariant_linearExtension
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g)
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R) :
    ∃! T : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ),
      (∀ f g, T (sumTensor f g) = R f g) ∧ T ≠ 0 ∧
      IsOperatorCovariant T c (bilinearToOperatorDistortion Φ_R) ∧
      (Measurable (bilinearToOperatorDistortion Φ_R) ↔ Measurable Φ_R) := by
  obtain ⟨T, hT, hTuniq⟩ := existsUnique_linearExtension_of_bilinear R hR₁ hR₂
  have hT_ne : T ≠ 0 := fun h0 ↦ hR_ne <| LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ by
    rw [← hT f g, h0]; rfl
  exact ⟨T, ⟨hT, hT_ne, (isOperatorCovariant_iff_isBilinearCovariant hT c Φ_R).mpr hRcov,
    measurable_bilinearToOperatorDistortion_iff Φ_R⟩, fun T' ⟨hT', _, _, _⟩ ↦ hTuniq T' hT'⟩

end AnalyticConsequences

/-! ### Section 4: Consequences of the general covariance property and projective kernel -/

section CovarianceConsequences

variable {κ : Type*} [Fintype κ]

/-- Projective kernel `H = { ν | ∃ c_ν ∈ ℂ, ∀ F ∈ 𝓢, ρ(ν) (T F) = c_ν • T F }` of the symmetric
time-frequency shift representation restricted to the range of `T`, bundled as an additive
subgroup of phase space `EuclideanSpace ℝ (κ ⊕ κ)`. -/
def projectiveKernel (T : 𝓢(EuclideanSpace ℝ κ, ℂ) → 𝓢'(EuclideanSpace ℝ κ, ℂ)) :
    AddSubgroup (EuclideanSpace ℝ (κ ⊕ κ)) where
  carrier := { ν | ∃ c_ν : ℂ, ∀ F : 𝓢(EuclideanSpace ℝ κ, ℂ),
    tfShiftTempered ν (T F) = c_ν • T F }
  zero_mem' := ⟨1, fun F ↦ by simp⟩
  add_mem' := by
    rintro ν η ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨Complex.exp (Real.pi * Complex.I * (symplecticForm ν η : ℂ)) * c₁ * c₂, fun F ↦ ?_⟩
    rw [tfShiftTempered_add, h₂ F, map_smul, h₁ F, smul_smul, smul_smul]
    congr 1; ring
  neg_mem' := by
    rintro ν ⟨c_ν, hν⟩
    by_cases hc : c_ν = 0
    · refine ⟨0, fun F ↦ ?_⟩
      have h0 := hν F; rw [hc, zero_smul] at h0
      rw [(tfShiftTempered ν).injective (h0.trans (map_zero _).symm), map_zero, zero_smul]
    · refine ⟨c_ν⁻¹, fun F ↦ ?_⟩
      have hsymm := congrArg (tfShiftTempered (-ν)) (hν F)
      rw [← tfShiftTempered_symm, ContinuousLinearEquiv.symm_apply_apply, map_smul,
        tfShiftTempered_symm] at hsymm
      exact ((congrArg (c_ν⁻¹ • ·) hsymm).trans (inv_smul_smul₀ hc _)).symm

/-- Definitional characterization of the carrier of `Papers.arxiv_2505_03218.projectiveKernel`. -/
theorem projectiveKernel_def (T : 𝓢(EuclideanSpace ℝ κ, ℂ) → 𝓢'(EuclideanSpace ℝ κ, ℂ)) :
    (projectiveKernel T : Set (EuclideanSpace ℝ (κ ⊕ κ))) =
      { ν | ∃ c_ν : ℂ, ∀ F, tfShiftTempered ν (T F) = c_ν • T F } := by rfl

@[simp, grind =]
theorem mem_projectiveKernel_iff {T : 𝓢(EuclideanSpace ℝ κ, ℂ) → 𝓢'(EuclideanSpace ℝ κ, ℂ)}
    {ν : EuclideanSpace ℝ (κ ⊕ κ)} :
    ν ∈ projectiveKernel T ↔ ∃ c_ν : ℂ, ∀ F, tfShiftTempered ν (T F) = c_ν • T F := by rfl

/-- **Closedness of the projective kernel**: for every `T : 𝓢(E_κ, ℂ) → 𝓢'(E_κ, ℂ)`,
`projectiveKernel T` is a closed subset of phase space `EuclideanSpace ℝ (κ ⊕ κ)`. -/
theorem isClosed_projectiveKernel (T : 𝓢(EuclideanSpace ℝ κ, ℂ) → 𝓢'(EuclideanSpace ℝ κ, ℂ)) :
    IsClosed (projectiveKernel T : Set (EuclideanSpace ℝ (κ ⊕ κ))) := by
  by_cases hT : ∃ F, T F ≠ 0
  · obtain ⟨F₀, hF₀⟩ := hT
    have hG₀ : ∃ G₀ : 𝓢(EuclideanSpace ℝ κ, ℂ), T F₀ G₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hF₀ (ContinuousLinearMap.ext hall)
    obtain ⟨G₀, hTFG₀⟩ := hG₀
    have hset : (projectiveKernel T : Set (EuclideanSpace ℝ (κ ⊕ κ))) =
        ⋂ (F : 𝓢(EuclideanSpace ℝ κ, ℂ)) (G : 𝓢(EuclideanSpace ℝ κ, ℂ)),
          { ν | T F₀ G₀ * tfShiftTempered ν (T F) G = tfShiftTempered ν (T F₀) G₀ * T F G } := by
      ext ν
      simp only [SetLike.mem_coe, mem_projectiveKernel_iff, mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun ⟨c_ν, hc_ν⟩ F G ↦ ?_, fun hcross ↦
        ⟨tfShiftTempered ν (T F₀) G₀ * (T F₀ G₀)⁻¹, fun F ↦ ?_⟩⟩
      · have h1 := DFunLike.congr_fun (hc_ν F₀) G₀
        have h2 := DFunLike.congr_fun (hc_ν F) G
        simp only [smul_apply, smul_eq_mul] at h1 h2; rw [h1, h2]; ring
      · ext G; simp only [smul_apply, smul_eq_mul]
        exact mul_left_cancel₀ hTFG₀ (by
          rw [hcross F G, show tfShiftTempered ν (T F₀) G₀ * T F G =
            T F₀ G₀ * ((T F₀ G₀)⁻¹ * tfShiftTempered ν (T F₀) G₀ * T F G) by
              rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hTFG₀, one_mul]]
          ring)
    rw [hset]
    refine isClosed_iInter fun F ↦ isClosed_iInter fun G ↦ ?_
    have hcont : ∀ (u : 𝓢'(EuclideanSpace ℝ κ, ℂ)) (H : 𝓢(EuclideanSpace ℝ κ, ℂ)),
        Continuous fun ν : EuclideanSpace ℝ (κ ⊕ κ) ↦ tfShiftTempered ν u H := fun u H ↦
      (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ H).continuous.comp
        (continuous_tfShiftTempered u)
    exact isClosed_eq (continuous_const.mul (hcont (T F) G))
      ((hcont (T F₀) G₀).mul continuous_const)
  · push Not at hT
    have huniv : (projectiveKernel T : Set (EuclideanSpace ℝ (κ ⊕ κ))) = Set.univ :=
      Set.eq_univ_of_forall fun ν ↦ ⟨0, fun F ↦ by rw [hT F, map_zero, zero_smul]⟩
    exact huniv ▸ isClosed_univ

/-- **Continuity and uniqueness of the projective-kernel eigenvalue function**: whenever `T` is
not identically zero, there exists a continuous map `χ : projectiveKernel T → ℂ` assigning to each
`ν ∈ projectiveKernel T` its unique eigenvalue `c_ν` on `range T`. -/
theorem exists_continuous_eigenvalue_projectiveKernel
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) → 𝓢'(EuclideanSpace ℝ κ, ℂ)} (hT : ∃ F, T F ≠ 0) :
    ∃ χ : projectiveKernel T → ℂ, Continuous χ ∧ ∀ ν : projectiveKernel T,
      (∀ F, tfShiftTempered ν.1 (T F) = χ ν • T F) ∧
      (∀ c' : ℂ, (∀ F, tfShiftTempered ν.1 (T F) = c' • T F) → c' = χ ν) := by
  obtain ⟨F₀, hF₀⟩ := hT
  have hG₀ : ∃ G₀ : 𝓢(EuclideanSpace ℝ κ, ℂ), T F₀ G₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hF₀ (ContinuousLinearMap.ext hall)
  obtain ⟨G₀, hTFG₀⟩ := hG₀
  let χ : projectiveKernel T → ℂ := fun ν ↦ tfShiftTempered ν.1 (T F₀) G₀ * (T F₀ G₀)⁻¹
  refine ⟨χ, (((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ G₀).continuous.comp
      (continuous_tfShiftTempered (T F₀))).comp continuous_subtype_val).mul continuous_const,
    fun ν ↦ ?_⟩
  have heq : ∀ {c' : ℂ}, (∀ F, tfShiftTempered ν.1 (T F) = c' • T F) → c' = χ ν := fun {c'} hc' ↦ by
    have hev := DFunLike.congr_fun (hc' F₀) G₀
    simp only [smul_apply, smul_eq_mul] at hev
    dsimp only [χ]; rw [hev, mul_inv_cancel_right₀ hTFG₀]
  obtain ⟨c_ν, hc_ν⟩ := ν.2
  exact ⟨fun F ↦ heq hc_ν ▸ hc_ν F, fun c' hc' ↦ heq hc'⟩

section GeneralAux

variable {T_fn : 𝓢(EuclideanSpace ℝ κ, ℂ) → 𝓢'(EuclideanSpace ℝ κ, ℂ)}
  {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}

private lemma scalar_ne_zero_aux (hT : ∃ F, T_fn F ≠ 0) (hTcov : IsOperatorCovariant T_fn c Φ) :
    c ≠ 0 := by
  obtain ⟨F₀, hF₀⟩ := hT
  intro hc; have h0 := hTcov 0 F₀; rw [tfShiftSchwartz_zero, hc, zero_smul] at h0; exact hF₀ h0

private lemma phi_zero_eigen_aux (hT : ∃ F, T_fn F ≠ 0) (hTcov : IsOperatorCovariant T_fn c Φ)
    (F : 𝓢(EuclideanSpace ℝ κ, ℂ)) : tfShiftTempered (Φ 0) (T_fn F) = c⁻¹ • T_fn F := by
  have hc := scalar_ne_zero_aux hT hTcov
  have h0 := hTcov 0 F; rw [tfShiftSchwartz_zero] at h0
  simpa only [inv_smul_smul₀ hc] using congrArg (c⁻¹ • ·) h0.symm

/-- For any map `T_fn` with `∃ F, T_fn F ≠ 0` satisfying `IsOperatorCovariant T_fn c Φ`, `Φ 0` lies
in `projectiveKernel T_fn` with eigenvalue `c⁻¹`. -/
theorem phi_zero_mem_projectiveKernel (hT : ∃ F, T_fn F ≠ 0)
    (hTcov : IsOperatorCovariant T_fn c Φ) : Φ 0 ∈ projectiveKernel T_fn :=
  ⟨c⁻¹, phi_zero_eigen_aux hT hTcov⟩

/-- Whenever `∃ F, T_fn F ≠ 0`, `IsOperatorCovariant T_fn c Φ`, and `projectiveKernel T_fn = ⊥`,
one automatically has `Φ 0 = 0` and `c = 1`. -/
theorem phi_zero_eq_zero_and_eq_one_of_projectiveKernel_eq_bot (hT : ∃ F, T_fn F ≠ 0)
    (hTcov : IsOperatorCovariant T_fn c Φ) (hbot : projectiveKernel T_fn = ⊥) :
    Φ 0 = 0 ∧ c = 1 := by
  have hΦ0 : Φ 0 = 0 := by
    have hmem := phi_zero_mem_projectiveKernel hT hTcov
    rwa [hbot, AddSubgroup.mem_bot] at hmem
  obtain ⟨F₀, hF₀⟩ := hT
  have hev := hTcov 0 F₀; rw [tfShiftSchwartz_zero, hΦ0, tfShiftTempered_zero] at hev
  have hsub : (c - 1) • T_fn F₀ = 0 := by rw [sub_smul, one_smul, ← hev, sub_self]
  exact ⟨hΦ0, sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hF₀)⟩

private lemma tfShiftTempered_phi_add_aux (hT : ∃ F, T_fn F ≠ 0)
    (hsmul : ∀ (a : ℂ) F, T_fn (a • F) = a • T_fn F) (hTcov : IsOperatorCovariant T_fn c Φ)
    (z w : EuclideanSpace ℝ (κ ⊕ κ)) (F : 𝓢(EuclideanSpace ℝ κ, ℂ)) :
    tfShiftTempered (Φ (z + w)) (T_fn F) =
      (c * Complex.exp
        (Real.pi * Complex.I * ((symplecticForm z w - symplecticForm (Φ z) (Φ w) : ℝ) : ℂ))) •
        tfShiftTempered (Φ z + Φ w) (T_fn F) := by
  have hc := scalar_ne_zero_aux hT hTcov
  have hzw : c • tfShiftTempered (Φ (z + w)) (T_fn F) =
      (c * c * Complex.exp (Real.pi * Complex.I * (symplecticForm z w : ℂ))) •
        tfShiftTempered (Φ z) (tfShiftTempered (Φ w) (T_fn F)) := by
    calc c • tfShiftTempered (Φ (z + w)) (T_fn F)
        = T_fn (tfShiftSchwartz (z + w) F) := (hTcov (z + w) F).symm
      _ = Complex.exp (Real.pi * Complex.I * (symplecticForm z w : ℂ)) •
            (c • tfShiftTempered (Φ z) (c • tfShiftTempered (Φ w) (T_fn F))) := by
            rw [tfShiftSchwartz_add, hsmul, hTcov z, hTcov w]
      _ = _ := by rw [map_smul, smul_smul, smul_smul]; congr 1; ring
  have hcomp : tfShiftTempered (Φ z) (tfShiftTempered (Φ w) (T_fn F)) =
      Complex.exp (-Real.pi * Complex.I * (symplecticForm (Φ z) (Φ w) : ℂ)) •
        tfShiftTempered (Φ z + Φ w) (T_fn F) := by
    have h := congrArg
      (Complex.exp (-Real.pi * Complex.I * (symplecticForm (Φ z) (Φ w) : ℂ)) • ·)
      (tfShiftTempered_add (Φ z) (Φ w) (T_fn F))
    simp only [smul_smul, ← Complex.exp_add] at h
    rw [show -Real.pi * Complex.I * (symplecticForm (Φ z) (Φ w) : ℂ) +
        Real.pi * Complex.I * (symplecticForm (Φ z) (Φ w) : ℂ) = 0 by ring,
      Complex.exp_zero, one_smul] at h
    exact h.symm
  rw [hcomp, smul_smul] at hzw
  have hcancel := congrArg (c⁻¹ • ·) hzw
  rw [inv_smul_smul₀ hc, smul_smul] at hcancel
  refine hcancel.trans (congrArg (· • _) ?_)
  calc c⁻¹ * (c * c * Complex.exp (Real.pi * Complex.I * (symplecticForm z w : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (symplecticForm (Φ z) (Φ w) : ℂ)))
      = (c⁻¹ * c) * c * (Complex.exp (Real.pi * Complex.I * (symplecticForm z w : ℂ)) *
          Complex.exp (-Real.pi * Complex.I * (symplecticForm (Φ z) (Φ w) : ℂ))) := by ring
    _ = c * Complex.exp
          (Real.pi * Complex.I * ((symplecticForm z w - symplecticForm (Φ z) (Φ w) : ℝ) : ℂ)) := by
          rw [inv_mul_cancel₀ hc, one_mul, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma symplecticForm_sub_mem_int_aux (hT : ∃ F, T_fn F ≠ 0)
    (hsmul : ∀ (a : ℂ) F, T_fn (a • F) = a • T_fn F) (hTcov : IsOperatorCovariant T_fn c Φ)
    (z w : EuclideanSpace ℝ (κ ⊕ κ)) :
    ∃ k : ℤ, symplecticForm z w - symplecticForm (Φ z) (Φ w) = k := by
  have hc := scalar_ne_zero_aux hT hTcov
  obtain ⟨F₀, hF₀⟩ := hT
  have h1 := tfShiftTempered_phi_add_aux ⟨F₀, hF₀⟩ hsmul hTcov z w F₀
  have h2 := tfShiftTempered_phi_add_aux ⟨F₀, hF₀⟩ hsmul hTcov w z F₀
  rw [add_comm w z, add_comm (Φ w) (Φ z), symplecticForm_skew w z,
    symplecticForm_skew (Φ w) (Φ z)] at h2
  set Δ : ℝ := symplecticForm z w - symplecticForm (Φ z) (Φ w)
  rw [show -symplecticForm z w - -symplecticForm (Φ z) (Φ w) = -Δ by simp only [Δ]; ring] at h2
  set u₀ := tfShiftTempered (Φ z + Φ w) (T_fn F₀)
  have hu₀ : u₀ ≠ 0 := fun h0 ↦ hF₀ ((tfShiftTempered (Φ z + Φ w)).injective
    (h0.trans (map_zero _).symm))
  have hsub : (c * Complex.exp (Real.pi * Complex.I * (Δ : ℂ)) -
      c * Complex.exp (Real.pi * Complex.I * ((-Δ : ℝ) : ℂ))) • u₀ = 0 := by
    rw [sub_smul, h1.symm.trans h2, sub_self]
  have hsc := mul_left_cancel₀ hc (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu₀))
  have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Δ : ℂ)) = 1 := by
    have hmul := congrArg (· * Complex.exp (Real.pi * Complex.I * (Δ : ℂ))) hsc
    rw [← Complex.exp_add, ← Complex.exp_add,
      show Real.pi * Complex.I * (Δ : ℂ) + Real.pi * Complex.I * (Δ : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (Δ : ℂ) by ring,
      show Real.pi * Complex.I * ((-Δ : ℝ) : ℂ) + Real.pi * Complex.I * (Δ : ℂ) = 0 by
        push_cast; ring,
      Complex.exp_zero] at hmul
    exact hmul
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact ⟨k, by exact_mod_cast mul_left_cancel₀ h2pi (by rw [hk]; ring :
    (2 * (Real.pi : ℂ) * Complex.I) * (Δ : ℂ) = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ))⟩

private lemma phi_add_sub_mem_projectiveKernel_aux (hT : ∃ F, T_fn F ≠ 0)
    (hsmul : ∀ (a : ℂ) F, T_fn (a • F) = a • T_fn F) (hTcov : IsOperatorCovariant T_fn c Φ)
    (z w : EuclideanSpace ℝ (κ ⊕ κ)) :
    Φ (z + w) - Φ z - Φ w ∈ projectiveKernel T_fn := by
  set η := Φ z + Φ w; set ν := Φ (z + w)
  set Δ : ℝ := symplecticForm z w - symplecticForm (Φ z) (Φ w)
  rw [show Φ (z + w) - Φ z - Φ w = -η + ν by simp only [η, ν, sub_sub]; abel,
    mem_projectiveKernel_iff]
  refine ⟨Complex.exp (Real.pi * Complex.I * (symplecticForm (-η) ν : ℂ)) *
      (c * Complex.exp (Real.pi * Complex.I * (Δ : ℂ))), fun F ↦ ?_⟩
  rw [tfShiftTempered_add (-η) ν (T_fn F), tfShiftTempered_phi_add_aux hT hsmul hTcov z w F,
    map_smul, ← tfShiftTempered_symm η, ContinuousLinearEquiv.symm_apply_apply, smul_smul]

end GeneralAux

section ContinuousOperator

variable {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)}
  {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}

/-- For any nonzero continuous linear operator `T` satisfying `IsOperatorCovariant T c Φ`, the
covariance scalar `c` is nonzero. -/
theorem covariant_scalar_ne_zero (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ) : c ≠ 0 :=
  scalar_ne_zero_aux (DFunLike.ne_iff.mp hT) hTcov

/-- **Injectivity of covariant operators**: every nonzero continuous linear operator
`T : 𝓢(E_κ, ℂ) →L[ℂ] 𝓢'(E_κ, ℂ)` satisfying `IsOperatorCovariant T c Φ` is injective. -/
theorem injective_of_isOperatorCovariant (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ) :
    Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro F₀ hTF₀; by_contra hF₀
  refine hT <| continuousLinearMap_eq_zero_of_apply_tfShiftSchwartz_eq_zero hF₀ fun z ↦ ?_
  rw [hTcov z F₀, hTF₀, map_zero, smul_zero]

/-- **Quasi-additivity of `Φ` on `range T`**: for a nonzero continuous linear operator `T`
satisfying `IsOperatorCovariant T c Φ`,
`ρ(Φ(z + w)) (T F) = (c * exp(π i ([z, w] - [Φ z, Φ w]))) • ρ(Φ z + Φ w) (T F)`. -/
theorem tfShiftTempered_phi_add (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ)
    (z w : EuclideanSpace ℝ (κ ⊕ κ)) (F : 𝓢(EuclideanSpace ℝ κ, ℂ)) :
    tfShiftTempered (Φ (z + w)) (T F) =
      (c * Complex.exp
        (Real.pi * Complex.I * ((symplecticForm z w - symplecticForm (Φ z) (Φ w) : ℝ) : ℂ))) •
        tfShiftTempered (Φ z + Φ w) (T F) :=
  tfShiftTempered_phi_add_aux (DFunLike.ne_iff.mp hT) T.map_smul hTcov z w F

/-- Specialization of `tfShiftTempered_phi_add` when `c = 1`:
`ρ(Φ(z + w)) (T F) = exp(π i ([z, w] - [Φ z, Φ w])) • ρ(Φ z + Φ w) (T F)`. -/
theorem tfShiftTempered_phi_add_of_eq_one (hT : T ≠ 0) (hTcov : IsOperatorCovariant T 1 Φ)
    (z w : EuclideanSpace ℝ (κ ⊕ κ)) (F : 𝓢(EuclideanSpace ℝ κ, ℂ)) :
    tfShiftTempered (Φ (z + w)) (T F) =
      Complex.exp
        (Real.pi * Complex.I * ((symplecticForm z w - symplecticForm (Φ z) (Φ w) : ℝ) : ℂ)) •
        tfShiftTempered (Φ z + Φ w) (T F) := by
  simpa only [one_mul] using tfShiftTempered_phi_add hT hTcov z w F

/-- **Symplectic integrality of covariant distortions**: for any nonzero continuous linear operator
`T` satisfying `IsOperatorCovariant T c Φ`, `[z, w] - [Φ z, Φ w]` is an integer for all `z, w`. -/
theorem exists_int_symplecticForm_sub_eq (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ)
    (z w : EuclideanSpace ℝ (κ ⊕ κ)) :
    ∃ k : ℤ, symplecticForm z w - symplecticForm (Φ z) (Φ w) = k :=
  symplecticForm_sub_mem_int_aux (DFunLike.ne_iff.mp hT) T.map_smul hTcov z w

/-- For any nonzero continuous linear operator `T` satisfying `IsOperatorCovariant T c Φ`, the
additivity defect `Φ(z + w) - Φ z - Φ w` lies in `projectiveKernel T`. -/
theorem phi_add_sub_mem_projectiveKernel (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ)
    (z w : EuclideanSpace ℝ (κ ⊕ κ)) : Φ (z + w) - Φ z - Φ w ∈ projectiveKernel T :=
  phi_add_sub_mem_projectiveKernel_aux (DFunLike.ne_iff.mp hT) T.map_smul hTcov z w

/-- If `T ≠ 0` is a continuous linear operator satisfying `IsOperatorCovariant T c Φ` with trivial
projective kernel `projectiveKernel T = ⊥`, then `Φ 0 = 0`, `c = 1`, and `Φ` is additive. -/
theorem additive_of_projectiveKernel_eq_bot (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ)
    (hbot : projectiveKernel T = ⊥) :
    Φ 0 = 0 ∧ c = 1 ∧ ∀ z w : EuclideanSpace ℝ (κ ⊕ κ), Φ (z + w) = Φ z + Φ w := by
  obtain ⟨hΦ0, hc1⟩ :=
    phi_zero_eq_zero_and_eq_one_of_projectiveKernel_eq_bot (DFunLike.ne_iff.mp hT) hTcov hbot
  refine ⟨hΦ0, hc1, fun z w ↦ ?_⟩
  have hmem := phi_add_sub_mem_projectiveKernel hT hTcov z w
  rwa [hbot, AddSubgroup.mem_bot, sub_sub, sub_eq_zero] at hmem

/-- **Injectivity modulo the projective kernel (`Φ z - Φ w ∈ H → z = w`)**: for a nonzero
continuous linear operator `T` satisfying `IsOperatorCovariant T c Φ`, if `Φ z - Φ w` belongs to
`projectiveKernel T`, then `z = w`. -/
theorem eq_of_phi_sub_mem_projectiveKernel (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ)
    {z w : EuclideanSpace ℝ (κ ⊕ κ)} (hmem : Φ z - Φ w ∈ projectiveKernel T) : z = w := by
  set ν := Φ z - Φ w
  obtain ⟨c_ν, hc_ν⟩ := mem_projectiveKernel_iff.mp hmem
  have hinj := injective_of_isOperatorCovariant hT hTcov
  set α : ℂ := c_ν * Complex.exp (Real.pi * Complex.I * (symplecticForm (Φ w) ν : ℂ))
  have hshift_eq : ∀ F : 𝓢(EuclideanSpace ℝ κ, ℂ),
      tfShiftSchwartz z F = α • tfShiftSchwartz w F := fun F ↦ hinj <| by
    calc T (tfShiftSchwartz z F)
        = c • tfShiftTempered (Φ w + ν) (T F) := by rw [hTcov z F, show Φ z = Φ w + ν by simp [ν]]
      _ = c • (Complex.exp (Real.pi * Complex.I * (symplecticForm (Φ w) ν : ℂ)) •
            tfShiftTempered (Φ w) (c_ν • T F)) := by rw [tfShiftTempered_add, hc_ν F]
      _ = α • (c • tfShiftTempered (Φ w) (T F)) := by
            simp only [α, map_smul, smul_smul]; congr 1; ring
      _ = T (α • tfShiftSchwartz w F) := by rw [← hTcov w F, T.map_smul]
  have hdiff : ∀ F : 𝓢(EuclideanSpace ℝ κ, ℂ),
      tfShiftSchwartz (z - w) F =
        (Complex.exp (Real.pi * Complex.I * (symplecticForm z (-w) : ℂ)) * α) • F := fun F ↦ by
    rw [sub_eq_add_neg, tfShiftSchwartz_add z (-w) F, hshift_eq (tfShiftSchwartz (-w) F),
      smul_smul, ← tfShiftSchwartz_symm w, ContinuousLinearEquiv.apply_symm_apply]
  exact sub_eq_zero.mp (eq_zero_and_eq_one_of_forall_tfShiftSchwartz_eq_smul hdiff).1

/-- **Injectivity of `q_H ∘ Φ`**: for a nonzero continuous linear operator `T` satisfying
`IsOperatorCovariant T c Φ`, the composition of `Φ` with the quotient projection onto
`EuclideanSpace ℝ (κ ⊕ κ) ⧸ projectiveKernel T` is injective. -/
theorem injective_quotient_comp_phi (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ) :
    Function.Injective (QuotientAddGroup.mk' (projectiveKernel T) ∘ Φ) := by
  intro z w hzw
  change (Φ z : EuclideanSpace ℝ (κ ⊕ κ) ⧸ projectiveKernel T) = Φ w at hzw
  rw [QuotientAddGroup.eq, ← sub_eq_neg_add] at hzw
  exact eq_of_phi_sub_mem_projectiveKernel hT hTcov
    (by simpa [neg_sub] using (projectiveKernel T).neg_mem hzw)

/-- The quotient-projected distortion `q_H ∘ Φ` bundled as an additive group homomorphism
`EuclideanSpace ℝ (κ ⊕ κ) →+ (EuclideanSpace ℝ (κ ⊕ κ) ⧸ projectiveKernel T)`. -/
def quotientPhiAddHom (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ) :
    EuclideanSpace ℝ (κ ⊕ κ) →+ (EuclideanSpace ℝ (κ ⊕ κ) ⧸ projectiveKernel T) where
  toFun z := QuotientAddGroup.mk' (projectiveKernel T) (Φ z)
  map_zero' := (QuotientAddGroup.eq_zero_iff (Φ 0)).mpr
    (phi_zero_mem_projectiveKernel (DFunLike.ne_iff.mp hT) hTcov)
  map_add' z w := by
    change (Φ (z + w) : EuclideanSpace ℝ (κ ⊕ κ) ⧸ projectiveKernel T) =
      ((Φ z + Φ w : EuclideanSpace ℝ (κ ⊕ κ)) : EuclideanSpace ℝ (κ ⊕ κ) ⧸ projectiveKernel T)
    rw [QuotientAddGroup.eq]
    have hmem := (projectiveKernel T).neg_mem (phi_add_sub_mem_projectiveKernel hT hTcov z w)
    rwa [show -(Φ (z + w) - Φ z - Φ w) = -(Φ (z + w)) + (Φ z + Φ w) by abel] at hmem

theorem quotientPhiAddHom_def (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ)
    (z : EuclideanSpace ℝ (κ ⊕ κ)) :
    quotientPhiAddHom hT hTcov z = QuotientAddGroup.mk' (projectiveKernel T) (Φ z) := by rfl

@[simp, grind =]
theorem quotientPhiAddHom_apply (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ)
    (z : EuclideanSpace ℝ (κ ⊕ κ)) :
    quotientPhiAddHom hT hTcov z = QuotientAddGroup.mk' (projectiveKernel T) (Φ z) := by rfl

/-- `quotientPhiAddHom hT hTcov` is an injective additive homomorphism from phase space into its
quotient by `projectiveKernel T`. -/
theorem injective_quotientPhiAddHom (hT : T ≠ 0) (hTcov : IsOperatorCovariant T c Φ) :
    Function.Injective (quotientPhiAddHom hT hTcov) :=
  injective_quotient_comp_phi hT hTcov

end ContinuousOperator

/-- **Non-degeneracy of covariant bilinear time-frequency representations**: for any nonzero
separately weak*-continuous bilinear mapping `R` satisfying `IsBilinearCovariant R c Φ_R`,
`R f g = 0` if and only if `f = 0` or `g = 0`. -/
theorem apply_eq_zero_iff_of_isBilinearCovariant {ι : Type*} [Fintype ι]
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g)
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R) (f g : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    R f g = 0 ↔ f = 0 ∨ g = 0 := by
  obtain ⟨T, ⟨hTR, hT_ne, hTcov, _⟩, -⟩ :=
    existsUnique_covariant_linearExtension hR_ne hR₁ hR₂ hRcov
  rw [← hTR f g, ← map_zero T, (injective_of_isOperatorCovariant hT_ne hTcov).eq_iff,
    sumTensor_eq_zero_iff]

end CovarianceConsequences

/-! ### Symplectic automatic linearity and metaplectic Schur endgame -/

section SymplecticAndMetaplectic

private lemma eq_zero_of_forall_symplecticForm_eq_zero {κ : Type*} [Fintype κ]
    {u : EuclideanSpace ℝ (κ ⊕ κ)}
    (hu : ∀ v : EuclideanSpace ℝ (κ ⊕ κ), symplecticForm u v = 0) : u = 0 := by
  have h := hu (phaseSpaceMk (-phaseSpaceFreq u) (phaseSpacePos u))
  nth_rw 1 [← phaseSpaceMk_pos_freq u] at h
  rw [symplecticForm_phaseSpaceMk, inner_neg_right, sub_neg_eq_add,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  obtain ⟨hp, hq⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  rw [← phaseSpaceMk_pos_freq u, norm_eq_zero.mp (sq_eq_zero_iff.mp hp),
    norm_eq_zero.mp (sq_eq_zero_iff.mp hq), phaseSpaceMk_zero]

private lemma symplecticForm_sum_left {κ α : Type*} [Fintype κ] (s : Finset α)
    (f : α → EuclideanSpace ℝ (κ ⊕ κ)) (w : EuclideanSpace ℝ (κ ⊕ κ)) :
    symplecticForm (∑ i ∈ s, f i) w = ∑ i ∈ s, symplecticForm (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, symplecticForm_add_left, ih, Finset.sum_insert ha]

private lemma symplecticForm_sum_right {κ α : Type*} [Fintype κ]
    (z : EuclideanSpace ℝ (κ ⊕ κ)) (s : Finset α) (f : α → EuclideanSpace ℝ (κ ⊕ κ)) :
    symplecticForm z (∑ i ∈ s, f i) = ∑ i ∈ s, symplecticForm z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, symplecticForm_add_right, ih, Finset.sum_insert ha]

/-- **Automatic linearity and symplectic matrix representation**: any map
`Ψ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)` (not assumed linear, continuous, or
measurable) satisfying `∀ z w, symplecticForm (Ψ z) (Ψ w) = symplecticForm z w` is represented by
a unique symplectic matrix `A : Matrix.symplecticGroup κ ℝ`. -/
theorem existsUnique_symplectic_matrix_of_preserves_symplecticForm
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ψ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hΨ : ∀ z w : EuclideanSpace ℝ (κ ⊕ κ), symplecticForm (Ψ z) (Ψ w) = symplecticForm z w) :
    ∃! A : Matrix.symplecticGroup κ ℝ,
      ∀ z : EuclideanSpace ℝ (κ ⊕ κ), Ψ z = Matrix.toEuclideanLin A.1 z := by
  let b := EuclideanSpace.basisFun (κ ⊕ κ) ℝ
  have hli : LinearIndependent ℝ (fun i : κ ⊕ κ ↦ Ψ (b i)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    refine Fintype.linearIndependent_iff.mp b.toBasis.linearIndependent g
      (eq_zero_of_forall_symplecticForm_eq_zero fun v ↦ ?_)
    rw [← b.sum_repr v, symplecticForm_sum_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis]
    rw [symplecticForm_smul_right, symplecticForm_sum_left,
      show ∑ x : κ ⊕ κ, symplecticForm (g x • b x) (b j) =
        symplecticForm (∑ x : κ ⊕ κ, g x • Ψ (b x)) (Ψ (b j)) by
        rw [symplecticForm_sum_left]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [symplecticForm_smul_left, symplecticForm_smul_left, hΨ],
      hg, symplecticForm_zero_left, mul_zero]
  have hspan : Submodule.span ℝ (Set.range fun i : κ ⊕ κ ↦ Ψ (b i)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm
  have heq_of_basis : ∀ u : EuclideanSpace ℝ (κ ⊕ κ),
      (∀ i : κ ⊕ κ, symplecticForm u (Ψ (b i)) = 0) → u = 0 := fun u hu ↦
    eq_zero_of_forall_symplecticForm_eq_zero fun v ↦ by
      have hv : v ∈ Submodule.span ℝ (Set.range fun i : κ ⊕ κ ↦ Ψ (b i)) := hspan ▸ trivial
      refine Submodule.span_induction (fun _ ⟨i, hx⟩ ↦ hx ▸ hu i) (by simp)
        (fun x y _ _ hx hy ↦ by rw [symplecticForm_add_right, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [symplecticForm_smul_right, hx, mul_zero]) hv
  let L : EuclideanSpace ℝ (κ ⊕ κ) →ₗ[ℝ] EuclideanSpace ℝ (κ ⊕ κ) :=
    { toFun := Ψ
      map_add' := fun z w ↦ sub_eq_zero.mp (heq_of_basis (Ψ (z + w) - (Ψ z + Ψ w)) fun i ↦ by
        rw [sub_eq_add_neg, symplecticForm_add_left, symplecticForm_neg_left,
          symplecticForm_add_left, hΨ, hΨ, hΨ, symplecticForm_add_left, add_neg_cancel])
      map_smul' := fun r z ↦ sub_eq_zero.mp (heq_of_basis (Ψ (r • z) - r • Ψ z) fun i ↦ by
        rw [sub_eq_add_neg, symplecticForm_add_left, symplecticForm_neg_left,
          symplecticForm_smul_left, hΨ, hΨ, symplecticForm_smul_left, add_neg_cancel]) }
  let A₀ : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := Matrix.toEuclideanLin.symm L
  have hLA₀ : ∀ z, Matrix.toEuclideanLin A₀ z = Ψ z := fun z ↦
    LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply L) z
  have hA₀_mem : A₀ ∈ Matrix.symplecticGroup κ ℝ :=
    (mem_symplecticGroup_iff_symplecticForm A₀).mpr fun z₁ z₂ ↦ by rw [hLA₀, hLA₀, hΨ]
  exact ⟨⟨A₀, hA₀_mem⟩, fun z ↦ (hLA₀ z).symm, fun A' hA' ↦ Subtype.ext <|
    Matrix.toEuclideanLin.injective <| LinearMap.ext fun z ↦ (hA' z).symm.trans (hLA₀ z).symm⟩

/-- **Continuity of `Φ` forces symplectic preservation**: if a nonzero continuous linear operator
`T` satisfies `IsOperatorCovariant T c Φ` with continuous `Φ`, then `Φ` preserves `symplecticForm`.
-/
theorem symplecticForm_eq_of_isOperatorCovariant_of_continuous {κ : Type*} [Fintype κ]
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)} (hT : T ≠ 0)
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ) (hΦ : Continuous Φ)
    (z w : EuclideanSpace ℝ (κ ⊕ κ)) : symplecticForm (Φ z) (Φ w) = symplecticForm z w := by
  let f : ℝ → ℝ := fun t ↦ symplecticForm (t • z) (t • w) - symplecticForm (Φ (t • z)) (Φ (t • w))
  have hf_cont : Continuous f := by
    have htz : Continuous fun t : ℝ ↦ t • z := continuous_id.smul continuous_const
    have htw : Continuous fun t : ℝ ↦ t • w := continuous_id.smul continuous_const
    exact (continuous_symplecticForm.comp (htz.prodMk htw)).sub
      (continuous_symplecticForm.comp ((hΦ.comp htz).prodMk (hΦ.comp htw)))
  have hf0 : f 0 = 0 := by simp [f]
  obtain ⟨k, hk⟩ := exists_int_symplecticForm_sub_eq hT hTcov z w
  have hf1 : f 1 = (k : ℝ) := by simpa [f] using hk
  have hno_half : ∀ y : ℝ, (∃ t ∈ Set.Icc (0 : ℝ) 1, f t = y) → ¬ (2 * y = 1 ∨ 2 * y = -1) := by
    rintro y ⟨t, _, rfl⟩ h2y
    obtain ⟨m, hm⟩ := exists_int_symplecticForm_sub_eq hT hTcov (t • z) (t • w)
    change f t = (m : ℝ) at hm; rw [hm] at h2y
    rcases h2y with hpos | hneg
    · have : (2 * m : ℤ) = 1 := by exact_mod_cast hpos
      omega
    · have : (2 * m : ℤ) = -1 := by exact_mod_cast hneg
      omega
  have hk0 : k = 0 := by
    by_cases hk1 : 1 ≤ k
    · exfalso
      refine hno_half (2 : ℝ)⁻¹ (intermediate_value_Icc zero_le_one hf_cont.continuousOn ?_)
        (Or.inl (by norm_num))
      rw [hf0, hf1]; exact ⟨by norm_num, by linarith [show (1 : ℝ) ≤ k from by exact_mod_cast hk1]⟩
    · by_cases hkn1 : k ≤ -1
      · exfalso
        refine hno_half (-(2 : ℝ)⁻¹)
          (intermediate_value_Icc' zero_le_one hf_cont.continuousOn ?_) (Or.inr (by norm_num))
        rw [hf0, hf1]
        exact ⟨by linarith [show (k : ℝ) ≤ -1 from by exact_mod_cast hkn1], by norm_num⟩
      · omega
  rw [hk0, Int.cast_zero, sub_eq_zero] at hk; exact hk.symm

/-- **Metaplectic classification under symplectic preservation**: if `T ≠ 0` satisfies
`IsOperatorCovariant T c Φ` and `Φ` preserves `symplecticForm`, then `c = 1` and there exist a
unique `A : Matrix.symplecticGroup κ ℝ` with `Φ = Matrix.toEuclideanLin A.1` and a unique nonzero
`a : ℂ` with `T F = a • (metaplecticSchwartz A F : 𝓢')`. -/
theorem existsUnique_metaplectic_of_isOperatorCovariant_of_preserves_symplecticForm
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)} (hT : T ≠ 0)
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ)
    (hpres : ∀ z w : EuclideanSpace ℝ (κ ⊕ κ), symplecticForm (Φ z) (Φ w) = symplecticForm z w) :
    c = 1 ∧ ∃! A : Matrix.symplecticGroup κ ℝ,
      (∀ z, Φ z = Matrix.toEuclideanLin A.1 z) ∧
      ∃! a : ℂ, a ≠ 0 ∧
        ∀ F, T F = a • (metaplecticSchwartz A F : 𝓢'(EuclideanSpace ℝ κ, ℂ)) := by
  obtain ⟨A, hA, hAuniq⟩ := existsUnique_symplectic_matrix_of_preserves_symplecticForm hpres
  obtain ⟨F₀, hF₀⟩ := DFunLike.ne_iff.mp hT
  have hc1 : c = 1 := by
    have hev := hTcov 0 F₀; rw [tfShiftSchwartz_zero, hA 0, map_zero, tfShiftTempered_zero] at hev
    have hsub : (c - 1) • T F₀ = 0 := by rw [sub_smul, one_smul, ← hev, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hF₀)
  let T₀ := (metaplecticTempered A).symm.toContinuousLinearMap.comp T
  obtain ⟨a, ha, ha_uniq⟩ := existsUnique_eq_smul_toTemperedDistribution_of_commute_tfShift T₀
    fun z F ↦ by
      change (metaplecticTempered A).symm (T (tfShiftSchwartz z F)) =
        tfShiftTempered z ((metaplecticTempered A).symm (T F))
      rw [hTcov z F, hc1, one_smul, hA z, metaplecticTempered_symm_tfShiftTempered]
  have hTF : ∀ F, T F = a • (metaplecticSchwartz A F : 𝓢'(EuclideanSpace ℝ κ, ℂ)) := fun F ↦ by
    have h1 := congrArg (metaplecticTempered A) (ha F)
    change metaplecticTempered A ((metaplecticTempered A).symm (T F)) =
      metaplecticTempered A (a • (F : 𝓢'(EuclideanSpace ℝ κ, ℂ))) at h1
    rwa [ContinuousLinearEquiv.apply_symm_apply, map_smul,
      ← toTemperedDistribution_metaplecticSchwartz] at h1
  have ha_ne : a ≠ 0 := fun ha0 ↦ hT <| ContinuousLinearMap.ext fun F ↦ by
    rw [hTF F, ha0, zero_smul]; rfl
  refine ⟨hc1, A, ⟨hA, a, ⟨ha_ne, hTF⟩, fun a' ⟨_, ha'⟩ ↦ ha_uniq a' fun F ↦ ?_⟩,
    fun A' ⟨hA', _⟩ ↦ hAuniq A' hA'⟩
  change (metaplecticTempered A).symm (T F) = a' • (F : 𝓢'(EuclideanSpace ℝ κ, ℂ))
  rw [ha' F, map_smul, toTemperedDistribution_metaplecticSchwartz,
    ContinuousLinearEquiv.symm_apply_apply]

/-- **Metaplectic classification under continuous distortion**: if `T ≠ 0` satisfies
`IsOperatorCovariant T c Φ` with `Continuous Φ`, then `c = 1` and there exist a unique symplectic
matrix `A` with `Φ = Matrix.toEuclideanLin A.1` and a unique nonzero `a : ℂ` with
`T F = a • (metaplecticSchwartz A F : 𝓢')`. -/
theorem existsUnique_metaplectic_of_isOperatorCovariant_of_continuous
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)} (hT : T ≠ 0)
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ) (hΦ : Continuous Φ) :
    c = 1 ∧ ∃! A : Matrix.symplecticGroup κ ℝ,
      (∀ z, Φ z = Matrix.toEuclideanLin A.1 z) ∧
      ∃! a : ℂ, a ≠ 0 ∧
        ∀ F, T F = a • (metaplecticSchwartz A F : 𝓢'(EuclideanSpace ℝ κ, ℂ)) :=
  existsUnique_metaplectic_of_isOperatorCovariant_of_preserves_symplecticForm hT hTcov
    (symplecticForm_eq_of_isOperatorCovariant_of_continuous hT hTcov hΦ)

/-- Every scaled metaplectic Schwartz operator `F ↦ a • (metaplecticSchwartz A F : 𝓢')` satisfies
`IsOperatorCovariant` with scalar `1` and linear symplectic distortion `Matrix.toEuclideanLin A.1`.
-/
theorem isOperatorCovariant_smul_metaplecticSchwartz {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : ℂ) (A : Matrix.symplecticGroup κ ℝ) :
    IsOperatorCovariant
      (fun F : 𝓢(EuclideanSpace ℝ κ, ℂ) ↦
        a • (metaplecticSchwartz A F : 𝓢'(EuclideanSpace ℝ κ, ℂ)))
      1 (Matrix.toEuclideanLin A.1) := by
  intro z F; dsimp only
  rw [one_smul, metaplecticSchwartz_tfShiftSchwartz, toTemperedDistribution_tfShiftSchwartz,
    map_smul]

/-- For `a ≠ 0`, the distortion `Matrix.toEuclideanLin A.1` and scalar `c = 1` in
`isOperatorCovariant_smul_metaplecticSchwartz` are uniquely determined. -/
theorem eq_and_eq_one_of_isOperatorCovariant_smul_metaplecticSchwartz
    {κ : Type*} [Fintype κ] [DecidableEq κ] {a : ℂ} (ha : a ≠ 0) (A : Matrix.symplecticGroup κ ℝ)
    {c : ℂ} {Φ' : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hcov : IsOperatorCovariant
      (fun F ↦ a • (metaplecticSchwartz A F : 𝓢'(EuclideanSpace ℝ κ, ℂ))) c Φ') :
    Φ' = Matrix.toEuclideanLin A.1 ∧ c = 1 := by
  have hboth : ∀ z, Φ' z = Matrix.toEuclideanLin A.1 z ∧ c = 1 := fun z ↦ by
    have hshift : ∀ G : 𝓢(EuclideanSpace ℝ κ, ℂ),
        tfShiftSchwartz (Matrix.toEuclideanLin A.1 z - Φ' z) G =
          (c * Complex.exp
            (Real.pi * Complex.I * (symplecticForm (-Φ' z) (Matrix.toEuclideanLin A.1 z) : ℂ))) •
            G := fun G ↦ by
      have heq := hcov z ((metaplecticSchwartz A).symm G); dsimp only at heq
      rw [metaplecticSchwartz_tfShiftSchwartz_conj, toTemperedDistribution_tfShiftSchwartz,
        ContinuousLinearEquiv.apply_symm_apply, map_smul, smul_comm c a] at heq
      have hsub : a • ((tfShiftTempered (Matrix.toEuclideanLin A.1 z)
            (G : 𝓢'(EuclideanSpace ℝ κ, ℂ))) -
          c • tfShiftTempered (Φ' z) (G : 𝓢'(EuclideanSpace ℝ κ, ℂ))) = 0 := by
        rw [smul_sub, heq, sub_self]
      have hG_eq := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left ha)
      rw [← toTemperedDistribution_tfShiftSchwartz, ← toTemperedDistribution_tfShiftSchwartz,
        ← map_smul (SchwartzMap.toTemperedDistributionCLM _ ℂ volume)] at hG_eq
      rw [show Matrix.toEuclideanLin A.1 z - Φ' z = -Φ' z + Matrix.toEuclideanLin A.1 z by abel,
        tfShiftSchwartz_add, toTemperedDistributionCLM_injective hG_eq, map_smul,
        ← tfShiftSchwartz_symm (Φ' z), ContinuousLinearEquiv.symm_apply_apply, smul_smul, mul_comm]
    obtain ⟨hz, hc⟩ := eq_zero_and_eq_one_of_forall_tfShiftSchwartz_eq_smul hshift
    have hz_eq := sub_eq_zero.mp hz
    rw [← hz_eq, symplecticForm_neg_left, symplecticForm_self, neg_zero, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one] at hc
    exact ⟨hz_eq.symm, hc⟩
  exact ⟨funext fun z ↦ (hboth z).1, (hboth 0).2⟩

/-- Every metaplectic bilinear time-frequency representation
`R(f, g) = a • (metaplecticSchwartz A (sumTensor f g) : 𝓢')` satisfies `IsBilinearCovariant` with
scalar `1` and linear distortion `z ↦ Matrix.toEuclideanLin A.1 (phaseSpaceTensorPerm ι ι z)`. -/
theorem isBilinearCovariant_smul_metaplecticSchwartz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℂ) (A : Matrix.symplecticGroup (ι ⊕ ι) ℝ) :
    IsBilinearCovariant
      (sumTensorBilin.compr₂ ((a • ((SchwartzMap.toTemperedDistributionCLM _ ℂ volume).comp
        (metaplecticSchwartz A).toContinuousLinearMap)).toLinearMap))
      1 (fun z ↦ Matrix.toEuclideanLin A.1 (phaseSpaceTensorPerm ι ι z)) := by
  let T : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ) :=
    a • ((SchwartzMap.toTemperedDistributionCLM _ ℂ volume).comp
      (metaplecticSchwartz A).toContinuousLinearMap)
  rw [← isOperatorCovariant_iff_isBilinearCovariant (T := T) (fun f g ↦ by simp [T])]
  have hdist : bilinearToOperatorDistortion
      (fun z ↦ Matrix.toEuclideanLin A.1 (phaseSpaceTensorPerm ι ι z)) =
      Matrix.toEuclideanLin A.1 := funext fun w ↦ by simp [bilinearToOperatorDistortion_apply]
  rw [hdist]
  exact isOperatorCovariant_smul_metaplecticSchwartz a A

/-- Uniqueness of the distortion function and scalar `c = 1` for any nonzero metaplectic bilinear
time-frequency representation `R(f, g) = a • (metaplecticSchwartz A (sumTensor f g) : 𝓢')`. -/
theorem eq_and_eq_one_of_isBilinearCovariant_smul_metaplecticSchwartz
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℂ} (ha : a ≠ 0)
    (A : Matrix.symplecticGroup (ι ⊕ ι) ℝ) {c : ℂ}
    {Φ_R' : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hcov : IsBilinearCovariant
      (sumTensorBilin.compr₂ ((a • ((SchwartzMap.toTemperedDistributionCLM _ ℂ volume).comp
        (metaplecticSchwartz A).toContinuousLinearMap)).toLinearMap)) c Φ_R') :
    Φ_R' = (fun z ↦ Matrix.toEuclideanLin A.1 (phaseSpaceTensorPerm ι ι z)) ∧ c = 1 := by
  let T : 𝓢(EuclideanSpace ℝ (ι ⊕ ι), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ) :=
    a • ((SchwartzMap.toTemperedDistributionCLM _ ℂ volume).comp
      (metaplecticSchwartz A).toContinuousLinearMap)
  have hTcov := (isOperatorCovariant_iff_isBilinearCovariant (T := T)
    (fun f g ↦ by simp [T]) c Φ_R').mpr hcov
  obtain ⟨hΦ, hc1⟩ := eq_and_eq_one_of_isOperatorCovariant_smul_metaplecticSchwartz ha A hTcov
  exact ⟨funext fun z ↦ by
    simpa [bilinearToOperatorDistortion_apply] using
      congrFun hΦ (phaseSpaceTensorPerm ι ι z), hc1⟩

end SymplecticAndMetaplectic

/-! ### Section 5: Final remarks — eigendistributions, dense range, and unique distortion -/

section FinalRemarks

/-- **Additivity of `Φ` from a nonzero `Lᵖ` image (`1 ≤ p < ∞`)**: if a linear operator
`T : 𝓢(E_κ, ℂ) →ₗ[ℂ] 𝓢'(E_κ, ℂ)` (not assumed continuous) satisfies `IsOperatorCovariant T c Φ`
(with `Φ` not assumed measurable) and maps at least one Schwartz function to a nonzero element of
`Lp ℂ p volume` (`1 ≤ p < ∞`), then `projectiveKernel T = ⊥`, `Φ 0 = 0`, `c = 1`, and `Φ` is
additive. -/
theorem projectiveKernel_eq_bot_and_additive_of_exists_lp_image {κ : Type*} [Fintype κ]
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)}
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {F₀ : 𝓢(EuclideanSpace ℝ κ, ℂ)} {g : Lp ℂ p (volume : Measure (EuclideanSpace ℝ κ))}
    (hg : g ≠ 0) (hTF₀ : T F₀ = (g : 𝓢'(EuclideanSpace ℝ κ, ℂ))) :
    projectiveKernel T = ⊥ ∧ Φ 0 = 0 ∧ c = 1 ∧
      ∀ z w : EuclideanSpace ℝ (κ ⊕ κ), Φ (z + w) = Φ z + Φ w := by
  have hTF₀_ne : T F₀ ≠ 0 := by
    rw [hTF₀]; intro h0
    refine hg (LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot ?_)
    change Lp.toTemperedDistribution g =
      Lp.toTemperedDistribution (0 : Lp ℂ p (volume : Measure (EuclideanSpace ℝ κ)))
    rw [Lp.toTemperedDistribution_zero]; exact h0
  have hbot : projectiveKernel T = ⊥ := eq_bot_iff.mpr fun ν hν ↦ by
    obtain ⟨c_ν, hc_ν⟩ := mem_projectiveKernel_iff.mp hν
    have heig := hc_ν F₀; rw [hTF₀] at heig
    exact (eq_zero_and_eq_one_of_tfShiftTempered_eq_smul_of_lp hp_top hg heig).1
  obtain ⟨hΦ0, hc1⟩ :=
    phi_zero_eq_zero_and_eq_one_of_projectiveKernel_eq_bot ⟨F₀, hTF₀_ne⟩ hTcov hbot
  refine ⟨hbot, hΦ0, hc1, fun z w ↦ ?_⟩
  have hmem := phi_add_sub_mem_projectiveKernel_aux ⟨F₀, hTF₀_ne⟩ T.map_smul hTcov z w
  rwa [hbot, AddSubgroup.mem_bot, sub_sub, sub_eq_zero] at hmem

/-- **Additivity of `Φ` from weak*-dense range**: if a linear operator
`T : 𝓢(E_κ, ℂ) →ₗ[ℂ] 𝓢'(E_κ, ℂ)` (not assumed continuous) satisfies `IsOperatorCovariant T c Φ`
(with `Φ` not assumed measurable) and `Set.range T` is weak*-dense in `𝓢'(E_κ, ℂ)`, then
`projectiveKernel T = ⊥`, `Φ 0 = 0`, `c = 1`, and `Φ` is additive. -/
theorem projectiveKernel_eq_bot_and_additive_of_dense_range {κ : Type*} [Fintype κ]
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)}
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ) (hdense : Dense (Set.range T)) :
    projectiveKernel T = ⊥ ∧ Φ 0 = 0 ∧ c = 1 ∧
      ∀ z w : EuclideanSpace ℝ (κ ⊕ κ), Φ (z + w) = Φ z + Φ w := by
  have hT_ne : ∃ F, T F ≠ 0 := by
    by_contra hall; push Not at hall
    have hcl := closure_minimal (s := Set.range T) (t := {(0 : 𝓢'(EuclideanSpace ℝ κ, ℂ))})
      (by rintro _ ⟨F, rfl⟩; exact Set.mem_singleton_iff.mpr (hall F)) isClosed_singleton
    let δ₀ : 𝓢'(EuclideanSpace ℝ κ, ℂ) := TemperedDistribution.delta 0
    have hδ0 := DFunLike.congr_fun (Set.mem_singleton_iff.mp (hcl (hdense δ₀)))
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ κ) (b := (1 : ℂ)) (by norm_num))
    simp [δ₀] at hδ0
  have hbot : projectiveKernel T = ⊥ := eq_bot_iff.mpr fun ν hν ↦ by
    obtain ⟨c_ν, hc_ν⟩ := mem_projectiveKernel_iff.mp hν
    have heq_on : Set.EqOn (fun u ↦ tfShiftTempered ν u) (fun u ↦ c_ν • u) (Set.range T) := by
      rintro _ ⟨F, rfl⟩; exact hc_ν F
    have heq_all : ∀ u : 𝓢'(EuclideanSpace ℝ κ, ℂ), tfShiftTempered ν u = c_ν • u := fun u ↦
      (heq_on.closure (tfShiftTempered ν).continuous (continuous_id.const_smul c_ν)) (hdense u)
    refine (eq_zero_and_eq_one_of_forall_tfShiftSchwartz_eq_smul (c := c_ν) fun F ↦
      toTemperedDistributionCLM_injective ?_).1
    rw [toTemperedDistribution_tfShiftSchwartz, map_smul]; exact heq_all _
  obtain ⟨hΦ0, hc1⟩ := phi_zero_eq_zero_and_eq_one_of_projectiveKernel_eq_bot hT_ne hTcov hbot
  refine ⟨hbot, hΦ0, hc1, fun z w ↦ ?_⟩
  have hmem := phi_add_sub_mem_projectiveKernel_aux hT_ne T.map_smul hTcov z w
  rwa [hbot, AddSubgroup.mem_bot, sub_sub, sub_eq_zero] at hmem

/-- **Combined additivity criterion without measurability**: for any linear operator
`T : 𝓢(E_κ, ℂ) →ₗ[ℂ] 𝓢'(E_κ, ℂ)` satisfying `IsOperatorCovariant T c Φ`, if either `(i)` some
`T F₀` is a nonzero element of `Lp ℂ p volume` (`1 ≤ p < ∞`) or `(ii)` `Set.range T` is
weak*-dense in `𝓢'(E_κ, ℂ)`, then `Φ` is an additive map (with `Φ 0 = 0` and `c = 1`). -/
theorem additive_of_isOperatorCovariant_of_lp_or_dense_range {κ : Type*} [Fintype κ]
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)}
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ)
    (h : (∃ (p : ℝ≥0∞) (hp : Fact (1 ≤ p)) (F₀ : 𝓢(EuclideanSpace ℝ κ, ℂ))
          (g : Lp ℂ p (volume : Measure (EuclideanSpace ℝ κ))),
          p ≠ ⊤ ∧ g ≠ 0 ∧ T F₀ = Lp.toTemperedDistribution (hp := hp) g) ∨
          Dense (Set.range T)) :
    Φ 0 = 0 ∧ c = 1 ∧ ∀ z w : EuclideanSpace ℝ (κ ⊕ κ), Φ (z + w) = Φ z + Φ w := by
  rcases h with ⟨p, hp, _, _, hp_top, hg, hTF₀⟩ | hdense
  · exact (projectiveKernel_eq_bot_and_additive_of_exists_lp_image hTcov hp_top hg hTF₀).2
  · exact (projectiveKernel_eq_bot_and_additive_of_dense_range hTcov hdense).2

private lemma eq_zero_of_forall_inv_two_pow_mul_mem_int {r : ℝ}
    (hr : ∀ m : ℕ, ∃ k : ℤ, ((2 : ℝ)⁻¹) ^ m * r = k) : r = 0 := by
  by_contra hr0
  have habs : 0 < |r| := abs_pos.mpr hr0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr habs) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hlt1 : |((2 : ℝ)⁻¹) ^ m * r| < 1 := by
    rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) m)]
    calc ((2 : ℝ)⁻¹) ^ m * |r| < |r|⁻¹ * |r| := mul_lt_mul_of_pos_right hm habs
      _ = 1 := inv_mul_cancel₀ habs.ne'
  have hpos : 0 < |((2 : ℝ)⁻¹) ^ m * r| :=
    abs_pos.mpr (mul_ne_zero (pow_ne_zero m (by norm_num)) hr0)
  obtain ⟨k, hk⟩ := hr m; rw [hk] at hlt1 hpos
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    rw [hk0, Int.cast_zero, abs_zero] at hpos; exact lt_irrefl 0 hpos
  have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk_ne
  linarith

/-- **Metaplectic classification from uniqueness of `Φ` (operator form, without measurability)**:
if a nonzero continuous linear operator `T : 𝓢(E_κ, ℂ) →L[ℂ] 𝓢'(E_κ, ℂ)` satisfies
`IsOperatorCovariant T c Φ` and `Φ` is the unique distortion map for `(T, c)`, then `c = 1` and
there exist a unique symplectic matrix `A` with `Φ = Matrix.toEuclideanLin A.1` and a unique
nonzero `a : ℂ` with `T F = a • (metaplecticSchwartz A F : 𝓢')`. -/
theorem exists_metaplectic_of_unique_isOperatorCovariant
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : 𝓢(EuclideanSpace ℝ κ, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ κ, ℂ)} (hT : T ≠ 0)
    {c : ℂ} {Φ : EuclideanSpace ℝ (κ ⊕ κ) → EuclideanSpace ℝ (κ ⊕ κ)}
    (hTcov : IsOperatorCovariant T c Φ)
    (huniq : ∀ Φ', IsOperatorCovariant T c Φ' → Φ' = Φ) :
    c = 1 ∧ ∃! A : Matrix.symplecticGroup κ ℝ,
      (∀ z, Φ z = Matrix.toEuclideanLin A.1 z) ∧
      ∃! a : ℂ, a ≠ 0 ∧
        ∀ F, T F = a • (metaplecticSchwartz A F : 𝓢'(EuclideanSpace ℝ κ, ℂ)) := by
  have hc := covariant_scalar_ne_zero hT hTcov
  have hneg_phi0 : ∀ F, tfShiftTempered (-Φ 0) (T F) = c • T F := fun F ↦ by
    have h1 := congrArg (fun u ↦ c • tfShiftTempered (-Φ 0) u)
      (phi_zero_eigen_aux (DFunLike.ne_iff.mp hT) hTcov F)
    rw [← tfShiftTempered_symm (Φ 0), ContinuousLinearEquiv.symm_apply_apply, map_smul,
      tfShiftTempered_symm, smul_inv_smul₀ hc] at h1
    exact h1.symm
  have hdouble_cov : ∀ z₀ F, T (tfShiftSchwartz (z₀ + z₀) F) =
      c • tfShiftTempered ((Φ z₀ + Φ z₀) - Φ 0) (T F) := fun z₀ F ↦ by
    obtain ⟨k, hk⟩ := exists_int_symplecticForm_sub_eq hT hTcov z₀ 0
    rw [symplecticForm_zero_right, zero_sub] at hk
    have hexp2 : Complex.exp
        (Real.pi * Complex.I * (symplecticForm (Φ z₀ + Φ z₀) (-Φ 0) : ℂ)) = 1 := by
      rw [symplecticForm_add_left, symplecticForm_neg_right, hk,
        show ((k : ℝ) + (k : ℝ)) = (2 * k : ℝ) by ring, Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; ring⟩
    calc T (tfShiftSchwartz (z₀ + z₀) F)
        = (c * c) • tfShiftTempered (Φ z₀ + Φ z₀) (T F) := by
            rw [tfShiftSchwartz_add z₀ z₀ F, symplecticForm_self, Complex.ofReal_zero, mul_zero,
              Complex.exp_zero, one_smul, hTcov z₀, hTcov z₀, map_smul, smul_smul,
              tfShiftTempered_add (Φ z₀) (Φ z₀) (T F), symplecticForm_self, Complex.ofReal_zero,
              mul_zero, Complex.exp_zero, one_smul]
      _ = c • tfShiftTempered ((Φ z₀ + Φ z₀) - Φ 0) (T F) := by
            rw [sub_eq_add_neg, tfShiftTempered_add (Φ z₀ + Φ z₀) (-Φ 0) (T F), hexp2, one_smul,
              hneg_phi0 F, map_smul, smul_smul]
  have hΦ_double : ∀ z₀, Φ (z₀ + z₀) = (Φ z₀ + Φ z₀) - Φ 0 := fun z₀ ↦ by
    classical
    let Φ' := fun w ↦ if w = z₀ + z₀ then (Φ z₀ + Φ z₀) - Φ 0 else Φ w
    have hΦ' := huniq Φ' fun w F ↦ by
      dsimp only [Φ']
      split_ifs with hw
      · exact hw ▸ hdouble_cov z₀ F
      · exact hTcov w F
    simpa [Φ'] using (congrFun hΦ' (z₀ + z₀)).symm
  let Ψ := fun z ↦ Φ z - Φ 0
  have hΦ_eq : ∀ z, Φ z = Ψ z + Φ 0 := fun z ↦ by simp [Ψ]
  have hΨ_two : ∀ z, Ψ ((2 : ℝ) • z) = (2 : ℝ) • Ψ z := fun z ↦ by
    simp only [two_smul, Ψ]; rw [hΦ_double z]; abel
  have hΨ_half : ∀ z, Ψ ((2 : ℝ)⁻¹ • z) = (2 : ℝ)⁻¹ • Ψ z := fun z ↦ by
    simpa only [smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using
      (congrArg ((2 : ℝ)⁻¹ • ·) (hΨ_two ((2 : ℝ)⁻¹ • z))).symm
  have hΨ_pow : ∀ (m : ℕ) z, Ψ (((2 : ℝ)⁻¹) ^ m • z) = ((2 : ℝ)⁻¹) ^ m • Ψ z := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => intro z; rw [pow_succ', mul_smul, hΨ_half, ih z, smul_smul]
  have hΨ_phi0 : ∀ z, symplecticForm (Ψ z) (Φ 0) = 0 := fun z ↦
    eq_zero_of_forall_inv_two_pow_mul_mem_int fun m ↦ by
      obtain ⟨k, hk⟩ := exists_int_symplecticForm_sub_eq hT hTcov (((2 : ℝ)⁻¹) ^ m • z) 0
      rw [symplecticForm_zero_right, zero_sub, hΦ_eq (((2 : ℝ)⁻¹) ^ m • z),
        symplecticForm_add_left, symplecticForm_self, add_zero, hΨ_pow,
        symplecticForm_smul_left] at hk
      exact ⟨-k, by push_cast; linarith⟩
  have hΨ_cov : IsOperatorCovariant T 1 Ψ := fun z F ↦ by
    rw [one_smul]; change T (tfShiftSchwartz z F) = tfShiftTempered (Φ z - Φ 0) (T F)
    rw [sub_eq_add_neg, tfShiftTempered_add (Φ z) (-Φ 0) (T F), symplecticForm_neg_right,
      hΦ_eq z, symplecticForm_add_left, hΨ_phi0 z, symplecticForm_self, add_zero, neg_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hneg_phi0 F, map_smul,
      ← hΦ_eq z, hTcov z F]
  have hΨ_pres : ∀ z w, symplecticForm (Ψ z) (Ψ w) = symplecticForm z w := fun z w ↦ by
    refine (sub_eq_zero.mp <| eq_zero_of_forall_inv_two_pow_mul_mem_int fun m ↦ ?_).symm
    obtain ⟨k, hk⟩ := exists_int_symplecticForm_sub_eq hT hTcov (((2 : ℝ)⁻¹) ^ m • z) w
    have hsame : ∀ u v, symplecticForm (Φ u) (Φ v) = symplecticForm (Ψ u) (Ψ v) := fun u v ↦ by
      rw [hΦ_eq u, hΦ_eq v, symplecticForm_add_left, symplecticForm_add_right,
        symplecticForm_add_right, hΨ_phi0 u, symplecticForm_skew (Φ 0) (Ψ v), hΨ_phi0 v,
        symplecticForm_self, neg_zero, add_zero, add_zero, add_zero]
    rw [hsame, symplecticForm_smul_left, hΨ_pow, symplecticForm_smul_left, ← mul_sub] at hk
    exact ⟨k, hk⟩
  obtain ⟨-, A, ⟨hAΨ, hexA⟩, -⟩ :=
    existsUnique_metaplectic_of_isOperatorCovariant_of_preserves_symplecticForm hT hΨ_cov hΨ_pres
  obtain ⟨a, ⟨ha_ne, hTF⟩, -⟩ := hexA
  have hTcov_A : IsOperatorCovariant
      (fun F ↦ a • (metaplecticSchwartz A F : 𝓢'(EuclideanSpace ℝ κ, ℂ))) c Φ := fun z F ↦ by
    dsimp only; rw [← hTF (tfShiftSchwartz z F), ← hTF F]; exact hTcov z F
  obtain ⟨hΦA, -⟩ := eq_and_eq_one_of_isOperatorCovariant_smul_metaplecticSchwartz ha_ne A hTcov_A
  have hΦ_eq_Ψ : Φ = Ψ := funext fun z ↦ (congrFun hΦA z).trans (hAΨ z).symm
  rw [hΦ_eq_Ψ]
  exact existsUnique_metaplectic_of_isOperatorCovariant_of_preserves_symplecticForm
    hT (hΦ_eq_Ψ ▸ hTcov) hΨ_pres

/-- **Characterization of metaplectic time-frequency representations under unique distortion**:
if `R` is a nonzero separately weak*-continuous bilinear mapping satisfying
`IsBilinearCovariant R c Φ_R` and `Φ_R` is the unique distortion map for `(R, c)` (without
assuming measurability of `Φ_R`), then `c = 1` and there exist
`A : Matrix.symplecticGroup (ι ⊕ ι) ℝ` and nonzero `a : ℂ` such that
`R f g = a • (metaplecticSchwartz A (sumTensor f g) : 𝓢')`. -/
theorem exists_metaplectic_of_unique_isBilinearCovariant
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)}
    (hR_ne : R ≠ 0) (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g)
    {c : ℂ} {Φ_R : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) → EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))}
    (hRcov : IsBilinearCovariant R c Φ_R)
    (huniq : ∀ Φ_R', IsBilinearCovariant R c Φ_R' → Φ_R' = Φ_R) :
    c = 1 ∧ ∃ (A : Matrix.symplecticGroup (ι ⊕ ι) ℝ) (a : ℂ), a ≠ 0 ∧
      (∀ z, Φ_R z = Matrix.toEuclideanLin A.1 (phaseSpaceTensorPerm ι ι z)) ∧
      ∀ f g : 𝓢(EuclideanSpace ℝ ι, ℂ),
        R f g = a • (metaplecticSchwartz A (sumTensor f g) :
          𝓢'(EuclideanSpace ℝ (ι ⊕ ι), ℂ)) := by
  obtain ⟨T, ⟨hTR, hT_ne, hTcov, _⟩, -⟩ :=
    existsUnique_covariant_linearExtension hR_ne hR₁ hR₂ hRcov
  have hT_uniq : ∀ Φ', IsOperatorCovariant T c Φ' → Φ' = bilinearToOperatorDistortion Φ_R := by
    intro Φ' hΦ'
    let Φ_R' := fun z ↦ Φ' (phaseSpaceTensorPerm ι ι z)
    have hbij : bilinearToOperatorDistortion Φ_R' = Φ' :=
      funext fun w ↦ by simp [bilinearToOperatorDistortion_apply, Φ_R']
    rw [← hbij] at hΦ' ⊢
    rw [huniq Φ_R' ((isOperatorCovariant_iff_isBilinearCovariant hTR c Φ_R').mp hΦ')]
  obtain ⟨hc1, A, ⟨hAΦ, a, ⟨ha_ne, hTF⟩, -⟩, -⟩ :=
    exists_metaplectic_of_unique_isOperatorCovariant hT_ne hTcov hT_uniq
  exact ⟨hc1, A, a, ha_ne, fun z ↦ by
    simpa [bilinearToOperatorDistortion_apply] using hAΦ (phaseSpaceTensorPerm ι ι z),
    fun f g ↦ by rw [← hTR f g, hTF (sumTensor f g)]⟩

end FinalRemarks

/-! ### Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

private lemma exists_schwartz_zero_at_origin_ne_zero :
    ∃ F : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ), F 0 = 0 ∧ F ≠ 0 := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (1 : ℂ)) (by norm_num)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let F := modulateSchwartz ((2 : ℝ)⁻¹ • e₀) g - g
  refine ⟨F, by simp [F], fun h0 ↦ ?_⟩
  have hev := congrArg (fun φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) ↦ φ e₀) h0
  simp only [F, sub_apply, modulateSchwartz_apply, zero_apply] at hev
  have hchar : modulateChar ((2 : ℝ)⁻¹ • e₀) e₀ = -1 := by
    rw [modulateChar_def, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ‖e₀‖ = 1 by simp [e₀],
      show 2 * (Real.pi : ℂ) * Complex.I * (((2 : ℝ)⁻¹ * 1 ^ 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [hchar, show (-1 : ℂ) * g e₀ - g e₀ = (-2 : ℂ) * g e₀ by ring] at hev
  exact mul_ne_zero (by norm_num) (by simp [g, Complex.exp_ne_zero]) hev

/-- Non-vacuity and separation witness on `EuclideanSpace ℝ (Fin 1)`:
1. The metaplectic Fourier operator associated with `stdSymplecticMatrix (Fin 1)` yields a nonzero
   continuous linear operator satisfying `IsOperatorCovariant` with unique distortion and trivial
   projective kernel;
2. The nonzero rank-one evaluation operator `F ↦ (F 0) • (g : 𝓢')` fails `IsOperatorCovariant` for
   every scalar `c` and distortion `Φ`. -/
theorem operatorCovariant_fin_one_witness :
    (∃ (T : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
        (Φ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
        T ≠ 0 ∧ IsOperatorCovariant T 1 Φ ∧ projectiveKernel T = ⊥ ∧
        ∀ Φ', IsOperatorCovariant T 1 Φ' → Φ' = Φ) ∧
    (∃ T_bad : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ),
        T_bad ≠ 0 ∧ ∀ c Φ, ¬ IsOperatorCovariant T_bad c Φ) := by
  let A : Matrix.symplecticGroup (Fin 1) ℝ :=
    ⟨stdSymplecticMatrix (Fin 1), stdSymplecticMatrix_mem_symplecticGroup (Fin 1)⟩
  let ιS' := SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin 1)) ℂ volume
  let T := ιS'.comp (metaplecticSchwartz A).toContinuousLinearMap
  have hT_apply : ∀ F, T F = (1 : ℂ) • (metaplecticSchwartz A F :
      𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) := fun F ↦ by simp [T, ιS']
  let g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (1 : ℂ)) (by norm_num)
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have hTg : ιS' (metaplecticSchwartz A g) = 0 := DFunLike.congr_fun h0 g
    exact gaussian_ne_zero <| (metaplecticSchwartz A).injective <|
      (toTemperedDistributionCLM_injective (hTg.trans (map_zero ιS').symm)).trans
        (map_zero (metaplecticSchwartz A)).symm
  have hT_cov : IsOperatorCovariant T 1 (Matrix.toEuclideanLin A.1) := fun z F ↦ by
    simpa only [hT_apply] using isOperatorCovariant_smul_metaplecticSchwartz 1 A z F
  have hT_bot : projectiveKernel T = ⊥ := by
    have hg_lp : g.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≠ 0 := fun h0 ↦
      gaussian_ne_zero (SchwartzMap.injective_toLp (p := 2) (μ := volume)
        (h0.trans (map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 volume)).symm))
    have hTF₀ : T.toLinearMap ((metaplecticSchwartz A).symm g) =
        ((g.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) : Lp ℂ 2 volume) :
          𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) := by
      change ιS' (metaplecticSchwartz A ((metaplecticSchwartz A).symm g)) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, ← Lp.toTemperedDistribution_toLp_eq (p := 2)]
    exact (projectiveKernel_eq_bot_and_additive_of_exists_lp_image
      (T := T.toLinearMap) hT_cov (by simp : (2 : ℝ≥0∞) ≠ ⊤) hg_lp hTF₀).1
  have hT_uniq : ∀ Φ', IsOperatorCovariant T 1 Φ' → Φ' = Matrix.toEuclideanLin A.1 := fun Φ' hΦ' ↦
    (eq_and_eq_one_of_isOperatorCovariant_smul_metaplecticSchwartz one_ne_zero A
      fun z F ↦ by simpa only [← hT_apply] using hΦ' z F).1
  let δ₀ : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) := TemperedDistribution.delta 0
  let eval0 : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ] ℂ :=
    ⟨PointwiseConvergenceCLM.coeLM ℂ _ ℂ δ₀, map_continuous δ₀⟩
  let T_bad := ιS'.comp (ContinuousLinearMap.smulRight eval0 g)
  have hT_bad_ne : T_bad ≠ 0 := fun h0 ↦ by
    have hg1 : g 0 = 1 := by simp [g]
    have hgg : ιS' ((g 0) • g) = 0 := DFunLike.congr_fun h0 g
    rw [hg1, one_smul] at hgg
    exact gaussian_ne_zero (toTemperedDistributionCLM_injective (hgg.trans (map_zero ιS').symm))
  refine ⟨⟨T, Matrix.toEuclideanLin A.1, hT_ne, hT_cov, hT_bot, hT_uniq⟩,
    ⟨T_bad, hT_bad_ne, fun c Φ hbad ↦ ?_⟩⟩
  obtain ⟨F_ker, hF0, hF_ne⟩ := exists_schwartz_zero_at_origin_ne_zero
  have hker : T_bad F_ker = 0 := by
    change ιS' ((F_ker 0) • g) = 0; rw [hF0, zero_smul, map_zero]
  exact hF_ne (injective_of_isOperatorCovariant hT_bad_ne hbad (hker.trans (map_zero T_bad).symm))

/-- Non-vacuity and separation witness for `IsBilinearCovariant` on `EuclideanSpace ℝ (Fin 1)`:
the tensor embedding `(f, g) ↦ (sumTensor f g : 𝓢')` is nonzero, separately weak*-continuous, and
satisfies `IsBilinearCovariant`, whereas `(f, g) ↦ (f 0 * g 0) • (g ⊗ g : 𝓢')` is nonzero and fails
`IsBilinearCovariant` for every `(c, Φ_R)`. -/
theorem bilinearCovariant_fin_one_witness :
    (∃ (R : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ]
          𝓢'(EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), ℂ))
        (Φ_R : EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) →
          EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))),
        R ≠ 0 ∧ (∀ g, Continuous fun f ↦ R f g) ∧ (∀ f, Continuous fun g ↦ R f g) ∧
        IsBilinearCovariant R 1 Φ_R) ∧
    (∃ R_bad : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →ₗ[ℂ]
          𝓢'(EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), ℂ),
        R_bad ≠ 0 ∧ (∀ g, Continuous fun f ↦ R_bad f g) ∧ (∀ f, Continuous fun g ↦ R_bad f g) ∧
        ∀ c Φ_R, ¬ IsBilinearCovariant R_bad c Φ_R) := by
  let ιS' := SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) ℂ volume
  let R := sumTensorBilin.compr₂ ιS'.toLinearMap
  let g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (1 : ℂ)) (by norm_num)
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    have hgg := toTemperedDistributionCLM_injective
      ((LinearMap.congr_fun (LinearMap.congr_fun h0 g) g).trans (map_zero ιS').symm)
    rw [sumTensorBilin_apply] at hgg
    rcases (sumTensor_eq_zero_iff g g).mp hgg with hg | hg <;> exact gaussian_ne_zero hg
  have hR_cov : IsBilinearCovariant R 1 (phaseSpaceTensorPerm (Fin 1) (Fin 1)) := by
    intro lam gam f₁ f₂
    simp only [R, LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, sumTensorBilin_apply,
      one_smul]
    rw [← tfShiftSchwartz_phaseSpaceTensorPerm_sumTensor, toTemperedDistribution_tfShiftSchwartz]
  have hR₁ : ∀ f₂, Continuous fun f₁ ↦ R f₁ f₂ := fun f₂ ↦
    (ιS'.continuous.comp (continuous_sumTensor_left f₂)).congr fun f₁ ↦ by simp [R]
  have hR₂ : ∀ f₁, Continuous fun f₂ ↦ R f₁ f₂ := fun f₁ ↦
    (ιS'.continuous.comp (continuous_sumTensor_right f₁)).congr fun f₂ ↦ by simp [R]
  let δ₂ : 𝓢'(EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), ℂ) := TemperedDistribution.delta 0
  let eval0₂ : 𝓢(EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), ℂ) →L[ℂ] ℂ :=
    ⟨PointwiseConvergenceCLM.coeLM ℂ _ ℂ δ₂, map_continuous δ₂⟩
  let gg := sumTensor g g
  let T_bad₂ := ιS'.comp (ContinuousLinearMap.smulRight eval0₂ gg)
  let R_bad := sumTensorBilin.compr₂ T_bad₂.toLinearMap
  have heval0₂ : ∀ H, eval0₂ H = H 0 := fun _ ↦ rfl
  have h0l : (WithLp.toLp 2 fun i : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)).ofLp
      (.inl i)) = 0 := by ext i; rfl
  have h0r : (WithLp.toLp 2 fun j : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)).ofLp
      (.inr j)) = 0 := by ext j; rfl
  have hR_bad_ne : R_bad ≠ 0 := fun h0 ↦ by
    have hg1 : sumTensor g g 0 = 1 := by rw [sumTensor_apply, h0l, h0r]; simp [g]
    have hev := LinearMap.congr_fun (LinearMap.congr_fun h0 g) g
    simp only [R_bad, LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, sumTensorBilin_apply,
      T_bad₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, heval0₂,
      hg1, one_smul, LinearMap.zero_apply] at hev
    have hgg0 : sumTensor g g = 0 :=
      toTemperedDistributionCLM_injective (hev.trans (map_zero ιS').symm)
    rcases (sumTensor_eq_zero_iff g g).mp hgg0 with hg | hg <;> exact gaussian_ne_zero hg
  have hRb₁ : ∀ f₂, Continuous fun f₁ ↦ R_bad f₁ f₂ := fun f₂ ↦
    (T_bad₂.continuous.comp (continuous_sumTensor_left f₂)).congr fun f₁ ↦ by simp [R_bad]
  have hRb₂ : ∀ f₁, Continuous fun f₂ ↦ R_bad f₁ f₂ := fun f₁ ↦
    (T_bad₂.continuous.comp (continuous_sumTensor_right f₁)).congr fun f₂ ↦ by simp [R_bad]
  refine ⟨⟨R, phaseSpaceTensorPerm (Fin 1) (Fin 1), hR_ne, hR₁, hR₂, hR_cov⟩,
    ⟨R_bad, hR_bad_ne, hRb₁, hRb₂, fun c Φ_R hbad ↦ ?_⟩⟩
  obtain ⟨F_ker, hF0, hF_ne⟩ := exists_schwartz_zero_at_origin_ne_zero
  have hRb_zero : R_bad F_ker g = 0 := by
    have hFG0 : sumTensor F_ker g 0 = 0 := by rw [sumTensor_apply, h0l, hF0, zero_mul]
    simp only [R_bad, LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, sumTensorBilin_apply,
      T_bad₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, heval0₂,
      hFG0, zero_smul, map_zero]
  rcases (apply_eq_zero_iff_of_isBilinearCovariant hR_bad_ne hRb₁ hRb₂ hbad F_ker g).mp hRb_zero
    with hFk | hg0
  · exact hF_ne hFk
  · exact gaussian_ne_zero hg0

end Witnesses

end Papers.arxiv_2505_03218

end
end
