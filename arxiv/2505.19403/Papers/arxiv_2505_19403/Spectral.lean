module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Mondon, Huong Thi Trinh, Anne
   Ruiz-Gazen, Christine Thomas-Agnan, "ICS for complex data with application to outlier
   detection for density data", arXiv:2505.19403 (v1), https://arxiv.org/abs/2505.19403.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19403.Scatter
public import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Isometric Transport, Spectral Existence, and Variational Principle for ICS

Formalizes the spectral, isometric-transport, and variational properties of coordinate-free
invariant coordinate selection (ICS) in finite-dimensional real inner product spaces
(`arXiv:2505.19403v1`, Section 2.1 and Appendix):

1. **Isometric pushforward of ICS problems**: transporting affine
   invariant sets (`pushforwardSet`), scatter operators (`pushforwardScatter`), and ICS
   solutions along a linear isometric equivalence `φ : E ≃ₗᵢ[ℝ] F` (`prp_isometry`).
2. **Whitening and generalized eigenvalue equivalences** (`index.tex:1804-1810`): representing
   a positive definite operator `S₁[X]` as a metric via `bilinOfCLM`, whitening `S₂[X]` by the
   metric-change transport `S₁[X]^{-1/2}` (`whitenedOp`), and proving equivalence between
   `IsICSSolution`, orthonormal eigenbases of `whitenedOp`, and eigenbases of `S₁[X]⁻¹ ∘ S₂[X]`.
3. **Existence and spectral uniqueness**: constructing an ICS
   solution with non-negative eigenvalues (`prp_existence`), proving strict positivity when
   `S₂[X]` is invertible (`prp_existence_pos_of_isUnit`), uniqueness of the ICS spectrum
   (`prp_existence_spectrum_unique`), and scatter-operator versions (`prp_existence_of_scatter`,
   `prp_reconstruction_of_scatter`).
4. **Courant-Fischer variational principle**: characterizing each ICS
   eigenvalue `Λ j` as the maximum of the generalized Rayleigh quotient over vectors `S₁[X]`-
   orthogonal to earlier eigenobjects (`rayleigh_ics_le_of_ortho`, `isGreatest_rayleigh_ics`).

## Main declarations

- `Papers.arxiv_2505_19403.pushforwardSet`
- `Papers.arxiv_2505_19403.pushforwardScatter`
- `Papers.arxiv_2505_19403.isAffineInvariant_pushforwardSet`
- `Papers.arxiv_2505_19403.isScatterOperator_pushforwardScatter`
- `Papers.arxiv_2505_19403.isICSSolution_pushforward_iff`
- `Papers.arxiv_2505_19403.prp_isometry`
- `Papers.arxiv_2505_19403.bilinOfCLM`
- `Papers.arxiv_2505_19403.whitenedOp`
- `Papers.arxiv_2505_19403.isICSSolution_iff_orthonormal_eigenvector_whitened`
- `Papers.arxiv_2505_19403.isICSSolution_iff_inv_comp_eigenvector`
- `Papers.arxiv_2505_19403.prp_existence`
- `Papers.arxiv_2505_19403.prp_existence_pos_of_isUnit`
- `Papers.arxiv_2505_19403.prp_existence_spectrum_unique`
- `Papers.arxiv_2505_19403.prp_existence_of_scatter`
- `Papers.arxiv_2505_19403.prp_reconstruction_of_scatter`
- `Papers.arxiv_2505_19403.rayleigh_ics_le_of_ortho`
- `Papers.arxiv_2505_19403.isGreatest_rayleigh_ics`

## Source correspondence

- `\label{prp-isometry}` (`index.tex:491-538, 1984-2040`): `pushforwardSet`,
  `pushforwardScatter`, `isAffineInvariant_pushforwardSet`, `integrable_comp_isometry_iff`,
  `isScatterOperator_pushforwardScatter`, `isICSSolution_pushforward_iff`, `prp_isometry`.
- Generalized eigenvalue reformulation (`index.tex:1804-1810`): `bilinOfCLM`, `whitenedOp`,
  `isICSSolution_iff_orthonormal_eigenvector_whitened`,
  `isICSSolution_iff_inv_comp_eigenvector`.
- `\label{prp-existence}` (`index.tex:1812-1837`): `prp_existence`,
  `prp_existence_pos_of_isUnit`, `prp_existence_spectrum_unique`, `prp_existence_of_scatter`.
- `\label{prp-reconstruction}` (`index.tex:1857-1872`): `prp_reconstruction_of_scatter`.
- `\label{eq-Courant}` (`index.tex:1844-1849`): `rayleigh_ics_le_of_ortho`,
  `rayleigh_ics_basis`, `isGreatest_rayleigh_ics`.

## Formalization Notes

In `\label{prp-existence}` (`index.tex:1821-1822`), the source states that `Λ` consists of
positive real numbers, whereas `\label{def-scatter}` (`index.tex:1780-1782`) only requires
`S₂[X]` to be non-negative symmetric (`IsPositive`). Hence in general `0 ≤ Λ j` (`prp_existence`),
with strict positivity `0 < Λ j` holding under the additional hypothesis `IsUnit (S₂ X)`
(`prp_existence_pos_of_isUnit`). The explicit zero-eigenvalue counterexample is formalized in
`Errata.lean`.
-/

public section

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2505_19403

/-! ### 1. Isometric Pushforward of ICS (`prp-isometry`) -/

section IsometryPushforward

section Basic

variable {Ω E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The pushforward `φ(Eset)` of a set `Eset` of `E`-valued random objects along a linear
isometric equivalence `φ : E ≃ₗᵢ[ℝ] F`. -/
def pushforwardSet (φ : E ≃ₗᵢ[ℝ] F) (Eset : Set (Ω → E)) : Set (Ω → F) :=
  {Y | ∃ X ∈ Eset, Y = fun ω ↦ φ (X ω)}

theorem pushforwardSet_def (φ : E ≃ₗᵢ[ℝ] F) (Eset : Set (Ω → E)) :
    pushforwardSet φ Eset = {Y | ∃ X ∈ Eset, Y = fun ω ↦ φ (X ω)} := (rfl)

@[simp, grind =]
theorem mem_pushforwardSet_iff (φ : E ≃ₗᵢ[ℝ] F) (Eset : Set (Ω → E)) (Y : Ω → F) :
    Y ∈ pushforwardSet φ Eset ↔ ∃ X ∈ Eset, Y = fun ω ↦ φ (X ω) := Iff.rfl

theorem pushforwardSet_eq_image (φ : E ≃ₗᵢ[ℝ] F) (Eset : Set (Ω → E)) :
    pushforwardSet φ Eset = (fun X ω ↦ φ (X ω)) '' Eset := by
  ext Y
  simp [pushforwardSet_def, Set.mem_image, eq_comm]

theorem comp_mem_pushforwardSet (φ : E ≃ₗᵢ[ℝ] F) {Eset : Set (Ω → E)} {X : Ω → E}
    (hX : X ∈ Eset) : (fun ω ↦ φ (X ω)) ∈ pushforwardSet φ Eset :=
  ⟨X, hX, rfl⟩

/-- The pushforward scatter operator `S^F[Y] = φ ∘L S[φ⁻¹ ∘ Y] ∘L φ⁻¹` induced on `F` by a
linear isometric equivalence `φ : E ≃ₗᵢ[ℝ] F`. -/
noncomputable def pushforwardScatter (φ : E ≃ₗᵢ[ℝ] F) (S : (Ω → E) → (E →L[ℝ] E)) :
    (Ω → F) → (F →L[ℝ] F) :=
  fun Y ↦ (φ : E →L[ℝ] F) ∘L S (fun ω ↦ φ.symm (Y ω)) ∘L (φ.symm : F →L[ℝ] E)

theorem pushforwardScatter_def (φ : E ≃ₗᵢ[ℝ] F) (S : (Ω → E) → (E →L[ℝ] E)) :
    pushforwardScatter φ S =
      fun Y ↦ (φ : E →L[ℝ] F) ∘L S (fun ω ↦ φ.symm (Y ω)) ∘L (φ.symm : F →L[ℝ] E) := (rfl)

@[simp, grind =]
theorem pushforwardScatter_apply (φ : E ≃ₗᵢ[ℝ] F) (S : (Ω → E) → (E →L[ℝ] E)) (Y : Ω → F) :
    pushforwardScatter φ S Y =
      (φ : E →L[ℝ] F) ∘L S (fun ω ↦ φ.symm (Y ω)) ∘L (φ.symm : F →L[ℝ] E) := (rfl)

theorem pushforwardScatter_comp (φ : E ≃ₗᵢ[ℝ] F) (S : (Ω → E) → (E →L[ℝ] E)) (X : Ω → E) :
    pushforwardScatter φ S (fun ω ↦ φ (X ω)) =
      (φ : E →L[ℝ] F) ∘L S X ∘L (φ.symm : F →L[ℝ] E) := by
  rw [pushforwardScatter_apply]
  congr 2
  ext ω
  simp

/-- Part (a) of `\label{prp-isometry}`: the isometric image of an affine-invariant set is affine
invariant. -/
theorem isAffineInvariant_pushforwardSet (φ : E ≃ₗᵢ[ℝ] F) {Eset : Set (Ω → E)}
    (hEset : IsAffineInvariant Eset) : IsAffineInvariant (pushforwardSet φ Eset) := by
  rw [isAffineInvariant_iff]
  intro Y hY A b
  obtain ⟨X, hX, rfl⟩ := (mem_pushforwardSet_iff φ Eset Y).mp hY
  let A' : E ≃L[ℝ] E :=
    φ.toContinuousLinearEquiv.trans (A.trans φ.symm.toContinuousLinearEquiv)
  refine ⟨fun ω ↦ A' (X ω) + φ.symm b,
    (isAffineInvariant_iff Eset).mp hEset X hX A' (φ.symm b), ?_⟩
  ext ω
  simp [A']

/-- Part (a) of `\label{prp-isometry}`: integrability is preserved under isometric pushforward. -/
theorem integrable_comp_isometry_iff [MeasurableSpace Ω] {P : Measure Ω} (φ : E ≃ₗᵢ[ℝ] F)
    (X : Ω → E) : Integrable (fun ω ↦ φ (X ω)) P ↔ Integrable X P := by
  constructor
  · intro hY
    have h : (fun ω ↦ (φ.symm : F →L[ℝ] E) (φ (X ω))) = X := by ext ω; simp
    rw [← h]
    exact (φ.symm : F →L[ℝ] E).integrable_comp hY
  · intro hX
    exact (φ : E →L[ℝ] F).integrable_comp hX

/-- `MemLp` is preserved under isometric pushforward. -/
theorem memLp_comp_isometry_iff [MeasurableSpace Ω] {P : Measure Ω} {q : ENNReal}
    (φ : E ≃ₗᵢ[ℝ] F) (X : Ω → E) : MemLp (fun ω ↦ φ (X ω)) q P ↔ MemLp X q P := by
  constructor
  · intro hY
    have h : (fun ω ↦ (φ.symm : F →L[ℝ] E) (φ (X ω))) = X := by ext ω; simp
    rw [← h]
    exact (φ.symm : F →L[ℝ] E).comp_memLp' hY
  · intro hX
    exact (φ : E →L[ℝ] F).comp_memLp' hX

theorem forall_integrable_pushforwardSet [MeasurableSpace Ω] {P : Measure Ω} (φ : E ≃ₗᵢ[ℝ] F)
    {Eset : Set (Ω → E)} (hInt : ∀ X ∈ Eset, Integrable X P) :
    ∀ Y ∈ pushforwardSet φ Eset, Integrable Y P := by
  intro Y hY
  obtain ⟨X, hX, rfl⟩ := (mem_pushforwardSet_iff φ Eset Y).mp hY
  exact (integrable_comp_isometry_iff φ X).mpr (hInt X hX)

/-- Equivalence (i) ↔ (ii) of `\label{prp-isometry}`: `(H, Λ)` solves `ICS(X, S₁, S₂)` in `E`
iff `(φ(H), Λ)` solves `ICS(φ(X), S₁^F, S₂^F)` in `F` (where `φ(H) j = φ (H j)`). -/
theorem isICSSolution_pushforward_iff (φ : E ≃ₗᵢ[ℝ] F) {p : ℕ}
    (S₁ S₂ : (Ω → E) → (E →L[ℝ] E)) (X : Ω → E) (H : Module.Basis (Fin p) ℝ E)
    (Λ : Fin p → ℝ) :
    IsICSSolution S₁ S₂ X H Λ ↔
      IsICSSolution (pushforwardScatter φ S₁) (pushforwardScatter φ S₂) (fun ω ↦ φ (X ω))
        (H.map φ.toLinearEquiv) Λ := by
  simp only [isICSSolution_iff, pushforwardScatter_comp, ContinuousLinearMap.comp_apply,
    Module.Basis.map_apply]
  have h1 : ∀ (T : E →L[ℝ] E) (j j' : Fin p),
      ⟪(φ : E →L[ℝ] F) (T ((φ.symm : F →L[ℝ] E) (φ.toLinearEquiv (H j)))),
        φ.toLinearEquiv (H j')⟫_ℝ = ⟪T (H j), H j'⟫_ℝ := fun T j j' ↦ by
    change ⟪φ (T (φ.symm (φ (H j)))), φ (H j')⟫_ℝ = ⟪T (H j), H j'⟫_ℝ
    rw [φ.symm_apply_apply, φ.inner_map_map]
  simp only [h1]

end Basic

private theorem adjoint_linearIsometryEquiv_coe {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (φ : E ≃ₗᵢ[ℝ] F) :
    (φ : E →L[ℝ] F).adjoint = (φ.symm : F →L[ℝ] E) :=
  LinearIsometryEquiv.adjoint_eq_symm φ

section Scatter

variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem measure_map_comp_isometry {P : Measure Ω} (φ : E ≃ₗᵢ[ℝ] F) {X : Ω → E}
    (hm : AEMeasurable X P) :
    P.map (fun ω ↦ φ (X ω)) = (P.map X).map φ :=
  (φ.continuous.measurable.aemeasurable.map_map_of_aemeasurable hm).symm

omit [CompleteSpace E] [CompleteSpace F] in
private theorem measure_map_comp_isometry_inj {P : Measure Ω} (φ : E ≃ₗᵢ[ℝ] F)
    {X Y : Ω → E} (hmX : AEMeasurable X P) (hmY : AEMeasurable Y P)
    (hLaw : P.map (fun ω ↦ φ (X ω)) = P.map (fun ω ↦ φ (Y ω))) :
    P.map X = P.map Y := by
  have hmφX : AEMeasurable (fun ω ↦ φ (X ω)) P := φ.continuous.measurable.comp_aemeasurable hmX
  have hmφY : AEMeasurable (fun ω ↦ φ (Y ω)) P := φ.continuous.measurable.comp_aemeasurable hmY
  have h1 := congrArg (Measure.map (φ.symm : F → E)) hLaw
  have hL : (P.map (fun ω ↦ φ (X ω))).map (φ.symm : F → E) = P.map X := by
    rw [← measure_map_comp_isometry φ.symm hmφX]
    congr 1; ext ω; simp
  have hR : (P.map (fun ω ↦ φ (Y ω))).map (φ.symm : F → E) = P.map Y := by
    rw [← measure_map_comp_isometry φ.symm hmφY]
    congr 1; ext ω; simp
  rwa [hL, hR] at h1

/-- Part (b) of `\label{prp-isometry}`: the isometric pushforward of an affine-equivariant
scatter operator is an affine-equivariant scatter operator on `pushforwardSet φ Eset`. -/
theorem isScatterOperator_pushforwardScatter {P : Measure Ω} (φ : E ≃ₗᵢ[ℝ] F)
    {Eset : Set (Ω → E)} {S : (Ω → E) → (E →L[ℝ] E)}
    (hMeas : ∀ X ∈ Eset, AEMeasurable X P) (hS : IsScatterOperator P Eset S) :
    IsScatterOperator P (pushforwardSet φ Eset) (pushforwardScatter φ S) := by
  rw [isScatterOperator_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro Y hY
    obtain ⟨X, hX, rfl⟩ := (mem_pushforwardSet_iff φ Eset Y).mp hY
    rw [pushforwardScatter_comp, ← adjoint_linearIsometryEquiv_coe φ]
    exact (hS.isPositive hX).conj_adjoint (φ : E →L[ℝ] F)
  · intro Y₁ hY₁ Y₂ hY₂ hLaw
    obtain ⟨X₁, hX₁, rfl⟩ := (mem_pushforwardSet_iff φ Eset Y₁).mp hY₁
    obtain ⟨X₂, hX₂, rfl⟩ := (mem_pushforwardSet_iff φ Eset Y₂).mp hY₂
    rw [pushforwardScatter_comp, pushforwardScatter_comp,
      hS.map_eq hX₁ hX₂ (measure_map_comp_isometry_inj φ (hMeas X₁ hX₁) (hMeas X₂ hX₂) hLaw)]
  · intro Y hY A b
    obtain ⟨X, hX, rfl⟩ := (mem_pushforwardSet_iff φ Eset Y).mp hY
    let A' : E ≃L[ℝ] E :=
      φ.toContinuousLinearEquiv.trans (A.trans φ.symm.toContinuousLinearEquiv)
    have hcomp :
        (fun ω ↦ φ.symm (A (φ (X ω)) + b)) = fun ω ↦ A' (X ω) + φ.symm b := by
      ext ω; simp [A']
    have hA'coe :
        (A' : E →L[ℝ] E) = (φ.symm : F →L[ℝ] E) ∘L (A : F →L[ℝ] F) ∘L (φ : E →L[ℝ] F) := by
      ext x; simp [A']
    have hLeft :
        (φ : E →L[ℝ] F) ∘L (A' : E →L[ℝ] E) = (A : F →L[ℝ] F) ∘L (φ : E →L[ℝ] F) := by
      ext x; simp [A']
    have hRight :
        (A' : E →L[ℝ] E).adjoint ∘L (φ.symm : F →L[ℝ] E) =
          (φ.symm : F →L[ℝ] E) ∘L (A : F →L[ℝ] F).adjoint := by
      rw [hA'coe, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        adjoint_linearIsometryEquiv_coe,
        show (φ.symm : F →L[ℝ] E).adjoint = (φ : E →L[ℝ] F) from by
          simpa using adjoint_linearIsometryEquiv_coe φ.symm]
      ext y
      simp
    rw [pushforwardScatter_apply, hcomp, hS.affine hX A' (φ.symm b), pushforwardScatter_comp]
    calc
      (φ : E →L[ℝ] F) ∘L ((A' : E →L[ℝ] E) ∘L S X ∘L (A' : E →L[ℝ] E).adjoint) ∘L
          (φ.symm : F →L[ℝ] E)
        = ((φ : E →L[ℝ] F) ∘L (A' : E →L[ℝ] E)) ∘L S X ∘L
            ((A' : E →L[ℝ] E).adjoint ∘L (φ.symm : F →L[ℝ] E)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = ((A : F →L[ℝ] F) ∘L (φ : E →L[ℝ] F)) ∘L S X ∘L
            ((φ.symm : F →L[ℝ] E) ∘L (A : F →L[ℝ] F).adjoint) := by
            rw [hLeft, hRight]
      _ = (A : F →L[ℝ] F) ∘L ((φ : E →L[ℝ] F) ∘L S X ∘L (φ.symm : F →L[ℝ] E)) ∘L
            (A : F →L[ℝ] F).adjoint := by
            simp only [ContinuousLinearMap.comp_assoc]

/-- **Isometric transport of ICS**: full bundled statement combining
parts (a), (b), (c), and the equivalence (i) ↔ (ii). -/
theorem prp_isometry {P : Measure Ω} (φ : E ≃ₗᵢ[ℝ] F) {Eset : Set (Ω → E)}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} (hEset : IsAffineInvariant Eset)
    (hInt : ∀ X ∈ Eset, Integrable X P)
    (hS1 : IsScatterOperator P Eset S₁) (hS2 : IsScatterOperator P Eset S₂) :
    (IsAffineInvariant (pushforwardSet φ Eset) ∧
      ∀ Y ∈ pushforwardSet φ Eset, Integrable Y P) ∧
    (IsScatterOperator P (pushforwardSet φ Eset) (pushforwardScatter φ S₁) ∧
      IsScatterOperator P (pushforwardSet φ Eset) (pushforwardScatter φ S₂)) ∧
    (∀ X ∈ Eset, ∀ {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ),
      IsICSSolution S₁ S₂ X H Λ ↔
        IsICSSolution (pushforwardScatter φ S₁) (pushforwardScatter φ S₂) (fun ω ↦ φ (X ω))
          (H.map φ.toLinearEquiv) Λ) :=
  ⟨⟨isAffineInvariant_pushforwardSet φ hEset, forall_integrable_pushforwardSet φ hInt⟩,
   ⟨isScatterOperator_pushforwardScatter φ (fun X hX ↦ (hInt X hX).aemeasurable) hS1,
     isScatterOperator_pushforwardScatter φ (fun X hX ↦ (hInt X hX).aemeasurable) hS2⟩,
   fun X _ _ H Λ ↦ isICSSolution_pushforward_iff φ S₁ S₂ X H Λ⟩

end Scatter

end IsometryPushforward

/-! ### 2. Metric-Change Transport and Equivalence with `S₁[X]⁻¹ ∘ S₂[X]` -/

section MetricChangeWhitening

section Bilin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bounded bilinear form `bilinOfCLM T u v = ⟪T u, v⟫` associated with an operator
`T : E →L[ℝ] E`. -/
noncomputable def bilinOfCLM (T : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp T

theorem bilinOfCLM_def (T : E →L[ℝ] E) :
    bilinOfCLM T = (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp T := (rfl)

@[simp, grind =]
theorem bilinOfCLM_apply (T : E →L[ℝ] E) (u v : E) :
    bilinOfCLM T u v = ⟪T u, v⟫_ℝ := (rfl)

@[simp, grind =]
theorem continuousLinearMapOfBilin_bilinOfCLM [CompleteSpace E] (T : E →L[ℝ] E) :
    InnerProductSpace.continuousLinearMapOfBilin (bilinOfCLM T) = T := by
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply, bilinOfCLM_apply]

/-- A positive invertible continuous linear operator is strictly positive. -/
theorem isStrictlyPositive_of_isPositive_of_isUnit {T : E →L[ℝ] E}
    (hPos : T.IsPositive) (hUnit : IsUnit T) : IsStrictlyPositive T :=
  hUnit.isStrictlyPositive (ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos)

/-- The Riesz operator of `bilinOfCLM T` is strictly positive whenever `T` is positive and
invertible. -/
theorem isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM [CompleteSpace E]
    {T : E →L[ℝ] E} (hPos : T.IsPositive) (hUnit : IsUnit T) :
    IsStrictlyPositive (InnerProductSpace.continuousLinearMapOfBilin (bilinOfCLM T)) := by
  rw [continuousLinearMapOfBilin_bilinOfCLM]
  exact isStrictlyPositive_of_isPositive_of_isUnit hPos hUnit

end Bilin

section Whitened

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The whitened operator `S₁[X]^{-1/2} ∘L S₂[X] ∘L S₁[X]^{-1/2}`, constructed via TauCeti's
metric-change transport `(bilinOfCLM S₁X).metricChangeTransport`. -/
noncomputable def whitenedOp (S₁X S₂X : E →L[ℝ] E) : E →L[ℝ] E :=
  (bilinOfCLM S₁X).metricChangeTransport ∘L S₂X ∘L (bilinOfCLM S₁X).metricChangeTransport

theorem whitenedOp_def (S₁X S₂X : E →L[ℝ] E) :
    whitenedOp S₁X S₂X =
      (bilinOfCLM S₁X).metricChangeTransport ∘L S₂X ∘L
        (bilinOfCLM S₁X).metricChangeTransport := (rfl)

@[simp, grind =]
theorem whitenedOp_apply (S₁X S₂X : E →L[ℝ] E) (x : E) :
    whitenedOp S₁X S₂X x =
      (bilinOfCLM S₁X).metricChangeTransport
        (S₂X ((bilinOfCLM S₁X).metricChangeTransport x)) := (rfl)

private theorem metricChangeTransport_bilinOfCLM_isStrictlyPositive {S₁X : E →L[ℝ] E}
    (hPos1 : S₁X.IsPositive) (hUnit1 : IsUnit S₁X) :
    IsStrictlyPositive (bilinOfCLM S₁X).metricChangeTransport :=
  ContinuousLinearMap.isStrictlyPositive_metricChangeTransport
    (isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM hPos1 hUnit1)

private theorem metricChangeTransport_bilinOfCLM_adjoint {S₁X : E →L[ℝ] E}
    (hPos1 : S₁X.IsPositive) (hUnit1 : IsUnit S₁X) :
    (bilinOfCLM S₁X).metricChangeTransport.adjoint =
      (bilinOfCLM S₁X).metricChangeTransport :=
  (metricChangeTransport_bilinOfCLM_isStrictlyPositive hPos1 hUnit1).isSelfAdjoint.adjoint_eq

/-- Squaring the metric-change transport `S₁[X]^{-1/2}` yields `S₁[X]⁻¹`. -/
theorem metricChangeTransport_bilinOfCLM_comp_self {S₁X : E →L[ℝ] E}
    (hPos1 : S₁X.IsPositive) (hUnit1 : IsUnit S₁X) :
    (bilinOfCLM S₁X).metricChangeTransport ∘L (bilinOfCLM S₁X).metricChangeTransport =
      ((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) := by
  have hH := isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM hPos1 hUnit1
  set B := (bilinOfCLM S₁X).metricChangeTransport
  have hsqrtB : CFC.sqrt S₁X * B = 1 := by
    have h1 := ContinuousLinearMap.sqrt_mul_metricChangeTransport hH
    rwa [continuousLinearMapOfBilin_bilinOfCLM] at h1
  have hBsqrt : B * CFC.sqrt S₁X = 1 := by
    have h1 := ContinuousLinearMap.metricChangeTransport_mul_sqrt hH
    rwa [continuousLinearMapOfBilin_bilinOfCLM] at h1
  have hsq : CFC.sqrt S₁X * CFC.sqrt S₁X = S₁X :=
    CFC.sqrt_mul_sqrt_self S₁X (ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos1)
  have hBB_S1 : (B * B) * S₁X = 1 := by
    calc (B * B) * S₁X = (B * B) * (CFC.sqrt S₁X * CFC.sqrt S₁X) := by rw [hsq]
      _ = B * ((B * CFC.sqrt S₁X) * CFC.sqrt S₁X) := by simp only [mul_assoc]
      _ = B * CFC.sqrt S₁X := by
        conv_lhs => rw [hBsqrt, one_mul]
      _ = 1 := hBsqrt
  change B * B = ((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
  have hS1_inv : S₁X * ((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = 1 := by
    change ((hUnit1.unit : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) *
        ((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc B * B = (B * B) * (S₁X * ((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)) := by
        rw [hS1_inv, mul_one]
    _ = ((B * B) * S₁X) * ((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) := by
        simp only [mul_assoc]
    _ = ((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) := by rw [hBB_S1, one_mul]

/-- If `S₂[X]` is symmetric and `S₁[X]` is positive and invertible, then `whitenedOp S₁X S₂X` is
symmetric. -/
theorem whitenedOp_isSymmetric {S₁X S₂X : E →L[ℝ] E} (hPos1 : S₁X.IsPositive)
    (hUnit1 : IsUnit S₁X) (hSymm2 : (S₂X : E →ₗ[ℝ] E).IsSymmetric) :
    (whitenedOp S₁X S₂X : E →ₗ[ℝ] E).IsSymmetric := by
  set B := (bilinOfCLM S₁X).metricChangeTransport
  have hBadj : B.adjoint = B := metricChangeTransport_bilinOfCLM_adjoint hPos1 hUnit1
  intro u v
  change ⟪B (S₂X (B u)), v⟫_ℝ = ⟪u, B (S₂X (B v))⟫_ℝ
  have hBsymm : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ := fun x y ↦ by
    calc ⟪B x, y⟫_ℝ = ⟪x, B.adjoint y⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right B x y).symm
      _ = ⟪x, B y⟫_ℝ := by rw [hBadj]
  calc ⟪B (S₂X (B u)), v⟫_ℝ = ⟪S₂X (B u), B v⟫_ℝ := hBsymm _ _
    _ = ⟪B u, S₂X (B v)⟫_ℝ := hSymm2 (B u) (B v)
    _ = ⟪u, B (S₂X (B v))⟫_ℝ := hBsymm u (S₂X (B v))

/-- If `S₂[X]` is positive and `S₁[X]` is positive and invertible, then `whitenedOp S₁X S₂X` is
positive. -/
theorem whitenedOp_isPositive {S₁X S₂X : E →L[ℝ] E} (hPos1 : S₁X.IsPositive)
    (hUnit1 : IsUnit S₁X) (hPos2 : S₂X.IsPositive) :
    (whitenedOp S₁X S₂X).IsPositive := by
  have hBadj := metricChangeTransport_bilinOfCLM_adjoint hPos1 hUnit1
  have heq : whitenedOp S₁X S₂X =
      (bilinOfCLM S₁X).metricChangeTransport ∘L S₂X ∘L
        (bilinOfCLM S₁X).metricChangeTransport.adjoint := by
    rw [whitenedOp_def, hBadj]
  rw [heq]
  exact hPos2.conj_adjoint (bilinOfCLM S₁X).metricChangeTransport

/-- If `S₂[X]` is also invertible, then `whitenedOp S₁X S₂X` is strictly positive. -/
theorem whitenedOp_isStrictlyPositive {S₁X S₂X : E →L[ℝ] E} (hPos1 : S₁X.IsPositive)
    (hUnit1 : IsUnit S₁X) (hPos2 : S₂X.IsPositive) (hUnit2 : IsUnit S₂X) :
    IsStrictlyPositive (whitenedOp S₁X S₂X) := by
  have hBunit : IsUnit (bilinOfCLM S₁X).metricChangeTransport :=
    (metricChangeTransport_bilinOfCLM_isStrictlyPositive hPos1 hUnit1).isUnit
  have hWunit : IsUnit (whitenedOp S₁X S₂X) :=
    (hBunit.mul hUnit2).mul hBunit
  exact isStrictlyPositive_of_isPositive_of_isUnit (whitenedOp_isPositive hPos1 hUnit1 hPos2) hWunit

/-- Equivalent whitened spectral formulation of `ICS(X, S₁, S₂)`: `(H, Λ)` solves
`ICS(X, S₁, S₂)` iff `Λ` is antitone, `(S₁[X]^{1/2} (H j))` is orthonormal, and each
`S₁[X]^{1/2} (H j)` is an eigenvector of `whitenedOp (S₁ X) (S₂ X)` with eigenvalue `Λ j`. -/
theorem isICSSolution_iff_orthonormal_eigenvector_whitened {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E} {H : Module.Basis (Fin p) ℝ E}
    {Λ : Fin p → ℝ} (hPos1 : (S₁ X).IsPositive) (hUnit1 : IsUnit (S₁ X)) :
    IsICSSolution S₁ S₂ X H Λ ↔
      Antitone Λ ∧
      Orthonormal ℝ (fun j ↦ CFC.sqrt (S₁ X) (H j)) ∧
      ∀ j : Fin p, whitenedOp (S₁ X) (S₂ X) (CFC.sqrt (S₁ X) (H j)) =
        Λ j • CFC.sqrt (S₁ X) (H j) := by
  have hH := isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM hPos1 hUnit1
  let e : E ≃L[ℝ] E := (bilinOfCLM (S₁ X)).metricChangeEquiv hH
  let B_u : Module.Basis (Fin p) ℝ E := H.map e.symm.toLinearEquiv
  have hu : ∀ j : Fin p, B_u j = CFC.sqrt (S₁ X) (H j) := fun j ↦ by
    simp [B_u, e]
  have hS1_inner : ∀ j j' : Fin p,
      ⟪S₁ X (H j), H j'⟫_ℝ = ⟪CFC.sqrt (S₁ X) (H j), CFC.sqrt (S₁ X) (H j')⟫_ℝ := by
    intro j j'
    have h := ContinuousLinearMap.inner_sqrt_apply_sqrt_apply hH.nonneg (H j) (H j')
    simpa [continuousLinearMapOfBilin_bilinOfCLM, bilinOfCLM_apply] using h.symm
  have hS2_inner : ∀ j j' : Fin p,
      ⟪whitenedOp (S₁ X) (S₂ X) (CFC.sqrt (S₁ X) (H j)), CFC.sqrt (S₁ X) (H j')⟫_ℝ =
        ⟪S₂ X (H j), H j'⟫_ℝ := by
    intro j j'
    have h1 : (bilinOfCLM (S₁ X)).metricChangeTransport (CFC.sqrt (S₁ X) (H j)) = H j := by
      simpa [continuousLinearMapOfBilin_bilinOfCLM] using
        ContinuousLinearMap.metricChangeTransport_apply_sqrt_apply hH (H j)
    have h2 : (bilinOfCLM (S₁ X)).metricChangeTransport (CFC.sqrt (S₁ X) (H j')) = H j' := by
      simpa [continuousLinearMapOfBilin_bilinOfCLM] using
        ContinuousLinearMap.metricChangeTransport_apply_sqrt_apply hH (H j')
    have hBadj := metricChangeTransport_bilinOfCLM_adjoint hPos1 hUnit1
    rw [whitenedOp_apply, h1, ← ContinuousLinearMap.adjoint_inner_right, hBadj, h2]
  rw [isICSSolution_iff]
  refine and_congr_right fun _ ↦ ?_
  have hOrtho_iff :
      (∀ j j' : Fin p, ⟪S₁ X (H j), H j'⟫_ℝ = if j = j' then 1 else 0) ↔
        Orthonormal ℝ (fun j ↦ CFC.sqrt (S₁ X) (H j)) := by
    rw [orthonormal_iff_ite]
    refine forall₂_congr fun j j' ↦ by rw [hS1_inner j j']
  constructor
  · rintro ⟨h1, h2⟩
    have ho : Orthonormal ℝ (fun j ↦ CFC.sqrt (S₁ X) (H j)) := hOrtho_iff.mp h1
    refine ⟨ho, fun j ↦ ?_⟩
    refine ext_inner_right_basis B_u fun j' ↦ ?_
    rw [hu j', hS2_inner j j', h2 j j', real_inner_smul_left,
      ← hS1_inner j j', h1 j j', mul_ite, mul_one, mul_zero]
  · rintro ⟨ho, heig⟩
    refine ⟨hOrtho_iff.mpr ho, fun j j' ↦ ?_⟩
    rw [← hS2_inner j j', heig j, real_inner_smul_left, (orthonormal_iff_ite.mp ho) j j',
      mul_ite, mul_one, mul_zero]

end Whitened

section InvComp

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Generalized eigenvalue reformulation (`index.tex:1804-1810`): `(H, Λ)` solves
`ICS(X, S₁, S₂)` iff `Λ` is antitone, `⟪S₁[X] H_j, H_{j'}⟫ = δ_{jj'}`, and
`(S₁[X]⁻¹ ∘ S₂[X]) (H_j) = Λ_j • H_j`. -/
theorem isICSSolution_iff_inv_comp_eigenvector {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E} {H : Module.Basis (Fin p) ℝ E}
    {Λ : Fin p → ℝ} (hUnit1 : IsUnit (S₁ X)) :
    IsICSSolution S₁ S₂ X H Λ ↔
      Antitone Λ ∧
      (∀ j j' : Fin p, ⟪S₁ X (H j), H j'⟫_ℝ = if j = j' then 1 else 0) ∧
      ∀ j : Fin p, (((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ∘L (S₂ X)) (H j) =
        Λ j • H j := by
  rw [isICSSolution_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j ↦ ?_⟩
    have hS2 : S₂ X (H j) = Λ j • S₁ X (H j) := by
      refine ext_inner_right_basis H fun j' ↦ ?_
      rw [h2 j j', real_inner_smul_left, h1 j j', mul_ite, mul_one, mul_zero]
    rw [ContinuousLinearMap.comp_apply, hS2, map_smul]
    congr 1
    change (((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) * (hUnit1.unit : (E →L[ℝ] E)ˣ) :
      (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (H j) = H j
    rw [inv_mul_cancel, Units.val_one, one_apply_eq_self]
  · rintro ⟨h1, heig⟩
    refine ⟨h1, fun j j' ↦ ?_⟩
    have hS2 : S₂ X (H j) = Λ j • S₁ X (H j) := by
      have hj := congrArg (S₁ X) (heig j)
      rw [ContinuousLinearMap.comp_apply] at hj
      have hL : S₁ X (((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (S₂ X (H j))) =
          S₂ X (H j) := by
        change (((hUnit1.unit : (E →L[ℝ] E)ˣ) * (hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) :
          (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (S₂ X (H j)) = S₂ X (H j)
        rw [mul_inv_cancel, Units.val_one, one_apply_eq_self]
      rw [hL, map_smul] at hj
      exact hj
    rw [hS2, real_inner_smul_left, h1 j j', mul_ite, mul_one, mul_zero]

end InvComp

end MetricChangeWhitening

/-! ### 3. Existence, Positivity, Spectral Uniqueness, and Reconstruction (`prp-existence`) -/

section Existence

section Core

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any ICS solution for a positive second scatter operator has non-negative eigenvalues. -/
theorem isICSSolution_eigenvalue_nonneg {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ} (hICS : IsICSSolution S₁ S₂ X H Λ)
    (hPos2 : (S₂ X).IsPositive) (j : Fin p) : 0 ≤ Λ j := by
  have h := hICS.inner_right j j
  simp only [↓reduceIte] at h
  rw [← h]
  exact hPos2.inner_nonneg_left (H j)

/-- Any ICS solution for a positive invertible second scatter operator has strictly positive
eigenvalues. -/
theorem isICSSolution_eigenvalue_pos_of_isUnit [CompleteSpace E] {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E} {H : Module.Basis (Fin p) ℝ E}
    {Λ : Fin p → ℝ} (hICS : IsICSSolution S₁ S₂ X H Λ)
    (hPos2 : (S₂ X).IsPositive) (hUnit2 : IsUnit (S₂ X)) (j : Fin p) : 0 < Λ j := by
  have hnn : 0 ≤ Λ j := isICSSolution_eigenvalue_nonneg hICS hPos2 j
  refine lt_of_le_of_ne hnn ?_
  intro h0
  have hinner : ⟪S₂ X (H j), H j⟫_ℝ = 0 := by
    have h := hICS.inner_right j j
    simp only [↓reduceIte, ← h0] at h
    exact h
  have hS2_nn : (0 : E →L[ℝ] E) ≤ S₂ X := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos2
  have hsqrt : CFC.sqrt (S₂ X) (H j) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ),
      ContinuousLinearMap.inner_sqrt_apply_sqrt_apply_eq_inner hS2_nn, hinner]
  have hS2Hj : S₂ X (H j) = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self (S₂ X) hS2_nn, mul_apply_eq_comp, hsqrt, map_zero]
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hUnit2).1
  exact H.ne_zero j (hinj (hS2Hj.trans (map_zero (S₂ X)).symm))

end Core

section FiniteDim

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Repaired `\label{prp-existence}`**: whenever `S₁[X]` is positive and invertible and
`S₂[X]` is positive, there exists an ICS solution `(H, Λ)` with `0 ≤ Λ j`. -/
theorem prp_existence {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    (hp : Module.finrank ℝ E = p) (hPos1 : (S₁ X).IsPositive) (hUnit1 : IsUnit (S₁ X))
    (hPos2 : (S₂ X).IsPositive) :
    ∃ (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ),
      IsICSSolution S₁ S₂ X H Λ ∧ ∀ j : Fin p, 0 ≤ Λ j := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hWPos : (whitenedOp (S₁ X) (S₂ X)).IsPositive :=
    whitenedOp_isPositive hPos1 hUnit1 hPos2
  have hWSymm : (whitenedOp (S₁ X) (S₂ X) : E →ₗ[ℝ] E).IsSymmetric := hWPos.isSymmetric
  let U : OrthonormalBasis (Fin p) ℝ E := hWSymm.eigenvectorBasis hp
  let Λ : Fin p → ℝ := hWSymm.eigenvalues hp
  have hH := isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM hPos1 hUnit1
  let e : E ≃L[ℝ] E := (bilinOfCLM (S₁ X)).metricChangeEquiv hH
  let H : Module.Basis (Fin p) ℝ E := U.toBasis.map e.toLinearEquiv
  have hsqrtH : ∀ j : Fin p, CFC.sqrt (S₁ X) (H j) = U j := fun j ↦ by
    dsimp [H, e]
    rw [ContinuousLinearMap.metricChangeEquiv_apply]
    simpa [continuousLinearMapOfBilin_bilinOfCLM] using
      ContinuousLinearMap.sqrt_apply_metricChangeTransport_apply hH (U j)
  have hICS : IsICSSolution S₁ S₂ X H Λ := by
    rw [isICSSolution_iff_orthonormal_eigenvector_whitened hPos1 hUnit1]
    refine ⟨hWSymm.eigenvalues_antitone hp, ?_, fun j ↦ ?_⟩
    · simp [hsqrtH, U.orthonormal]
    · rw [hsqrtH]
      exact hWSymm.apply_eigenvectorBasis hp j
  refine ⟨H, Λ, hICS, fun j ↦ ?_⟩
  have hWPosL : (whitenedOp (S₁ X) (S₂ X) : E →ₗ[ℝ] E).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr hWPos
  exact hWPosL.nonneg_eigenvalues hp j

/-- Strict positivity of ICS eigenvalues (`index.tex:1821-1822`) under `IsUnit (S₂ X)`. -/
theorem prp_existence_pos_of_isUnit {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    (hp : Module.finrank ℝ E = p) (hPos1 : (S₁ X).IsPositive) (hUnit1 : IsUnit (S₁ X))
    (hPos2 : (S₂ X).IsPositive) (hUnit2 : IsUnit (S₂ X)) :
    ∃ (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ),
      IsICSSolution S₁ S₂ X H Λ ∧ ∀ j : Fin p, 0 < Λ j := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨H, Λ, hICS, _⟩ := prp_existence hp hPos1 hUnit1 hPos2
  exact ⟨H, Λ, hICS, isICSSolution_eigenvalue_pos_of_isUnit hICS hPos2 hUnit2⟩

/-- Any ICS spectrum `Λ` agrees with the sorted eigenvalues of `whitenedOp (S₁ X) (S₂ X)`. -/
theorem prp_existence_eigenvalues_eq {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E} {H : Module.Basis (Fin p) ℝ E}
    {Λ : Fin p → ℝ} (hp : Module.finrank ℝ E = p) (hPos1 : (S₁ X).IsPositive)
    (hSymm2 : (S₂ X : E →ₗ[ℝ] E).IsSymmetric) (hICS : IsICSSolution S₁ S₂ X H Λ) :
    Λ = (whitenedOp_isSymmetric hPos1 (isUnit_of_isICSSolution hICS) hSymm2).eigenvalues hp := by
  have hUnit1 : IsUnit (S₁ X) := isUnit_of_isICSSolution hICS
  have hWSymm := whitenedOp_isSymmetric hPos1 hUnit1 hSymm2
  have hWchar := (isICSSolution_iff_orthonormal_eigenvector_whitened hPos1 hUnit1).mp hICS
  have hH := isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM hPos1 hUnit1
  let e : E ≃L[ℝ] E := (bilinOfCLM (S₁ X)).metricChangeEquiv hH
  let B_u : Module.Basis (Fin p) ℝ E := H.map e.symm.toLinearEquiv
  have hBu_diag :
      LinearMap.toMatrix B_u B_u (whitenedOp (S₁ X) (S₂ X) : E →ₗ[ℝ] E) = Matrix.diagonal Λ := by
    ext i j
    have happly : (whitenedOp (S₁ X) (S₂ X) : E →ₗ[ℝ] E) (B_u j) = Λ j • B_u j := by
      simpa [B_u, e] using hWchar.2.2 j
    rw [LinearMap.toMatrix_apply, happly, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hcp : (whitenedOp (S₁ X) (S₂ X) : E →ₗ[ℝ] E).charpoly =
      ∏ i : Fin p, (Polynomial.X - Polynomial.C (Λ i)) := by
    rw [← LinearMap.charpoly_toMatrix _ B_u, hBu_diag, Matrix.charpoly_diagonal]
  have hroots :
      (whitenedOp (S₁ X) (S₂ X) : E →ₗ[ℝ] E).charpoly.roots =
        Multiset.map Λ Finset.univ.val := by
    have hnz : (∏ i ∈ (Finset.univ : Finset (Fin p)),
        (Polynomial.X - Polynomial.C (Λ i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (Λ i)
    rw [hcp, Polynomial.roots_prod _ _ hnz]
    simp
  have hsort :
      ((whitenedOp (S₁ X) (S₂ X) : E →ₗ[ℝ] E).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn Λ := by
    have hre : (RCLike.re ∘ Λ) = Λ := by ext i; exact RCLike.re_to_real
    rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, hre, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by
      simp only [decide_eq_true_eq]
      exact List.sortedGE_iff_pairwise.mp hWchar.1.sortedGE_ofFn)
  rw [← List.ofFn_inj, ← hsort, hWSymm.sort_roots_charpoly_eq_eigenvalues hp]

/-- **Uniqueness of the ICS spectrum**: any two solutions `(H, Λ)` and
`(H', Λ')` of `ICS(X, S₁, S₂)` have the same spectrum `Λ = Λ'`. -/
theorem prp_existence_spectrum_unique {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H H' : Module.Basis (Fin p) ℝ E} {Λ Λ' : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) (hICS' : IsICSSolution S₁ S₂ X H' Λ') : Λ = Λ' := by
  have hUnit1 : IsUnit (S₁ X) := isUnit_of_isICSSolution hICS
  let T : E →ₗ[ℝ] E := ((((hUnit1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ∘L (S₂ X)) : E →L[ℝ] E)
  have heig : ∀ j : Fin p, T (H j) = Λ j • H j :=
    ((isICSSolution_iff_inv_comp_eigenvector hUnit1).mp hICS).2.2
  have heig' : ∀ j : Fin p, T (H' j) = Λ' j • H' j :=
    ((isICSSolution_iff_inv_comp_eigenvector hUnit1).mp hICS').2.2
  have hmat : LinearMap.toMatrix H H T = Matrix.diagonal Λ := by
    ext i j
    rw [LinearMap.toMatrix_apply, heig j, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hmat' : LinearMap.toMatrix H' H' T = Matrix.diagonal Λ' := by
    ext i j
    rw [LinearMap.toMatrix_apply, heig' j, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hprod :
      (∏ i : Fin p, (Polynomial.X - Polynomial.C (Λ i))) =
        ∏ i : Fin p, (Polynomial.X - Polynomial.C (Λ' i)) := by
    rw [← Matrix.charpoly_diagonal Λ, ← hmat, LinearMap.charpoly_toMatrix T H,
      ← LinearMap.charpoly_toMatrix T H', hmat', Matrix.charpoly_diagonal Λ']
  have hroots : Multiset.map Λ Finset.univ.val = Multiset.map Λ' Finset.univ.val := by
    have h := congrArg Polynomial.roots hprod
    have hnz1 : (∏ i ∈ (Finset.univ : Finset (Fin p)),
        (Polynomial.X - Polynomial.C (Λ i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (Λ i)
    have hnz2 : (∏ i ∈ (Finset.univ : Finset (Fin p)),
        (Polynomial.X - Polynomial.C (Λ' i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (Λ' i)
    rw [Polynomial.roots_prod _ _ hnz1, Polynomial.roots_prod _ _ hnz2] at h
    simpa using h
  have hsort : List.ofFn Λ = List.ofFn Λ' := by
    have h := congrArg (fun m : Multiset ℝ ↦ m.sort (· ≥ ·)) hroots
    have hL : (Multiset.map Λ Finset.univ.val).sort (· ≥ ·) = List.ofFn Λ := by
      rw [Fin.univ_val_map, Multiset.coe_sort]
      exact List.mergeSort_of_pairwise (by
        simp only [decide_eq_true_eq]
        exact List.sortedGE_iff_pairwise.mp hICS.antitone.sortedGE_ofFn)
    have hR : (Multiset.map Λ' Finset.univ.val).sort (· ≥ ·) = List.ofFn Λ' := by
      rw [Fin.univ_val_map, Multiset.coe_sort]
      exact List.mergeSort_of_pairwise (by
        simp only [decide_eq_true_eq]
        exact List.sortedGE_iff_pairwise.mp hICS'.antitone.sortedGE_ofFn)
    rwa [hL, hR] at h
  exact List.ofFn_inj.mp hsort

/-- Scatter-operator version of `\label{prp-existence}`. -/
theorem prp_existence_of_scatter [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Eset : Set (Ω → E)} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)}
    (hS1 : IsScatterOperator P Eset S₁) (hS2 : IsScatterOperator P Eset S₂)
    {X : Ω → E} (hX : X ∈ Eset) (hUnit1 : IsUnit (S₁ X))
    {p : ℕ} (hp : Module.finrank ℝ E = p) :
    ∃ (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ),
      IsICSSolution S₁ S₂ X H Λ ∧ ∀ j : Fin p, 0 ≤ Λ j :=
  prp_existence hp (hS1.isPositive hX) hUnit1 (hS2.isPositive hX)

/-- Scatter-operator version of `\label{prp-reconstruction}` (`index.tex:1857-1872`). -/
theorem prp_reconstruction_of_scatter [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Eset : Set (Ω → E)} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)}
    (hS1 : IsScatterOperator P Eset S₁) {X : Ω → E} (hX : X ∈ Eset)
    {p : ℕ} {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) (ω : Ω) :
    X ω = (∫ t, X t ∂P) +
      ∑ j : Fin p, invariantCoord P X H j ω •
        dualEigenbasis (S₁ X) (isUnit_of_isICSSolution hICS) H j :=
  prp_reconstruction P (hS1.isPositive hX).isSymmetric hICS (isUnit_of_isICSSolution hICS) ω

end FiniteDim

end Existence

/-! ### 4. Courant-Fischer Variational Principle (`eq-Courant`) -/

section CourantFischer

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem inner_S1_basis_eq_repr {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)}
    {X : Ω → E} {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) (h : E) (k : Fin p) :
    ⟪S₁ X h, H k⟫_ℝ = H.repr h k := by
  conv_lhs => rw [← H.sum_repr h, map_sum]
  simp only [map_smul, sum_inner, real_inner_smul_left]
  refine (Finset.sum_eq_single k ?_ (by simp)).trans ?_
  · intro i _ hik
    rw [hICS.inner_left i k, ite_eq_right hik, mul_zero]
  · rw [hICS.inner_left k k, ite_eq_left rfl, mul_one]

private theorem inner_S1_self_eq_sum_sq {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)}
    {X : Ω → E} {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) (h : E) :
    ⟪S₁ X h, h⟫_ℝ = ∑ i : Fin p, (H.repr h i) ^ 2 := by
  conv_lhs => rw [← H.sum_repr h, map_sum]
  simp only [map_smul, sum_inner, real_inner_smul_left, inner_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_eq_single i ?_ (by simp)).trans ?_
  · intro k _ hki
    rw [hICS.inner_left k i, ite_eq_right hki, mul_zero, mul_zero]
  · rw [hICS.inner_left i i, ite_eq_left rfl, mul_one, sq]

private theorem inner_S2_self_eq_sum_sq_mul {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)}
    {X : Ω → E} {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) (h : E) :
    ⟪S₂ X h, h⟫_ℝ = ∑ i : Fin p, (H.repr h i) ^ 2 * Λ i := by
  conv_lhs => rw [← H.sum_repr h, map_sum]
  simp only [map_smul, sum_inner, real_inner_smul_left, inner_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_eq_single i ?_ (by simp)).trans ?_
  · intro k _ hki
    rw [hICS.inner_right k i, ite_eq_right hki, mul_zero, mul_zero]
  · rw [hICS.inner_right i i, ite_eq_left rfl]
    ring

/-- For any ICS solution `(H, Λ)` and any nonzero `h : E`, `⟪S₁[X] h, h⟫ > 0`. -/
theorem inner_S1_self_pos_of_isICSSolution {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)}
    {X : Ω → E} {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) {h : E} (hh : h ≠ 0) :
    0 < ⟪S₁ X h, h⟫_ℝ := by
  rw [inner_S1_self_eq_sum_sq hICS]
  by_contra hle
  push Not at hle
  have hsum0 : ∑ i : Fin p, (H.repr h i) ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hzero : ∀ i ∈ Finset.univ, (H.repr h i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum0
  apply hh
  rw [← H.sum_repr h]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hci : H.repr h i = 0 := sq_eq_zero_iff.mp (hzero i hi)
  rw [hci, zero_smul]

/-- **Courant-Fischer upper bound**: if `(H, Λ)` solves `ICS(X, S₁, S₂)`,
then for every `j : Fin p` and every nonzero `h : E` orthogonal in `⟪S₁[X] ·, ·⟫` to `H j'` for
all `j' < j`, the generalized Rayleigh quotient satisfies `⟪S₂[X] h, h⟫ / ⟪S₁[X] h, h⟫ ≤ Λ j`. -/
theorem rayleigh_ics_le_of_ortho {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) (j : Fin p) {h : E} (hh : h ≠ 0)
    (hortho : ∀ j' < j, ⟪S₁ X h, H j'⟫_ℝ = 0) :
    ⟪S₂ X h, h⟫_ℝ / ⟪S₁ X h, h⟫_ℝ ≤ Λ j := by
  have hden : 0 < ⟪S₁ X h, h⟫_ℝ := inner_S1_self_pos_of_isICSSolution hICS hh
  rw [div_le_iff₀ hden, inner_S2_self_eq_sum_sq_mul hICS, inner_S1_self_eq_sum_sq hICS,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hij : i < j
  · have hci : H.repr h i = 0 := by
      rw [← inner_S1_basis_eq_repr hICS h i]
      exact hortho i hij
    simp [hci]
  · have hji : j ≤ i := le_of_not_gt hij
    rw [mul_comm (Λ j)]
    exact mul_le_mul_of_nonneg_left (hICS.antitone hji) (sq_nonneg _)

/-- Attainment of the generalized Rayleigh quotient at the `j`-th ICS eigenobject `H j`. -/
theorem rayleigh_ics_basis {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) (j : Fin p) :
    ⟪S₂ X (H j), H j⟫_ℝ / ⟪S₁ X (H j), H j⟫_ℝ = Λ j := by
  rw [hICS.inner_right j j, hICS.inner_left j j]
  simp

/-- **Courant-Fischer variational principle**: `Λ j` is the maximum of the
generalized Rayleigh quotient `⟪S₂[X] h, h⟫ / ⟪S₁[X] h, h⟫` over nonzero vectors `h` satisfying
`⟪S₁[X] h, H j'⟫ = 0` for all `j' < j`. -/
theorem isGreatest_rayleigh_ics {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) (j : Fin p) :
    IsGreatest
      {r : ℝ | ∃ h : E, h ≠ 0 ∧ (∀ j' < j, ⟪S₁ X h, H j'⟫_ℝ = 0) ∧
        r = ⟪S₂ X h, h⟫_ℝ / ⟪S₁ X h, h⟫_ℝ}
      (Λ j) := by
  refine ⟨⟨H j, H.ne_zero j, fun j' hj' ↦ ?_, (rayleigh_ics_basis hICS j).symm⟩, ?_⟩
  · rw [hICS.inner_left j j', ite_eq_right (ne_of_gt hj')]
  · rintro r ⟨h, hh, hortho, rfl⟩
    exact rayleigh_ics_le_of_ortho hICS j hh hortho

end CourantFischer

end Papers.arxiv_2505_19403
