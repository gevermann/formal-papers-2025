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

public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Scatter Operators, Covariance, Coordinate-Free ICS, and Reconstruction

Formalizes the foundational definitions and reconstruction results for coordinate-free
invariant coordinate selection (ICS) in real Hilbert and Euclidean spaces (`arXiv:2505.19403v1`,
Section 2.1 and Appendix):

1. **Affine-invariant sets and scatter operators** (`IsAffineInvariant`, `IsScatterOperator`).
2. **Centered covariance operator** (`covOp`), constructed via
   `ProbabilityTheory.centeredCovarianceOperator`, with its inner-product formula, distribution
   invariance, and affine equivariance (`covOp_affine`, `covOp_isScatterOperator`).
3. **Coordinate-free ICS and invariant coordinates** (`IsICSSolution`, `invariantCoordAt`,
   `invariantCoord`), together with the multivariate matrix identification on
   `EuclideanSpace ℝ (Fin p)`.
4. **Dual eigenbasis and reconstruction formula** (`dualEigenbasis`, `prp_reconstruction_pointwise`,
   `prp_reconstruction`).

## Main declarations

- `Papers.arxiv_2505_19403.IsAffineInvariant`
- `Papers.arxiv_2505_19403.IsScatterOperator`
- `Papers.arxiv_2505_19403.covOp`
- `Papers.arxiv_2505_19403.covOp_affine`
- `Papers.arxiv_2505_19403.covOp_isScatterOperator`
- `Papers.arxiv_2505_19403.IsICSSolution`
- `Papers.arxiv_2505_19403.invariantCoordAt`
- `Papers.arxiv_2505_19403.invariantCoord`
- `Papers.arxiv_2505_19403.isICSSolution_euclidean_iff_matrix`
- `Papers.arxiv_2505_19403.dualEigenbasis`
- `Papers.arxiv_2505_19403.prp_reconstruction`

## Source correspondence

- `\label{def-scatter}`, `\label{eq-cov}`
  (`index.tex:1764-1795`): `IsAffineInvariant`, `IsScatterOperator`, `covOp`, `covOp_affine`,
  `covOp_isScatterOperator`.
- `\label{def-ics}`, `\label{eq-ic}` (`index.tex:435-462`):
  `IsICSSolution`, `invariantCoord`, `invariantCoordAt`.
- Multivariate remark (`index.tex:469-476`): `isICSSolution_euclidean_iff_matrix`.
- `\label{prp-reconstruction}` (`index.tex:1851-1872, 2102-2115`): `dualEigenbasis`,
  `dualEigenbasis_unique`, `prp_reconstruction_pointwise`, `prp_reconstruction`.

## Formalization Notes

None in this module (the eigenvalue-positivity discrepancy in `\label{prp-existence}` is
formalized in `Spectral.lean` and `Errata.lean`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace InnerProductSpace Matrix

namespace Papers.arxiv_2505_19403

/-! ### 1. Affine-Invariant Sets and Scatter Operators -/

section AffineInvariant

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `Eset` of `E`-valued random objects on `Ω` is **affine invariant** if it is closed
under all invertible continuous affine transformations `X ↦ A ∘ X + const b` for
`A : E ≃L[ℝ] E` and `b : E`. -/
def IsAffineInvariant (Eset : Set (Ω → E)) : Prop :=
  ∀ X ∈ Eset, ∀ (A : E ≃L[ℝ] E) (b : E), (fun ω ↦ A (X ω) + b) ∈ Eset

theorem isAffineInvariant_def (Eset : Set (Ω → E)) :
    IsAffineInvariant Eset ↔
      ∀ X ∈ Eset, ∀ (A : E ≃L[ℝ] E) (b : E), (fun ω ↦ A (X ω) + b) ∈ Eset := Iff.rfl

@[simp, grind =]
theorem isAffineInvariant_iff (Eset : Set (Ω → E)) :
    IsAffineInvariant Eset ↔
      ∀ X ∈ Eset, ∀ (A : E ≃L[ℝ] E) (b : E), (fun ω ↦ A (X ω) + b) ∈ Eset := Iff.rfl

/-- Helper: affine image of a random variable preserves `MemLp X q P`. -/
theorem memLp_affine [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {q : ENNReal}
    {X : Ω → E} (hX : MemLp X q P) (A : E →L[ℝ] E) (b : E) :
    MemLp (fun ω ↦ A (X ω) + b) q P :=
  (A.comp_memLp' hX).add (memLp_const b)

/-- Helper: affine image of an integrable random variable is integrable. -/
theorem integrable_affine [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E}
    (hX : Integrable X P) (A : E →L[ℝ] E) (b : E) :
    Integrable (fun ω ↦ A (X ω) + b) P :=
  (A.integrable_comp hX).add (integrable_const b)

/-- The set `{X | MemLp X q P}` is affine invariant. -/
theorem isAffineInvariant_memLp [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (q : ENNReal) : IsAffineInvariant {X : Ω → E | MemLp X q P} :=
  fun _ hX A b ↦ memLp_affine hX (A : E →L[ℝ] E) b

end AffineInvariant

section ScatterOperators

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E]

/-- An **affine equivariant scatter operator** on an affine-invariant set `Eset` of `E`-valued
random objects on `(Ω, P)` maps each `X ∈ Eset` to a positive symmetric operator `S X`,
is invariant under equality in law (`P.map X = P.map Y`), and satisfies
`S (fun ω ↦ A (X ω) + b) = A ∘L S X ∘L A†`. -/
def IsScatterOperator (P : Measure Ω) (Eset : Set (Ω → E))
    (S : (Ω → E) → (E →L[ℝ] E)) : Prop :=
  (∀ X ∈ Eset, (S X).IsPositive) ∧
  (∀ X ∈ Eset, ∀ Y ∈ Eset, P.map X = P.map Y → S X = S Y) ∧
  (∀ X ∈ Eset, ∀ (A : E ≃L[ℝ] E) (b : E),
    S (fun ω ↦ A (X ω) + b) = (A : E →L[ℝ] E) ∘L S X ∘L (A : E →L[ℝ] E).adjoint)

theorem isScatterOperator_def (P : Measure Ω) (Eset : Set (Ω → E))
    (S : (Ω → E) → (E →L[ℝ] E)) :
    IsScatterOperator P Eset S ↔
      (∀ X ∈ Eset, (S X).IsPositive) ∧
      (∀ X ∈ Eset, ∀ Y ∈ Eset, P.map X = P.map Y → S X = S Y) ∧
      (∀ X ∈ Eset, ∀ (A : E ≃L[ℝ] E) (b : E),
        S (fun ω ↦ A (X ω) + b) = (A : E →L[ℝ] E) ∘L S X ∘L (A : E →L[ℝ] E).adjoint) :=
  Iff.rfl

@[simp, grind =]
theorem isScatterOperator_iff (P : Measure Ω) (Eset : Set (Ω → E))
    (S : (Ω → E) → (E →L[ℝ] E)) :
    IsScatterOperator P Eset S ↔
      (∀ X ∈ Eset, (S X).IsPositive) ∧
      (∀ X ∈ Eset, ∀ Y ∈ Eset, P.map X = P.map Y → S X = S Y) ∧
      (∀ X ∈ Eset, ∀ (A : E ≃L[ℝ] E) (b : E),
        S (fun ω ↦ A (X ω) + b) = (A : E →L[ℝ] E) ∘L S X ∘L (A : E →L[ℝ] E).adjoint) :=
  Iff.rfl

theorem IsScatterOperator.isPositive {P : Measure Ω} {Eset : Set (Ω → E)}
    {S : (Ω → E) → (E →L[ℝ] E)} (hS : IsScatterOperator P Eset S)
    {X : Ω → E} (hX : X ∈ Eset) : (S X).IsPositive :=
  hS.1 X hX

theorem IsScatterOperator.map_eq {P : Measure Ω} {Eset : Set (Ω → E)}
    {S : (Ω → E) → (E →L[ℝ] E)} (hS : IsScatterOperator P Eset S)
    {X Y : Ω → E} (hX : X ∈ Eset) (hY : Y ∈ Eset) (hLaw : P.map X = P.map Y) :
    S X = S Y :=
  hS.2.1 X hX Y hY hLaw

theorem IsScatterOperator.affine {P : Measure Ω} {Eset : Set (Ω → E)}
    {S : (Ω → E) → (E →L[ℝ] E)} (hS : IsScatterOperator P Eset S)
    {X : Ω → E} (hX : X ∈ Eset) (A : E ≃L[ℝ] E) (b : E) :
    S (fun ω ↦ A (X ω) + b) = (A : E →L[ℝ] E) ∘L S X ∘L (A : E →L[ℝ] E).adjoint :=
  hS.2.2 X hX A b

end ScatterOperators

/-! ### 2. Centered Covariance Operator -/

section AffineExpectation

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- Expectation of an integrable `E`-valued random object under an affine map `X ↦ A X + b`. -/
theorem integral_affine {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : Integrable X P) (A : E →L[ℝ] E) (b : E) :
    (∫ ω, A (X ω) + b ∂P) = A (∫ ω, X ω ∂P) + b := by
  rw [integral_add (A.integrable_comp hX) (integrable_const b),
    A.integral_comp_comm hX, integral_const, probReal_univ, one_smul]

/-- Centered identity for `X ↦ A X + b` under a probability measure `P`. -/
theorem affine_sub_integral {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : Integrable X P) (A : E →L[ℝ] E) (b : E) (ω : Ω) :
    (A (X ω) + b) - (∫ t, A (X t) + b ∂P) = A (X ω - ∫ t, X t ∂P) := by
  rw [integral_affine hX A b, map_sub]
  abel

end AffineExpectation

section CenteredCovariance

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The **centered covariance operator** `Cov[X]` of a random object `X : Ω → E` under `P`,
defined via `ProbabilityTheory.centeredCovarianceOperator (P.map X)`. -/
noncomputable def covOp (P : Measure Ω) (X : Ω → E) : E →L[ℝ] E :=
  ProbabilityTheory.centeredCovarianceOperator (P.map X)

theorem covOp_def (P : Measure Ω) (X : Ω → E) :
    covOp P X = ProbabilityTheory.centeredCovarianceOperator (P.map X) := (rfl)

/-- `covOp P X` is always a positive symmetric operator. -/
theorem covOp_isPositive (P : Measure Ω) (X : Ω → E) : (covOp P X).IsPositive :=
  isPositive_centeredCovarianceOperator (P.map X)

/-- `covOp P X` depends only on the law `P.map X`. -/
theorem covOp_congr_law {P : Measure Ω} {X Y : Ω → E} (h : P.map X = P.map Y) :
    covOp P X = covOp P Y := by
  rw [covOp_def, covOp_def, h]

/-- Integral characterization of the centered covariance operator:
`⟪covOp P X x, y⟫ = ∫ ω, ⟪X ω - ∫ t, X t ∂P, x⟫ * ⟪X ω - ∫ t, X t ∂P, y⟫ ∂P`. -/
theorem inner_covOp {P : Measure Ω} [IsProbabilityMeasure P] [SecondCountableTopology E]
    {X : Ω → E} (hX : MemLp X 2 P) (x y : E) :
    ⟪covOp P X x, y⟫_ℝ =
      ∫ ω, ⟪X ω - ∫ t, X t ∂P, x⟫_ℝ * ⟪X ω - ∫ t, X t ∂P, y⟫_ℝ ∂P := by
  have hm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hmap_lp : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hm).2 hX
  have hmean : ∫ z : E, id z ∂(P.map X) = ∫ t, X t ∂P :=
    integral_map hm aestronglyMeasurable_id
  rw [covOp_def, inner_centeredCovarianceOperator_eq_integral hmap_lp, hmean]
  refine integral_map hm ?_
  have h1 : AEStronglyMeasurable (fun z : E ↦ ⟪z - ∫ t, X t ∂P, x⟫_ℝ) (P.map X) :=
    ((continuous_id.sub continuous_const).inner continuous_const).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun z : E ↦ ⟪z - ∫ t, X t ∂P, y⟫_ℝ) (P.map X) :=
    ((continuous_id.sub continuous_const).inner continuous_const).aestronglyMeasurable
  exact h1.mul h2

/-- Continuous linear map pushforward of `covOp`: `covOp P (L ∘ X) = L ∘L covOp P X ∘L L†`. -/
theorem covOp_comp {P : Measure Ω} [IsFiniteMeasure P] [SecondCountableTopology E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {X : Ω → E} (hX : MemLp X 2 P) (L : E →L[ℝ] F) :
    covOp P (fun ω ↦ L (X ω)) = L ∘L covOp P X ∘L L.adjoint := by
  have hm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hmap_lp : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hm).2 hX
  have hmap_eq : P.map (fun ω ↦ L (X ω)) = (P.map X).map L :=
    (L.continuous.measurable.aemeasurable.map_map_of_aemeasurable hm).symm
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [covOp_def, hmap_eq, inner_centeredCovarianceOperator,
    covarianceBilin_map hmap_lp L u v,
    ← inner_centeredCovarianceOperator (P.map X), ← covOp_def]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- **Affine equivariance of `covOp`**: `covOp P (fun ω ↦ L (X ω) + b) = L ∘L covOp P X ∘L L†`
for any continuous linear map `L : E →L[ℝ] F` and shift `b : F`. -/
theorem covOp_affine {P : Measure Ω} [IsProbabilityMeasure P] [SecondCountableTopology E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {X : Ω → E} (hX : MemLp X 2 P) (L : E →L[ℝ] F) (b : F) :
    covOp P (fun ω ↦ L (X ω) + b) = L ∘L covOp P X ∘L L.adjoint := by
  have hm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hLX : AEMeasurable (fun ω ↦ L (X ω)) P := L.continuous.measurable.comp_aemeasurable hm
  have hadd : Measurable (fun z : F ↦ b + z) := (continuous_const.add continuous_id).measurable
  have hmap_eq :
      P.map (fun ω ↦ L (X ω) + b) = (P.map (fun ω ↦ L (X ω))).map (fun z ↦ b + z) := by
    rw [hadd.aemeasurable.map_map_of_aemeasurable hLX]
    congr 1; ext ω; exact add_comm _ _
  have h_eq : covOp P (fun ω ↦ L (X ω) + b) = covOp P (fun ω ↦ L (X ω)) := by
    rw [covOp_def, covOp_def, centeredCovarianceOperator_eq_iff, hmap_eq]
    have : IsProbabilityMeasure (P.map (fun ω ↦ L (X ω))) :=
      (Measure.isProbabilityMeasure_map_iff hLX).2 inferInstance
    exact covarianceBilin_map_const_add b
  rw [h_eq, covOp_comp hX L]

/-- `covOp P` is an affine equivariant scatter operator on any affine-invariant subset of
`L^2(P, E)`. -/
theorem covOp_isScatterOperator {P : Measure Ω} [IsProbabilityMeasure P]
    [SecondCountableTopology E] {Eset : Set (Ω → E)} (hSub : ∀ X ∈ Eset, MemLp X 2 P) :
    IsScatterOperator P Eset (covOp P) :=
  ⟨fun X _ ↦ covOp_isPositive P X,
   fun _ _ _ _ h ↦ covOp_congr_law h,
   fun X hX A b ↦ covOp_affine (hSub X hX) (A : E →L[ℝ] E) b⟩

/-- Covariance bilinear form agreement: `covarianceBilin (P.map X) x y = ⟪covOp P X x, y⟫`. -/
theorem covarianceBilin_map_eq_inner_covOp (P : Measure Ω) (X : Ω → E) (x y : E) :
    covarianceBilin (P.map X) x y = ⟪covOp P X x, y⟫_ℝ :=
  (inner_centeredCovarianceOperator (P.map X) x y).symm

end CenteredCovariance

/-! ### 3. Coordinate-Free ICS and Invariant Coordinates -/

section CoordinateFreeICS

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pair `(H, Λ)` solves the coordinate-free **invariant coordinate selection problem**
`ICS(X, S₁, S₂)` in a `p`-dimensional Euclidean space `E` if `H` is a basis of `E`, `Λ` is
non-increasing (`Antitone Λ`),
`⟪S₁ X (H j), H j'⟫ = δ_{jj'}`, and `⟪S₂ X (H j), H j'⟫ = δ_{jj'} * Λ j`. -/
def IsICSSolution {p : ℕ} (S₁ S₂ : (Ω → E) → (E →L[ℝ] E)) (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) : Prop :=
  Antitone Λ ∧
  (∀ j j' : Fin p, ⟪S₁ X (H j), H j'⟫_ℝ = if j = j' then 1 else 0) ∧
  (∀ j j' : Fin p, ⟪S₂ X (H j), H j'⟫_ℝ = if j = j' then Λ j else 0)

theorem isICSSolution_def {p : ℕ} (S₁ S₂ : (Ω → E) → (E →L[ℝ] E)) (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution S₁ S₂ X H Λ ↔
      Antitone Λ ∧
      (∀ j j' : Fin p, ⟪S₁ X (H j), H j'⟫_ℝ = if j = j' then 1 else 0) ∧
      (∀ j j' : Fin p, ⟪S₂ X (H j), H j'⟫_ℝ = if j = j' then Λ j else 0) :=
  Iff.rfl

@[simp, grind =]
theorem isICSSolution_iff {p : ℕ} (S₁ S₂ : (Ω → E) → (E →L[ℝ] E)) (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution S₁ S₂ X H Λ ↔
      Antitone Λ ∧
      (∀ j j' : Fin p, ⟪S₁ X (H j), H j'⟫_ℝ = if j = j' then 1 else 0) ∧
      (∀ j j' : Fin p, ⟪S₂ X (H j), H j'⟫_ℝ = if j = j' then Λ j else 0) :=
  Iff.rfl

/-- Non-increasingness of the ICS spectrum `Λ` from `IsICSSolution`. -/
theorem IsICSSolution.antitone {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) : Antitone Λ :=
  (isICSSolution_iff S₁ S₂ X H Λ).mp hICS |>.1

/-- First scatter normalization `⟪S₁ X (H j), H j'⟫ = δ_{jj'}` from `IsICSSolution`. -/
theorem IsICSSolution.inner_left {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) (j j' : Fin p) :
    ⟪S₁ X (H j), H j'⟫_ℝ = if j = j' then 1 else 0 :=
  (isICSSolution_iff S₁ S₂ X H Λ).mp hICS |>.2.1 j j'

/-- Second scatter diagonalization `⟪S₂ X (H j), H j'⟫ = δ_{jj'} * Λ j` from `IsICSSolution`. -/
theorem IsICSSolution.inner_right {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hICS : IsICSSolution S₁ S₂ X H Λ) (j j' : Fin p) :
    ⟪S₂ X (H j), H j'⟫_ℝ = if j = j' then Λ j else 0 :=
  (isICSSolution_iff S₁ S₂ X H Λ).mp hICS |>.2.2 j j'

/-- The `j`-th invariant coordinate evaluated at a deterministic point `x ∈ E` relative to
mean `μ ∈ E`: `⟪x - μ, H j⟫`. -/
noncomputable def invariantCoordAt {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    (j : Fin p) (x : E) : ℝ :=
  ⟪x - μ, H j⟫_ℝ

theorem invariantCoordAt_def {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (j : Fin p) :
    invariantCoordAt μ H j = fun x ↦ ⟪x - μ, H j⟫_ℝ := (rfl)

@[simp, grind =]
theorem invariantCoordAt_apply {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    (j : Fin p) (x : E) :
    invariantCoordAt μ H j x = ⟪x - μ, H j⟫_ℝ := (rfl)

/-- The `j`-th invariant coordinate random variable:
`z_j(ω) = ⟪X ω - ∫ t, X t ∂P, H j⟫`. -/
noncomputable def invariantCoord [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (j : Fin p) (ω : Ω) : ℝ :=
  invariantCoordAt (∫ t, X t ∂P) H j (X ω)

theorem invariantCoord_def [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (j : Fin p) :
    invariantCoord P X H j = fun ω ↦ ⟪X ω - ∫ t, X t ∂P, H j⟫_ℝ := (rfl)

@[simp, grind =]
theorem invariantCoord_apply [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (j : Fin p) (ω : Ω) :
    invariantCoord P X H j ω = ⟪X ω - ∫ t, X t ∂P, H j⟫_ℝ := (rfl)

/-- Any solution `(H, Λ)` to `ICS(X, S₁, S₂)` automatically forces `S₁ X` to be injective and
bijective, hence an automorphism of `E`. -/
theorem isUnit_of_isICSSolution [FiniteDimensional ℝ E] {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E} {H : Module.Basis (Fin p) ℝ E}
    {Λ : Fin p → ℝ} (hICS : IsICSSolution S₁ S₂ X H Λ) :
    IsUnit (S₁ X) := by
  have hinj : Function.Injective (S₁ X : E →ₗ[ℝ] E) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_lin : (S₁ X) v = 0 := hv
    rw [← H.sum_repr v]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : H.repr v j = 0 := by
      have h0 : ⟪(S₁ X) v, H j⟫_ℝ = 0 := by rw [hv_lin, inner_zero_left]
      rw [← H.sum_repr v, map_sum] at h0
      simp only [map_smul, sum_inner, real_inner_smul_left] at h0
      have hsum : ∑ i : Fin p, H.repr v i * ⟪(S₁ X) (H i), H j⟫_ℝ = H.repr v j := by
        refine (Finset.sum_eq_single j ?_ (by simp)).trans ?_
        · intro i _ hij
          rw [hICS.2.1 i j]; simp [hij]
        · rw [hICS.2.1 j j]; simp
      rw [← hsum]
      exact Eq.trans (Finset.sum_congr rfl fun i _ ↦ rfl) h0
    rw [hj, zero_smul]
  have hbij : Function.Bijective (S₁ X) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr hbij

end CoordinateFreeICS

/-! ### 4. Multivariate Matrix Formulation on `ℝ^p` -/

section MultivariateMatrix

/-- Matrix representation of a basis `H` of `EuclideanSpace ℝ (Fin p)` with columns `H j`. -/
noncomputable def basisMatrix {p : ℕ} (H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (H j) i

theorem basisMatrix_def {p : ℕ} (H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) :
    basisMatrix H = Matrix.of fun i j ↦ (H j) i := (rfl)

@[simp, grind =]
theorem basisMatrix_apply {p : ℕ} (H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)))
    (i j : Fin p) : basisMatrix H i j = (H j) i := (rfl)

/-- The `(p × p)` matrix representing a linear operator `T` in the canonical basis of `ℝ^p`. -/
noncomputable def euclideanOpMatrix {p : ℕ}
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).symm T

theorem euclideanOpMatrix_def {p : ℕ}
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    euclideanOpMatrix T = (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).symm T := (rfl)

@[simp, grind =]
theorem toEuclideanCLM_euclideanOpMatrix {p : ℕ}
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (euclideanOpMatrix T) = T := by
  rw [euclideanOpMatrix_def]
  exact (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).apply_symm_apply T

@[simp, grind =]
theorem euclideanOpMatrix_apply {p : ℕ}
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    euclideanOpMatrix T i j =
      ⟪EuclideanSpace.basisFun (Fin p) ℝ i, T (EuclideanSpace.basisFun (Fin p) ℝ j)⟫_ℝ := by
  have hT : T = Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (euclideanOpMatrix T) :=
    (toEuclideanCLM_euclideanOpMatrix T).symm
  conv_rhs => rw [hT, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec_apply, EuclideanSpace.basisFun_apply]
  rw [Finset.sum_eq_single i]
  · simp only [PiLp.single_apply, one_mul, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · simp
  · intro r _ hri; simp [hri]
  · simp

private lemma inner_euclideanOp_basis_eq {p : ℕ}
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (j j' : Fin p) :
    ⟪T (H j), H j'⟫_ℝ =
      ((basisMatrix H)ᵀ * euclideanOpMatrix T * basisMatrix H) j' j := by
  have hT : T (H j) = Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (euclideanOpMatrix T) (H j) := by
    rw [toEuclideanCLM_euclideanOpMatrix]
  rw [real_inner_comm, hT, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.row_apply, basisMatrix_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Multivariate case remark (`index.tex:469-476`)**: On `EuclideanSpace ℝ (Fin p)`, `(H, Λ)`
solves `ICS(X, S₁, S₂)` iff `Λ` is antitone and the stacked-column matrix `H_mat = basisMatrix H`
simultaneously satisfies `H_matᵀ * M₁ * H_mat = 1` and `H_matᵀ * M₂ * H_mat = Matrix.diagonal Λ`. -/
theorem isICSSolution_euclidean_iff_matrix {Ω : Type*} {p : ℕ}
    (S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)))
    (X : Ω → EuclideanSpace ℝ (Fin p))
    (H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))) (Λ : Fin p → ℝ) :
    IsICSSolution S₁ S₂ X H Λ ↔
      Antitone Λ ∧
      (basisMatrix H)ᵀ * euclideanOpMatrix (S₁ X) * basisMatrix H = 1 ∧
      (basisMatrix H)ᵀ * euclideanOpMatrix (S₂ X) * basisMatrix H = Matrix.diagonal Λ := by
  rw [isICSSolution_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · intro h
      ext j' j
      rw [← inner_euclideanOp_basis_eq (S₁ X) H j j', h j j', Matrix.one_apply]
      by_cases hij : j = j'
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro h j j'
      have hjj := congr_fun (congr_fun h j') j
      rw [← inner_euclideanOp_basis_eq (S₁ X) H j j'] at hjj
      rw [hjj, Matrix.one_apply]
      by_cases hij : j = j'
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  · constructor
    · intro h
      ext j' j
      rw [← inner_euclideanOp_basis_eq (S₂ X) H j j', h j j', Matrix.diagonal_apply]
      by_cases hij : j = j'
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro h j j'
      have hjj := congr_fun (congr_fun h j') j
      rw [← inner_euclideanOp_basis_eq (S₂ X) H j j'] at hjj
      rw [hjj, Matrix.diagonal_apply]
      by_cases hij : j = j'
      · subst hij; simp
      · simp [hij, Ne.symm hij]

end MultivariateMatrix

/-! ### 5. Dual Eigenbasis and Reconstruction Formula (`prp-reconstruction`) -/

section Reconstruction

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Dual eigenbasis `H^* = (S₁[X] h_j)` associated with an ICS solution `(H, Λ)` when
`S₁[X]` is an automorphism (`IsUnit (S₁ X)`). -/
noncomputable def dualEigenbasis {p : ℕ} (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X)
    (H : Module.Basis (Fin p) ℝ E) : Module.Basis (Fin p) ℝ E :=
  H.map (LinearEquiv.ofBijective (S₁X : E →ₗ[ℝ] E)
    (ContinuousLinearMap.isUnit_iff_bijective.mp hUnit))

theorem dualEigenbasis_def {p : ℕ} (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X)
    (H : Module.Basis (Fin p) ℝ E) :
    dualEigenbasis S₁X hUnit H = H.map (LinearEquiv.ofBijective (S₁X : E →ₗ[ℝ] E)
      (ContinuousLinearMap.isUnit_iff_bijective.mp hUnit)) := by rfl

@[simp, grind =]
theorem dualEigenbasis_apply {p : ℕ} (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X)
    (H : Module.Basis (Fin p) ℝ E) (j : Fin p) :
    dualEigenbasis S₁X hUnit H j = S₁X (H j) := by rfl

/-- Biorthogonality of `H` and `dualEigenbasis (S₁ X) hUnit H`:
`⟪H j, H* j'⟫ = δ_{jj'}`. -/
theorem inner_basis_dualEigenbasis {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hSymm : (S₁ X : E →ₗ[ℝ] E).IsSymmetric)
    (hICS : IsICSSolution S₁ S₂ X H Λ) (hUnit : IsUnit (S₁ X))
    (j j' : Fin p) :
    ⟪H j, dualEigenbasis (S₁ X) hUnit H j'⟫_ℝ = if j = j' then 1 else 0 := by
  have hsymm_eq : ⟪H j, S₁ X (H j')⟫_ℝ = ⟪S₁ X (H j), H j'⟫_ℝ :=
    (hSymm (H j) (H j')).symm
  rw [dualEigenbasis_apply, hsymm_eq, hICS.2.1 j j']

/-- Uniqueness of the dual basis `H^*`: any family `v : Fin p → E` satisfying
`⟪H j, v j'⟫ = δ_{jj'}` equals `dualEigenbasis (S₁ X) hUnit H`. -/
theorem dualEigenbasis_unique {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hSymm : (S₁ X : E →ₗ[ℝ] E).IsSymmetric)
    (hICS : IsICSSolution S₁ S₂ X H Λ) (hUnit : IsUnit (S₁ X))
    {v : Fin p → E}
    (hv : ∀ j j' : Fin p, ⟪H j, v j'⟫_ℝ = if j = j' then 1 else 0) :
    ∀ j' : Fin p, v j' = dualEigenbasis (S₁ X) hUnit H j' := by
  intro j'
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [← H.sum_repr x]
  simp only [sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hv j j', inner_basis_dualEigenbasis hSymm hICS hUnit j j']

/-- **Pointwise reconstruction formula**: for any `x ∈ E`,
`x = μ + ∑ j, ⟪x - μ, H j⟫ • (S₁ X (H j))`. -/
theorem prp_reconstruction_pointwise {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hSymm : (S₁ X : E →ₗ[ℝ] E).IsSymmetric)
    (hICS : IsICSSolution S₁ S₂ X H Λ) (hUnit : IsUnit (S₁ X))
    (μ x : E) :
    x = μ + ∑ j : Fin p, invariantCoordAt μ H j x • dualEigenbasis (S₁ X) hUnit H j := by
  set Hstar := dualEigenbasis (S₁ X) hUnit H
  have hy : x - μ = ∑ j : Fin p, Hstar.repr (x - μ) j • Hstar j := (Hstar.sum_repr (x - μ)).symm
  have hcoeff : ∀ k : Fin p, Hstar.repr (x - μ) k = invariantCoordAt μ H k x := by
    intro k
    rw [invariantCoordAt_apply]
    conv_rhs => rw [hy, sum_inner]
    simp only [real_inner_smul_left]
    symm
    refine (Finset.sum_eq_single k ?_ (by simp)).trans ?_
    · intro j _ hjk
      rw [real_inner_comm, inner_basis_dualEigenbasis hSymm hICS hUnit k j]
      simp [Ne.symm hjk]
    · rw [real_inner_comm, inner_basis_dualEigenbasis hSymm hICS hUnit k k]
      simp
  calc x = μ + (x - μ) := (add_sub_cancel μ x).symm
    _ = μ + ∑ j : Fin p, Hstar.repr (x - μ) j • Hstar j := by
      rw [Hstar.sum_repr (x - μ)]
    _ = μ + ∑ j : Fin p, invariantCoordAt μ H j x • Hstar j := by
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]

/-- **Reconstruction formula**: for any `X ∈ Eset` with `S₁[X]` an
automorphism and any `ICS(X, S₁, S₂)` eigenbasis `H`,
`X ω = ∫ t, X t ∂P + ∑ j, z_j(ω) • h_j^*` where `h_j^* = S₁[X] h_j` is the dual basis of `H`. -/
theorem prp_reconstruction [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hSymm : (S₁ X : E →ₗ[ℝ] E).IsSymmetric)
    (hICS : IsICSSolution S₁ S₂ X H Λ) (hUnit : IsUnit (S₁ X)) (ω : Ω) :
    X ω = (∫ t, X t ∂P) +
      ∑ j : Fin p, invariantCoord P X H j ω • dualEigenbasis (S₁ X) hUnit H j :=
  prp_reconstruction_pointwise hSymm hICS hUnit (∫ t, X t ∂P) (X ω)

end Reconstruction

end Papers.arxiv_2505_19403
