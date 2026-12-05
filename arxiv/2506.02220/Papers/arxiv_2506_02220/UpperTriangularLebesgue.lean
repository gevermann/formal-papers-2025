module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02220.OrthogonalQR
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Coordinates
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Cholesky

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2506_02220.HomogeneousDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Lebesgue Measure on `G_U^+`, Proposition 4.1, and Strictly Upper-Triangular Coordinates

This module formalizes the Lebesgue measure `upperTriangularLebesgue` on the group $G_U^+$ of
upper-triangular matrices with positive diagonal entries (`upperTriangularPosDiagSet`), the
almost-sure positive definiteness of singular Gram matrices (`volume_not_posDef_gram_eq_zero`),
Proposition 4.1 (`\label{prop: density on homogeneous spaces version R}`) for $O(n)$-invariant
matrix densities, and the strictly upper-triangular parameterization
`upperTriangularOfStrictUpper` together with the repaired marginalized density
`strictUpperDensity`.

## Main declarations

- **Lebesgue measure on $G_U^+$**: `upperTriangularOfCoords`, `upperTriangularPosDiagRegion`,
  `upperTriangularLebesgue`, `upperTriangularLebesgue_eq_map_transpose_lowerTriangleMatrix`.
- **Singular Gram nullity & Proposition 4.1**: `volume_not_posDef_gram_eq_zero`,
  `integral_withDensity_gramSchmidtR_eq_upperTriangularLebesgue`.
- **Strictly upper-triangular parameterization**: `strictUpperTriangle`, `colOffSqSum`,
  `strictUpperSupport`, `openStrictUpperSupport`, `volume_strictUpperSupport_diff_open_eq_zero`,
  `upperTriangularOfStrictUpper`, `strictUpperDensity`.

## Source correspondence

- `main.tex` (Section 4.2, lines 579-580):
  `upperTriangularOfCoords`, `upperTriangularPosDiagRegion`, `upperTriangularLebesgue`.
- `main.tex`
  (`\label{prop: density on homogeneous spaces version R}`, lines 608-618):
  `integral_withDensity_gramSchmidtR_eq_upperTriangularLebesgue`.
- `main.tex` (`\label{eqn: sphere density}`, lines 596-605):
  `strictUpperTriangle`, `colOffSqSum`, `strictUpperSupport`, `openStrictUpperSupport`,
  `upperTriangularOfStrictUpper`, `strictUpperDensity`.

## Formalization notes

The index-swapped exponent in `\label{eqn: sphere density}` is refuted in
`Papers.arxiv_2506_02220.UpperTriangularDensity`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2506_02220

/-! ### Lebesgue Measure on `G_U^+` (`upperTriangularPosDiagSet k`) -/

/-- Construct an upper-triangular `k × k` real matrix from its on-or-above-diagonal coordinates
`x : TauCeti.upperTriangle k → ℝ`. -/
def upperTriangularOfCoords (k : ℕ) (x : TauCeti.upperTriangle k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if h : i ≤ j then x ⟨(i, j), h⟩ else 0

/-- Definitional unfolding lemma for `upperTriangularOfCoords`. -/
theorem upperTriangularOfCoords_def (k : ℕ) (x : TauCeti.upperTriangle k → ℝ) :
    upperTriangularOfCoords k x =
      Matrix.of fun i j ↦ if h : i ≤ j then x ⟨(i, j), h⟩ else 0 := by
  rw [upperTriangularOfCoords]

/-- Entrywise evaluation of `upperTriangularOfCoords` on or above the diagonal (`i ≤ j`). -/
@[simp]
theorem upperTriangularOfCoords_apply_of_le (k : ℕ) (x : TauCeti.upperTriangle k → ℝ)
    {i j : Fin k} (h : i ≤ j) :
    upperTriangularOfCoords k x i j = x ⟨(i, j), h⟩ := by
  rw [upperTriangularOfCoords_def, Matrix.of_apply, dite_eq_left h]

/-- Entrywise evaluation of `upperTriangularOfCoords` strictly below the diagonal (`j < i`). -/
@[simp]
theorem upperTriangularOfCoords_apply_of_gt (k : ℕ) (x : TauCeti.upperTriangle k → ℝ)
    {i j : Fin k} (h : j < i) :
    upperTriangularOfCoords k x i j = 0 := by
  rw [upperTriangularOfCoords_def, Matrix.of_apply, dite_eq_right (not_le_of_gt h)]

/-- `upperTriangularOfCoords k` is continuous. -/
@[fun_prop]
theorem continuous_upperTriangularOfCoords (k : ℕ) :
    Continuous (upperTriangularOfCoords k) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases h : i ≤ j
  · exact (continuous_apply ⟨(i, j), h⟩).congr fun x ↦
      (upperTriangularOfCoords_apply_of_le k x h).symm
  · exact continuous_const.congr fun x ↦
      (upperTriangularOfCoords_apply_of_gt k x (lt_of_not_ge h)).symm

/-- `upperTriangularOfCoords k` is Borel measurable. -/
@[fun_prop]
theorem measurable_upperTriangularOfCoords (k : ℕ) :
    Measurable (upperTriangularOfCoords k) :=
  (continuous_upperTriangularOfCoords k).measurable

/-- Positive-diagonal region in upper-triangular coordinate space `TauCeti.upperTriangle k → ℝ`. -/
def upperTriangularPosDiagRegion (k : ℕ) : Set (TauCeti.upperTriangle k → ℝ) :=
  {x | ∀ i : Fin k, 0 < x ⟨(i, i), le_rfl⟩}

/-- Definitional unfolding lemma for `upperTriangularPosDiagRegion`. -/
theorem upperTriangularPosDiagRegion_def (k : ℕ) :
    upperTriangularPosDiagRegion k =
      {x : TauCeti.upperTriangle k → ℝ | ∀ i : Fin k, 0 < x ⟨(i, i), le_rfl⟩} := by
  rw [upperTriangularPosDiagRegion]

/-- Membership characterization for `upperTriangularPosDiagRegion`. -/
@[simp]
theorem mem_upperTriangularPosDiagRegion {k : ℕ} {x : TauCeti.upperTriangle k → ℝ} :
    x ∈ upperTriangularPosDiagRegion k ↔ ∀ i : Fin k, 0 < x ⟨(i, i), le_rfl⟩ := by
  rw [upperTriangularPosDiagRegion_def]
  rfl

/-- `upperTriangularPosDiagRegion k` is open. -/
theorem isOpen_upperTriangularPosDiagRegion (k : ℕ) :
    IsOpen (upperTriangularPosDiagRegion k) := by
  have heq : upperTriangularPosDiagRegion k =
      ⋂ i : Fin k, (fun x : TauCeti.upperTriangle k → ℝ ↦ x ⟨(i, i), le_rfl⟩) ⁻¹' Ioi 0 := by
    ext x
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply _)

/-- `upperTriangularPosDiagRegion k` is Borel measurable. -/
theorem measurableSet_upperTriangularPosDiagRegion (k : ℕ) :
    MeasurableSet (upperTriangularPosDiagRegion k) :=
  (isOpen_upperTriangularPosDiagRegion k).measurableSet

/-- On `upperTriangularPosDiagRegion k`, `upperTriangularOfCoords k` lands in
`upperTriangularPosDiagSet k`. -/
theorem upperTriangularOfCoords_mem_upperTriangularPosDiagSet {k : ℕ}
    {x : TauCeti.upperTriangle k → ℝ} (hx : x ∈ upperTriangularPosDiagRegion k) :
    upperTriangularOfCoords k x ∈ upperTriangularPosDiagSet k := by
  refine mem_upperTriangularPosDiagSet_iff.mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · exact upperTriangularOfCoords_apply_of_gt k x hji
  · rw [upperTriangularOfCoords_apply_of_le k x le_rfl]
    exact mem_upperTriangularPosDiagRegion.mp hx i

/-- Lebesgue measure `μ_R` on `G_U^+` (`upperTriangularPosDiagSet k`), defined as the pushforward
of Lebesgue measure restricted to `upperTriangularPosDiagRegion k` under
`upperTriangularOfCoords k`. -/
def upperTriangularLebesgue (k : ℕ) : Measure (Matrix (Fin k) (Fin k) ℝ) :=
  (volume.restrict (upperTriangularPosDiagRegion k)).map (upperTriangularOfCoords k)

/-- Definitional unfolding lemma for `upperTriangularLebesgue`. -/
theorem upperTriangularLebesgue_def (k : ℕ) :
    upperTriangularLebesgue k =
      (volume.restrict (upperTriangularPosDiagRegion k)).map (upperTriangularOfCoords k) := by
  rw [upperTriangularLebesgue]

/-- Evaluation of `upperTriangularLebesgue k` on a measurable set. -/
theorem upperTriangularLebesgue_apply {k : ℕ} {s : Set (Matrix (Fin k) (Fin k) ℝ)}
    (hs : MeasurableSet s) :
    upperTriangularLebesgue k s =
      volume (upperTriangularPosDiagRegion k ∩ upperTriangularOfCoords k ⁻¹' s) := by
  rw [upperTriangularLebesgue_def, Measure.map_apply (measurable_upperTriangularOfCoords k) hs,
    Measure.restrict_apply ((measurable_upperTriangularOfCoords k) hs), inter_comm]

/-- `upperTriangularLebesgue k` coincides with the pushforward of Lebesgue measure on
`TauCeti.posDiagLowerRegion k` under `y ↦ (TauCeti.lowerTriangleMatrix k y)ᵀ`. -/
theorem upperTriangularLebesgue_eq_map_transpose_lowerTriangleMatrix (k : ℕ) :
    upperTriangularLebesgue k =
      (volume.restrict (TauCeti.posDiagLowerRegion k)).map
        fun y : TauCeti.lowerTriangle k → ℝ ↦ (TauCeti.lowerTriangleMatrix k y)ᵀ := by
  let e := TauCeti.lowerTriangleEquivUpperTriangle k
  let eME : (TauCeti.lowerTriangle k → ℝ) ≃ᵐ (TauCeti.upperTriangle k → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : TauCeti.upperTriangle k ↦ ℝ) e
  have hmp : MeasurePreserving eME volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : TauCeti.upperTriangle k ↦ ℝ) e
  have hpre : eME ⁻¹' upperTriangularPosDiagRegion k = TauCeti.posDiagLowerRegion k := by
    ext y
    simp only [mem_preimage, mem_upperTriangularPosDiagRegion, TauCeti.mem_posDiagLowerRegion]
    refine forall_congr' fun i ↦ ?_
    have heq : (⟨(i, i), le_rfl⟩ : TauCeti.upperTriangle k) = e ⟨(i, i), le_rfl⟩ :=
      Subtype.ext (TauCeti.lowerTriangleEquivUpperTriangle_apply_coe k
        (⟨(i, i), le_rfl⟩ : TauCeti.lowerTriangle k)).symm
    change 0 < eME y ⟨(i, i), le_rfl⟩ ↔ _
    rw [heq, show eME y (e ⟨(i, i), le_rfl⟩) = y ⟨(i, i), le_rfl⟩ from
      MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : TauCeti.upperTriangle k ↦ ℝ) e y _]
  have hres : (volume.restrict (TauCeti.posDiagLowerRegion k)).map eME =
      volume.restrict (upperTriangularPosDiagRegion k) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply eME.measurable hs,
      Measure.restrict_apply (eME.measurable hs),
      Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter,
      ← hmp.measure_preimage
        (hs.inter (measurableSet_upperTriangularPosDiagRegion k)).nullMeasurableSet]
  have hcomp : upperTriangularOfCoords k ∘ eME =
      fun y : TauCeti.lowerTriangle k → ℝ ↦ (TauCeti.lowerTriangleMatrix k y)ᵀ := by
    funext y
    ext i j
    simp only [Function.comp_apply, Matrix.transpose_apply]
    by_cases hij : i ≤ j
    · rw [upperTriangularOfCoords_apply_of_le k _ hij,
        TauCeti.lowerTriangleMatrix_apply_of_le y hij]
      have heq : (⟨(i, j), hij⟩ : TauCeti.upperTriangle k) = e ⟨(j, i), hij⟩ :=
        Subtype.ext (TauCeti.lowerTriangleEquivUpperTriangle_apply_coe k
          (⟨(j, i), hij⟩ : TauCeti.lowerTriangle k)).symm
      change eME y ⟨(i, j), hij⟩ = _
      rw [heq]
      exact MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : TauCeti.upperTriangle k ↦ ℝ) e y _
    · have hji : j < i := lt_of_not_ge hij
      rw [upperTriangularOfCoords_apply_of_gt k _ hji,
        TauCeti.lowerTriangleMatrix_apply_of_lt y hji]
  rw [upperTriangularLebesgue_def, ← hres,
    Measure.map_map (measurable_upperTriangularOfCoords k) eME.measurable, hcomp]

/-! ### Singular Gram Nullity and Proposition 4.1 -/

/-- For `k ≤ n`, the set of `n × k` real matrices whose Gram matrix `Xᵀ * X` fails to be positive
definite has Lebesgue measure zero. -/
theorem volume_not_posDef_gram_eq_zero {n k : ℕ} (hk : k ≤ n) :
    volume {X : Matrix (Fin n) (Fin k) ℝ | ¬ (Xᵀ * X).PosDef} = 0 := by
  have hgram_meas : Measurable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ Xᵀ * X) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
  have hset_meas : MeasurableSet {X : Matrix (Fin n) (Fin k) ℝ | ¬ (Xᵀ * X).PosDef} :=
    ((measurableSet_posDef k).preimage hgram_meas).compl
  let f : Matrix (Fin k) (Fin k) ℝ → ℝ :=
    {M : Matrix (Fin k) (Fin k) ℝ | ¬ M.PosDef}.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f :=
    measurable_const.indicator (measurableSet_posDef k).compl
  have hf_nn : ∀ M, 0 ≤ f M := fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hlint := lintegral_gram_withDensity_eq_symmetricLebesgue hk
    (h := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one) hf_meas hf_nn
  have hlhs :
      (∫⁻ X : Matrix (Fin n) (Fin k) ℝ, ENNReal.ofReal ((1 : ℝ) * f (Xᵀ * X))) =
        volume {X : Matrix (Fin n) (Fin k) ℝ | ¬ (Xᵀ * X).PosDef} := by
    have heq : (fun X : Matrix (Fin n) (Fin k) ℝ ↦ ENNReal.ofReal ((1 : ℝ) * f (Xᵀ * X))) =
        {X : Matrix (Fin n) (Fin k) ℝ | ¬ (Xᵀ * X).PosDef}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext X
      by_cases hX : (Xᵀ * X).PosDef <;> simp [f, hX]
    rw [heq, lintegral_indicator hset_meas, lintegral_one, Measure.restrict_apply_univ]
  have hrhs :
      (∫⁻ S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) in
          {S | (S : Matrix (Fin k) (Fin k) ℝ).PosDef},
        ENNReal.ofReal
          (wishartNormConst n k *
            (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
            (1 : ℝ) * f (S : Matrix (Fin k) (Fin k) ℝ)) ∂TauCeti.symmetricLebesgue k) = 0 := by
    have heq0 : ∀ S ∈ {S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) |
          (S : Matrix (Fin k) (Fin k) ℝ).PosDef},
        ENNReal.ofReal
          (wishartNormConst n k *
            (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
            (1 : ℝ) * f (S : Matrix (Fin k) (Fin k) ℝ)) = 0 := by
      intro S hS
      have hfS : f (S : Matrix (Fin k) (Fin k) ℝ) = 0 :=
        indicator_of_notMem (by simpa using hS) _
      rw [hfS, mul_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun (TauCeti.measurableSet_posDefMatrix k) heq0, lintegral_zero]
  rw [← hlhs, ← hrhs]
  simpa using hlint

/-- **Proposition 4.1 (`prop: density on homogeneous spaces version R`, Eaton 1983 Prop. 7.5)**:
for `k ≤ n` and a density `X ↦ h(Xᵀ * X)` on `Matrix (Fin n) (Fin k) ℝ`, integrating
`f (gramSchmidtR X)` pushes forward to `upperTriangularLebesgue k` with density
`2^k * wishartNormConst n k * h(Rᵀ * R) * ∏ j, R j j ^ (n - j.1 - 1)`. -/
theorem integral_withDensity_gramSchmidtR_eq_upperTriangularLebesgue
    {n k : ℕ} (hk : k ≤ n)
    {h : Matrix (Fin k) (Fin k) ℝ → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ M, 0 ≤ h M)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf_meas : Measurable f)
    (hint : Integrable
      (fun X : Matrix (Fin n) (Fin k) ℝ ↦ h (Xᵀ * X) * f (gramSchmidtR X)) volume) :
    ∫ X : Matrix (Fin n) (Fin k) ℝ, f (gramSchmidtR X)
      ∂((volume : Measure (Matrix (Fin n) (Fin k) ℝ)).withDensity
        fun X ↦ ENNReal.ofReal (h (Xᵀ * X))) =
      ∫ R : Matrix (Fin k) (Fin k) ℝ,
        (2 : ℝ) ^ k * wishartNormConst n k * h (Rᵀ * R) *
          (∏ j : Fin k, R j j ^ (n - j.1 - 1)) * f R
        ∂upperTriangularLebesgue k := by
  let g : Matrix (Fin k) (Fin k) ℝ → ℝ := fun M ↦ f (rightCholesky M)
  have hg_meas : Measurable g := hf_meas.comp measurable_rightCholesky
  have hgram_eq : ∀ X : Matrix (Fin n) (Fin k) ℝ, f (gramSchmidtR X) = g (Xᵀ * X) := fun X ↦ by
    dsimp [g]
    rw [gramSchmidtR_def]
  have hint_g : Integrable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ h (Xᵀ * X) * g (Xᵀ * X)) volume := by
    simpa only [hgram_eq] using hint
  simp_rw [hgram_eq]
  rw [integral_withDensity_gram_eq_symmetricLebesgue hk hh_meas hh_nonneg hg_meas hint_g]
  let F : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) → ℝ := fun S ↦
    wishartNormConst n k *
      (S : Matrix (Fin k) (Fin k) ℝ).det ^ (((n : ℝ) - (k : ℝ) - 1) / 2) *
      h (S : Matrix (Fin k) (Fin k) ℝ) * g (S : Matrix (Fin k) (Fin k) ℝ)
  have h_posdef := TauCeti.integral_posDef_symmetricLebesgue k F
  change (∫ S in {S : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) |
          (S : Matrix (Fin k) (Fin k) ℝ).PosDef}, F S ∂TauCeti.symmetricLebesgue k) = _
  rw [h_posdef]
  let φ : (TauCeti.lowerTriangle k → ℝ) → Matrix (Fin k) (Fin k) ℝ := fun y ↦
    (TauCeti.lowerTriangleMatrix k y)ᵀ
  have hφ_meas : Measurable φ :=
    (TauCeti.continuous_lowerTriangleMatrix.matrix_transpose).measurable
  let Rhs : Matrix (Fin k) (Fin k) ℝ → ℝ := fun R ↦
    (2 : ℝ) ^ k * wishartNormConst n k * h (Rᵀ * R) *
      (∏ j : Fin k, R j j ^ (n - j.1 - 1)) * f R
  have hRhs_meas : Measurable Rhs := by
    dsimp [Rhs]
    have hgram : Measurable (fun R : Matrix (Fin k) (Fin k) ℝ ↦ Rᵀ * R) :=
      (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
    have hprod : Measurable (fun R : Matrix (Fin k) (Fin k) ℝ ↦
        ∏ j : Fin k, R j j ^ (n - j.1 - 1)) :=
      Finset.measurable_prod _ fun j _ ↦
        ((continuous_id.matrix_elem j j).pow (n - j.1 - 1)).measurable
    exact ((measurable_const.mul (hh_meas.comp hgram)).mul hprod).mul hf_meas
  rw [upperTriangularLebesgue_eq_map_transpose_lowerTriangleMatrix,
    integral_map hφ_meas.aemeasurable hRhs_meas.aestronglyMeasurable]
  refine setIntegral_congr_fun (TauCeti.measurableSet_posDiagLowerRegion k) fun y hy ↦ ?_
  have hy_pos : ∀ j : Fin k, 0 < y ⟨(j, j), le_rfl⟩ := by
    rw [TauCeti.mem_posDiagLowerRegion] at hy
    exact hy
  let L := TauCeti.lowerTriangleMatrix k y
  let R := φ y
  have hR_mem : R ∈ upperTriangularPosDiagSet k := by
    refine mem_upperTriangularPosDiagSet_iff.mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · simp only [R, φ, Matrix.transpose_apply]
      exact TauCeti.lowerTriangleMatrix_apply_of_lt y hji
    · simp only [R, φ, Matrix.transpose_apply]
      rw [TauCeti.lowerTriangleMatrix_apply_of_le y le_rfl]
      exact hy_pos i
  have hRR : Rᵀ * R = (TauCeti.lowerTriangleGram k y : Matrix (Fin k) (Fin k) ℝ) := by
    simp [R, φ, TauCeti.coe_lowerTriangleGram]
  have hpd : (TauCeti.lowerTriangleGram k y : Matrix (Fin k) (Fin k) ℝ).PosDef :=
    TauCeti.posDef_lowerTriangleGram k hy
  have hchol : rightCholesky (TauCeti.lowerTriangleGram k y : Matrix (Fin k) (Fin k) ℝ) = R :=
    (rightCholesky_unique hpd hR_mem hRR).symm
  have hdetL : L.det = ∏ j : Fin k, y ⟨(j, j), le_rfl⟩ :=
    TauCeti.det_lowerTriangleMatrix y
  have hdet_pos : 0 < ∏ j : Fin k, y ⟨(j, j), le_rfl⟩ := Finset.prod_pos fun j _ ↦ hy_pos j
  have hdet_rpow :
      (TauCeti.lowerTriangleGram k y : Matrix (Fin k) (Fin k) ℝ).det ^
          (((n : ℝ) - (k : ℝ) - 1) / 2) =
        ∏ j : Fin k, y ⟨(j, j), le_rfl⟩ ^ ((n : ℝ) - (k : ℝ) - 1) := by
    rw [TauCeti.coe_lowerTriangleGram, Matrix.det_mul, Matrix.det_transpose, ← sq, hdetL,
      ← Real.rpow_natCast (∏ j : Fin k, y ⟨(j, j), le_rfl⟩) 2, ← Real.rpow_mul hdet_pos.le]
    have hexp : ((2 : ℕ) : ℝ) * (((n : ℝ) - (k : ℝ) - 1) / 2) = (n : ℝ) - (k : ℝ) - 1 := by
      norm_num
      ring
    have hprod_rpow : ∀ s : Finset (Fin k),
        (∏ j ∈ s, y ⟨(j, j), le_rfl⟩) ^ ((n : ℝ) - (k : ℝ) - 1) =
          ∏ j ∈ s, y ⟨(j, j), le_rfl⟩ ^ ((n : ℝ) - (k : ℝ) - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hy_pos a).le (Finset.prod_nonneg fun j _ ↦ (hy_pos j).le), ih]
    rw [hexp, hprod_rpow Finset.univ]
  have hprod_comb :
      (∏ j : Fin k, y ⟨(j, j), le_rfl⟩ ^ (k - j.1)) *
          (∏ j : Fin k, y ⟨(j, j), le_rfl⟩ ^ ((n : ℝ) - (k : ℝ) - 1)) =
        ∏ j : Fin k, R j j ^ (n - j.1 - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hRjj : R j j = y ⟨(j, j), le_rfl⟩ := by
      simp only [R, φ, Matrix.transpose_apply]
      exact TauCeti.lowerTriangleMatrix_apply_of_le y le_rfl
    rw [hRjj, ← Real.rpow_natCast (y ⟨(j, j), le_rfl⟩) (k - j.1),
      ← Real.rpow_add (hy_pos j)]
    have hjk : j.1 ≤ k := j.2.le
    have hjn : j.1 + 1 ≤ n := Nat.le_trans j.2 hk
    have hexp : ((k - j.1 : ℕ) : ℝ) + ((n : ℝ) - (k : ℝ) - 1) =
        ((n - j.1 - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjk, Nat.cast_sub (by omega : 1 ≤ n - j.1),
        Nat.cast_sub (by omega : j.1 ≤ n), Nat.cast_one]
      ring
    rw [hexp, Real.rpow_natCast]
  dsimp only [F, Rhs, g]
  rw [smul_eq_mul, hchol, hdet_rpow, ← hRR]
  calc
    (2 : ℝ) ^ k * (∏ j : Fin k, y ⟨(j, j), le_rfl⟩ ^ (k - j.1)) *
        (wishartNormConst n k *
          (∏ j : Fin k, y ⟨(j, j), le_rfl⟩ ^ ((n : ℝ) - (k : ℝ) - 1)) *
          h (Rᵀ * R) * f R)
      = (2 : ℝ) ^ k * wishartNormConst n k * h (Rᵀ * R) *
          ((∏ j : Fin k, y ⟨(j, j), le_rfl⟩ ^ (k - j.1)) *
            (∏ j : Fin k, y ⟨(j, j), le_rfl⟩ ^ ((n : ℝ) - (k : ℝ) - 1))) * f R := by ring
    _ = (2 : ℝ) ^ k * wishartNormConst n k * h (Rᵀ * R) *
          (∏ j : Fin k, R j j ^ (n - j.1 - 1)) * f R := by rw [hprod_comb]

/-! ### Strictly Upper-Triangular Parameterization and Density -/

/-- Index type for strictly upper-triangular entries `(i, j)` with `i < j`. -/
abbrev strictUpperTriangle (k : ℕ) := {ij : Fin k × Fin k // ij.1 < ij.2}

/-- Column-wise sum of squared strictly upper-triangular entries `∑_{i < j} u_{ij}^2`. -/
def colOffSqSum (k : ℕ) (u : strictUpperTriangle k → ℝ) (j : Fin k) : ℝ :=
  ∑ i : {i : Fin k // i < j}, (u ⟨(i.1, j), i.2⟩) ^ 2

/-- Definitional unfolding lemma for `colOffSqSum`. -/
theorem colOffSqSum_def (k : ℕ) (u : strictUpperTriangle k → ℝ) (j : Fin k) :
    colOffSqSum k u j = ∑ i : {i : Fin k // i < j}, (u ⟨(i.1, j), i.2⟩) ^ 2 := by
  rw [colOffSqSum]

/-- `colOffSqSum k u j` is nonnegative. -/
theorem colOffSqSum_nonneg (k : ℕ) (u : strictUpperTriangle k → ℝ) (j : Fin k) :
    0 ≤ colOffSqSum k u j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `u ↦ colOffSqSum k u j` is continuous. -/
@[fun_prop]
theorem continuous_colOffSqSum (k : ℕ) (j : Fin k) :
    Continuous (fun u : strictUpperTriangle k → ℝ ↦ colOffSqSum k u j) := by
  have hfun : (fun u : strictUpperTriangle k → ℝ ↦ colOffSqSum k u j) =
      fun u ↦ ∑ i : {i : Fin k // i < j}, (u ⟨(i.1, j), i.2⟩) ^ 2 := by
    funext u
    exact colOffSqSum_def k u j
  rw [hfun]
  exact continuous_finsetSum (Finset.univ : Finset {i : Fin k // i < j}) fun i _ ↦
    (continuous_apply (⟨(i.1, j), i.2⟩ : strictUpperTriangle k)).pow 2

/-- Closed support `{u | ∀ j, ∑_{i < j} u_{ij}^2 ≤ 1}` of the strictly upper-triangular entries
of `gramSchmidtR X` under spherical spin configurations. -/
def strictUpperSupport (k : ℕ) : Set (strictUpperTriangle k → ℝ) :=
  {u | ∀ j : Fin k, ∑ i : {i : Fin k // i < j}, (u ⟨(i.1, j), i.2⟩) ^ 2 ≤ 1}

/-- Definitional unfolding lemma for `strictUpperSupport`. -/
theorem strictUpperSupport_def (k : ℕ) :
    strictUpperSupport k =
      {u : strictUpperTriangle k → ℝ |
        ∀ j : Fin k, ∑ i : {i : Fin k // i < j}, (u ⟨(i.1, j), i.2⟩) ^ 2 ≤ 1} := by
  rw [strictUpperSupport]

/-- Membership characterization for `strictUpperSupport`. -/
@[simp]
theorem mem_strictUpperSupport_iff {k : ℕ} {u : strictUpperTriangle k → ℝ} :
    u ∈ strictUpperSupport k ↔
      ∀ j : Fin k, ∑ i : {i : Fin k // i < j}, (u ⟨(i.1, j), i.2⟩) ^ 2 ≤ 1 := by
  rw [strictUpperSupport_def]
  rfl

/-- Open interior `{u | ∀ j, ∑_{i < j} u_{ij}^2 < 1}` of `strictUpperSupport k`, corresponding to
strictly positive diagonal entries in `upperTriangularOfStrictUpper k u`. -/
def openStrictUpperSupport (k : ℕ) : Set (strictUpperTriangle k → ℝ) :=
  {u | ∀ j : Fin k, ∑ i : {i : Fin k // i < j}, (u ⟨(i.1, j), i.2⟩) ^ 2 < 1}

/-- Definitional unfolding lemma for `openStrictUpperSupport`. -/
theorem openStrictUpperSupport_def (k : ℕ) :
    openStrictUpperSupport k =
      {u : strictUpperTriangle k → ℝ |
        ∀ j : Fin k, ∑ i : {i : Fin k // i < j}, (u ⟨(i.1, j), i.2⟩) ^ 2 < 1} := by
  rw [openStrictUpperSupport]

/-- Membership characterization for `openStrictUpperSupport`. -/
@[simp]
theorem mem_openStrictUpperSupport_iff {k : ℕ} {u : strictUpperTriangle k → ℝ} :
    u ∈ openStrictUpperSupport k ↔
      ∀ j : Fin k, ∑ i : {i : Fin k // i < j}, (u ⟨(i.1, j), i.2⟩) ^ 2 < 1 := by
  rw [openStrictUpperSupport_def]
  rfl

/-- `openStrictUpperSupport k` is contained in `strictUpperSupport k`. -/
theorem openStrictUpperSupport_subset_strictUpperSupport (k : ℕ) :
    openStrictUpperSupport k ⊆ strictUpperSupport k := fun _ hu j ↦ (hu j).le

/-- `strictUpperSupport k` is closed. -/
theorem isClosed_strictUpperSupport (k : ℕ) : IsClosed (strictUpperSupport k) := by
  have heq : strictUpperSupport k =
      ⋂ j : Fin k, (fun u : strictUpperTriangle k → ℝ ↦ colOffSqSum k u j) ⁻¹' Iic 1 := by
    ext u
    simp [colOffSqSum_def]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_Iic.preimage (continuous_colOffSqSum k j)

/-- `strictUpperSupport k` is Borel measurable. -/
theorem measurableSet_strictUpperSupport (k : ℕ) : MeasurableSet (strictUpperSupport k) :=
  (isClosed_strictUpperSupport k).measurableSet

/-- `openStrictUpperSupport k` is open. -/
theorem isOpen_openStrictUpperSupport (k : ℕ) : IsOpen (openStrictUpperSupport k) := by
  have heq : openStrictUpperSupport k =
      ⋂ j : Fin k, (fun u : strictUpperTriangle k → ℝ ↦ colOffSqSum k u j) ⁻¹' Iio 1 := by
    ext u
    simp [colOffSqSum_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_Iio.preimage (continuous_colOffSqSum k j)

/-- `openStrictUpperSupport k` is Borel measurable. -/
theorem measurableSet_openStrictUpperSupport (k : ℕ) :
    MeasurableSet (openStrictUpperSupport k) :=
  (isOpen_openStrictUpperSupport k).measurableSet

/-- `strictUpperSupport k` is compact. -/
theorem isCompact_strictUpperSupport (k : ℕ) : IsCompact (strictUpperSupport k) := by
  let box : Set (strictUpperTriangle k → ℝ) := univ.pi fun _ ↦ Icc (-1 : ℝ) 1
  have hsub : strictUpperSupport k ⊆ box := by
    intro u hu p _
    have hsq : (u p) ^ 2 ≤ 1 := by
      have hle : (u p) ^ 2 ≤
          ∑ i : {i : Fin k // i < p.1.2}, (u ⟨(i.1, p.1.2), i.2⟩) ^ 2 := by
        have hmem : (⟨p.1.1, p.2⟩ : {i : Fin k // i < p.1.2}) ∈ Finset.univ := Finset.mem_univ _
        exact Finset.single_le_sum
          (f := fun i : {i : Fin k // i < p.1.2} ↦ (u ⟨(i.1, p.1.2), i.2⟩) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hmem
      exact hle.trans (mem_strictUpperSupport_iff.mp hu p.1.2)
    exact mem_Icc.mpr (abs_le.mp (by nlinarith [abs_nonneg (u p), sq_abs (u p)]))
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_strictUpperSupport k) hsub

/-- Each unit-sphere boundary slice `{u | ∑_{i < j} u_{ij}^2 = 1}` has Lebesgue measure zero. -/
private theorem volume_colOffSqSum_eq_one_zero (k : ℕ) (j : Fin k) :
    volume {u : strictUpperTriangle k → ℝ | colOffSqSum k u j = 1} = 0 := by
  by_cases hj : ∃ i : Fin k, i < j
  · obtain ⟨i₀, hi₀⟩ := hj
    let p₀ : strictUpperTriangle k := ⟨(i₀, j), hi₀⟩
    let S : Set (strictUpperTriangle k → ℝ) := {u | colOffSqSum k u j = 1}
    have hS_closed : IsClosed S := isClosed_eq (continuous_colOffSqSum k j) continuous_const
    let f := Equiv.piSplitAt p₀ (fun _ : strictUpperTriangle k ↦ ℝ)
    let g : ℝ × ({q : strictUpperTriangle k // q ≠ p₀} → ℝ) →
        (strictUpperTriangle k → ℝ) := f.symm
    have hg_cont : Continuous g := by
      refine continuous_pi fun q ↦ ?_
      by_cases hq : q = p₀
      · subst hq
        exact continuous_fst.congr fun p ↦ by simp [g, f]
      · exact ((continuous_apply ⟨q, hq⟩).comp continuous_snd).congr fun p ↦ by
          simp [g, f, Equiv.piSplitAt_symm_apply, hq]
    have hmp : MeasurePreserving f (Measure.pi fun _ ↦ (volume : Measure ℝ))
        ((volume : Measure ℝ).prod
          (Measure.pi fun _ : {q : strictUpperTriangle k // q ≠ p₀} ↦
            (volume : Measure ℝ))) :=
      TauCeti.measurePreserving_piSplitAt
        (fun _ : strictUpperTriangle k ↦ (volume : Measure ℝ)) p₀
    have hS_eq : f ⁻¹' (g ⁻¹' S) = S := by
      ext u
      simp [g]
    have hvol : volume S =
        ((volume : Measure ℝ).prod
          (Measure.pi fun _ : {q : strictUpperTriangle k // q ≠ p₀} ↦ (volume : Measure ℝ)))
          (g ⁻¹' S) := by
      rw [volume_pi]
      nth_rw 1 [← hS_eq]
      rw [hmp.measure_preimage
        (hS_closed.measurableSet.preimage hg_cont.measurable).nullMeasurableSet]
    rw [hvol, Measure.prod_apply_symm (hS_closed.measurableSet.preimage hg_cont.measurable)]
    have hsec : ∀ u' : {q : strictUpperTriangle k // q ≠ p₀} → ℝ,
        (volume : Measure ℝ) ((fun r : ℝ ↦ (r, u')) ⁻¹' (g ⁻¹' S)) = 0 := by
      intro u'
      let rest : ℝ := ∑ i : {i : Fin k // i < j},
        if h : (⟨(i.1, j), i.2⟩ : strictUpperTriangle k) = p₀ then 0
        else (u' ⟨⟨(i.1, j), i.2⟩, h⟩) ^ 2
      let a := Real.sqrt (1 - rest)
      have hsub : (fun r : ℝ ↦ (r, u')) ⁻¹' (g ⁻¹' S) ⊆ ({a, -a} : Set ℝ) := by
        intro r hr
        have hsum : colOffSqSum k (g (r, u')) j = 1 := hr
        have hsplit : colOffSqSum k (g (r, u')) j = r ^ 2 + rest := by
          rw [colOffSqSum_def]
          dsimp [rest]
          have heq : ∀ i : {i : Fin k // i < j},
              (g (r, u') ⟨(i.1, j), i.2⟩) ^ 2 =
                (if h : (⟨(i.1, j), i.2⟩ : strictUpperTriangle k) = p₀ then r ^ 2 else 0) +
                (if h : (⟨(i.1, j), i.2⟩ : strictUpperTriangle k) = p₀ then 0
                 else (u' ⟨⟨(i.1, j), i.2⟩, h⟩) ^ 2) := by
            intro i
            by_cases hi : (⟨(i.1, j), i.2⟩ : strictUpperTriangle k) = p₀
            · have hval : g (r, u') ⟨(i.1, j), i.2⟩ = r := by simp [g, f, hi]
              rw [hval]
              simp [hi]
            · have hval : g (r, u') ⟨(i.1, j), i.2⟩ = u' ⟨⟨(i.1, j), i.2⟩, hi⟩ := by
                simp [g, f, Equiv.piSplitAt_symm_apply, hi]
              rw [hval]
              simp [hi]
          simp_rw [heq, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
          · simp [p₀]
          · intro b _ hb
            have hne : (⟨(b.1, j), b.2⟩ : strictUpperTriangle k) ≠ p₀ := fun h ↦
              hb (Subtype.ext (congrArg (fun x : strictUpperTriangle k ↦ x.1.1) h))
            simp [hne]
          · simp
        rw [hsplit] at hsum
        have hsq : r ^ 2 = a ^ 2 := by
          have h1 : 0 ≤ 1 - rest := by linarith [sq_nonneg r]
          rw [Real.sq_sqrt h1]
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
      refine measure_mono_null hsub ?_
      rw [← Set.singleton_union]
      exact measure_union_null Real.volume_singleton Real.volume_singleton
    simp_rw [hsec]
    simp
  · have hemp : {u : strictUpperTriangle k → ℝ | colOffSqSum k u j = 1} = ∅ := by
      ext u
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have h0 : colOffSqSum k u j = 0 := by
        rw [colOffSqSum_def]
        exact Finset.sum_eq_zero fun i _ ↦ absurd ⟨i.1, i.2⟩ hj
      rw [h0]
      norm_num
    rw [hemp, measure_empty]

/-- The boundary `strictUpperSupport k \ openStrictUpperSupport k` has Lebesgue measure zero. -/
theorem volume_strictUpperSupport_diff_open_eq_zero (k : ℕ) :
    volume (strictUpperSupport k \ openStrictUpperSupport k) = 0 := by
  have hsub : strictUpperSupport k \ openStrictUpperSupport k ⊆
      ⋃ j : Fin k, {u : strictUpperTriangle k → ℝ | colOffSqSum k u j = 1} := by
    intro u ⟨hu_le, hu_not_lt⟩
    rw [mem_openStrictUpperSupport_iff] at hu_not_lt
    push Not at hu_not_lt
    obtain ⟨j, hj⟩ := hu_not_lt
    exact mem_iUnion.mpr ⟨j, le_antisymm (mem_strictUpperSupport_iff.mp hu_le j) hj⟩
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun j ↦ volume_colOffSqSum_eq_one_zero k j

/-- Reconstruct the `k × k` upper-triangular matrix `R` from its strictly upper-triangular entries
`u : strictUpperTriangle k → ℝ` via `R j j = √(1 - ∑_{i < j} u_{ij}^2)`. -/
def upperTriangularOfStrictUpper (k : ℕ) (u : strictUpperTriangle k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if hij : i < j then u ⟨(i, j), hij⟩
    else if i = j then Real.sqrt (1 - ∑ m : {m : Fin k // m < j}, (u ⟨(m.1, j), m.2⟩) ^ 2)
    else 0

/-- Definitional unfolding lemma for `upperTriangularOfStrictUpper`. -/
theorem upperTriangularOfStrictUpper_def (k : ℕ) (u : strictUpperTriangle k → ℝ) :
    upperTriangularOfStrictUpper k u =
      Matrix.of fun i j ↦
        if hij : i < j then u ⟨(i, j), hij⟩
        else if i = j then
          Real.sqrt (1 - ∑ m : {m : Fin k // m < j}, (u ⟨(m.1, j), m.2⟩) ^ 2)
        else 0 := by
  rw [upperTriangularOfStrictUpper]

/-- Evaluation of `upperTriangularOfStrictUpper` strictly above the diagonal (`i < j`). -/
@[simp]
theorem upperTriangularOfStrictUpper_apply_of_lt (k : ℕ) (u : strictUpperTriangle k → ℝ)
    {i j : Fin k} (hij : i < j) :
    upperTriangularOfStrictUpper k u i j = u ⟨(i, j), hij⟩ := by
  rw [upperTriangularOfStrictUpper_def, Matrix.of_apply, dite_eq_left hij]

/-- Diagonal evaluation of `upperTriangularOfStrictUpper`. -/
@[simp]
theorem upperTriangularOfStrictUpper_apply_diag (k : ℕ) (u : strictUpperTriangle k → ℝ)
    (j : Fin k) :
    upperTriangularOfStrictUpper k u j j =
      Real.sqrt (1 - ∑ m : {m : Fin k // m < j}, (u ⟨(m.1, j), m.2⟩) ^ 2) := by
  rw [upperTriangularOfStrictUpper_def, Matrix.of_apply, dite_eq_right (lt_irrefl j),
    ite_eq_left rfl]

/-- Evaluation of `upperTriangularOfStrictUpper` strictly below the diagonal (`j < i`). -/
@[simp]
theorem upperTriangularOfStrictUpper_apply_of_gt (k : ℕ) (u : strictUpperTriangle k → ℝ)
    {i j : Fin k} (hji : j < i) :
    upperTriangularOfStrictUpper k u i j = 0 := by
  rw [upperTriangularOfStrictUpper_def, Matrix.of_apply, dite_eq_right (not_lt_of_gt hji),
    ite_eq_right (ne_of_gt hji)]

/-- `upperTriangularOfStrictUpper k` is continuous everywhere. -/
@[fun_prop]
theorem continuous_upperTriangularOfStrictUpper (k : ℕ) :
    Continuous (upperTriangularOfStrictUpper k) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (continuous_apply ⟨(i, j), hij⟩).congr fun u ↦
      (upperTriangularOfStrictUpper_apply_of_lt k u hij).symm
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_colOffSqSum k i))).congr
      fun u ↦ (upperTriangularOfStrictUpper_apply_diag k u i).symm
  · exact continuous_const.congr fun u ↦
      (upperTriangularOfStrictUpper_apply_of_gt k u hji).symm

/-- `upperTriangularOfStrictUpper k` is Borel measurable. -/
@[fun_prop]
theorem measurable_upperTriangularOfStrictUpper (k : ℕ) :
    Measurable (upperTriangularOfStrictUpper k) :=
  (continuous_upperTriangularOfStrictUpper k).measurable

/-- On `openStrictUpperSupport k`, `upperTriangularOfStrictUpper k u` lies in
`upperTriangularPosDiagSet k`. -/
theorem upperTriangularOfStrictUpper_mem_upperTriangularPosDiagSet {k : ℕ}
    {u : strictUpperTriangle k → ℝ} (hu : u ∈ openStrictUpperSupport k) :
    upperTriangularOfStrictUpper k u ∈ upperTriangularPosDiagSet k := by
  refine mem_upperTriangularPosDiagSet_iff.mpr ⟨fun i j hji ↦ ?_, fun j ↦ ?_⟩
  · exact upperTriangularOfStrictUpper_apply_of_gt k u hji
  · rw [upperTriangularOfStrictUpper_apply_diag]
    exact Real.sqrt_pos.mpr (sub_pos.mpr (mem_openStrictUpperSupport_iff.mp hu j))

/-- The exact marginalized unnormalized density
`2^k * C_{n,k} * exp(β * n * tr(A * (Rᵀ * R))) * ∏ j, R j j ^ (n - j.1 - 2)` of the strictly
upper-triangular entries `u = (R_{ij})_{i < j}` of `gramSchmidtR X` under the `n`-vector
spherical spin model (repaired `\label{eqn: sphere density}`). -/
def strictUpperDensity (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (u : strictUpperTriangle k → ℝ) : ℝ :=
  let R := upperTriangularOfStrictUpper k u
  (2 : ℝ) ^ k * wishartNormConst n k *
    Real.exp (β * (n : ℝ) * (A * (Rᵀ * R)).trace) *
    ∏ j : Fin k, (R j j) ^ (n - j.1 - 2)

/-- Definitional unfolding lemma for `strictUpperDensity`. -/
theorem strictUpperDensity_def (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (u : strictUpperTriangle k → ℝ) :
    strictUpperDensity n k β A u =
      (2 : ℝ) ^ k * wishartNormConst n k *
        Real.exp (β * (n : ℝ) *
          (A * ((upperTriangularOfStrictUpper k u)ᵀ * upperTriangularOfStrictUpper k u)).trace) *
        ∏ j : Fin k, (upperTriangularOfStrictUpper k u j j) ^ (n - j.1 - 2) := by
  rw [strictUpperDensity]

/-- `strictUpperDensity n k β A` is continuous everywhere. -/
@[fun_prop]
theorem continuous_strictUpperDensity (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (strictUpperDensity n k β A) := by
  have hfun : strictUpperDensity n k β A = fun u ↦
      (2 : ℝ) ^ k * wishartNormConst n k *
        Real.exp (β * (n : ℝ) *
          (A * ((upperTriangularOfStrictUpper k u)ᵀ * upperTriangularOfStrictUpper k u)).trace) *
        ∏ j : Fin k, (upperTriangularOfStrictUpper k u j j) ^ (n - j.1 - 2) := by
    funext u
    exact strictUpperDensity_def n k β A u
  rw [hfun]
  have hR := continuous_upperTriangularOfStrictUpper k
  have hgram : Continuous (fun u : strictUpperTriangle k → ℝ ↦
      (upperTriangularOfStrictUpper k u)ᵀ * upperTriangularOfStrictUpper k u) :=
    hR.matrix_transpose.matrix_mul hR
  have htr : Continuous (fun u : strictUpperTriangle k → ℝ ↦
      (A * ((upperTriangularOfStrictUpper k u)ᵀ * upperTriangularOfStrictUpper k u)).trace) :=
    (continuous_const.matrix_mul hgram).matrix_trace
  have hprod : Continuous (fun u : strictUpperTriangle k → ℝ ↦
      ∏ j : Fin k, (upperTriangularOfStrictUpper k u j j) ^ (n - j.1 - 2)) :=
    continuous_finsetProd (Finset.univ : Finset (Fin k)) fun j _ ↦ (hR.matrix_elem j j).pow _
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul htr))).mul hprod

/-- For `k ≤ n`, `strictUpperDensity n k β A` is nonnegative everywhere. -/
theorem strictUpperDensity_nonneg {n k : ℕ} (hk : k ≤ n) (β : ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (u : strictUpperTriangle k → ℝ) :
    0 ≤ strictUpperDensity n k β A u := by
  rw [strictUpperDensity_def]
  have hC : 0 ≤ wishartNormConst n k := (wishartNormConst_pos hk).le
  have hprod : 0 ≤ ∏ j : Fin k, (upperTriangularOfStrictUpper k u j j) ^ (n - j.1 - 2) :=
    Finset.prod_nonneg fun j _ ↦ by
      rw [upperTriangularOfStrictUpper_apply_diag]
      exact pow_nonneg (Real.sqrt_nonneg _) _
  positivity

end Papers.arxiv_2506_02220

end
