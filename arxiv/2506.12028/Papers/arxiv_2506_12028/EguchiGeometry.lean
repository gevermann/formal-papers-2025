module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Björn Malte Schäfer, "Rényi-Induced Information Geometry and Hartigan's Prior Family",
   arXiv:2506.12028v1, https://arxiv.org/abs/2506.12028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12028.OpenDomainGeometry

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Eguchi's Divergence-Induced Information Geometry

This module formalizes Eguchi's construction of an information geometry from a smooth statistical
divergence `D : E_n × E_n → ℝ` on an open parameter domain
`Θ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))` under standard Lean axioms, establishing
diagonal first-order stationarity (`∂_i D[θ : θ']|_{θ = θ'} = 0 = ∂_{j'} D[θ : θ']|_{θ = θ'}`),
symmetry and smoothness of Eguchi's metric `({}^D g)_{ij} = -∂_i ∂_{j'} D[θ : θ']|_{θ = θ'}`,
torsion-freeness of the primal and dual Eguchi connections `${}^D \nabla` and `${}^{D*} \nabla`,
coordinate and connection-level dual metric compatibility (`AreConjugateConnections`), statistical
connection structure (`IsStatisticalConnection`), the Levi-Civita midpoint theorem, and self-duality
for symmetric divergences (`D(θ, θ') = D(θ', θ)`).

## Main declarations

- `Papers.arxiv_2506_12028.bivPartialLeft`,
  `Papers.arxiv_2506_12028.bivPartialRight`: bivariate partial derivatives `∂_i D[θ : θ']` and
  `∂_{j'} D[θ : θ']` with slice and `ContDiffOn` APIs.
- `Papers.arxiv_2506_12028.eguchiMetricMatrix`,
  `Papers.arxiv_2506_12028.eguchiPrimalChristoffel1`,
  `Papers.arxiv_2506_12028.eguchiDualChristoffel1`,
  `Papers.arxiv_2506_12028.eguchiPrimalChristoffel2`,
  `Papers.arxiv_2506_12028.eguchiDualChristoffel2`: Eguchi's divergence-induced metric matrix and
  primal/dual Christoffel symbols of the first and second kinds.
- `Papers.arxiv_2506_12028.IsStatisticalDivergenceOn`: statistical divergence structure on `Θ`
  (nonnegativity, identity of indiscernibles, `C^∞` smoothness on `Θ ×ˢ Θ`, and positive
  definiteness of Eguchi's metric).
- `Papers.arxiv_2506_12028.IsStatisticalDivergenceOn.bivPartial_diag_eq_zero`,
  `Papers.arxiv_2506_12028.IsStatisticalDivergenceOn.coordPartial_eguchiMetricMatrix_eq`,
  `Papers.arxiv_2506_12028.IsStatisticalDivergenceOn.areConjugateConnections_eguchiConnections`,
  `Papers.arxiv_2506_12028.IsStatisticalDivergenceOn.midpoint_eguchiChristoffel2_eq_leviCivita`,
  `Papers.arxiv_2506_12028.eguchi_self_dual_of_symm`: diagonal stationarity, dual metric
  compatibility, statistical connections, Levi-Civita midpoint, and self-duality for symmetric
  divergences.

## Source correspondence

- `renyi_volume_forms.tex`:
  - Section 2.2: `IsStatisticalDivergenceOn`,
    `eguchiMetricMatrix`, `eguchiPrimalChristoffel1`, `eguchiDualChristoffel1`,
    `eguchiPrimalChristoffel2`, `eguchiDualChristoffel2`, `bivPartial_diag_eq_zero`,
    `isTorsionFree_eguchiConnections`, `coordPartial_eguchiMetricMatrix_eq`,
    `areConjugateConnections_eguchiConnections`,
    `isStatistical_and_midpoint_isLeviCivita_eguchiConnections`,
    `midpoint_eguchiChristoffel2_eq_leviCivita`.
  - Section 2.6: `eguchi_self_dual_of_symm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2506_12028

section EguchiGeometry

variable {n : ℕ}

/-- Partial derivative with respect to the first `i`-th argument `θ^i` of a bivariate function
`D : E_n × E_n → ℝ`: `∂_i D[θ : θ']`. -/
def bivPartialLeft (i : Fin n)
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ D p (coordVec i, 0)

/-- Partial derivative with respect to the second `j'`-th argument `θ'^j` of a bivariate function
`D : E_n × E_n → ℝ`: `∂_{j'} D[θ : θ']`. -/
def bivPartialRight (j : Fin n)
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ D p (0, coordVec j)

theorem bivPartialLeft_def (i : Fin n)
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    bivPartialLeft i D p = fderiv ℝ D p (coordVec i, 0) := by
  rw [bivPartialLeft]

theorem bivPartialRight_def (j : Fin n)
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    bivPartialRight j D p = fderiv ℝ D p (0, coordVec j) := by
  rw [bivPartialRight]

/-- Evaluating `bivPartialLeft` via slice partial differentiation in the first variable. -/
theorem bivPartialLeft_eq_coordPartial {i : Fin n}
    {D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hD : DifferentiableAt ℝ D p) :
    bivPartialLeft i D p = coordPartial i (fun θ ↦ D (θ, p.2)) p.1 := by
  have hcomp : HasFDerivAt (fun θ ↦ D (θ, p.2))
      ((fderiv ℝ D p).comp (ContinuousLinearMap.inl ℝ _ _)) p.1 :=
    hD.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  rw [coordPartial_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, bivPartialLeft_def]

/-- Evaluating `bivPartialRight` via slice partial differentiation in the second variable. -/
theorem bivPartialRight_eq_coordPartial {j : Fin n}
    {D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hD : DifferentiableAt ℝ D p) :
    bivPartialRight j D p = coordPartial j (fun θ' ↦ D (p.1, θ')) p.2 := by
  have hcomp : HasFDerivAt (fun θ' ↦ D (p.1, θ'))
      ((fderiv ℝ D p).comp (ContinuousLinearMap.inr ℝ _ _)) p.2 :=
    hD.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [coordPartial_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, bivPartialRight_def]

/-- Smoothness (`C^m`) on an open set `U` of `bivPartialLeft i D` when `D` is `C^(m + 1)` on `U`. -/
theorem contDiffOn_bivPartialLeft {m : ℕ∞ω}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : ContDiffOn ℝ (m + 1) D U) (i : Fin n) :
    ContDiffOn ℝ m (bivPartialLeft i D) U := by
  have hf := hD.fderivWithin hU.uniqueDiffOn (m := m) le_rfl
  let ev := ContinuousLinearMap.apply ℝ ℝ ((coordVec i, (0 : EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  exact (ev.contDiff.comp_contDiffOn hf).congr fun p hp ↦ by
    simp [ev, bivPartialLeft_def, fderivWithin_of_isOpen hU hp]

/-- Smoothness (`C^m`) on an open set `U` of `bivPartialRight j D` when `D` is `C^(m + 1)` on `U`.
-/
theorem contDiffOn_bivPartialRight {m : ℕ∞ω}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : ContDiffOn ℝ (m + 1) D U) (j : Fin n) :
    ContDiffOn ℝ m (bivPartialRight j D) U := by
  have hf := hD.fderivWithin hU.uniqueDiffOn (m := m) le_rfl
  let ev := ContinuousLinearMap.apply ℝ ℝ (((0 : EuclideanSpace ℝ (Fin n)), coordVec j) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  exact (ev.contDiff.comp_contDiffOn hf).congr fun p hp ↦ by
    simp [ev, bivPartialRight_def, fderivWithin_of_isOpen hU hp]

/-- Commutativity of bivariate partial derivatives along arbitrary product directions `u, v` at a
`C²` point. -/
private theorem fderiv_biv_comm
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F p)
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun q ↦ fderiv ℝ F q v) p u = fderiv ℝ (fun q ↦ fderiv ℝ F q u) p v := by
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [TauCeti.fderiv_clm_apply_const_apply hDF, TauCeti.fderiv_clm_apply_const_apply hDF]
  exact ContDiffAt.isSymmSndFDerivAt hF (by simp) u v

/-- **Eguchi's divergence-induced metric matrix**:
`({}^D g)_{ij}(θ) = -∂_i ∂_{j'} D[θ : θ']|_{θ' = θ}`. -/
def eguchiMetricMatrix (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ -bivPartialLeft i (bivPartialRight j D) (θ, θ)

theorem eguchiMetricMatrix_def (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    eguchiMetricMatrix D θ =
      Matrix.of fun i j ↦ -bivPartialLeft i (bivPartialRight j D) (θ, θ) := by
  rw [eguchiMetricMatrix]

@[simp, grind =]
theorem eguchiMetricMatrix_apply (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    eguchiMetricMatrix D θ i j = -bivPartialLeft i (bivPartialRight j D) (θ, θ) := by
  rw [eguchiMetricMatrix_def, Matrix.of_apply]

/-- **Eguchi's primal Christoffel symbols of the first kind**:
`({}^D Γ)_{ij,k}(θ) = -∂_i ∂_j ∂_{k'} D[θ : θ']|_{θ' = θ}`. -/
def eguchiPrimalChristoffel1 (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  -bivPartialLeft i (bivPartialLeft j (bivPartialRight k D)) (θ, θ)

theorem eguchiPrimalChristoffel1_def
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    eguchiPrimalChristoffel1 D θ i j k =
      -bivPartialLeft i (bivPartialLeft j (bivPartialRight k D)) (θ, θ) := by
  rw [eguchiPrimalChristoffel1]

/-- **Eguchi's dual Christoffel symbols of the first kind**:
`({}^{D*} Γ)_{ij,k}(θ) = -∂_k ∂_{i'} ∂_{j'} D[θ : θ']|_{θ' = θ}`.
Note that the two primed derivatives correspond to the symmetric pair `(i, j)` and the unprimed
derivative corresponds to the last index `k`. -/
def eguchiDualChristoffel1 (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  -bivPartialLeft k (bivPartialRight i (bivPartialRight j D)) (θ, θ)

theorem eguchiDualChristoffel1_def
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    eguchiDualChristoffel1 D θ i j k =
      -bivPartialLeft k (bivPartialRight i (bivPartialRight j D)) (θ, θ) := by
  rw [eguchiDualChristoffel1]

/-- **Eguchi's primal Christoffel symbols of the second kind**:
`({}^D Γ)^k_{ij}(θ) = ∑ m, (({}^D g)(θ))⁻¹ k m * ({}^D Γ)_{ij,m}(θ)`. -/
def eguchiPrimalChristoffel2 (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  raiseChristoffel (eguchiMetricMatrix D) (eguchiPrimalChristoffel1 D) θ i j k

theorem eguchiPrimalChristoffel2_def
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    eguchiPrimalChristoffel2 D θ i j k =
      raiseChristoffel (eguchiMetricMatrix D) (eguchiPrimalChristoffel1 D) θ i j k := by
  rw [eguchiPrimalChristoffel2]

/-- **Eguchi's dual Christoffel symbols of the second kind**:
`({}^{D*} Γ)^k_{ij}(θ) = ∑ m, (({}^D g)(θ))⁻¹ k m * ({}^{D*} Γ)_{ij,m}(θ)`. -/
def eguchiDualChristoffel2 (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  raiseChristoffel (eguchiMetricMatrix D) (eguchiDualChristoffel1 D) θ i j k

theorem eguchiDualChristoffel2_def
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    eguchiDualChristoffel2 D θ i j k =
      raiseChristoffel (eguchiMetricMatrix D) (eguchiDualChristoffel1 D) θ i j k := by
  rw [eguchiDualChristoffel2]

/-- **Statistical divergence axioms on an open parameter domain `Θ`** (Section 2.2):
nonnegativity `0 ≤ D(θ, θ')`, identity of indiscernibles `D(θ, θ') = 0 ↔ θ = θ'` on `Θ ×ˢ Θ`,
`C^∞` smoothness on `Θ ×ˢ Θ`, and positive definiteness of `eguchiMetricMatrix D θ` for all `θ ∈ Θ`.
-/
structure IsStatisticalDivergenceOn (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  nonneg : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, 0 ≤ D (θ, θ')
  eq_zero_iff : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, D (θ, θ') = 0 ↔ θ = θ'
  contDiffOn : ContDiffOn ℝ ∞ D ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
    (Θ : Set (EuclideanSpace ℝ (Fin n))))
  posDef_eguchiMetric : ∀ θ ∈ Θ, (eguchiMetricMatrix D θ).PosDef

namespace IsStatisticalDivergenceOn

variable {Θ : Opens (EuclideanSpace ℝ (Fin n))}
  {D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}

/-- Diagonal vanishing `D(θ, θ) = 0` for `θ ∈ Θ`. -/
theorem diag_eq_zero (hD : IsStatisticalDivergenceOn Θ D) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ Θ) : D (θ, θ) = 0 :=
  (hD.eq_zero_iff θ hθ θ hθ).mpr rfl

/-- First-order stationarity on the diagonal:
`∂_i D[θ : θ']|_{θ = θ'} = 0` and `∂_{j'} D[θ : θ']|_{θ = θ'} = 0` because `D ≥ 0` achieves its
minimum `0` along the diagonal `θ = θ'`. -/
theorem bivPartial_diag_eq_zero (hD : IsStatisticalDivergenceOn Θ D)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ) (i : Fin n) :
    bivPartialLeft i D (θ, θ) = 0 ∧ bivPartialRight i D (θ, θ) = 0 := by
  have hU2 : IsOpen ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      (Θ : Set (EuclideanSpace ℝ (Fin n)))) := Θ.isOpen.prod Θ.isOpen
  have hdiff : DifferentiableAt ℝ D (θ, θ) :=
    ((hD.contDiffOn.differentiableOn (by simp)) (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩)
  have hmin1 : IsLocalMin (fun x ↦ D (x, θ)) θ := by
    filter_upwards [Θ.isOpen.mem_nhds hθ] with x hx
    rw [hD.diag_eq_zero hθ]
    exact hD.nonneg x hx θ hθ
  have hmin2 : IsLocalMin (fun y ↦ D (θ, y)) θ := by
    filter_upwards [Θ.isOpen.mem_nhds hθ] with y hy
    rw [hD.diag_eq_zero hθ]
    exact hD.nonneg θ hθ y hy
  rw [bivPartialLeft_eq_coordPartial hdiff, bivPartialRight_eq_coordPartial hdiff,
    coordPartial_def, coordPartial_def, hmin1.fderiv_eq_zero, hmin2.fderiv_eq_zero]
  simp

/-- Symmetry of `eguchiMetricMatrix D θ` for `θ ∈ Θ`. -/
theorem eguchiMetricMatrix_isSymm (hD : IsStatisticalDivergenceOn Θ D)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ) :
    (eguchiMetricMatrix D θ).IsSymm :=
  (hD.posDef_eguchiMetric θ hθ).isHermitian

/-- Smoothness (`C^∞`) of the entries of `eguchiMetricMatrix D` on `Θ`. -/
theorem contDiffOn_eguchiMetricMatrix (hD : IsStatisticalDivergenceOn Θ D) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun θ ↦ eguchiMetricMatrix D θ i j) (Θ : Set (EuclideanSpace ℝ (Fin n))) := by
  have hU2 : IsOpen ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      (Θ : Set (EuclideanSpace ℝ (Fin n)))) := Θ.isOpen.prod Θ.isOpen
  have h1 := contDiffOn_bivPartialRight (m := ∞) hU2 (by simpa using hD.contDiffOn) j
  have h2 := contDiffOn_bivPartialLeft (m := ∞) hU2 (by simpa using h1) i
  have hdiag : ContDiffOn ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin n) ↦ (θ, θ))
      (Θ : Set (EuclideanSpace ℝ (Fin n))) :=
    contDiffOn_id.prodMk contDiffOn_id
  exact (h2.comp hdiag fun θ hθ ↦ ⟨hθ, hθ⟩).neg

/-- Smoothness (`C^∞`) of `eguchiPrimalChristoffel1 D` on `Θ`. -/
theorem contDiffOn_eguchiPrimalChristoffel1 (hD : IsStatisticalDivergenceOn Θ D)
    (i j k : Fin n) :
    ContDiffOn ℝ ∞ (fun θ ↦ eguchiPrimalChristoffel1 D θ i j k)
      (Θ : Set (EuclideanSpace ℝ (Fin n))) := by
  have hU2 : IsOpen ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      (Θ : Set (EuclideanSpace ℝ (Fin n)))) := Θ.isOpen.prod Θ.isOpen
  have h1 := contDiffOn_bivPartialRight (m := ∞) hU2 (by simpa using hD.contDiffOn) k
  have h2 := contDiffOn_bivPartialLeft (m := ∞) hU2 (by simpa using h1) j
  have h3 := contDiffOn_bivPartialLeft (m := ∞) hU2 (by simpa using h2) i
  have hdiag : ContDiffOn ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin n) ↦ (θ, θ))
      (Θ : Set (EuclideanSpace ℝ (Fin n))) :=
    contDiffOn_id.prodMk contDiffOn_id
  exact (h3.comp hdiag fun θ hθ ↦ ⟨hθ, hθ⟩).neg

/-- Smoothness (`C^∞`) of `eguchiDualChristoffel1 D` on `Θ`. -/
theorem contDiffOn_eguchiDualChristoffel1 (hD : IsStatisticalDivergenceOn Θ D)
    (i j k : Fin n) :
    ContDiffOn ℝ ∞ (fun θ ↦ eguchiDualChristoffel1 D θ i j k)
      (Θ : Set (EuclideanSpace ℝ (Fin n))) := by
  have hU2 : IsOpen ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      (Θ : Set (EuclideanSpace ℝ (Fin n)))) := Θ.isOpen.prod Θ.isOpen
  have h1 := contDiffOn_bivPartialRight (m := ∞) hU2 (by simpa using hD.contDiffOn) j
  have h2 := contDiffOn_bivPartialRight (m := ∞) hU2 (by simpa using h1) i
  have h3 := contDiffOn_bivPartialLeft (m := ∞) hU2 (by simpa using h2) k
  have hdiag : ContDiffOn ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin n) ↦ (θ, θ))
      (Θ : Set (EuclideanSpace ℝ (Fin n))) :=
    contDiffOn_id.prodMk contDiffOn_id
  exact (h3.comp hdiag fun θ hθ ↦ ⟨hθ, hθ⟩).neg

/-- Smoothness (`C^∞`) of `eguchiPrimalChristoffel2 D` on `Θ`. -/
theorem contDiffOn_eguchiPrimalChristoffel2 (hD : IsStatisticalDivergenceOn Θ D)
    (i j k : Fin n) :
    ContDiffOn ℝ ∞ (fun θ ↦ eguchiPrimalChristoffel2 D θ i j k)
      (Θ : Set (EuclideanSpace ℝ (Fin n))) := by
  simp only [eguchiPrimalChristoffel2_def, raiseChristoffel_def]
  exact ContDiffOn.sum fun m _ ↦
    (contDiffOn_matrix_inv_entry hD.contDiffOn_eguchiMetricMatrix
      (fun θ hθ ↦ (hD.posDef_eguchiMetric θ hθ).det_pos.ne') k m).mul
      (hD.contDiffOn_eguchiPrimalChristoffel1 i j m)

/-- Smoothness (`C^∞`) of `eguchiDualChristoffel2 D` on `Θ`. -/
theorem contDiffOn_eguchiDualChristoffel2 (hD : IsStatisticalDivergenceOn Θ D)
    (i j k : Fin n) :
    ContDiffOn ℝ ∞ (fun θ ↦ eguchiDualChristoffel2 D θ i j k)
      (Θ : Set (EuclideanSpace ℝ (Fin n))) := by
  simp only [eguchiDualChristoffel2_def, raiseChristoffel_def]
  exact ContDiffOn.sum fun m _ ↦
    (contDiffOn_matrix_inv_entry hD.contDiffOn_eguchiMetricMatrix
      (fun θ hθ ↦ (hD.posDef_eguchiMetric θ hθ).det_pos.ne') k m).mul
      (hD.contDiffOn_eguchiDualChristoffel1 i j m)

/-- Symmetry of `eguchiPrimalChristoffel1` in `(i, j)` by Schwarz's theorem. -/
theorem eguchiPrimalChristoffel1_symm (hD : IsStatisticalDivergenceOn Θ D)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ) (i j k : Fin n) :
    eguchiPrimalChristoffel1 D θ i j k = eguchiPrimalChristoffel1 D θ j i k := by
  have hU2 : IsOpen ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      (Θ : Set (EuclideanSpace ℝ (Fin n)))) := Θ.isOpen.prod Θ.isOpen
  have h1 : ContDiffOn ℝ ∞ (bivPartialRight k D)
      ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Θ : Set (EuclideanSpace ℝ (Fin n)))) :=
    contDiffOn_bivPartialRight (m := ∞) hU2 (by simpa using hD.contDiffOn) k
  have hcd : ContDiffAt ℝ 2 (bivPartialRight k D) (θ, θ) :=
    ((h1.contDiffAt (hU2.mem_nhds ⟨hθ, hθ⟩)).of_le (by simp))
  simp only [eguchiPrimalChristoffel1_def, bivPartialLeft_def]
  exact congrArg Neg.neg (fderiv_biv_comm hcd (coordVec i, 0) (coordVec j, 0))

/-- Symmetry of `eguchiDualChristoffel1` in `(i, j)` by Schwarz's theorem. -/
theorem eguchiDualChristoffel1_symm (hD : IsStatisticalDivergenceOn Θ D)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ) (i j k : Fin n) :
    eguchiDualChristoffel1 D θ i j k = eguchiDualChristoffel1 D θ j i k := by
  have hU2 : IsOpen ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      (Θ : Set (EuclideanSpace ℝ (Fin n)))) := Θ.isOpen.prod Θ.isOpen
  have hev : bivPartialRight i (bivPartialRight j D) =ᶠ[𝓝 (θ, θ)]
      bivPartialRight j (bivPartialRight i D) := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    have hq_cd : ContDiffAt ℝ 2 D q :=
      ((hD.contDiffOn.contDiffAt (hU2.mem_nhds hq)).of_le (by simp))
    exact fderiv_biv_comm hq_cd (0, coordVec i) (0, coordVec j)
  simp only [eguchiDualChristoffel1_def, bivPartialLeft_def, hev.fderiv_eq]

/-- **Coordinate dual metric compatibility of Eguchi's connections**:
`∂_i ({}^D g)_{jk}(θ) = ({}^D Γ)_{ij,k}(θ) + ({}^{D*} Γ)_{ik,j}(θ)`. -/
theorem coordPartial_eguchiMetricMatrix_eq (hD : IsStatisticalDivergenceOn Θ D)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ) (i j k : Fin n) :
    coordPartial i (fun x ↦ eguchiMetricMatrix D x j k) θ =
      eguchiPrimalChristoffel1 D θ i j k + eguchiDualChristoffel1 D θ i k j := by
  have hU2 : IsOpen ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      (Θ : Set (EuclideanSpace ℝ (Fin n)))) := Θ.isOpen.prod Θ.isOpen
  let F := bivPartialLeft j (bivPartialRight k D)
  have hRk : ContDiffOn ℝ ∞ (bivPartialRight k D)
      ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Θ : Set (EuclideanSpace ℝ (Fin n)))) :=
    contDiffOn_bivPartialRight (m := ∞) hU2 (by simpa using hD.contDiffOn) k
  have hF_cd : ContDiffOn ℝ ∞ F
      ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Θ : Set (EuclideanSpace ℝ (Fin n)))) :=
    contDiffOn_bivPartialLeft (m := ∞) hU2 (by simpa using hRk) j
  have hF_diff : DifferentiableAt ℝ F (θ, θ) :=
    ((hF_cd.differentiableOn (by simp)) (θ, θ) ⟨hθ, hθ⟩).differentiableAt
      (hU2.mem_nhds ⟨hθ, hθ⟩)
  let diagCLM : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)
  have hF_diag : HasFDerivAt F (fderiv ℝ F (diagCLM θ)) (diagCLM θ) := hF_diff.hasFDerivAt
  have hdiag : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ -(F (diagCLM x)))
      (-((fderiv ℝ F (diagCLM θ)).comp diagCLM)) θ :=
    (hF_diag.comp θ (diagCLM.hasFDerivAt (x := θ))).neg
  have h1 : coordPartial i (fun x ↦ eguchiMetricMatrix D x j k) θ =
      -(fderiv ℝ F (θ, θ) (coordVec i, 0) + fderiv ℝ F (θ, θ) (0, coordVec i)) := by
    change coordPartial i (fun x ↦ -(F (diagCLM x))) θ = _
    rw [coordPartial_def, hdiag.fderiv]
    have hsplit : (coordVec i, coordVec i) =
        ((coordVec i, (0 : EuclideanSpace ℝ (Fin n))) + (0, coordVec i)) := by simp
    simp only [neg_apply, ContinuousLinearMap.comp_apply, diagCLM,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
    rw [hsplit, map_add]
  have hRk2 : ContDiffAt ℝ 2 (bivPartialRight k D) (θ, θ) :=
    ((hRk.contDiffAt (hU2.mem_nhds ⟨hθ, hθ⟩)).of_le (by simp))
  have hcomm2 : fderiv ℝ F (θ, θ) (0, coordVec i) =
      bivPartialLeft j (bivPartialRight i (bivPartialRight k D)) (θ, θ) :=
    fderiv_biv_comm hRk2 (0, coordVec i) (coordVec j, 0)
  have hleft : fderiv ℝ F (θ, θ) (coordVec i, 0) =
      bivPartialLeft i (bivPartialLeft j (bivPartialRight k D)) (θ, θ) := rfl
  rw [h1, hleft, hcomm2, eguchiPrimalChristoffel1_def, eguchiDualChristoffel1_def]
  ring

/-- **Eguchi's Riemannian metric** on `Θ` as a `ContMDiffRiemannianMetric`. -/
def eguchiRiemannianMetric (hD : IsStatisticalDivergenceOn Θ D) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : Θ ↦ TangentSpace (𝓡 n) x) :=
  openMatrixRiemannianMetric Θ (eguchiMetricMatrix D)
    hD.contDiffOn_eguchiMetricMatrix hD.posDef_eguchiMetric

/-- **Eguchi's primal affine connection** `${}^D \nabla` on `Θ`. -/
def eguchiPrimalConnection (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (fun x : Θ ↦ TangentSpace (𝓡 n) x) :=
  openChristoffelConnection Θ (eguchiPrimalChristoffel2 D)

/-- **Eguchi's dual affine connection** `${}^{D*} \nabla` on `Θ`. -/
def eguchiDualConnection (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) :
    CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (fun x : Θ ↦ TangentSpace (𝓡 n) x) :=
  openChristoffelConnection Θ (eguchiDualChristoffel2 D)

/-- Both Eguchi connections `${}^D \nabla` and `${}^{D*} \nabla` are torsion-free on `Θ`. -/
theorem isTorsionFree_eguchiConnections (hD : IsStatisticalDivergenceOn Θ D) :
    (eguchiPrimalConnection Θ D).IsTorsionFree ∧
      (eguchiDualConnection Θ D).IsTorsionFree := by
  rw [eguchiPrimalConnection, eguchiDualConnection,
    isTorsionFree_openChristoffelConnection_iff, isTorsionFree_openChristoffelConnection_iff]
  refine ⟨fun x hx i j k ↦ ?_, fun x hx i j k ↦ ?_⟩
  · simp only [eguchiPrimalChristoffel2_def, raiseChristoffel_def,
      hD.eguchiPrimalChristoffel1_symm hx i j]
  · simp only [eguchiDualChristoffel2_def, raiseChristoffel_def,
      hD.eguchiDualChristoffel1_symm hx i j]

/-- **Eguchi's dual metric compatibility theorem**: `${}^D \nabla` and `${}^{D*} \nabla` form a
conjugate pair (`AreConjugateConnections`) with respect to
`hD.eguchiRiemannianMetric.toNondegenerateMetric`. -/
theorem areConjugateConnections_eguchiConnections (hD : IsStatisticalDivergenceOn Θ D) :
    hD.eguchiRiemannianMetric.toNondegenerateMetric.AreConjugateConnections
      (eguchiPrimalConnection Θ D) (eguchiDualConnection Θ D) := by
  rw [eguchiRiemannianMetric, eguchiPrimalConnection, eguchiDualConnection]
  change (openMatrixRiemannianMetric Θ (eguchiMetricMatrix D) _ _).toNondegenerateMetric
      |>.AreConjugateConnections
        (openChristoffelConnection Θ
          (raiseChristoffel (eguchiMetricMatrix D) (eguchiPrimalChristoffel1 D)))
        (openChristoffelConnection Θ
          (raiseChristoffel (eguchiMetricMatrix D) (eguchiDualChristoffel1 D)))
  rw [areConjugateConnections_openChristoffelConnection_iff]
  exact fun x hx i j k ↦ hD.coordPartial_eguchiMetricMatrix_eq hx i j k

/-- Both `${}^D \nabla` and `${}^{D*} \nabla` are statistical connections
(`IsStatisticalConnection`, i.e. torsion-free Codazzi connections) for Eguchi's metric, and their
arithmetic mean `(1/2)({}^D \nabla + {}^{D*} \nabla)` is a Levi-Civita connection of Eguchi's
metric. -/
theorem isStatistical_and_midpoint_isLeviCivita_eguchiConnections
    (hD : IsStatisticalDivergenceOn Θ D) :
    hD.eguchiRiemannianMetric.toNondegenerateMetric.IsStatisticalConnection
        (eguchiPrimalConnection Θ D) ∧
      hD.eguchiRiemannianMetric.toNondegenerateMetric.IsStatisticalConnection
        (eguchiDualConnection Θ D) ∧
      hD.eguchiRiemannianMetric.toNondegenerateMetric.IsLeviCivitaConnection
        ((eguchiPrimalConnection Θ D).affineCombination (eguchiDualConnection Θ D)
          (fun _ ↦ 1 / 2)) := by
  let gM := hD.eguchiRiemannianMetric.toNondegenerateMetric
  have hconj := hD.areConjugateConnections_eguchiConnections
  obtain ⟨ht1, ht2⟩ := hD.isTorsionFree_eguchiConnections
  have htConj : (gM.conjugateConnection (eguchiPrimalConnection Θ D)).IsTorsionFree := by
    rw [CovariantDerivative.isTorsionFree_iff]
    intro X Y x hX hY
    rw [← hconj.apply_eq_conjugateConnection hY (X x),
      ← hconj.apply_eq_conjugateConnection hX (Y x)]
    exact (CovariantDerivative.isTorsionFree_iff _).mp ht2 hX hY
  have hstat1 : gM.IsStatisticalConnection (eguchiPrimalConnection Θ D) :=
    (gM.isStatisticalConnection_iff _).mpr
      ⟨ht1, (gM.isTorsionFree_conjugateConnection_iff_isCodazziPair ht1).mp htConj⟩
  have hconjSymm : gM.AreConjugateConnections
      (eguchiDualConnection Θ D) (eguchiPrimalConnection Θ D) :=
    (gM.areConjugateConnections_comm _ _).mp hconj
  have htConj2 : (gM.conjugateConnection (eguchiDualConnection Θ D)).IsTorsionFree := by
    rw [CovariantDerivative.isTorsionFree_iff]
    intro X Y x hX hY
    rw [← hconjSymm.apply_eq_conjugateConnection hY (X x),
      ← hconjSymm.apply_eq_conjugateConnection hX (Y x)]
    exact (CovariantDerivative.isTorsionFree_iff _).mp ht1 hX hY
  have hstat2 : gM.IsStatisticalConnection (eguchiDualConnection Θ D) :=
    (gM.isStatisticalConnection_iff _).mpr
      ⟨ht2, (gM.isTorsionFree_conjugateConnection_iff_isCodazziPair ht2).mp htConj2⟩
  exact ⟨hstat1, hstat2, hconj.isLeviCivitaConnection_midpoint ht1 ht2⟩

/-- First-kind Christoffel midpoint identity for Eguchi's connections:
`(1 / 2) * (({}^D Γ)_{ij,m}(θ) + ({}^{D*} Γ)_{ij,m}(θ)) = Γ^{LC}_{ij,m}(θ)` for Eguchi's metric. -/
theorem midpoint_eguchiChristoffel1_eq_leviCivita (hD : IsStatisticalDivergenceOn Θ D)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ) (i j m : Fin n) :
    (1 / 2 : ℝ) * (eguchiPrimalChristoffel1 D θ i j m + eguchiDualChristoffel1 D θ i j m) =
      leviCivitaChristoffel1 (eguchiMetricMatrix D) θ i j m := by
  have hLC_mid := (hD.isStatistical_and_midpoint_isLeviCivita_eguchiConnections).2.2
  have hLC_std := isLeviCivitaConnection_openChristoffelConnection Θ (eguchiMetricMatrix D)
    hD.contDiffOn_eguchiMetricMatrix hD.posDef_eguchiMetric
  let x : Θ := ⟨θ, hθ⟩
  have hYj : MDiffAt (T% (openCoordVecField Θ j)) x :=
    (contMDiff_openCoordVecField Θ j x).mdifferentiableAt (by simp)
  have heq_vec := hLC_mid.uniqueness hLC_std hYj (openCoordVecField Θ i x)
  rw [eguchiPrimalConnection, eguchiDualConnection, ← openChristoffelConnection_midpoint_eq]
    at heq_vec
  have h2nd : ∀ k : Fin n,
      (1 / 2 : ℝ) * (eguchiPrimalChristoffel2 D θ i j k + eguchiDualChristoffel2 D θ i j k) =
        leviCivitaChristoffel2 (eguchiMetricMatrix D) θ i j k := fun k ↦ by
    have hk := congrArg (openCoordCoframe x k) heq_vec
    simpa only [openChristoffelConnection_coframe_pairing] using hk
  have hlow : (∑ k : Fin n, eguchiMetricMatrix D θ m k *
      ((1 / 2 : ℝ) * (eguchiPrimalChristoffel2 D θ i j k + eguchiDualChristoffel2 D θ i j k))) =
      ∑ k : Fin n, eguchiMetricMatrix D θ m k *
        leviCivitaChristoffel2 (eguchiMetricMatrix D) θ i j k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [h2nd k]
  have hlhs : (∑ k : Fin n, eguchiMetricMatrix D θ m k *
      ((1 / 2 : ℝ) * (eguchiPrimalChristoffel2 D θ i j k + eguchiDualChristoffel2 D θ i j k))) =
      (1 / 2 : ℝ) * (eguchiPrimalChristoffel1 D θ i j m + eguchiDualChristoffel1 D θ i j m) := by
    have hsplit : (∑ k : Fin n, eguchiMetricMatrix D θ m k *
        ((1 / 2 : ℝ) * (eguchiPrimalChristoffel2 D θ i j k + eguchiDualChristoffel2 D θ i j k))) =
        (1 / 2 : ℝ) * ((∑ k : Fin n, eguchiMetricMatrix D θ m k *
          eguchiPrimalChristoffel2 D θ i j k) +
        (∑ k : Fin n, eguchiMetricMatrix D θ m k *
          eguchiDualChristoffel2 D θ i j k)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    congr 1
    simp only [eguchiPrimalChristoffel2_def, eguchiDualChristoffel2_def]
    rw [sum_mul_raiseChristoffel (hD.posDef_eguchiMetric θ hθ),
      sum_mul_raiseChristoffel (hD.posDef_eguchiMetric θ hθ)]
  have hrhs : (∑ k : Fin n, eguchiMetricMatrix D θ m k *
      leviCivitaChristoffel2 (eguchiMetricMatrix D) θ i j k) =
      leviCivitaChristoffel1 (eguchiMetricMatrix D) θ i j m := by
    simp only [leviCivitaChristoffel2_def]
    rw [sum_mul_raiseChristoffel (hD.posDef_eguchiMetric θ hθ)]
  rw [hlhs, hrhs] at hlow
  exact hlow

/-- Second-kind Christoffel midpoint identity for Eguchi's connections:
`(1 / 2) * (({}^D Γ)^k_{ij}(θ) + ({}^{D*} Γ)^k_{ij}(θ)) = Γ^{LC,k}_{ij}(θ)`. -/
theorem midpoint_eguchiChristoffel2_eq_leviCivita (hD : IsStatisticalDivergenceOn Θ D)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ) (i j k : Fin n) :
    (1 / 2 : ℝ) * (eguchiPrimalChristoffel2 D θ i j k + eguchiDualChristoffel2 D θ i j k) =
      leviCivitaChristoffel2 (eguchiMetricMatrix D) θ i j k := by
  simp only [eguchiPrimalChristoffel2_def, eguchiDualChristoffel2_def,
    leviCivitaChristoffel2_def, raiseChristoffel_def]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← hD.midpoint_eguchiChristoffel1_eq_leviCivita hθ i j m]
  ring

end IsStatisticalDivergenceOn

private theorem eguchiPrimalChristoffel1_eq_dual_of_symm {Θ : Opens (EuclideanSpace ℝ (Fin n))}
    {D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : IsStatisticalDivergenceOn Θ D)
    (hsym : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, D (θ, θ') = D (θ', θ))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ) (i j k : Fin n) :
    eguchiPrimalChristoffel1 D θ i j k = eguchiDualChristoffel1 D θ i j k := by
  let S : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)
  have hU2 : IsOpen ((Θ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      (Θ : Set (EuclideanSpace ℝ (Fin n)))) := Θ.isOpen.prod Θ.isOpen
  have hRj : ContDiffOn ℝ ∞ (bivPartialRight j D) ((Θ : Set _) ×ˢ (Θ : Set _)) :=
    contDiffOn_bivPartialRight (m := ∞) hU2 (by simpa using hD.contDiffOn) j
  have hstep2 : (bivPartialRight i (bivPartialRight j D)) ∘ S =ᶠ[𝓝 (θ, θ)]
      bivPartialLeft i (bivPartialLeft j D) := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    have hev_q : (bivPartialRight j D) ∘ S =ᶠ[𝓝 q] bivPartialLeft j D := by
      filter_upwards [hU2.mem_nhds hq] with r hr
      have hev_r : D ∘ S =ᶠ[𝓝 r] D := by
        filter_upwards [hU2.mem_nhds hr] with w hw
        exact (hsym w.1 hw.1 w.2 hw.2).symm
      have hd_Sr : DifferentiableAt ℝ D (S r) :=
        ((hD.contDiffOn.differentiableOn (by simp)) (S r) ⟨hr.2, hr.1⟩).differentiableAt
          (hU2.mem_nhds ⟨hr.2, hr.1⟩)
      have hcomp := (hd_Sr.hasFDerivAt.comp r S.hasFDerivAt).fderiv
      rw [hev_r.fderiv_eq] at hcomp
      simpa [S, bivPartialRight_def, bivPartialLeft_def] using
        (DFunLike.congr_fun hcomp (coordVec j, 0)).symm
    have hd_Sq : DifferentiableAt ℝ (bivPartialRight j D) (S q) :=
      ((hRj.differentiableOn (by simp)) (S q) ⟨hq.2, hq.1⟩).differentiableAt
        (hU2.mem_nhds ⟨hq.2, hq.1⟩)
    have hcomp := (hd_Sq.hasFDerivAt.comp q S.hasFDerivAt).fderiv
    rw [hev_q.fderiv_eq] at hcomp
    simpa [S, bivPartialRight_def, bivPartialLeft_def] using
      (DFunLike.congr_fun hcomp (coordVec i, 0)).symm
  have hRij : ContDiffOn ℝ ∞ (bivPartialRight i (bivPartialRight j D))
      ((Θ : Set _) ×ˢ (Θ : Set _)) :=
    contDiffOn_bivPartialRight (m := ∞) hU2 (by simpa using hRj) i
  have hd_S0 : DifferentiableAt ℝ (bivPartialRight i (bivPartialRight j D)) (S (θ, θ)) :=
    ((hRij.differentiableOn (by simp)) (θ, θ) ⟨hθ, hθ⟩).differentiableAt (hU2.mem_nhds ⟨hθ, hθ⟩)
  have hcomp3 := (hd_S0.hasFDerivAt.comp (θ, θ) S.hasFDerivAt).fderiv
  rw [hstep2.fderiv_eq] at hcomp3
  have h3 : bivPartialLeft k (bivPartialRight i (bivPartialRight j D)) (θ, θ) =
      bivPartialRight k (bivPartialLeft i (bivPartialLeft j D)) (θ, θ) := by
    simpa [S, bivPartialLeft_def, bivPartialRight_def] using
      (DFunLike.congr_fun hcomp3 (0, coordVec k)).symm
  have hLj : ContDiffOn ℝ ∞ (bivPartialLeft j D) ((Θ : Set _) ×ˢ (Θ : Set _)) :=
    contDiffOn_bivPartialLeft (m := ∞) hU2 (by simpa using hD.contDiffOn) j
  have hcomm_ik : bivPartialRight k (bivPartialLeft i (bivPartialLeft j D)) (θ, θ) =
      bivPartialLeft i (bivPartialRight k (bivPartialLeft j D)) (θ, θ) :=
    fderiv_biv_comm ((hLj.contDiffAt (hU2.mem_nhds ⟨hθ, hθ⟩)).of_le (by simp))
      (0, coordVec k) (coordVec i, 0)
  have hev_jk : bivPartialRight k (bivPartialLeft j D) =ᶠ[𝓝 (θ, θ)]
      bivPartialLeft j (bivPartialRight k D) := by
    filter_upwards [hU2.mem_nhds ⟨hθ, hθ⟩] with q hq
    exact fderiv_biv_comm ((hD.contDiffOn.contDiffAt (hU2.mem_nhds hq)).of_le (by simp))
      (0, coordVec k) (coordVec j, 0)
  rw [eguchiDualChristoffel1_def, h3, hcomm_ik, eguchiPrimalChristoffel1_def,
    bivPartialLeft_def, bivPartialLeft_def, hev_jk.fderiv_eq]

/-- Symmetric divergence implies self-dual Eguchi connections: if `D(θ, θ') = D(θ', θ)` on `Θ ×ˢ Θ`,
then `eguchiPrimalChristoffel1 D θ = eguchiDualChristoffel1 D θ`,
`eguchiPrimalChristoffel2 D θ = eguchiDualChristoffel2 D θ`, and both equal the Levi-Civita
connection of `eguchiMetricMatrix D`. -/
theorem eguchi_self_dual_of_symm {Θ : Opens (EuclideanSpace ℝ (Fin n))}
    {D : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : IsStatisticalDivergenceOn Θ D)
    (hsym : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, D (θ, θ') = D (θ', θ))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ) (i j k : Fin n) :
    eguchiPrimalChristoffel1 D θ i j k = eguchiDualChristoffel1 D θ i j k ∧
      eguchiPrimalChristoffel2 D θ i j k = eguchiDualChristoffel2 D θ i j k ∧
      eguchiPrimalChristoffel2 D θ i j k =
        leviCivitaChristoffel2 (eguchiMetricMatrix D) θ i j k := by
  have h1 := eguchiPrimalChristoffel1_eq_dual_of_symm hD hsym hθ i j k
  have h2 : eguchiPrimalChristoffel2 D θ i j k = eguchiDualChristoffel2 D θ i j k := by
    simp only [eguchiPrimalChristoffel2_def, eguchiDualChristoffel2_def, raiseChristoffel_def]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [eguchiPrimalChristoffel1_eq_dual_of_symm hD hsym hθ i j m]
  have hmid := hD.midpoint_eguchiChristoffel2_eq_leviCivita hθ i j k
  exact ⟨h1, h2, by linarith⟩

end EguchiGeometry

end Papers.arxiv_2506_12028
