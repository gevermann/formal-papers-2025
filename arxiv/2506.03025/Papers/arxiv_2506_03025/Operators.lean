module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Francesco Dell'Accio,
   Wolfgang Erb, Federico Nudo, "Bivariate polynomial histopolation techniques on Padua, Fekete
   and Leja triangles", arXiv:2506.03025, https://arxiv.org/abs/2506.03025v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03025.Benchmarks
public import Papers.arxiv_2506_03025.FeketeLeja

/-!
# Named Padua, Approximate Fekete, and Discrete Leja Histopolation and Regression Operators

Formalization of the six concrete polynomial histopolation and histopolation-regression operators
introduced in Sections 2.3, 2.4, and 3.3 and Algorithm 4 of Ludovico Bruni Bruno, Francesco
Dell'Accio, Wolfgang Erb, and Federico Nudo, *Bivariate polynomial histopolation techniques on
Padua, Fekete and Leja triangles* (`arXiv:2506.03025v1`):

* `paduaHistopolationPolyOp`, `paduaHistopolationCLM` (`\Pi_m^{\mathrm{Pad}}`,
  `\eqref{ea:histopolationPadua}`) and `paduaHistopolationRegressionPolyOp`,
  `paduaHistopolationRegressionCLM` (`\hat{\Pi}_d^{\mathrm{Pad}}`, `\eqref{operatorPhat}`) on
  `paduaSquare = [-1, 1]²`.
* `feketeHistopolationPolyOp`, `feketeHistopolationCLM` (`\Pi_m^{\mathrm{Fek}}`, `paper.tex:898`)
  and `feketeHistopolationRegressionPolyOp`, `feketeHistopolationRegressionCLM`
  (`\hat{\Pi}_d^{\mathrm{Fek}}`, `\eqref{operatorPhatFek}`) on any compact triangulated domain `Ω`.
* `lejaHistopolationPolyOp`, `lejaHistopolationCLM` (`\Pi_m^{\mathrm{Leja}}`, `paper.tex:911`)
  and `lejaHistopolationRegressionPolyOp`, `lejaHistopolationRegressionCLM`
  (`\hat{\Pi}_d^{\mathrm{Leja}}`, `\eqref{operatorPhatLeja}`) on any compact triangulated domain
  `Ω`.

## Main declarations

* `histopolationPolyOp_eq_sum_generalizedVandermonde_inv`: basis-expansion representation
  `Π_m[f] = ∑_j (V⁻¹ d)_j p_j` of exact histopolation (`paper.tex:898-900, 910-913`).
* `paduaHistopolationPolyOp`, `paduaHistopolationCLM`,
  `norm_paduaHistopolationCLM_eq_lebesgueConst`, `exists_paduaHistopolationCLM_norm_le_log_sq`:
  Padua histopolation operator, Lebesgue constant equality, and `O((ln m)²)` operator-norm bound.
* `paduaHistopolationRegressionPolyOp`, `paduaHistopolationRegressionCLM`,
  `paduaHistopolationRegressionCLM_idemp`,
  `exists_best_poly_paduaHistopolationRegressionCLM_lebesgue_inequality`,
  `paduaHistopolationRegressionCLM_norm_le_sharp`, `paduaHistopolationRegressionCLM_reorder_eq`:
  Padua histopolation-regression projector, Lebesgue inequality, matrix `1`-norm bound, and
  Algorithm 4 row-reordering equivalence.
* `feketeHistopolationPolyOp`, `feketeHistopolationCLM`,
  `norm_feketeHistopolationCLM_eq_lebesgueConst`, `feketeHistopolationRegressionPolyOp`,
  `feketeHistopolationRegressionCLM`, `feketeHistopolationRegressionCLM_idemp`,
  `exists_best_poly_feketeHistopolationRegressionCLM_lebesgue_inequality`,
  `feketeHistopolationRegressionCLM_norm_le_sharp`, `feketeHistopolationRegressionCLM_reorder_eq`:
  approximate Fekete histopolation and histopolation-regression operators on general domains `Ω`.
* `lejaHistopolationPolyOp`, `lejaHistopolationCLM`,
  `norm_lejaHistopolationCLM_eq_lebesgueConst`, `lejaHistopolationRegressionPolyOp`,
  `lejaHistopolationRegressionCLM`, `lejaHistopolationRegressionCLM_idemp`,
  `exists_best_poly_lejaHistopolationRegressionCLM_lebesgue_inequality`,
  `lejaHistopolationRegressionCLM_norm_le_sharp`, `lejaHistopolationRegressionCLM_reorder_eq`:
  discrete Leja histopolation and histopolation-regression operators on general domains `Ω`.

## Source correspondence

* `paper.tex` (`arXiv:2506.03025v1`):
  * Eq. `\eqref{ea:histopolationPadua}`, Propositions `\ref{prop:stability}`,
    `\ref{prop:intnorm}`, `\ref{prop:stability2}`: `paduaHistopolationPolyOp`,
    `paduaHistopolationCLM`, `norm_paduaHistopolationCLM_eq_lebesgueConst`,
    `exists_paduaHistopolationCLM_norm_le_log_sq`.
  * Eq. `\eqref{operatorPhat}`, `\eqref{cind2}`, `\eqref{eq:lebesguelikeinequality}`,
    Proposition `\ref{Thm:EstimateOfNorm}`: `paduaHistopolationRegressionPolyOp`,
    `paduaHistopolationRegressionCLM`, `paduaHistopolationRegressionCLM_idemp`,
    `exists_best_poly_paduaHistopolationRegressionCLM_lebesgue_inequality`,
    `paduaHistopolationRegressionCLM_norm_le_sharp`.
  * Section 3.3 (`\eqref{operatorPhatFek}`, `\eqref{operatorPhatLeja}`) and Algorithm
    `\ref{algfinal}`: `feketeHistopolationCLM`, `feketeHistopolationRegressionCLM`,
    `lejaHistopolationCLM`, `lejaHistopolationRegressionCLM`, and `*_reorder_eq`.

## Formalization Notes

None (all operator-norm bounds use the corrected `(N - M)` formula from `Regression.lean`, and the
`O((ln m)²)` Padua histopolation bound includes `2 ≤ m` from `PaduaHistopolation.lean`).
-/

public section

namespace Papers.arxiv_2506_03025

open MeasureTheory Set
open scoped BigOperators Matrix

/-! ### 1. Basis-Expansion Formula for Exact Histopolation -/

/-- Basis-expansion formula `Π_m[f] = ∑_j (V⁻¹ d)_j B_j` for the exact histopolation polynomial in
terms of the inverse generalized Vandermonde matrix `V⁻¹` of any basis `B` of `ℙ_m(ℝ²)`. -/
theorem histopolationPolyOp_eq_sum_generalizedVandermonde_inv {Ω : Set Vec2} {m : ℕ}
    (B : Module.Basis (Fin (paduaDim m)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m))
    {t : Fin (paduaDim m) → Tri2} (huni : IsHistopolationUnisolvent m t)
    (ht_sub : ∀ i : Fin (paduaDim m), (t i).closedInterior ⊆ Ω) (f : C(Ω, ℝ)) :
    histopolationPolyOp huni ht_sub f =
      ∑ j : Fin (paduaDim m),
        ((generalizedVandermonde (fun k ↦ (B k).1) t)⁻¹ *ᵥ
          fun i ↦ triangleAvgLinearMap (t i) (ht_sub i) f) j • B j := by
  rw [histopolationPolyOp_def]
  apply Subtype.ext
  rw [Submodule.coe_sum, Submodule.coe_sum]
  simp_rw [Submodule.coe_smul, histopolationLagrangeBasis_eq_sum_inv_generalizedVandermonde B huni,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mul_comm]

/-! ### 2. Padua Histopolation and Histopolation-Regression Operators -/

/-- Reduced regression matrix `A = W₂ - W₁ R₁⁻¹ R₂` in the direct-elimination operator-norm
estimate. -/
noncomputable def regressionReducedMatrix {N M D K : ℕ}
    (W : Matrix (Fin N) (Fin D) ℝ) (e : Fin M ⊕ Fin K ≃ Fin D)
    (R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ) :
    Matrix (Fin N) (Fin K) ℝ :=
  W.submatrix id (e ∘ Sum.inr) - W.submatrix id (e ∘ Sum.inl) * R₁⁻¹ * R₂

/-- Unapplied definitional equation for `regressionReducedMatrix`. -/
theorem regressionReducedMatrix_def {N M D K : ℕ}
    (W : Matrix (Fin N) (Fin D) ℝ) (e : Fin M ⊕ Fin K ≃ Fin D)
    (R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ) :
    regressionReducedMatrix W e R₁ R₂ =
      W.submatrix id (e ∘ Sum.inr) - W.submatrix id (e ∘ Sum.inl) * R₁⁻¹ * R₂ := by
  rw [regressionReducedMatrix]

/-- Unconstrained-block `1`-norm factor `η_d` (with residual row count `L`) in the
histopolation-regression operator-norm estimate. -/
noncomputable def regressionEtaBound {N M D K : ℕ} (L : ℕ)
    (W : Matrix (Fin N) (Fin D) ℝ) (e : Fin M ⊕ Fin K ≃ Fin D)
    (Q R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ) : ℝ :=
  matrixOneNorm (((regressionReducedMatrix W e R₁ R₂)ᵀ *
    regressionReducedMatrix W e R₁ R₂)⁻¹ * (regressionReducedMatrix W e R₁ R₂)ᵀ) *
    ((L : ℝ) + (M : ℝ) * matrixOneNorm (W.submatrix id (e ∘ Sum.inl) * R₁⁻¹ * Qᵀ))

/-- Unapplied definitional equation for `regressionEtaBound`. -/
theorem regressionEtaBound_def {N M D K : ℕ} (L : ℕ)
    (W : Matrix (Fin N) (Fin D) ℝ) (e : Fin M ⊕ Fin K ≃ Fin D)
    (Q R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ) :
    regressionEtaBound L W e Q R₁ R₂ =
      matrixOneNorm (((regressionReducedMatrix W e R₁ R₂)ᵀ *
        regressionReducedMatrix W e R₁ R₂)⁻¹ * (regressionReducedMatrix W e R₁ R₂)ᵀ) *
        ((L : ℝ) + (M : ℝ) * matrixOneNorm (W.submatrix id (e ∘ Sum.inl) * R₁⁻¹ * Qᵀ)) := by
  rw [regressionEtaBound]

/-- Constrained-block `1`-norm factor `ζ_d` in the histopolation-regression operator-norm
estimate. -/
noncomputable def regressionZetaBound {N M D K : ℕ} (L : ℕ)
    (W : Matrix (Fin N) (Fin D) ℝ) (e : Fin M ⊕ Fin K ≃ Fin D)
    (Q R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ) : ℝ :=
  matrixOneNorm R₁⁻¹ *
    ((M : ℝ) * matrixOneNorm Qᵀ + matrixOneNorm R₂ * regressionEtaBound L W e Q R₁ R₂)

/-- Unapplied definitional equation for `regressionZetaBound`. -/
theorem regressionZetaBound_def {N M D K : ℕ} (L : ℕ)
    (W : Matrix (Fin N) (Fin D) ℝ) (e : Fin M ⊕ Fin K ≃ Fin D)
    (Q R₁ : Matrix (Fin M) (Fin M) ℝ) (R₂ : Matrix (Fin M) (Fin K) ℝ) :
    regressionZetaBound L W e Q R₁ R₂ =
      matrixOneNorm R₁⁻¹ *
        ((M : ℝ) * matrixOneNorm Qᵀ + matrixOneNorm R₂ * regressionEtaBound L W e Q R₁ R₂) := by
  rw [regressionZetaBound]

/-- Polynomial-valued Padua histopolation operator `Π_m^Pad : C([-1, 1]², ℝ) →ₗ[ℝ] ℙ_m(ℝ²)`. -/
noncomputable def paduaHistopolationPolyOp {N m : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m)) :
    C(paduaSquare, ℝ) →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
  histopolationPolyOp huni (paduaTrianglesFin_subset_paduaSquare 𝒯 m)

/-- Unapplied definitional equation for `paduaHistopolationPolyOp`. -/
theorem paduaHistopolationPolyOp_def {N m : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m)) :
    paduaHistopolationPolyOp 𝒯 huni =
      histopolationPolyOp huni (paduaTrianglesFin_subset_paduaSquare 𝒯 m) := by
  rw [paduaHistopolationPolyOp]

/-- Continuous linear Padua histopolation operator
`Π_m^Pad : C([-1, 1]², ℝ) →L[ℝ] C([-1, 1]², ℝ)`. -/
noncomputable def paduaHistopolationCLM {N m : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m)) :
    C(paduaSquare, ℝ) →L[ℝ] C(paduaSquare, ℝ) :=
  histopolationCLM huni (paduaTrianglesFin_subset_paduaSquare 𝒯 m)

/-- Unapplied definitional equation for `paduaHistopolationCLM`. -/
theorem paduaHistopolationCLM_def {N m : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m)) :
    paduaHistopolationCLM 𝒯 huni =
      histopolationCLM huni (paduaTrianglesFin_subset_paduaSquare 𝒯 m) := by
  rw [paduaHistopolationCLM]

/-- Pointwise evaluation of `paduaHistopolationCLM`. -/
@[simp, grind =]
theorem paduaHistopolationCLM_apply {N m : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m))
    (f : C(paduaSquare, ℝ)) (x : paduaSquare) :
    paduaHistopolationCLM 𝒯 huni f x =
      evalVec2 (paduaHistopolationPolyOp 𝒯 huni f).1 x.1 := by
  rw [paduaHistopolationCLM_def, paduaHistopolationPolyOp_def, histopolationCLM_apply]

/-- Exact cell-average histopolation of `paduaHistopolationPolyOp` on every Padua triangle
`paduaTriangle 𝒯 idx`. -/
@[simp]
theorem triangleAvg_paduaHistopolationPolyOp {N m : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m))
    (f : C(paduaSquare, ℝ)) (idx : PaduaIndex m) :
    triangleAvg (paduaTriangle 𝒯 idx) (evalVec2 (paduaHistopolationPolyOp 𝒯 huni f).1) =
      triangleAvgLinearMap (paduaTriangle 𝒯 idx) (paduaTriangle_subset_paduaSquare 𝒯 idx) f := by
  let i := paduaIndexEquivFin m idx
  have htri : paduaTriangle 𝒯 idx = paduaTrianglesFin 𝒯 m i := by
    simp [i, paduaTrianglesFin_def]
  have h1 := triangleAvg_histopolationPolyOp huni (paduaTrianglesFin_subset_paduaSquare 𝒯 m) f i
  simpa only [paduaHistopolationPolyOp_def, ← htri] using h1

/-- Exact polynomial reproduction for `paduaHistopolationPolyOp`. -/
@[simp]
theorem paduaHistopolationPolyOp_polyToContinuousMap {N m : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m))
    (p : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) :
    paduaHistopolationPolyOp 𝒯 huni (polyToContinuousMap paduaSquare p) = p :=
  histopolationPolyOp_polyToContinuousMap huni (paduaTrianglesFin_subset_paduaSquare 𝒯 m) p

/-- Projector idempotence of `paduaHistopolationCLM`. -/
@[simp]
theorem paduaHistopolationCLM_idemp {N m : ℕ} (𝒯 : PlanarTriangulation paduaSquare N)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m)) (f : C(paduaSquare, ℝ)) :
    paduaHistopolationCLM 𝒯 huni (paduaHistopolationCLM 𝒯 huni f) =
      paduaHistopolationCLM 𝒯 huni f := by
  ext x
  have hpoly : polyToContinuousMap paduaSquare (paduaHistopolationPolyOp 𝒯 huni f) =
      paduaHistopolationCLM 𝒯 huni f := by
    ext y
    change evalVec2 (paduaHistopolationPolyOp 𝒯 huni f).1 y.1 =
      paduaHistopolationCLM 𝒯 huni f y
    exact (paduaHistopolationCLM_apply 𝒯 huni f y).symm
  rw [paduaHistopolationCLM_apply, paduaHistopolationCLM_apply, ← hpoly,
    paduaHistopolationPolyOp_polyToContinuousMap]

/-- Equality of the operator norm `‖paduaHistopolationCLM 𝒯 huni‖` and the Padua histopolation
Lebesgue constant when `paduaAttributedIndex 𝒯` is injective. -/
theorem norm_paduaHistopolationCLM_eq_lebesgueConst {N m : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N)
    (hinj : Function.Injective (paduaAttributedIndex (m := m) 𝒯))
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m)) :
    ‖paduaHistopolationCLM 𝒯 huni‖ =
      histopolationLebesgueConst paduaSquare m (paduaTrianglesFin 𝒯 m) huni :=
  norm_histopolationCLM_eq_lebesgueConst huni (paduaTrianglesFin_subset_paduaSquare 𝒯 m)
    ((pairwise_disjoint_interior_iff_volume_inter_eq_zero (paduaTrianglesFin 𝒯 m)).mp
      (pairwise_disjoint_interior_paduaTrianglesFin 𝒯 hinj))

/-- Combined unisolvence and `O((ln m)²)` operator-norm bound for `paduaHistopolationCLM` when
`2 ≤ m` and `𝒯.maxEdgeLength` satisfies the mesh-refinement condition. -/
theorem exists_paduaHistopolationCLM_norm_le_log_sq {m N : ℕ}
    (𝒯 : PlanarTriangulation paduaSquare N) (hm : 2 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hhmax : 𝒯.maxEdgeLength <
      min (α / (2 * paduaLebesgueConstFactor * ((m : ℝ) * Real.log (m : ℝ)) ^ 2))
        (Real.sqrt 2 * (1 - Real.cos (Real.pi / (m + 1 : ℝ))))) :
    ∃ huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m),
      ‖paduaHistopolationCLM 𝒯 huni‖ =
        histopolationLebesgueConst paduaSquare m (paduaTrianglesFin 𝒯 m) huni ∧
      ‖paduaHistopolationCLM 𝒯 huni‖ ≤
        (paduaLebesgueConstFactor / (1 - α)) * (Real.log (m : ℝ)) ^ 2 := by
  obtain ⟨hinj, _, huni⟩ := paduaTriangle_unisolvent_of_hmax_factor 𝒯 hm hα0 hα1 hhmax
  have hnorm := norm_paduaHistopolationCLM_eq_lebesgueConst 𝒯 hinj huni
  refine ⟨huni, hnorm, ?_⟩
  rw [hnorm]
  exact paduaHistopolationLebesgueConst_le_factor 𝒯 hm hα0 hα1 hhmax

/-- Polynomial-valued Padua histopolation-regression operator
`Π̂_d^Pad : C([-1, 1]², ℝ) →ₗ[ℝ] ℙ_d(ℝ²)` enforcing exact histopolation on the attributed Padua
triangles of degree `m` and least-squares regression across `𝒯`. -/
noncomputable def paduaHistopolationRegressionPolyOp {N d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation paduaSquare N) (m : ℕ) :
    C(paduaSquare, ℝ) →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ d :=
  histopolationRegressionPolyOp B 𝒯.cells (paduaTrianglesIndexFin 𝒯 m) 𝒯.closedInterior_subset

/-- Unapplied definitional equation for `paduaHistopolationRegressionPolyOp`. -/
theorem paduaHistopolationRegressionPolyOp_def {N d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation paduaSquare N) (m : ℕ) :
    paduaHistopolationRegressionPolyOp B 𝒯 m =
      histopolationRegressionPolyOp B 𝒯.cells (paduaTrianglesIndexFin 𝒯 m)
        𝒯.closedInterior_subset := by
  rw [paduaHistopolationRegressionPolyOp]

/-- Continuous linear Padua histopolation-regression projector
`Π̂_d^Pad : C([-1, 1]², ℝ) →L[ℝ] C([-1, 1]², ℝ)`. -/
noncomputable def paduaHistopolationRegressionCLM {N d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation paduaSquare N) (m : ℕ) :
    C(paduaSquare, ℝ) →L[ℝ] C(paduaSquare, ℝ) :=
  histopolationRegressionCLM B 𝒯.cells (paduaTrianglesIndexFin 𝒯 m) 𝒯.closedInterior_subset

/-- Unapplied definitional equation for `paduaHistopolationRegressionCLM`. -/
theorem paduaHistopolationRegressionCLM_def {N d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation paduaSquare N) (m : ℕ) :
    paduaHistopolationRegressionCLM B 𝒯 m =
      histopolationRegressionCLM B 𝒯.cells (paduaTrianglesIndexFin 𝒯 m)
        𝒯.closedInterior_subset := by
  rw [paduaHistopolationRegressionCLM]

/-- Pointwise evaluation of `paduaHistopolationRegressionCLM`. -/
@[simp, grind =]
theorem paduaHistopolationRegressionCLM_apply {N d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation paduaSquare N) (m : ℕ)
    (f : C(paduaSquare, ℝ)) (x : paduaSquare) :
    paduaHistopolationRegressionCLM B 𝒯 m f x =
      evalVec2 (paduaHistopolationRegressionPolyOp B 𝒯 m f).1 x.1 := by
  rw [paduaHistopolationRegressionCLM_def, paduaHistopolationRegressionPolyOp_def,
    histopolationRegressionCLM_apply]

/-- Exact histopolation of `paduaHistopolationRegressionPolyOp` on all degree-`m` Padua triangles.
-/
theorem triangleAvg_paduaHistopolationRegressionPolyOp {N m d : ℕ} (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation paduaSquare N)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m))
    (f : C(paduaSquare, ℝ)) (i : Fin (paduaDim m)) :
    triangleAvg (paduaTrianglesFin 𝒯 m i)
        (evalVec2 (paduaHistopolationRegressionPolyOp B 𝒯 m f).1) =
      triangleAvgLinearMap (paduaTrianglesFin 𝒯 m i)
        (paduaTrianglesFin_subset_paduaSquare 𝒯 m i) f := by
  have hC : Function.Surjective
      (collocationMatrix (fun j ↦ (B j).1) (𝒯.cells ∘ paduaTrianglesIndexFin 𝒯 m)).mulVec := by
    rw [cells_comp_paduaTrianglesIndexFin]
    exact collocationMatrix_surjective_of_isUnisolvent hmd B (paduaTrianglesFin 𝒯 m) huni
  have h1 := triangleAvg_histopolationRegressionPolyOp_constraint B 𝒯.cells
    (paduaTrianglesIndexFin 𝒯 m) 𝒯.closedInterior_subset hW hC f i
  have htri : 𝒯.cells (paduaTrianglesIndexFin 𝒯 m i) = paduaTrianglesFin 𝒯 m i := by
    rw [← Function.comp_apply (f := 𝒯.cells), cells_comp_paduaTrianglesIndexFin]
  rw [paduaHistopolationRegressionPolyOp_def]
  simp only [triangleAvgLinearMap_apply] at h1 ⊢
  simpa only [← htri] using h1

/-- Projector idempotence of `paduaHistopolationRegressionCLM`. -/
@[simp]
theorem paduaHistopolationRegressionCLM_idemp {N m d : ℕ} (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation paduaSquare N)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m)) (f : C(paduaSquare, ℝ)) :
    paduaHistopolationRegressionCLM B 𝒯 m (paduaHistopolationRegressionCLM B 𝒯 m f) =
      paduaHistopolationRegressionCLM B 𝒯 m f := by
  have hC : Function.Surjective
      (collocationMatrix (fun j ↦ (B j).1) (𝒯.cells ∘ paduaTrianglesIndexFin 𝒯 m)).mulVec := by
    rw [cells_comp_paduaTrianglesIndexFin]
    exact collocationMatrix_surjective_of_isUnisolvent hmd B (paduaTrianglesFin 𝒯 m) huni
  exact histopolationRegressionCLM_idemp B 𝒯.cells (paduaTrianglesIndexFin 𝒯 m)
    𝒯.closedInterior_subset hW hC f

/-- Attained-minimum Lebesgue inequality for `paduaHistopolationRegressionCLM`. -/
theorem exists_best_poly_paduaHistopolationRegressionCLM_lebesgue_inequality {N m d : ℕ}
    (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation paduaSquare N)
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (huni : IsHistopolationUnisolvent m (paduaTrianglesFin 𝒯 m)) (f : C(paduaSquare, ℝ)) :
    ∃ p_best : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      (∀ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
        ‖f - polyToContinuousMap paduaSquare p_best‖ ≤
          ‖f - polyToContinuousMap paduaSquare q‖) ∧
      ‖f - paduaHistopolationRegressionCLM B 𝒯 m f‖ ≤
        (1 + ‖paduaHistopolationRegressionCLM B 𝒯 m‖) *
          ‖f - polyToContinuousMap paduaSquare p_best‖ := by
  have hC : Function.Surjective
      (collocationMatrix (fun j ↦ (B j).1) (𝒯.cells ∘ paduaTrianglesIndexFin 𝒯 m)).mulVec := by
    rw [cells_comp_paduaTrianglesIndexFin]
    exact collocationMatrix_surjective_of_isUnisolvent hmd B (paduaTrianglesFin 𝒯 m) huni
  exact exists_best_poly_histopolationRegressionCLM_lebesgue_inequality B 𝒯.cells
    (paduaTrianglesIndexFin 𝒯 m) 𝒯.closedInterior_subset hW hC f

/-- Sharp `(N - paduaDim m)` matrix `1`-norm bound on `‖paduaHistopolationRegressionCLM B 𝒯 m‖`. -/
theorem paduaHistopolationRegressionCLM_norm_le_sharp {N m d K : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (hB_norm : ∀ j : Fin (paduaDim d), supNormOn paduaSquare (evalVec2 (B j).1) ≤ 1)
    (𝒯 : PlanarTriangulation paduaSquare N)
    (hinj : Function.Injective (paduaAttributedIndex (m := m) 𝒯))
    (e : Fin (paduaDim m) ⊕ Fin K ≃ Fin (paduaDim d))
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (Q R₁ : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ)
    (R₂ : Matrix (Fin (paduaDim m)) (Fin K) ℝ)
    (hQTQ : Qᵀ * Q = 1) (hR₁ : IsUnit R₁.det)
    (hQR₁ : Q * R₁ =
      (collocationMatrix (fun j ↦ (B j).1) (paduaTrianglesFin 𝒯 m)).submatrix id (e ∘ Sum.inl))
    (hQR₂ : Q * R₂ =
      (collocationMatrix (fun j ↦ (B j).1) (paduaTrianglesFin 𝒯 m)).submatrix id (e ∘ Sum.inr)) :
    let W := collocationMatrix (fun j ↦ (B j).1) 𝒯.cells
    ‖paduaHistopolationRegressionCLM B 𝒯 m‖ ≤
      regressionZetaBound (N - paduaDim m) W e Q R₁ R₂ +
        regressionEtaBound (N - paduaDim m) W e Q R₁ R₂ := by
  intro W
  rw [regressionZetaBound_def, regressionEtaBound_def, regressionReducedMatrix_def,
    paduaHistopolationRegressionCLM_def]
  exact histopolationRegressionCLM_norm_le_sharp paduaSquare_nonempty B hB_norm 𝒯.cells
    (paduaTrianglesIndexFin 𝒯 m) ((paduaTrianglesIndexFin_injective_iff 𝒯 m).mpr hinj)
    𝒯.closedInterior_subset e hW Q R₁ R₂ hQTQ hR₁
    (by rwa [cells_comp_paduaTrianglesIndexFin]) (by rwa [cells_comp_paduaTrianglesIndexFin])

/-- Reordering `𝒯` to place the attributed Padua triangles in the first `paduaDim m` positions
yields the exact same operator as `paduaHistopolationRegressionCLM B 𝒯 m`. -/
theorem paduaHistopolationRegressionCLM_reorder_eq {N m d : ℕ} (hMN : paduaDim m ≤ N)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation paduaSquare N)
    (hinj : Function.Injective (paduaAttributedIndex (m := m) 𝒯))
    (σ : Equiv.Perm (Fin N))
    (hσ : ∀ k : Fin (paduaDim m), σ (Fin.castLE hMN k) = paduaTrianglesIndexFin 𝒯 m k) :
    histopolationRegressionCLM B (𝒯.cells ∘ σ) (Fin.castLE hMN)
        (fun i ↦ 𝒯.closedInterior_subset (σ i)) =
      paduaHistopolationRegressionCLM B 𝒯 m := by
  rw [paduaHistopolationRegressionCLM_def]
  exact histopolationRegressionCLM_reorder_first_eq B 𝒯.cells hMN
    ⟨paduaTrianglesIndexFin 𝒯 m, (paduaTrianglesIndexFin_injective_iff 𝒯 m).mpr hinj⟩
    𝒯.closedInterior_subset σ hσ

/-! ### 3. Approximate Fekete Histopolation and Histopolation-Regression Operators -/

/-- Polynomial-valued approximate Fekete histopolation operator `Π_m^Fek : C(Ω, ℝ) →ₗ[ℝ] ℙ_m(ℝ²)`
on any triangulated domain `Ω`. -/
noncomputable def feketeHistopolationPolyOp {Ω : Set Vec2} {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (approxFeketeTriangles hMN 𝒯.cells σ)) :
    C(Ω, ℝ) →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
  histopolationPolyOp huni fun k ↦ 𝒯.closedInterior_subset (approxFeketeIdx hMN σ k)

/-- Unapplied definitional equation for `feketeHistopolationPolyOp`. -/
theorem feketeHistopolationPolyOp_def {Ω : Set Vec2} {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (approxFeketeTriangles hMN 𝒯.cells σ)) :
    feketeHistopolationPolyOp 𝒯 hMN σ huni =
      histopolationPolyOp huni fun k ↦ 𝒯.closedInterior_subset (approxFeketeIdx hMN σ k) := by
  rw [feketeHistopolationPolyOp]

/-- Continuous linear approximate Fekete histopolation operator
`Π_m^Fek : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ)`. -/
noncomputable def feketeHistopolationCLM {Ω : Set Vec2} [CompactSpace Ω] {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (approxFeketeTriangles hMN 𝒯.cells σ)) :
    C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) :=
  histopolationCLM huni fun k ↦ 𝒯.closedInterior_subset (approxFeketeIdx hMN σ k)

/-- Unapplied definitional equation for `feketeHistopolationCLM`. -/
theorem feketeHistopolationCLM_def {Ω : Set Vec2} [CompactSpace Ω] {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (approxFeketeTriangles hMN 𝒯.cells σ)) :
    feketeHistopolationCLM 𝒯 hMN σ huni =
      histopolationCLM huni fun k ↦ 𝒯.closedInterior_subset (approxFeketeIdx hMN σ k) := by
  rw [feketeHistopolationCLM]

/-- Pointwise evaluation of `feketeHistopolationCLM`. -/
@[simp, grind =]
theorem feketeHistopolationCLM_apply {Ω : Set Vec2} [CompactSpace Ω] {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (approxFeketeTriangles hMN 𝒯.cells σ))
    (f : C(Ω, ℝ)) (x : Ω) :
    feketeHistopolationCLM 𝒯 hMN σ huni f x =
      evalVec2 (feketeHistopolationPolyOp 𝒯 hMN σ huni f).1 x.1 := by
  rw [feketeHistopolationCLM_def, feketeHistopolationPolyOp_def]
  exact histopolationCLM_apply huni
    (fun k ↦ 𝒯.closedInterior_subset (approxFeketeIdx hMN σ k)) f x

/-- Exact cell-average histopolation of `feketeHistopolationPolyOp` on every extracted approximate
Fekete triangle. -/
theorem triangleAvg_feketeHistopolationPolyOp {Ω : Set Vec2} {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (approxFeketeTriangles hMN 𝒯.cells σ))
    (f : C(Ω, ℝ)) (k : Fin (paduaDim m)) :
    triangleAvg (approxFeketeTriangles hMN 𝒯.cells σ k)
        (evalVec2 (feketeHistopolationPolyOp 𝒯 hMN σ huni f).1) =
      triangleAvgLinearMap (approxFeketeTriangles hMN 𝒯.cells σ k)
        (𝒯.closedInterior_subset (approxFeketeIdx hMN σ k)) f := by
  rw [feketeHistopolationPolyOp_def]
  exact triangleAvg_histopolationPolyOp huni
    (fun j ↦ 𝒯.closedInterior_subset (approxFeketeIdx hMN σ j)) f k

/-- Operator norm of `feketeHistopolationCLM` equals the Lebesgue constant of
`approxFeketeTriangles hMN 𝒯.cells σ`. -/
theorem norm_feketeHistopolationCLM_eq_lebesgueConst {Ω : Set Vec2} [CompactSpace Ω] {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (approxFeketeTriangles hMN 𝒯.cells σ)) :
    ‖feketeHistopolationCLM 𝒯 hMN σ huni‖ =
      histopolationLebesgueConst Ω m (approxFeketeTriangles hMN 𝒯.cells σ) huni := by
  rw [feketeHistopolationCLM_def]
  exact norm_histopolationCLM_eq_lebesgueConst huni
    (fun k ↦ 𝒯.closedInterior_subset (approxFeketeIdx hMN σ k))
    ((pairwise_disjoint_interior_iff_volume_inter_eq_zero _).mp fun _ _ hij ↦
      𝒯.pairwise_disjoint_interior ((approxFeketeIdx hMN σ).injective.ne hij))

/-- Polynomial-valued approximate Fekete histopolation-regression operator
`Π̂_d^Fek : C(Ω, ℝ) →ₗ[ℝ] ℙ_d(ℝ²)` on any triangulated domain `Ω`. -/
noncomputable def feketeHistopolationRegressionPolyOp {Ω : Set Vec2} {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N)) :
    C(Ω, ℝ) →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ d :=
  histopolationRegressionPolyOp B 𝒯.cells (approxFeketeIdx hMN σ) 𝒯.closedInterior_subset

/-- Unapplied definitional equation for `feketeHistopolationRegressionPolyOp`. -/
theorem feketeHistopolationRegressionPolyOp_def {Ω : Set Vec2} {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N)) :
    feketeHistopolationRegressionPolyOp B 𝒯 hMN σ =
      histopolationRegressionPolyOp B 𝒯.cells (approxFeketeIdx hMN σ) 𝒯.closedInterior_subset := by
  rw [feketeHistopolationRegressionPolyOp]

/-- Continuous linear approximate Fekete histopolation-regression projector
`Π̂_d^Fek : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ)` on any compact triangulated domain `Ω`. -/
noncomputable def feketeHistopolationRegressionCLM {Ω : Set Vec2} [CompactSpace Ω] {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N)) :
    C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) :=
  histopolationRegressionCLM B 𝒯.cells (approxFeketeIdx hMN σ) 𝒯.closedInterior_subset

/-- Unapplied definitional equation for `feketeHistopolationRegressionCLM`. -/
theorem feketeHistopolationRegressionCLM_def {Ω : Set Vec2} [CompactSpace Ω] {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N)) :
    feketeHistopolationRegressionCLM B 𝒯 hMN σ =
      histopolationRegressionCLM B 𝒯.cells (approxFeketeIdx hMN σ) 𝒯.closedInterior_subset := by
  rw [feketeHistopolationRegressionCLM]

/-- Pointwise evaluation of `feketeHistopolationRegressionCLM`. -/
@[simp, grind =]
theorem feketeHistopolationRegressionCLM_apply {Ω : Set Vec2} [CompactSpace Ω] {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (f : C(Ω, ℝ)) (x : Ω) :
    feketeHistopolationRegressionCLM B 𝒯 hMN σ f x =
      evalVec2 (feketeHistopolationRegressionPolyOp B 𝒯 hMN σ f).1 x.1 := by
  rw [feketeHistopolationRegressionCLM_def, feketeHistopolationRegressionPolyOp_def,
    histopolationRegressionCLM_apply]

/-- Exact histopolation of `feketeHistopolationRegressionPolyOp` on every approximate Fekete
triangle. -/
theorem triangleAvg_feketeHistopolationRegressionPolyOp {Ω : Set Vec2} {N m d : ℕ} (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (huni : IsHistopolationUnisolvent m (approxFeketeTriangles hMN 𝒯.cells σ))
    (f : C(Ω, ℝ)) (k : Fin (paduaDim m)) :
    triangleAvg (approxFeketeTriangles hMN 𝒯.cells σ k)
        (evalVec2 (feketeHistopolationRegressionPolyOp B 𝒯 hMN σ f).1) =
      triangleAvgLinearMap (approxFeketeTriangles hMN 𝒯.cells σ k)
        (𝒯.closedInterior_subset (approxFeketeIdx hMN σ k)) f := by
  rw [feketeHistopolationRegressionPolyOp_def]
  exact triangleAvg_histopolationRegressionPolyOp_constraint B 𝒯.cells (approxFeketeIdx hMN σ)
    𝒯.closedInterior_subset hW (collocationMatrix_surjective_of_isUnisolvent hmd B _ huni) f k

/-- Projector idempotence of `feketeHistopolationRegressionCLM`. -/
@[simp]
theorem feketeHistopolationRegressionCLM_idemp {Ω : Set Vec2} [CompactSpace Ω] {N m d : ℕ}
    (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (huni : IsHistopolationUnisolvent m (approxFeketeTriangles hMN 𝒯.cells σ)) (f : C(Ω, ℝ)) :
    feketeHistopolationRegressionCLM B 𝒯 hMN σ (feketeHistopolationRegressionCLM B 𝒯 hMN σ f) =
      feketeHistopolationRegressionCLM B 𝒯 hMN σ f := by
  rw [feketeHistopolationRegressionCLM_def]
  exact histopolationRegressionCLM_idemp B 𝒯.cells (approxFeketeIdx hMN σ)
    𝒯.closedInterior_subset hW (collocationMatrix_surjective_of_isUnisolvent hmd B _ huni) f

/-- Attained-minimum Lebesgue inequality for `feketeHistopolationRegressionCLM`. -/
theorem exists_best_poly_feketeHistopolationRegressionCLM_lebesgue_inequality {Ω : Set Vec2}
    [CompactSpace Ω] {N m d : ℕ} (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (huni : IsHistopolationUnisolvent m (approxFeketeTriangles hMN 𝒯.cells σ)) (f : C(Ω, ℝ)) :
    ∃ p_best : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      (∀ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
        ‖f - polyToContinuousMap Ω p_best‖ ≤ ‖f - polyToContinuousMap Ω q‖) ∧
      ‖f - feketeHistopolationRegressionCLM B 𝒯 hMN σ f‖ ≤
        (1 + ‖feketeHistopolationRegressionCLM B 𝒯 hMN σ‖) *
          ‖f - polyToContinuousMap Ω p_best‖ := by
  rw [feketeHistopolationRegressionCLM_def]
  exact exists_best_poly_histopolationRegressionCLM_lebesgue_inequality B 𝒯.cells
    (approxFeketeIdx hMN σ) 𝒯.closedInterior_subset hW
    (collocationMatrix_surjective_of_isUnisolvent hmd B _ huni) f

/-- Sharp `(N - paduaDim m)` matrix `1`-norm bound on `‖feketeHistopolationRegressionCLM‖`. -/
theorem feketeHistopolationRegressionCLM_norm_le_sharp {Ω : Set Vec2} [CompactSpace Ω]
    {N m d K : ℕ} (hΩn : Ω.Nonempty)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (hB_norm : ∀ j : Fin (paduaDim d), supNormOn Ω (evalVec2 (B j).1) ≤ 1)
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (e : Fin (paduaDim m) ⊕ Fin K ≃ Fin (paduaDim d))
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (Q R₁ : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ)
    (R₂ : Matrix (Fin (paduaDim m)) (Fin K) ℝ)
    (hQTQ : Qᵀ * Q = 1) (hR₁ : IsUnit R₁.det)
    (hQR₁ : Q * R₁ =
      (collocationMatrix (fun j ↦ (B j).1) (approxFeketeTriangles hMN 𝒯.cells σ)).submatrix id
        (e ∘ Sum.inl))
    (hQR₂ : Q * R₂ =
      (collocationMatrix (fun j ↦ (B j).1) (approxFeketeTriangles hMN 𝒯.cells σ)).submatrix id
        (e ∘ Sum.inr)) :
    let W := collocationMatrix (fun j ↦ (B j).1) 𝒯.cells
    ‖feketeHistopolationRegressionCLM B 𝒯 hMN σ‖ ≤
      regressionZetaBound (N - paduaDim m) W e Q R₁ R₂ +
        regressionEtaBound (N - paduaDim m) W e Q R₁ R₂ := by
  intro W
  rw [regressionZetaBound_def, regressionEtaBound_def, regressionReducedMatrix_def,
    feketeHistopolationRegressionCLM_def]
  exact histopolationRegressionCLM_norm_le_sharp hΩn B hB_norm 𝒯.cells (approxFeketeIdx hMN σ)
    (approxFeketeIdx hMN σ).injective 𝒯.closedInterior_subset e hW Q R₁ R₂ hQTQ hR₁ hQR₁ hQR₂

/-- Reordering `𝒯` by the QR column permutation `σ` so that `approxFeketeTriangles` occupy the
first `paduaDim m` positions yields `feketeHistopolationRegressionCLM B 𝒯 hMN σ`. -/
theorem feketeHistopolationRegressionCLM_reorder_eq {Ω : Set Vec2} [CompactSpace Ω] {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N)) :
    histopolationRegressionCLM B (𝒯.cells ∘ σ) (Fin.castLE hMN)
        (fun i ↦ 𝒯.closedInterior_subset (σ i)) =
      feketeHistopolationRegressionCLM B 𝒯 hMN σ := by
  rw [feketeHistopolationRegressionCLM_def]
  exact histopolationRegressionCLM_reorder_first_eq B 𝒯.cells hMN (approxFeketeIdx hMN σ)
    𝒯.closedInterior_subset σ fun _ ↦ rfl

/-! ### 4. Discrete Leja Histopolation and Histopolation-Regression Operators -/

/-- Polynomial-valued discrete Leja histopolation operator `Π_m^Leja : C(Ω, ℝ) →ₗ[ℝ] ℙ_m(ℝ²)` on
any triangulated domain `Ω`. -/
noncomputable def lejaHistopolationPolyOp {Ω : Set Vec2} {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (discreteLejaTriangles hMN 𝒯.cells σ)) :
    C(Ω, ℝ) →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
  histopolationPolyOp huni fun k ↦ 𝒯.closedInterior_subset (discreteLejaIdx hMN σ k)

/-- Unapplied definitional equation for `lejaHistopolationPolyOp`. -/
theorem lejaHistopolationPolyOp_def {Ω : Set Vec2} {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (discreteLejaTriangles hMN 𝒯.cells σ)) :
    lejaHistopolationPolyOp 𝒯 hMN σ huni =
      histopolationPolyOp huni fun k ↦ 𝒯.closedInterior_subset (discreteLejaIdx hMN σ k) := by
  rw [lejaHistopolationPolyOp]

/-- Continuous linear discrete Leja histopolation operator `Π_m^Leja : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ)`. -/
noncomputable def lejaHistopolationCLM {Ω : Set Vec2} [CompactSpace Ω] {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (discreteLejaTriangles hMN 𝒯.cells σ)) :
    C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) :=
  histopolationCLM huni fun k ↦ 𝒯.closedInterior_subset (discreteLejaIdx hMN σ k)

/-- Unapplied definitional equation for `lejaHistopolationCLM`. -/
theorem lejaHistopolationCLM_def {Ω : Set Vec2} [CompactSpace Ω] {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (discreteLejaTriangles hMN 𝒯.cells σ)) :
    lejaHistopolationCLM 𝒯 hMN σ huni =
      histopolationCLM huni fun k ↦ 𝒯.closedInterior_subset (discreteLejaIdx hMN σ k) := by
  rw [lejaHistopolationCLM]

/-- Pointwise evaluation of `lejaHistopolationCLM`. -/
@[simp, grind =]
theorem lejaHistopolationCLM_apply {Ω : Set Vec2} [CompactSpace Ω] {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (discreteLejaTriangles hMN 𝒯.cells σ))
    (f : C(Ω, ℝ)) (x : Ω) :
    lejaHistopolationCLM 𝒯 hMN σ huni f x =
      evalVec2 (lejaHistopolationPolyOp 𝒯 hMN σ huni f).1 x.1 := by
  rw [lejaHistopolationCLM_def, lejaHistopolationPolyOp_def]
  exact histopolationCLM_apply huni
    (fun k ↦ 𝒯.closedInterior_subset (discreteLejaIdx hMN σ k)) f x

/-- Exact cell-average histopolation of `lejaHistopolationPolyOp` on every extracted discrete Leja
triangle. -/
theorem triangleAvg_lejaHistopolationPolyOp {Ω : Set Vec2} {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (discreteLejaTriangles hMN 𝒯.cells σ))
    (f : C(Ω, ℝ)) (k : Fin (paduaDim m)) :
    triangleAvg (discreteLejaTriangles hMN 𝒯.cells σ k)
        (evalVec2 (lejaHistopolationPolyOp 𝒯 hMN σ huni f).1) =
      triangleAvgLinearMap (discreteLejaTriangles hMN 𝒯.cells σ k)
        (𝒯.closedInterior_subset (discreteLejaIdx hMN σ k)) f := by
  rw [lejaHistopolationPolyOp_def]
  exact triangleAvg_histopolationPolyOp huni
    (fun j ↦ 𝒯.closedInterior_subset (discreteLejaIdx hMN σ j)) f k

/-- Operator norm of `lejaHistopolationCLM` equals the Lebesgue constant of
`discreteLejaTriangles hMN 𝒯.cells σ`. -/
theorem norm_lejaHistopolationCLM_eq_lebesgueConst {Ω : Set Vec2} [CompactSpace Ω] {N m : ℕ}
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (huni : IsHistopolationUnisolvent m (discreteLejaTriangles hMN 𝒯.cells σ)) :
    ‖lejaHistopolationCLM 𝒯 hMN σ huni‖ =
      histopolationLebesgueConst Ω m (discreteLejaTriangles hMN 𝒯.cells σ) huni := by
  rw [lejaHistopolationCLM_def]
  exact norm_histopolationCLM_eq_lebesgueConst huni
    (fun k ↦ 𝒯.closedInterior_subset (discreteLejaIdx hMN σ k))
    ((pairwise_disjoint_interior_iff_volume_inter_eq_zero _).mp fun _ _ hij ↦
      𝒯.pairwise_disjoint_interior ((discreteLejaIdx hMN σ).injective.ne hij))

/-- Polynomial-valued discrete Leja histopolation-regression operator
`Π̂_d^Leja : C(Ω, ℝ) →ₗ[ℝ] ℙ_d(ℝ²)` on any triangulated domain `Ω`. -/
noncomputable def lejaHistopolationRegressionPolyOp {Ω : Set Vec2} {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N)) :
    C(Ω, ℝ) →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin 2) ℝ d :=
  histopolationRegressionPolyOp B 𝒯.cells (discreteLejaIdx hMN σ) 𝒯.closedInterior_subset

/-- Unapplied definitional equation for `lejaHistopolationRegressionPolyOp`. -/
theorem lejaHistopolationRegressionPolyOp_def {Ω : Set Vec2} {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N)) :
    lejaHistopolationRegressionPolyOp B 𝒯 hMN σ =
      histopolationRegressionPolyOp B 𝒯.cells (discreteLejaIdx hMN σ) 𝒯.closedInterior_subset := by
  rw [lejaHistopolationRegressionPolyOp]

/-- Continuous linear discrete Leja histopolation-regression projector
`Π̂_d^Leja : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ)` on any compact triangulated domain `Ω`. -/
noncomputable def lejaHistopolationRegressionCLM {Ω : Set Vec2} [CompactSpace Ω] {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N)) :
    C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) :=
  histopolationRegressionCLM B 𝒯.cells (discreteLejaIdx hMN σ) 𝒯.closedInterior_subset

/-- Unapplied definitional equation for `lejaHistopolationRegressionCLM`. -/
theorem lejaHistopolationRegressionCLM_def {Ω : Set Vec2} [CompactSpace Ω] {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N)) :
    lejaHistopolationRegressionCLM B 𝒯 hMN σ =
      histopolationRegressionCLM B 𝒯.cells (discreteLejaIdx hMN σ) 𝒯.closedInterior_subset := by
  rw [lejaHistopolationRegressionCLM]

/-- Pointwise evaluation of `lejaHistopolationRegressionCLM`. -/
@[simp, grind =]
theorem lejaHistopolationRegressionCLM_apply {Ω : Set Vec2} [CompactSpace Ω] {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (f : C(Ω, ℝ)) (x : Ω) :
    lejaHistopolationRegressionCLM B 𝒯 hMN σ f x =
      evalVec2 (lejaHistopolationRegressionPolyOp B 𝒯 hMN σ f).1 x.1 := by
  rw [lejaHistopolationRegressionCLM_def, lejaHistopolationRegressionPolyOp_def,
    histopolationRegressionCLM_apply]

/-- Exact histopolation of `lejaHistopolationRegressionPolyOp` on every discrete Leja triangle. -/
theorem triangleAvg_lejaHistopolationRegressionPolyOp {Ω : Set Vec2} {N m d : ℕ} (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (huni : IsHistopolationUnisolvent m (discreteLejaTriangles hMN 𝒯.cells σ))
    (f : C(Ω, ℝ)) (k : Fin (paduaDim m)) :
    triangleAvg (discreteLejaTriangles hMN 𝒯.cells σ k)
        (evalVec2 (lejaHistopolationRegressionPolyOp B 𝒯 hMN σ f).1) =
      triangleAvgLinearMap (discreteLejaTriangles hMN 𝒯.cells σ k)
        (𝒯.closedInterior_subset (discreteLejaIdx hMN σ k)) f := by
  rw [lejaHistopolationRegressionPolyOp_def]
  exact triangleAvg_histopolationRegressionPolyOp_constraint B 𝒯.cells (discreteLejaIdx hMN σ)
    𝒯.closedInterior_subset hW (collocationMatrix_surjective_of_isUnisolvent hmd B _ huni) f k

/-- Projector idempotence of `lejaHistopolationRegressionCLM`. -/
@[simp]
theorem lejaHistopolationRegressionCLM_idemp {Ω : Set Vec2} [CompactSpace Ω] {N m d : ℕ}
    (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (huni : IsHistopolationUnisolvent m (discreteLejaTriangles hMN 𝒯.cells σ)) (f : C(Ω, ℝ)) :
    lejaHistopolationRegressionCLM B 𝒯 hMN σ (lejaHistopolationRegressionCLM B 𝒯 hMN σ f) =
      lejaHistopolationRegressionCLM B 𝒯 hMN σ f := by
  rw [lejaHistopolationRegressionCLM_def]
  exact histopolationRegressionCLM_idemp B 𝒯.cells (discreteLejaIdx hMN σ)
    𝒯.closedInterior_subset hW (collocationMatrix_surjective_of_isUnisolvent hmd B _ huni) f

/-- Attained-minimum Lebesgue inequality for `lejaHistopolationRegressionCLM`. -/
theorem exists_best_poly_lejaHistopolationRegressionCLM_lebesgue_inequality {Ω : Set Vec2}
    [CompactSpace Ω] {N m d : ℕ} (hmd : m ≤ d)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (huni : IsHistopolationUnisolvent m (discreteLejaTriangles hMN 𝒯.cells σ)) (f : C(Ω, ℝ)) :
    ∃ p_best : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      (∀ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
        ‖f - polyToContinuousMap Ω p_best‖ ≤ ‖f - polyToContinuousMap Ω q‖) ∧
      ‖f - lejaHistopolationRegressionCLM B 𝒯 hMN σ f‖ ≤
        (1 + ‖lejaHistopolationRegressionCLM B 𝒯 hMN σ‖) *
          ‖f - polyToContinuousMap Ω p_best‖ := by
  rw [lejaHistopolationRegressionCLM_def]
  exact exists_best_poly_histopolationRegressionCLM_lebesgue_inequality B 𝒯.cells
    (discreteLejaIdx hMN σ) 𝒯.closedInterior_subset hW
    (collocationMatrix_surjective_of_isUnisolvent hmd B _ huni) f

/-- Sharp `(N - paduaDim m)` matrix `1`-norm bound on `‖lejaHistopolationRegressionCLM‖`. -/
theorem lejaHistopolationRegressionCLM_norm_le_sharp {Ω : Set Vec2} [CompactSpace Ω]
    {N m d K : ℕ} (hΩn : Ω.Nonempty)
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (hB_norm : ∀ j : Fin (paduaDim d), supNormOn Ω (evalVec2 (B j).1) ≤ 1)
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N))
    (e : Fin (paduaDim m) ⊕ Fin K ≃ Fin (paduaDim d))
    (hW : Function.Injective (collocationMatrix (fun j ↦ (B j).1) 𝒯.cells).mulVec)
    (Q R₁ : Matrix (Fin (paduaDim m)) (Fin (paduaDim m)) ℝ)
    (R₂ : Matrix (Fin (paduaDim m)) (Fin K) ℝ)
    (hQTQ : Qᵀ * Q = 1) (hR₁ : IsUnit R₁.det)
    (hQR₁ : Q * R₁ =
      (collocationMatrix (fun j ↦ (B j).1) (discreteLejaTriangles hMN 𝒯.cells σ)).submatrix id
        (e ∘ Sum.inl))
    (hQR₂ : Q * R₂ =
      (collocationMatrix (fun j ↦ (B j).1) (discreteLejaTriangles hMN 𝒯.cells σ)).submatrix id
        (e ∘ Sum.inr)) :
    let W := collocationMatrix (fun j ↦ (B j).1) 𝒯.cells
    ‖lejaHistopolationRegressionCLM B 𝒯 hMN σ‖ ≤
      regressionZetaBound (N - paduaDim m) W e Q R₁ R₂ +
        regressionEtaBound (N - paduaDim m) W e Q R₁ R₂ := by
  intro W
  rw [regressionZetaBound_def, regressionEtaBound_def, regressionReducedMatrix_def,
    lejaHistopolationRegressionCLM_def]
  exact histopolationRegressionCLM_norm_le_sharp hΩn B hB_norm 𝒯.cells (discreteLejaIdx hMN σ)
    (discreteLejaIdx hMN σ).injective 𝒯.closedInterior_subset e hW Q R₁ R₂ hQTQ hR₁ hQR₁ hQR₂

/-- Reordering `𝒯` by the LU row permutation `σ` so that `discreteLejaTriangles` occupy the first
`paduaDim m` positions yields `lejaHistopolationRegressionCLM B 𝒯 hMN σ`. -/
theorem lejaHistopolationRegressionCLM_reorder_eq {Ω : Set Vec2} [CompactSpace Ω] {N m d : ℕ}
    (B : Module.Basis (Fin (paduaDim d)) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d))
    (𝒯 : PlanarTriangulation Ω N) (hMN : paduaDim m ≤ N) (σ : Equiv.Perm (Fin N)) :
    histopolationRegressionCLM B (𝒯.cells ∘ σ) (Fin.castLE hMN)
        (fun i ↦ 𝒯.closedInterior_subset (σ i)) =
      lejaHistopolationRegressionCLM B 𝒯 hMN σ := by
  rw [lejaHistopolationRegressionCLM_def]
  exact histopolationRegressionCLM_reorder_first_eq B 𝒯.cells hMN (discreteLejaIdx hMN σ)
    𝒯.closedInterior_subset σ fun _ ↦ rfl

end Papers.arxiv_2506_03025
end
