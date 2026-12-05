module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CompactLaplacian
public import Papers.arxiv_2508_17178.TemporalDefs

/-!
# Spatial Compact Finite-Difference Operators, Energies, and Fully Discrete TFCH Scheme

This module defines the uniform spatial discretization on $\Omega = (a, b)$, the discrete function
spaces $\mathcal{U}_h$ and $\mathring{\mathcal{U}}_h$, the fourth-order compact averaging operator
$\mathscr{A}$, centered second-difference operator $\delta_x^2$, and compact discrete Laplacian
$\mathcal{H} = \mathscr{A}^{-1}\delta_x^2$ bridged canonically to
`PaperLib.NumericalAnalysis.FiniteDifference.CompactLaplacian`, together with the discrete inner
products, norms, Ginzburg--Landau free energy $E^n$, modified compatible energy $\mathcal{E}^n$,
composite trapezoidal mass, and fully discrete nonlinear time-fractional Cahn--Hilliard scheme
(`arXiv:2508.17178v1`, Sections 3--5), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17178.spatialStep`, `Papers.arxiv_2508_17178.spatialNode`,
  `Papers.arxiv_2508_17178.GridVec`, `Papers.arxiv_2508_17178.zeroBoundarySubmodule`,
  `Papers.arxiv_2508_17178.ZeroBoundaryGridVec`, `Papers.arxiv_2508_17178.interiorVecEquiv`:
  spatial grid parameters, discrete spaces $\mathcal{U}_h$ and $\mathring{\mathcal{U}}_h$, and
  canonical linear equivalence $\mathring{\mathcal{U}}_h \simeq_\mathbb{R} \mathbb{R}^{M-1}$.
* `Papers.arxiv_2508_17178.compactAvgStencil`, `Papers.arxiv_2508_17178.secondDiffStencil`,
  `Papers.arxiv_2508_17178.compactAvgOp`, `Papers.arxiv_2508_17178.secondDiffOp`,
  `Papers.arxiv_2508_17178.compactLaplacianOp`,
  `Papers.arxiv_2508_17178.negCompactLaplacianInvOp`,
  `Papers.arxiv_2508_17178.hadamardPow`, `Papers.arxiv_2508_17178.mapReactionGrid`:
  stencil operators $\mathscr{A}, \delta_x^2, \mathcal{H}, (-\mathcal{H})^{-1}$ and pointwise
  nonlinear maps on $\mathring{\mathcal{U}}_h$.
* `Papers.arxiv_2508_17178.gridInner`, `Papers.arxiv_2508_17178.gridNorm`,
  `Papers.arxiv_2508_17178.diff1Inner`, `Papers.arxiv_2508_17178.diff1Norm`,
  `Papers.arxiv_2508_17178.diff2Norm`, `Papers.arxiv_2508_17178.compactH1Inner`,
  `Papers.arxiv_2508_17178.compactH1Norm`, `Papers.arxiv_2508_17178.gridSupNorm`,
  `Papers.arxiv_2508_17178.negHInvInner`, `Papers.arxiv_2508_17178.negHInvNorm`:
  discrete inner products and norms of Section 4.
* `Papers.arxiv_2508_17178.discreteFreeEnergy`,
  `Papers.arxiv_2508_17178.discreteGradFunctionalGH`,
  `Papers.arxiv_2508_17178.modifiedDiscreteEnergy`,
  `Papers.arxiv_2508_17178.trapezoidalMass`,
  `Papers.arxiv_2508_17178.IsReactionTFCHSchemeSolution`,
  `Papers.arxiv_2508_17178.IsTFCHSchemeSolution`:
  discrete free energy $E^n$, compatible energy $\mathcal{E}^n$, composite trapezoidal mass, and
  fully discrete TFCH difference scheme.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * Section 3, `\label{eq.3.1}`--`\label{eq.3.5}` (L570--640): spatial grid, spaces
    $\mathcal{U}_h, \mathring{\mathcal{U}}_h$, operators $\mathscr{A}, \delta_x^2$, and fully
    discrete scheme.
  * Section 4.1, L648--676: discrete inner products, norms, and Hadamard power notation.
  * Section 4.3, `\label{eq.4.1}`--`\label{eq.4.2}` (L824--848): compact Laplacian
    $\mathcal{H} = \mathscr{A}^{-1}\delta_x^2$, $(-\mathcal{H})^{-1}$ inner product, discrete free
    energy $E^n$, and modified compatible energy $\mathcal{E}^n$.
  * Section 5.4, `\label{ex.5.4}` (L1261--1266): composite trapezoidal rule for total mass.

## Formalization Notes

None in this module (pure definitions and exact stencil-matrix bridge lemmas).
-/

public section

namespace Papers.arxiv_2508_17178

open scoped Matrix

/-! ### 1. Spatial Grid and Discrete Function Spaces $\mathcal{U}_h$, $\mathring{\mathcal{U}}_h$ -/

/-- Uniform spatial step size $h = (b - a) / M$ over $\Omega = (a, b)$. -/
noncomputable def spatialStep (a b : ℝ) (M : ℕ) : ℝ :=
  (b - a) / (M : ℝ)

/-- Definitional unfolding of `spatialStep`. -/
theorem spatialStep_def (a b : ℝ) (M : ℕ) :
    spatialStep a b M = (b - a) / (M : ℝ) := by
  rfl

/-- Strict positivity of $h = (b - a) / M > 0$ when $a < b$ and $M > 0$. -/
theorem spatialStep_pos {a b : ℝ} {M : ℕ} (hab : a < b) (hM : 0 < M) :
    0 < spatialStep a b M := by
  rw [spatialStep_def]
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  exact div_pos (sub_pos.mpr hab) hMr

/-- Nonvanishing of $h = (b - a) / M \neq 0$ when $a < b$ and $M > 0$. -/
theorem spatialStep_ne_zero {a b : ℝ} {M : ℕ} (hab : a < b) (hM : 0 < M) :
    spatialStep a b M ≠ 0 :=
  (spatialStep_pos hab hM).ne'

/-- Uniform spatial grid nodes $x_i = a + i h$ for $0 \le i \le M$. -/
noncomputable def spatialNode (a b : ℝ) (M : ℕ) (i : Fin (M + 1)) : ℝ :=
  a + (i.1 : ℝ) * spatialStep a b M

/-- Definitional unfolding of `spatialNode`. -/
theorem spatialNode_def (a b : ℝ) (M : ℕ) (i : Fin (M + 1)) :
    spatialNode a b M i = a + (i.1 : ℝ) * spatialStep a b M := by
  rfl

/-- Discrete mesh-function space $\mathcal{U}_h = \{u = (u_0, u_1, \ldots, u_M)\}$. -/
abbrev GridVec (M : ℕ) : Type :=
  Fin (M + 1) → ℝ

/-- Submodule of mesh functions vanishing at both boundary nodes,
$\mathring{\mathcal{U}}_h = \{u \in \mathcal{U}_h \mid u_0 = u_M = 0\}$. -/
def zeroBoundarySubmodule (M : ℕ) : Submodule ℝ (GridVec M) where
  carrier := {u : GridVec M | u 0 = 0 ∧ u (Fin.last M) = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ hu := ⟨by simp [hu.1], by simp [hu.2]⟩

/-- Membership characterization for `zeroBoundarySubmodule`. -/
@[simp, grind =]
theorem mem_zeroBoundarySubmodule_iff {M : ℕ} {u : GridVec M} :
    u ∈ zeroBoundarySubmodule M ↔ u 0 = 0 ∧ u (Fin.last M) = 0 :=
  Iff.rfl

/-- Type of homogeneous-boundary mesh functions $\mathring{\mathcal{U}}_h$. -/
abbrev ZeroBoundaryGridVec (M : ℕ) : Type :=
  zeroBoundarySubmodule M

/-- Vanishing of a zero-boundary grid vector at the left endpoint $i = 0$. -/
@[simp]
theorem ZeroBoundaryGridVec.apply_zero {M : ℕ} (u : ZeroBoundaryGridVec M) : u.1 0 = 0 :=
  u.2.1

/-- Vanishing of a zero-boundary grid vector at the right endpoint $i = M$. -/
@[simp]
theorem ZeroBoundaryGridVec.apply_last {M : ℕ} (u : ZeroBoundaryGridVec M) :
    u.1 (Fin.last M) = 0 :=
  u.2.2

/-- Canonical linear equivalence $\mathring{\mathcal{U}}_h \simeq_\mathbb{R} (\mathrm{Fin}(M-1)
\to \mathbb{R})$ identifying a zero-boundary grid vector with its interior node values
$(u_1, \ldots, u_{M-1})$. -/
def interiorVecEquiv (M : ℕ) : ZeroBoundaryGridVec M ≃ₗ[ℝ] (Fin (M - 1) → ℝ) where
  toFun u k := u.1 ⟨k.1 + 1, by omega⟩
  invFun w :=
    ⟨fun i ↦ if hi : 1 ≤ i.1 ∧ i.1 ≤ M - 1 then w ⟨i.1 - 1, by omega⟩ else 0, by
      constructor
      · simp
      · simp only [Fin.val_last]
        split_ifs with h
        · omega
        · rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by
    ext i
    by_cases hi0 : i.1 = 0
    · have hi : i = 0 := Fin.ext hi0
      subst hi
      simp
    · by_cases hiM : i.1 = M
      · have hi : i = Fin.last M := Fin.ext hiM
        subst hi
        simp only [Fin.val_last, ZeroBoundaryGridVec.apply_last]
        split_ifs with h
        · omega
        · rfl
      · simp only
        split_ifs with h
        · exact congrArg u.1 (Fin.ext (by simp; omega))
        · omega
  right_inv w := by
    ext k
    simp only
    split_ifs with h
    · exact congrArg w (Fin.ext (by simp))
    · omega

/-- Coordinate formula for `interiorVecEquiv`. -/
theorem interiorVecEquiv_apply {M : ℕ} (u : ZeroBoundaryGridVec M) (k : Fin (M - 1)) :
    interiorVecEquiv M u k = u.1 ⟨k.1 + 1, by omega⟩ := by
  rfl

/-- Inverse coordinate formula for `interiorVecEquiv` on interior indices. -/
@[simp]
theorem interiorVecEquiv_symm_apply_interior {M : ℕ} (w : Fin (M - 1) → ℝ) (k : Fin (M - 1)) :
    ((interiorVecEquiv M).symm w).1 ⟨k.1 + 1, by omega⟩ = w k := by
  rw [← interiorVecEquiv_apply, LinearEquiv.apply_symm_apply]

/-! ### 2. Fourth-Order Compact Stencil Operators $\mathscr{A}$, $\delta_x^2$, and $\mathcal{H}$ -/

/-- Full-grid fourth-order compact averaging stencil $\mathscr{A} u_i = \frac{1}{12}(u_{i-1} +
10 u_i + u_{i+1})$ for $1 \le i \le M - 1$ and $\mathscr{A} u_i = u_i$ at $i = 0, M$. -/
noncomputable def compactAvgStencil (M : ℕ) (u : GridVec M) (i : Fin (M + 1)) : ℝ :=
  if hi : 1 ≤ i.1 ∧ i.1 + 1 ≤ M then
    (1 / 12 : ℝ) * (u ⟨i.1 - 1, by omega⟩ + 10 * u i + u ⟨i.1 + 1, by omega⟩)
  else
    u i

/-- Definitional unfolding of `compactAvgStencil`. -/
theorem compactAvgStencil_def (M : ℕ) (u : GridVec M) (i : Fin (M + 1)) :
    compactAvgStencil M u i =
      if hi : 1 ≤ i.1 ∧ i.1 + 1 ≤ M then
        (1 / 12 : ℝ) * (u ⟨i.1 - 1, by omega⟩ + 10 * u i + u ⟨i.1 + 1, by omega⟩)
      else
        u i := by
  rfl

/-- Full-grid centered second-difference stencil $\delta_x^2 u_i = (u_{i-1} - 2u_i + u_{i+1}) /
h^2$ at interior nodes $1 \le i \le M - 1$ (and $0$ at boundary indices). -/
noncomputable def secondDiffStencil (h : ℝ) (M : ℕ) (u : GridVec M) (i : Fin (M + 1)) : ℝ :=
  if hi : 1 ≤ i.1 ∧ i.1 + 1 ≤ M then
    (u ⟨i.1 - 1, by omega⟩ - 2 * u i + u ⟨i.1 + 1, by omega⟩) / h ^ 2
  else
    0

/-- Definitional unfolding of `secondDiffStencil`. -/
theorem secondDiffStencil_def (h : ℝ) (M : ℕ) (u : GridVec M) (i : Fin (M + 1)) :
    secondDiffStencil h M u i =
      if hi : 1 ≤ i.1 ∧ i.1 + 1 ≤ M then
        (u ⟨i.1 - 1, by omega⟩ - 2 * u i + u ⟨i.1 + 1, by omega⟩) / h ^ 2
      else
        0 := by
  rfl

/-- Compact averaging linear operator $\mathscr{A}$ on $\mathring{\mathcal{U}}_h$, transported
canonically from `Matrix.compactAvgMatrix (M - 1)`. -/
noncomputable def compactAvgOp (M : ℕ) : ZeroBoundaryGridVec M →ₗ[ℝ] ZeroBoundaryGridVec M :=
  (interiorVecEquiv M).symm.toLinearMap.comp
    ((Matrix.toLin' (Matrix.compactAvgMatrix (M - 1))).comp (interiorVecEquiv M).toLinearMap)

/-- Definitional unfolding of `compactAvgOp` on interior coordinates. -/
@[simp]
theorem interiorVecEquiv_compactAvgOp (M : ℕ) (u : ZeroBoundaryGridVec M) :
    interiorVecEquiv M (compactAvgOp M u) =
      Matrix.compactAvgMatrix (M - 1) *ᵥ interiorVecEquiv M u := by
  simp [compactAvgOp]

/-- Centered second-difference linear operator $\delta_x^2$ on $\mathring{\mathcal{U}}_h$,
transported canonically from `-Matrix.dirichletLaplacian1D (M - 1) h`. -/
noncomputable def secondDiffOp (M : ℕ) (h : ℝ) :
    ZeroBoundaryGridVec M →ₗ[ℝ] ZeroBoundaryGridVec M :=
  (interiorVecEquiv M).symm.toLinearMap.comp
    ((Matrix.toLin' (-Matrix.dirichletLaplacian1D (M - 1) h)).comp
      (interiorVecEquiv M).toLinearMap)

/-- Definitional unfolding of `secondDiffOp` on interior coordinates. -/
@[simp]
theorem interiorVecEquiv_secondDiffOp (M : ℕ) (h : ℝ) (u : ZeroBoundaryGridVec M) :
    interiorVecEquiv M (secondDiffOp M h u) =
      -(Matrix.dirichletLaplacian1D (M - 1) h *ᵥ interiorVecEquiv M u) := by
  simp [secondDiffOp]

/-- Inverse compact averaging linear operator $\mathscr{A}^{-1}$ on $\mathring{\mathcal{U}}_h$,
transported from `(Matrix.compactAvgMatrix (M - 1))⁻¹`. -/
noncomputable def compactAvgInvOp (M : ℕ) : ZeroBoundaryGridVec M →ₗ[ℝ] ZeroBoundaryGridVec M :=
  (interiorVecEquiv M).symm.toLinearMap.comp
    ((Matrix.toLin' (Matrix.compactAvgMatrix (M - 1))⁻¹).comp (interiorVecEquiv M).toLinearMap)

/-- Action of `compactAvgInvOp` in interior coordinates. -/
@[simp]
theorem interiorVecEquiv_compactAvgInvOp (M : ℕ) (u : ZeroBoundaryGridVec M) :
    interiorVecEquiv M (compactAvgInvOp M u) =
      (Matrix.compactAvgMatrix (M - 1))⁻¹ *ᵥ interiorVecEquiv M u := by
  simp [compactAvgInvOp]

/-- Right-inverse identity $\mathscr{A}(\mathscr{A}^{-1} u) = u$ on $\mathring{\mathcal{U}}_h$. -/
@[simp]
theorem compactAvgOp_compactAvgInvOp (M : ℕ) (u : ZeroBoundaryGridVec M) :
    compactAvgOp M (compactAvgInvOp M u) = u := by
  apply (interiorVecEquiv M).injective
  rw [interiorVecEquiv_compactAvgOp, interiorVecEquiv_compactAvgInvOp, Matrix.mulVec_mulVec]
  rw [Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_compactAvgMatrix (M - 1)))]
  simp

/-- Left-inverse identity $\mathscr{A}^{-1}(\mathscr{A} u) = u$ on $\mathring{\mathcal{U}}_h$. -/
@[simp]
theorem compactAvgInvOp_compactAvgOp (M : ℕ) (u : ZeroBoundaryGridVec M) :
    compactAvgInvOp M (compactAvgOp M u) = u := by
  apply (interiorVecEquiv M).injective
  rw [interiorVecEquiv_compactAvgInvOp, interiorVecEquiv_compactAvgOp, Matrix.mulVec_mulVec]
  rw [Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_compactAvgMatrix (M - 1)))]
  simp

/-- Compact discrete Laplacian $\mathcal{H} = \mathscr{A}^{-1}\delta_x^2$ on
$\mathring{\mathcal{U}}_h$, transported from `Matrix.compactLaplacian1D (M - 1) h`. -/
noncomputable def compactLaplacianOp (M : ℕ) (h : ℝ) :
    ZeroBoundaryGridVec M →ₗ[ℝ] ZeroBoundaryGridVec M :=
  (interiorVecEquiv M).symm.toLinearMap.comp
    ((Matrix.toLin' (Matrix.compactLaplacian1D (M - 1) h)).comp
      (interiorVecEquiv M).toLinearMap)

/-- Action of `compactLaplacianOp` in interior coordinates. -/
@[simp]
theorem interiorVecEquiv_compactLaplacianOp (M : ℕ) (h : ℝ) (u : ZeroBoundaryGridVec M) :
    interiorVecEquiv M (compactLaplacianOp M h u) =
      Matrix.compactLaplacian1D (M - 1) h *ᵥ interiorVecEquiv M u := by
  simp [compactLaplacianOp]

/-- Exact operator identity $\mathcal{H} u = \mathscr{A}^{-1}(\delta_x^2 u)$ on
$\mathring{\mathcal{U}}_h$. -/
theorem compactLaplacianOp_eq_inv_secondDiffOp (M : ℕ) (h : ℝ) (u : ZeroBoundaryGridVec M) :
    compactLaplacianOp M h u = compactAvgInvOp M (secondDiffOp M h u) := by
  apply (interiorVecEquiv M).injective
  rw [interiorVecEquiv_compactLaplacianOp, interiorVecEquiv_compactAvgInvOp,
    interiorVecEquiv_secondDiffOp, Matrix.compactLaplacian1D_def,
    Matrix.compactNegLaplacian1D_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]

/-- Inverse negative compact Laplacian $(-\mathcal{H})^{-1}$ on $\mathring{\mathcal{U}}_h$,
transported from `(Matrix.compactNegLaplacian1D (M - 1) h)⁻¹`. -/
noncomputable def negCompactLaplacianInvOp (M : ℕ) (h : ℝ) :
    ZeroBoundaryGridVec M →ₗ[ℝ] ZeroBoundaryGridVec M :=
  (interiorVecEquiv M).symm.toLinearMap.comp
    ((Matrix.toLin' (Matrix.compactNegLaplacian1D (M - 1) h)⁻¹).comp
      (interiorVecEquiv M).toLinearMap)

/-- Action of `negCompactLaplacianInvOp` in interior coordinates. -/
@[simp]
theorem interiorVecEquiv_negCompactLaplacianInvOp (M : ℕ) (h : ℝ) (u : ZeroBoundaryGridVec M) :
    interiorVecEquiv M (negCompactLaplacianInvOp M h u) =
      (Matrix.compactNegLaplacian1D (M - 1) h)⁻¹ *ᵥ interiorVecEquiv M u := by
  simp [negCompactLaplacianInvOp]

private theorem poissonTridiag_mulVec_interiorVecEquiv {M : ℕ} (u : ZeroBoundaryGridVec M)
    (k : Fin (M - 1)) :
    (Matrix.poissonTridiag (M - 1) *ᵥ interiorVecEquiv M u) k =
      2 * u.1 ⟨k.1 + 1, by omega⟩ - u.1 ⟨k.1, by omega⟩ - u.1 ⟨k.1 + 2, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin (M - 1),
      Matrix.poissonTridiag (M - 1) k j * interiorVecEquiv M u j =
        (if j = k then 2 * u.1 ⟨j.1 + 1, by omega⟩ else 0) +
        (if hk0 : 0 < k.1 then
          if j = ⟨k.1 - 1, by omega⟩ then -u.1 ⟨j.1 + 1, by omega⟩ else 0 else 0) +
        (if hkM : k.1 + 1 < M - 1 then
          if j = ⟨k.1 + 1, by omega⟩ then -u.1 ⟨j.1 + 1, by omega⟩ else 0 else 0) := fun j ↦ by
    rw [Matrix.poissonTridiag_apply, interiorVecEquiv_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin (M - 1), if j = k then 2 * u.1 ⟨j.1 + 1, by omega⟩ else 0) =
      2 * u.1 ⟨k.1 + 1, by omega⟩ := by simp
  have h2 : (∑ j : Fin (M - 1),
      if hk0 : 0 < k.1 then
        if j = ⟨k.1 - 1, by omega⟩ then -u.1 ⟨j.1 + 1, by omega⟩ else 0 else 0) =
      -u.1 ⟨k.1, by omega⟩ := by
    by_cases hk0 : 0 < k.1
    · simp only [hk0, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact congrArg Neg.neg (congrArg u.1 (Fin.ext (by simp; omega)))
    · simp only [hk0, ↓reduceDIte, Finset.sum_const_zero]
      have hk_eq : (⟨k.1, by omega⟩ : Fin (M + 1)) = 0 := Fin.ext (by simp; omega)
      rw [hk_eq, u.apply_zero, neg_zero]
  have h3 : (∑ j : Fin (M - 1),
      if hkM : k.1 + 1 < M - 1 then
        if j = ⟨k.1 + 1, by omega⟩ then -u.1 ⟨j.1 + 1, by omega⟩ else 0 else 0) =
      -u.1 ⟨k.1 + 2, by omega⟩ := by
    by_cases hkM : k.1 + 1 < M - 1
    · simp only [hkM, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hkM, ↓reduceDIte, Finset.sum_const_zero]
      have hk_eq : (⟨k.1 + 2, by omega⟩ : Fin (M + 1)) = Fin.last M := Fin.ext (by simp; omega)
      rw [hk_eq, u.apply_last, neg_zero]
  rw [h1, h2, h3]
  ring

/-- Pointwise agreement of `compactAvgOp` with the full-grid Numerov stencil
`compactAvgStencil` on $\mathring{\mathcal{U}}_h$. -/
theorem compactAvgOp_val_eq_stencil (M : ℕ) (u : ZeroBoundaryGridVec M) (i : Fin (M + 1)) :
    (compactAvgOp M u).1 i = compactAvgStencil M u.1 i := by
  rw [compactAvgStencil_def]
  split_ifs with hi
  · let k : Fin (M - 1) := ⟨i.1 - 1, by omega⟩
    have hk : k.1 = i.1 - 1 := rfl
    have hlhs : (compactAvgOp M u).1 i = (compactAvgOp M u).1 ⟨k.1 + 1, by omega⟩ :=
      congrArg (compactAvgOp M u).1 (Fin.ext (by change i.1 = k.1 + 1; rw [hk]; omega))
    rw [hlhs, ← interiorVecEquiv_apply, interiorVecEquiv_compactAvgOp,
      Matrix.compactAvgMatrix_mulVec_eq_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      interiorVecEquiv_apply, poissonTridiag_mulVec_interiorVecEquiv]
    have hprev : (⟨k.1, by omega⟩ : Fin (M + 1)) = ⟨i.1 - 1, by omega⟩ :=
      Fin.ext hk
    have hmid : (⟨k.1 + 1, by omega⟩ : Fin (M + 1)) = i :=
      Fin.ext (by change k.1 + 1 = i.1; rw [hk]; omega)
    have hnext : (⟨k.1 + 2, by omega⟩ : Fin (M + 1)) = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (by change k.1 + 2 = i.1 + 1; rw [hk]; omega)
    rw [hprev, hmid, hnext]
    ring
  · by_cases hi0 : i.1 = 0
    · have h0 : i = 0 := Fin.ext hi0
      subst h0; simp
    · have hM : i = Fin.last M := Fin.ext (by simp; omega)
      subst hM; simp

/-- Pointwise agreement of `secondDiffOp` with the centered second-difference stencil
`secondDiffStencil` on $\mathring{\mathcal{U}}_h$. -/
theorem secondDiffOp_val_eq_stencil (M : ℕ) (h : ℝ) (u : ZeroBoundaryGridVec M)
    (i : Fin (M + 1)) :
    (secondDiffOp M h u).1 i = secondDiffStencil h M u.1 i := by
  rw [secondDiffStencil_def]
  split_ifs with hi
  · let k : Fin (M - 1) := ⟨i.1 - 1, by omega⟩
    have hk : k.1 = i.1 - 1 := rfl
    have hlhs : (secondDiffOp M h u).1 i = (secondDiffOp M h u).1 ⟨k.1 + 1, by omega⟩ :=
      congrArg (secondDiffOp M h u).1 (Fin.ext (by change i.1 = k.1 + 1; rw [hk]; omega))
    rw [hlhs, ← interiorVecEquiv_apply, interiorVecEquiv_secondDiffOp, Pi.neg_apply,
      Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      poissonTridiag_mulVec_interiorVecEquiv]
    have hprev : (⟨k.1, by omega⟩ : Fin (M + 1)) = ⟨i.1 - 1, by omega⟩ :=
      Fin.ext hk
    have hmid : (⟨k.1 + 1, by omega⟩ : Fin (M + 1)) = i :=
      Fin.ext (by change k.1 + 1 = i.1; rw [hk]; omega)
    have hnext : (⟨k.1 + 2, by omega⟩ : Fin (M + 1)) = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (by change k.1 + 2 = i.1 + 1; rw [hk]; omega)
    rw [hprev, hmid, hnext]
    ring
  · by_cases hi0 : i.1 = 0
    · have h0 : i = 0 := Fin.ext hi0
      subst h0; simp
    · have hM : i = Fin.last M := Fin.ext (by simp; omega)
      subst hM; simp

/-- Pointwise application of a reaction function $f : \mathbb{R} \to \mathbb{R}$ on interior nodes
of $\mathring{\mathcal{U}}_h$ (preserving zero boundary values via `interiorVecEquiv`). -/
def mapReactionGrid {M : ℕ} (f : ℝ → ℝ) (u : ZeroBoundaryGridVec M) : ZeroBoundaryGridVec M :=
  (interiorVecEquiv M).symm (fun k ↦ f (interiorVecEquiv M u k))

/-- Definitional unfolding of `mapReactionGrid`. -/
theorem mapReactionGrid_def {M : ℕ} (f : ℝ → ℝ) (u : ZeroBoundaryGridVec M) :
    mapReactionGrid f u = (interiorVecEquiv M).symm (fun k ↦ f (interiorVecEquiv M u k)) := by
  rfl

/-- Coordinate evaluation of `mapReactionGrid`. -/
@[simp, grind =]
theorem interiorVecEquiv_mapReactionGrid {M : ℕ} (f : ℝ → ℝ) (u : ZeroBoundaryGridVec M)
    (k : Fin (M - 1)) :
    interiorVecEquiv M (mapReactionGrid f u) k = f (interiorVecEquiv M u k) := by
  simp [mapReactionGrid]

/-- Element-wise Hadamard power $(u)^{\circ p}$ ($p \ge 1$) on $\mathring{\mathcal{U}}_h$. -/
def hadamardPow {M : ℕ} (u : ZeroBoundaryGridVec M) (p : ℕ) : ZeroBoundaryGridVec M :=
  mapReactionGrid (fun x ↦ x ^ p) u

/-- Definitional unfolding of `hadamardPow`. -/
theorem hadamardPow_def {M : ℕ} (u : ZeroBoundaryGridVec M) (p : ℕ) :
    hadamardPow u p = mapReactionGrid (fun x ↦ x ^ p) u := by
  rfl

/-- Coordinate evaluation of `hadamardPow`. -/
@[simp, grind =]
theorem interiorVecEquiv_hadamardPow {M : ℕ} (u : ZeroBoundaryGridVec M) (p : ℕ)
    (k : Fin (M - 1)) :
    interiorVecEquiv M (hadamardPow u p) k = (interiorVecEquiv M u k) ^ p := by
  simp [hadamardPow]

/-! ### 3. Discrete Inner Products, Norms, and Energies -/

/-- Discrete $L^2_h$ inner product $(u, v) = h \sum_{i=1}^{M-1} u_i v_i$ on
$\mathring{\mathcal{U}}_h$. -/
noncomputable def gridInner {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) : ℝ :=
  h * dotProduct (interiorVecEquiv M u) (interiorVecEquiv M v)

/-- Definitional unfolding of `gridInner`. -/
theorem gridInner_def {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) :
    gridInner h u v = h * dotProduct (interiorVecEquiv M u) (interiorVecEquiv M v) := by
  rfl

/-- Discrete $L^2_h$ norm $\|u\| = \sqrt{(u, u)}$ on $\mathring{\mathcal{U}}_h$. -/
noncomputable def gridNorm {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) : ℝ :=
  Real.sqrt (gridInner h u u)

/-- Definitional unfolding of `gridNorm`. -/
theorem gridNorm_def {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) :
    gridNorm h u = Real.sqrt (gridInner h u u) := by
  rfl

/-- Discrete $H^1_0$ difference inner product
$(\delta_x u, \delta_x v) = \frac{1}{h} \sum_{i=1}^M (u_i - u_{i-1})(v_i - v_{i-1})$ on
$\mathring{\mathcal{U}}_h$. -/
noncomputable def diff1Inner {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) : ℝ :=
  (1 / h) * ∑ i : Fin M,
    (u.1 ⟨i.1 + 1, by omega⟩ - u.1 ⟨i.1, by omega⟩) *
      (v.1 ⟨i.1 + 1, by omega⟩ - v.1 ⟨i.1, by omega⟩)

/-- Definitional unfolding of `diff1Inner`. -/
theorem diff1Inner_def {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) :
    diff1Inner h u v =
      (1 / h) * ∑ i : Fin M,
        (u.1 ⟨i.1 + 1, by omega⟩ - u.1 ⟨i.1, by omega⟩) *
          (v.1 ⟨i.1 + 1, by omega⟩ - v.1 ⟨i.1, by omega⟩) := by
  rfl

private theorem diffBidiag_transpose_mulVec_interiorVecEquiv {m : ℕ}
    (u : ZeroBoundaryGridVec (m + 1)) (j : Fin (m + 1)) :
    ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ interiorVecEquiv (m + 1) u) j =
      u.1 ⟨j.1 + 1, by omega⟩ - u.1 ⟨j.1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ i : Fin m,
      (Matrix.diffBidiagMatrix m)ᵀ j i * interiorVecEquiv (m + 1) u i =
        (if hj : j.1 < m then if i = ⟨j.1, hj⟩ then u.1 ⟨i.1 + 1, by omega⟩ else 0 else 0) +
        (if hj0 : 0 < j.1 then
          if i = ⟨j.1 - 1, by omega⟩ then -u.1 ⟨i.1 + 1, by omega⟩ else 0 else 0) := fun i ↦ by
    rw [Matrix.transpose_apply, Matrix.diffBidiagMatrix_apply, interiorVecEquiv_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin m,
      if hj : j.1 < m then if i = ⟨j.1, hj⟩ then u.1 ⟨i.1 + 1, by omega⟩ else 0 else 0) =
      u.1 ⟨j.1 + 1, by omega⟩ := by
    by_cases hj : j.1 < m
    · simp only [hj, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hj, ↓reduceDIte, Finset.sum_const_zero]
      have hj_eq : (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by simp; omega)
      rw [hj_eq, u.apply_last]
  have h2 : (∑ i : Fin m,
      if hj0 : 0 < j.1 then
        if i = ⟨j.1 - 1, by omega⟩ then -u.1 ⟨i.1 + 1, by omega⟩ else 0 else 0) =
      -u.1 ⟨j.1, by omega⟩ := by
    by_cases hj0 : 0 < j.1
    · simp only [hj0, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact congrArg Neg.neg (congrArg u.1 (Fin.ext (by simp; omega)))
    · simp only [hj0, ↓reduceDIte, Finset.sum_const_zero]
      have hj0_eq : j.1 = 0 := by omega
      have hj_eq : (⟨j.1, by omega⟩ : Fin (m + 2)) = 0 := Fin.ext hj0_eq
      rw [hj_eq, u.apply_zero, neg_zero]
  rw [h1, h2]
  ring

/-- Discrete summation-by-parts identity $(\delta_x u, \delta_x v) = (u, -\delta_x^2 v)$ on
$\mathring{\mathcal{U}}_h$ for $h \neq 0$. -/
theorem diff1Inner_eq_gridInner_neg_secondDiffOp {M : ℕ} {h : ℝ} (hh : h ≠ 0)
    (u v : ZeroBoundaryGridVec M) :
    diff1Inner h u v = gridInner h u (-secondDiffOp M h v) := by
  obtain _ | m := M
  · simp [diff1Inner_def, gridInner_def]
  · rw [diff1Inner_def, gridInner_def, map_neg, interiorVecEquiv_secondDiffOp, neg_neg]
    have hsum : (∑ j : Fin (m + 1),
        (u.1 ⟨j.1 + 1, by omega⟩ - u.1 ⟨j.1, by omega⟩) *
          (v.1 ⟨j.1 + 1, by omega⟩ - v.1 ⟨j.1, by omega⟩)) =
        dotProduct ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ interiorVecEquiv (m + 1) v)
          ((Matrix.diffBidiagMatrix m)ᵀ *ᵥ interiorVecEquiv (m + 1) u) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [diffBidiag_transpose_mulVec_interiorVecEquiv,
        diffBidiag_transpose_mulVec_interiorVecEquiv, mul_comm]
    rw [hsum, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      Matrix.diffBidiagMatrix_mul_transpose, dotProduct_comm, Matrix.dirichletLaplacian1D_def,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change (1 / h) * dotProduct (interiorVecEquiv (m + 1) u)
        (Matrix.poissonTridiag m *ᵥ interiorVecEquiv (m + 1) v) =
      h * ((1 / h ^ 2) * dotProduct (interiorVecEquiv (m + 1) u)
        (Matrix.poissonTridiag m *ᵥ interiorVecEquiv (m + 1) v))
    field_simp

/-- Discrete $H^1_0$ seminorm $\|\delta_x u\| = \sqrt{(\delta_x u, \delta_x u)}$. -/
noncomputable def diff1Norm {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) : ℝ :=
  Real.sqrt (diff1Inner h u u)

/-- Definitional unfolding of `diff1Norm`. -/
theorem diff1Norm_def {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) :
    diff1Norm h u = Real.sqrt (diff1Inner h u u) := by
  rfl

/-- Discrete second-difference norm $\|\delta_x^2 u\| = \sqrt{(\delta_x^2 u, \delta_x^2 u)}$. -/
noncomputable def diff2Norm {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) : ℝ :=
  gridNorm h (secondDiffOp M h u)

/-- Definitional unfolding of `diff2Norm`. -/
theorem diff2Norm_def {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) :
    diff2Norm h u = gridNorm h (secondDiffOp M h u) := by
  rfl

/-- Compact weighted gradient inner product $(u, v)_{1, \mathcal{A}} = (\mathscr{A} u,
-\delta_x^2 v)$ on $\mathring{\mathcal{U}}_h$. -/
noncomputable def compactH1Inner {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) : ℝ :=
  gridInner h (compactAvgOp M u) (-secondDiffOp M h v)

/-- Definitional unfolding of `compactH1Inner`. -/
theorem compactH1Inner_def {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) :
    compactH1Inner h u v = gridInner h (compactAvgOp M u) (-secondDiffOp M h v) := by
  rfl

/-- Compact weighted gradient norm $\|\delta_x u\|_{\mathcal{A}} = \sqrt{(u, u)_{1,
\mathcal{A}}}$. -/
noncomputable def compactH1Norm {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) : ℝ :=
  Real.sqrt (compactH1Inner h u u)

/-- Definitional unfolding of `compactH1Norm`. -/
theorem compactH1Norm_def {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) :
    compactH1Norm h u = Real.sqrt (compactH1Inner h u u) := by
  rfl

/-- Discrete maximum norm $\|u\|_\infty = \max_{1 \le i \le M-1} |u_i|$ on
$\mathring{\mathcal{U}}_h$. -/
noncomputable def gridSupNorm {M : ℕ} (u : ZeroBoundaryGridVec M) : ℝ :=
  if hM : 0 < M - 1 then
    Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun k : Fin (M - 1) ↦ |interiorVecEquiv M u k|)
  else
    0

/-- Definitional unfolding of `gridSupNorm`. -/
theorem gridSupNorm_def {M : ℕ} (u : ZeroBoundaryGridVec M) :
    gridSupNorm u =
      if hM : 0 < M - 1 then
        Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          (fun k : Fin (M - 1) ↦ |interiorVecEquiv M u k|)
      else
        0 := by
  rfl

/-- Negative-compact-Laplacian inverse inner product
$(u, v)_{-\mathcal{H}} := (u, (-\mathcal{H})^{-1} v)$ on $\mathring{\mathcal{U}}_h$. -/
noncomputable def negHInvInner {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) : ℝ :=
  gridInner h u (negCompactLaplacianInvOp M h v)

/-- Definitional unfolding of `negHInvInner`. -/
theorem negHInvInner_def {M : ℕ} (h : ℝ) (u v : ZeroBoundaryGridVec M) :
    negHInvInner h u v = gridInner h u (negCompactLaplacianInvOp M h v) := by
  rfl

/-- Induced norm $\|u\|_{-\mathcal{H}} := \sqrt{(u, u)_{-\mathcal{H}}}$ on
$\mathring{\mathcal{U}}_h$. -/
noncomputable def negHInvNorm {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) : ℝ :=
  Real.sqrt (negHInvInner h u u)

/-- Definitional unfolding of `negHInvNorm`. -/
theorem negHInvNorm_def {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) :
    negHInvNorm h u = Real.sqrt (negHInvInner h u u) := by
  rfl

/-- Squared discrete gradient norm $\|\nabla_h u\|^2 := (-\mathcal{H} u, u)$ satisfying
$(\mathcal{H} u, v) = -(\nabla_h u, \nabla_h v)$. -/
noncomputable def compactGradNormSq {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) : ℝ :=
  gridInner h (-compactLaplacianOp M h u) u

/-- Definitional unfolding of `compactGradNormSq`. -/
theorem compactGradNormSq_def {M : ℕ} (h : ℝ) (u : ZeroBoundaryGridVec M) :
    compactGradNormSq h u = gridInner h (-compactLaplacianOp M h u) u := by
  rfl

/-- Discrete Ginzburg--Landau free energy
$E^n := \frac{\varepsilon^2}{2} \|\nabla_h u^n\|^2 + \frac{1}{4} h \sum_{i=1}^{M-1}
((u_i^n)^2 - 1)^2$. -/
noncomputable def discreteFreeEnergy {M : ℕ} (ε h : ℝ) (u : ZeroBoundaryGridVec M) : ℝ :=
  (ε ^ 2 / 2) * compactGradNormSq h u +
    (1 / 4 : ℝ) * h * ∑ k : Fin (M - 1), ((interiorVecEquiv M u k) ^ 2 - 1) ^ 2

/-- Definitional unfolding of `discreteFreeEnergy`. -/
theorem discreteFreeEnergy_def {M : ℕ} (ε h : ℝ) (u : ZeroBoundaryGridVec M) :
    discreteFreeEnergy ε h u =
      (ε ^ 2 / 2) * compactGradNormSq h u +
        (1 / 4 : ℝ) * h * ∑ k : Fin (M - 1), ((interiorVecEquiv M u k) ^ 2 - 1) ^ 2 := by
  rfl

/-- Spatial $(-\mathcal{H})^{-1}$-integrated discrete gradient functional
$(\mathcal{G}[\nabla_\tau u^n], 1)_{-\mathcal{H}}$. -/
noncomputable def discreteGradFunctionalGH {N M : ℕ} {T : ℝ}
    (mesh : TemporalMesh N T) (α h : ℝ) (u : ℕ → ZeroBoundaryGridVec M) (n : ℕ) : ℝ :=
  (α * mesh.ratio (n + 1) ^ (2 - α / 2) * (negHInvNorm h (backDiff u n)) ^ 2) /
      (2 * (1 + mesh.ratio (n + 1)) * mesh.step n ^ α * Real.Gamma (3 - α)) +
    (1 / 2 : ℝ) *
      (∑ j ∈ Finset.Icc 1 (n - 1),
        (auxKernelJ mesh α n (n - j - 1) - auxKernelJ mesh α n (n - j)) *
          (negHInvNorm h (u n - u j)) ^ 2) +
    (1 / 2 : ℝ) * auxKernelJ mesh α n (n - 1) * (negHInvNorm h (u n - u 0)) ^ 2

/-- Definitional unfolding of `discreteGradFunctionalGH`. -/
theorem discreteGradFunctionalGH_def {N M : ℕ} {T : ℝ}
    (mesh : TemporalMesh N T) (α h : ℝ) (u : ℕ → ZeroBoundaryGridVec M) (n : ℕ) :
    discreteGradFunctionalGH mesh α h u n =
      (α * mesh.ratio (n + 1) ^ (2 - α / 2) * (negHInvNorm h (backDiff u n)) ^ 2) /
          (2 * (1 + mesh.ratio (n + 1)) * mesh.step n ^ α * Real.Gamma (3 - α)) +
        (1 / 2 : ℝ) *
          (∑ j ∈ Finset.Icc 1 (n - 1),
            (auxKernelJ mesh α n (n - j - 1) - auxKernelJ mesh α n (n - j)) *
              (negHInvNorm h (u n - u j)) ^ 2) +
        (1 / 2 : ℝ) * auxKernelJ mesh α n (n - 1) * (negHInvNorm h (u n - u 0)) ^ 2 := by
  rfl

/-- Modified compatible discrete energy $\mathcal{E}^n := E^n + \frac{1}{\kappa}
(\mathcal{G}[\nabla_\tau u^n], 1)_{-\mathcal{H}}$ (`n ≥ 1`). -/
noncomputable def modifiedDiscreteEnergy {N M : ℕ} {T : ℝ}
    (mesh : TemporalMesh N T) (α κ ε h : ℝ) (u : ℕ → ZeroBoundaryGridVec M) (n : ℕ) : ℝ :=
  discreteFreeEnergy ε h (u n) + (1 / κ) * discreteGradFunctionalGH mesh α h u n

/-- Definitional unfolding of `modifiedDiscreteEnergy`. -/
theorem modifiedDiscreteEnergy_def {N M : ℕ} {T : ℝ}
    (mesh : TemporalMesh N T) (α κ ε h : ℝ) (u : ℕ → ZeroBoundaryGridVec M) (n : ℕ) :
    modifiedDiscreteEnergy mesh α κ ε h u n =
      discreteFreeEnergy ε h (u n) + (1 / κ) * discreteGradFunctionalGH mesh α h u n := by
  rfl

/-- Composite trapezoidal rule approximation of $\int_a^b u(x)\,\mathrm{d}x$,
$h \left\{\frac{1}{2}(u_0 + u_M) + \sum_{i=1}^{M-1} u_i\right\}$. -/
noncomputable def trapezoidalMass {M : ℕ} (h : ℝ) (u : GridVec M) : ℝ :=
  h * ((1 / 2 : ℝ) * (u 0 + u (Fin.last M)) +
    ∑ k : Fin (M - 1), u ⟨k.1 + 1, by omega⟩)

/-- Definitional unfolding of `trapezoidalMass`. -/
theorem trapezoidalMass_def {M : ℕ} (h : ℝ) (u : GridVec M) :
    trapezoidalMass h u =
      h * ((1 / 2 : ℝ) * (u 0 + u (Fin.last M)) +
        ∑ k : Fin (M - 1), u ⟨k.1 + 1, by omega⟩) := by
  rfl

/-! ### 4. Fully Discrete Nonlinear TFCH Difference Scheme (Equation 3.5) -/

/-- Solution predicate for the fully discrete compact finite-difference TFCH scheme with general
reaction function $f : \mathbb{R} \to \mathbb{R}$ on $\mathring{\mathcal{U}}_h$:
$\mathscr{A} \sum_{k=1}^n B_{n-k}^{(n)} \nabla_\tau u^k = \kappa \delta_x^2 f(u^n) +
\kappa \varepsilon^2 \delta_x^2 v^n$, $\mathscr{A} v^n = -\delta_x^2 u^n$ for $1 \le n \le N$,
with initial condition $u^0 = u_{\mathrm{init}}$. -/
def IsReactionTFCHSchemeSolution {N M : ℕ} {T : ℝ}
    (mesh : TemporalMesh N T) (α κ ε h : ℝ) (f : ℝ → ℝ)
    (uInit : ZeroBoundaryGridVec M) (u v : ℕ → ZeroBoundaryGridVec M) : Prop :=
  u 0 = uInit ∧
    ∀ n, 1 ≤ n → n ≤ N →
      compactAvgOp M (discreteCaputoL2 mesh α u n) =
          κ • secondDiffOp M h (mapReactionGrid f (u n)) +
            (κ * ε ^ 2) • secondDiffOp M h (v n) ∧
        compactAvgOp M (v n) = -secondDiffOp M h (u n)

/-- Definitional unfolding of `IsReactionTFCHSchemeSolution`. -/
theorem isReactionTFCHSchemeSolution_iff {N M : ℕ} {T : ℝ}
    (mesh : TemporalMesh N T) (α κ ε h : ℝ) (f : ℝ → ℝ)
    (uInit : ZeroBoundaryGridVec M) (u v : ℕ → ZeroBoundaryGridVec M) :
    IsReactionTFCHSchemeSolution mesh α κ ε h f uInit u v ↔
      u 0 = uInit ∧
        ∀ n, 1 ≤ n → n ≤ N →
          compactAvgOp M (discreteCaputoL2 mesh α u n) =
              κ • secondDiffOp M h (mapReactionGrid f (u n)) +
                (κ * ε ^ 2) • secondDiffOp M h (v n) ∧
            compactAvgOp M (v n) = -secondDiffOp M h (u n) := by
  rfl

/-- Solution predicate for the cubic Cahn--Hilliard compact finite-difference scheme with
$f(u) = u^3 - u$. -/
def IsTFCHSchemeSolution {N M : ℕ} {T : ℝ}
    (mesh : TemporalMesh N T) (α κ ε h : ℝ)
    (uInit : ZeroBoundaryGridVec M) (u v : ℕ → ZeroBoundaryGridVec M) : Prop :=
  IsReactionTFCHSchemeSolution mesh α κ ε h cahnHilliardReaction uInit u v

/-- Definitional unfolding of `IsTFCHSchemeSolution`. -/
theorem isTFCHSchemeSolution_iff {N M : ℕ} {T : ℝ}
    (mesh : TemporalMesh N T) (α κ ε h : ℝ)
    (uInit : ZeroBoundaryGridVec M) (u v : ℕ → ZeroBoundaryGridVec M) :
    IsTFCHSchemeSolution mesh α κ ε h uInit u v ↔
      IsReactionTFCHSchemeSolution mesh α κ ε h cahnHilliardReaction uInit u v := by
  rfl

end Papers.arxiv_2508_17178
