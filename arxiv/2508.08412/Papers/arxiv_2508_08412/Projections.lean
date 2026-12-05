module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Knaeble, R Mitchell Hughes, "Multiple
   Regression Analysis of Unmeasured Confounding", arXiv:2508.08412 (v1),
   https://arxiv.org/abs/2508.08412v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.GaussianProjection
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.LinearModel.SimpleOLS

/-!
# Orthogonal Least-Squares Projections, Residuals, and Coefficients of Determination

Foundational Hilbert-space geometry for multiple linear regression in finite-dimensional real inner
product spaces `(E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]`,
representing the least-squares projections, residual vectors, partialled-out confounder subspaces,
coefficients of determination $R^2$, vector correlations, and partial regression slope
coefficients of Knaeble and Hughes (`arXiv:2508.08412v1`, Section 2.1), together with bridges to
finite-sample `ProbabilityTheory.multipleOlsEstimate` and `ProbabilityTheory.empiricalCorrelation`.

## Main declarations

- `Papers.arxiv_2508_08412.lsProj`, `Papers.arxiv_2508_08412.lsResid`,
  `Papers.arxiv_2508_08412.residSubspace`: orthogonal least-squares projection $\hat{v}_V$,
  residual $r(v; V) = v - \hat{v}_V$, and partialled-out confounder subspace $r(U; W)$.
- `Papers.arxiv_2508_08412.rSquared`, `Papers.arxiv_2508_08412.rCoeff`,
  `Papers.arxiv_2508_08412.vecCorr`, `Papers.arxiv_2508_08412.olsPartialSlope`: coefficient
  of determination $R^2_{V; v} = \|\hat{v}_V\|^2 / \|v\|^2$, multiple correlation $R_{V; v}$,
  inner-product correlation $\rho(a, b)$, and partial regression slope $\beta_{x.y|V}$.
- `Papers.arxiv_2508_08412.norm_sq_eq_norm_sq_lsResid_add_lsProj`,
  `Papers.arxiv_2508_08412.sup_residSubspace_eq_sup`,
  `Papers.arxiv_2508_08412.isOrtho_residSubspace`,
  `Papers.arxiv_2508_08412.norm_sq_lsProj_sup_residSubspace`,
  `Papers.arxiv_2508_08412.lsProj_residSubspace_eq_lsProj_lsResid`,
  `Papers.arxiv_2508_08412.lsResid_lsResid_residSubspace`: Pythagorean and subspace
  decomposition identities underlying Proposition 2.1 and Proposition 2.2.
- `Papers.arxiv_2508_08412.olsPartialSlope_unique_decomp`,
  `Papers.arxiv_2508_08412.olsPartialSlope_eq_multipleOlsEstimate_zero`,
  `Papers.arxiv_2508_08412.vecCorr_eq_empiricalCorrelation`: exact bridges between inner-product
  partial slopes / correlations and matrix-based `ProbabilityTheory.multipleOlsEstimate` /
  `ProbabilityTheory.empiricalCorrelation`.

## Source correspondence

From `main.tex` (`arXiv:2508.08412v1`, Section 2.1):

- `\label{themod}`, `\label{pramod}`: `lsProj`, `lsResid`, `residSubspace`, `rSquared`,
  `rCoeff`, `vecCorr`, `olsPartialSlope`, `olsPartialSlope_unique_decomp`,
  `olsPartialSlope_eq_multipleOlsEstimate_zero`, `vecCorr_eq_empiricalCorrelation`.
- `\label{firstsumsquares}`: `norm_sq_eq_norm_sq_lsResid_add_lsProj`.
- `\label{secondsumsquares}`: `norm_sq_lsProj_sup_residSubspace`.
- `\label{rephrased}`, `\label{conclusion}`: `lsProj_residSubspace_eq_lsProj_lsResid`,
  `sup_residSubspace_eq_sup`, `lsResid_lsResid_residSubspace`.

## Formalization Notes

See `README.md#formalization-notes` (Section 2.1, p. 3 defines $R^2_{w,u;y}$ and $R^2_{w,u;x}$
with unsquared norms and $\hat{y}_{w,u}$ in both numerators; `rSquared` uses the standard squared
norm ratio $\|\hat{v}_V\|^2 / \|v\|^2$ used in the proof of Proposition 2.2).
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2508_08412

section VecCorrDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product correlation $\rho(a, b) = \langle a, b\rangle / (\|a\| \|b\|)$ between vectors
`a, b : E` (which equals Pearson's sample correlation when `a` and `b` are centered). -/
noncomputable def vecCorr (a b : E) : ℝ :=
  ⟪a, b⟫ / (‖a‖ * ‖b‖)

lemma vecCorr_def (a b : E) :
    vecCorr a b = ⟪a, b⟫ / (‖a‖ * ‖b‖) := rfl

@[simp, grind =]
lemma vecCorr_zero_left (b : E) :
    vecCorr 0 b = 0 := by
  simp [vecCorr_def]

@[simp, grind =]
lemma vecCorr_zero_right (a : E) :
    vecCorr a 0 = 0 := by
  simp [vecCorr_def]

lemma vecCorr_comm (a b : E) :
    vecCorr a b = vecCorr b a := by
  rw [vecCorr_def, vecCorr_def, real_inner_comm, mul_comm]

theorem abs_vecCorr_le_one (a b : E) :
    |vecCorr a b| ≤ 1 := by
  rw [vecCorr_def, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b))]
  by_cases h : ‖a‖ * ‖b‖ = 0
  · simp [h]
  · rw [div_le_one (lt_of_le_of_ne (mul_nonneg (norm_nonneg a) (norm_nonneg b)) (Ne.symm h))]
    exact abs_real_inner_le_norm a b

theorem vecCorr_mem_Icc (a b : E) :
    vecCorr a b ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_vecCorr_le_one a b)

end VecCorrDefs

section HilbertRegressionDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Least-squares orthogonal projection $\hat{v}_V$ of a vector `v : E` onto a covariate
subspace `V : Submodule ℝ E`. -/
noncomputable def lsProj (V : Submodule ℝ E) (v : E) : E :=
  V.starProjection v

lemma lsProj_def (V : Submodule ℝ E) (v : E) :
    lsProj V v = V.starProjection v := rfl

@[simp]
lemma lsProj_mem (V : Submodule ℝ E) (v : E) :
    lsProj V v ∈ V :=
  Submodule.starProjection_apply_mem V v

@[simp, grind =]
lemma lsProj_zero (V : Submodule ℝ E) :
    lsProj V 0 = 0 :=
  map_zero _

@[simp, grind =]
lemma lsProj_add (V : Submodule ℝ E) (u v : E) :
    lsProj V (u + v) = lsProj V u + lsProj V v :=
  map_add _ u v

@[simp, grind =]
lemma lsProj_sub (V : Submodule ℝ E) (u v : E) :
    lsProj V (u - v) = lsProj V u - lsProj V v :=
  map_sub _ u v

@[simp, grind =]
lemma lsProj_smul (V : Submodule ℝ E) (c : ℝ) (v : E) :
    lsProj V (c • v) = c • lsProj V v :=
  map_smul _ c v

lemma lsProj_eq_self_iff {V : Submodule ℝ E} {v : E} :
    lsProj V v = v ↔ v ∈ V :=
  Submodule.starProjection_eq_self_iff

lemma lsProj_eq_zero_iff {V : Submodule ℝ E} {v : E} :
    lsProj V v = 0 ↔ v ∈ Vᗮ :=
  V.starProjection_apply_eq_zero_iff

/-- Least-squares residual vector $r(v; V) = v - \hat{v}_V$ after regressing `v` onto `V`. -/
noncomputable def lsResid (V : Submodule ℝ E) (v : E) : E :=
  v - lsProj V v

lemma lsResid_def (V : Submodule ℝ E) (v : E) :
    lsResid V v = v - lsProj V v := rfl

/-- The residual $r(v; V)$ coincides with the orthogonal projection of `v` onto $V^\perp$. -/
lemma lsResid_eq_orthogonal_starProjection (V : Submodule ℝ E) (v : E) :
    lsResid V v = Vᗮ.starProjection v :=
  (Submodule.starProjection_orthogonal_val v).symm

@[simp]
lemma lsResid_mem_orthogonal (V : Submodule ℝ E) (v : E) :
    lsResid V v ∈ Vᗮ := by
  rw [lsResid_eq_orthogonal_starProjection]
  exact Submodule.starProjection_apply_mem Vᗮ v

@[simp, grind =]
lemma lsResid_zero (V : Submodule ℝ E) :
    lsResid V 0 = 0 := by
  simp [lsResid_def]

@[simp, grind =]
lemma lsResid_add (V : Submodule ℝ E) (u v : E) :
    lsResid V (u + v) = lsResid V u + lsResid V v := by
  simp only [lsResid_def, lsProj_add]
  abel

@[simp, grind =]
lemma lsResid_sub (V : Submodule ℝ E) (u v : E) :
    lsResid V (u - v) = lsResid V u - lsResid V v := by
  simp only [lsResid_def, lsProj_sub]
  abel

@[simp, grind =]
lemma lsResid_smul (V : Submodule ℝ E) (c : ℝ) (v : E) :
    lsResid V (c • v) = c • lsResid V v := by
  simp only [lsResid_def, lsProj_smul, smul_sub]

lemma lsResid_of_mem {V : Submodule ℝ E} {v : E} (hv : v ∈ V) :
    lsResid V v = 0 := by
  rw [lsResid_def, lsProj_eq_self_iff.mpr hv, sub_self]

lemma lsResid_eq_zero_iff {V : Submodule ℝ E} {v : E} :
    lsResid V v = 0 ↔ v ∈ V := by
  rw [lsResid_def, sub_eq_zero, eq_comm, lsProj_eq_self_iff]

lemma lsResid_add_lsProj (V : Submodule ℝ E) (v : E) :
    lsResid V v + lsProj V v = v :=
  sub_add_cancel v (lsProj V v)

lemma inner_lsProj_lsResid (V : Submodule ℝ E) (u v : E) :
    ⟪lsProj V u, lsResid V v⟫ = 0 :=
  (Submodule.mem_orthogonal V _).mp (lsResid_mem_orthogonal V v) _ (lsProj_mem V u)

lemma inner_lsResid_lsProj (V : Submodule ℝ E) (u v : E) :
    ⟪lsResid V u, lsProj V v⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_lsProj_lsResid V v u

/-- Partialled-out confounder subspace $r(U; W) = \{u - \hat{u}_W : u \in U\}$, obtained by
projecting `U` orthogonally onto $W^\perp$. -/
noncomputable def residSubspace (W U : Submodule ℝ E) : Submodule ℝ E :=
  U.map Wᗮ.starProjection.toLinearMap

lemma residSubspace_def (W U : Submodule ℝ E) :
    residSubspace W U = U.map Wᗮ.starProjection.toLinearMap := rfl

lemma mem_residSubspace_iff {W U : Submodule ℝ E} {z : E} :
    z ∈ residSubspace W U ↔ ∃ u ∈ U, lsResid W u = z := by
  simp only [residSubspace_def, Submodule.mem_map, ContinuousLinearMap.coe_coe,
    lsResid_eq_orthogonal_starProjection]

lemma lsResid_mem_residSubspace {W U : Submodule ℝ E} {u : E} (hu : u ∈ U) :
    lsResid W u ∈ residSubspace W U :=
  mem_residSubspace_iff.mpr ⟨u, hu, rfl⟩

lemma residSubspace_le_orthogonal (W U : Submodule ℝ E) :
    residSubspace W U ≤ Wᗮ := by
  rintro z hz
  obtain ⟨u, _, rfl⟩ := mem_residSubspace_iff.mp hz
  exact lsResid_mem_orthogonal W u

/-- Orthogonality of $W$ and $r(U; W)$: every vector in $W$ is orthogonal to every residualized
vector in $r(U; W)$. -/
theorem isOrtho_residSubspace (W U : Submodule ℝ E) :
    W ⟂ residSubspace W U := by
  intro w hw z hz
  obtain ⟨u, _, rfl⟩ := mem_residSubspace_iff.mp hz
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal W _).mp (lsResid_mem_orthogonal W u) w hw

/-- Span invariance under partialling out $W$:
$\mathrm{span}\{W, r(U; W)\} = \mathrm{span}\{W, U\}$. -/
theorem sup_residSubspace_eq_sup (W U : Submodule ℝ E) :
    W ⊔ residSubspace W U = W ⊔ U := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro z hz
    obtain ⟨u, hu, rfl⟩ := mem_residSubspace_iff.mp hz
    rw [lsResid_def]
    exact sub_mem (Submodule.mem_sup_right hu) (Submodule.mem_sup_left (lsProj_mem W u))
  · refine sup_le le_sup_left ?_
    intro u hu
    rw [← lsResid_add_lsProj W u]
    exact add_mem (Submodule.mem_sup_right (lsResid_mem_residSubspace hu))
      (Submodule.mem_sup_left (lsProj_mem W u))

/-- Coefficient of determination $R^2_{V; v} = \|\hat{v}_V\|^2 / \|v\|^2$ for projecting `v` onto
`V` (totalized to `0` when `v = 0`). -/
noncomputable def rSquared (V : Submodule ℝ E) (v : E) : ℝ :=
  ‖lsProj V v‖ ^ 2 / ‖v‖ ^ 2

lemma rSquared_def (V : Submodule ℝ E) (v : E) :
    rSquared V v = ‖lsProj V v‖ ^ 2 / ‖v‖ ^ 2 := rfl

/-- Multiple correlation $R_{V; v} = \sqrt{R^2_{V; v}} = \|\hat{v}_V\| / \|v\|$. -/
noncomputable def rCoeff (V : Submodule ℝ E) (v : E) : ℝ :=
  √(rSquared V v)

lemma rCoeff_def (V : Submodule ℝ E) (v : E) :
    rCoeff V v = √(rSquared V v) := rfl

lemma rSquared_nonneg (V : Submodule ℝ E) (v : E) :
    0 ≤ rSquared V v := by
  rw [rSquared_def]
  positivity

lemma rCoeff_nonneg (V : Submodule ℝ E) (v : E) :
    0 ≤ rCoeff V v :=
  Real.sqrt_nonneg _

@[simp, grind =]
lemma rCoeff_sq (V : Submodule ℝ E) (v : E) :
    rCoeff V v ^ 2 = rSquared V v :=
  Real.sq_sqrt (rSquared_nonneg V v)

lemma rCoeff_eq_norm_div_norm (V : Submodule ℝ E) (v : E) :
    rCoeff V v = ‖lsProj V v‖ / ‖v‖ := by
  rw [rCoeff_def, rSquared_def, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Partial OLS regression slope coefficient $\beta_{x.y|V}$ of explanatory vector `x` on
response `y` controlling for covariate subspace `V`:
$\beta_{x.y|V} = \langle r(x; V), r(y; V)\rangle / \|r(x; V)\|^2$. -/
noncomputable def olsPartialSlope (V : Submodule ℝ E) (x y : E) : ℝ :=
  ⟪lsResid V x, lsResid V y⟫ / ‖lsResid V x‖ ^ 2

lemma olsPartialSlope_def (V : Submodule ℝ E) (x y : E) :
    olsPartialSlope V x y = ⟪lsResid V x, lsResid V y⟫ / ‖lsResid V x‖ ^ 2 := rfl

lemma olsPartialSlope_eq_inner_right_div (V : Submodule ℝ E) (x y : E) :
    olsPartialSlope V x y = ⟪lsResid V x, y⟫ / ‖lsResid V x‖ ^ 2 := by
  rw [olsPartialSlope_def]
  congr 1
  have hy : y = lsResid V y + lsProj V y := (lsResid_add_lsProj V y).symm
  conv_rhs => rw [hy]
  rw [inner_add_right, inner_lsResid_lsProj, add_zero]

lemma olsPartialSlope_eq_inner_left_div (V : Submodule ℝ E) (x y : E) :
    olsPartialSlope V x y = ⟪x, lsResid V y⟫ / ‖lsResid V x‖ ^ 2 := by
  rw [olsPartialSlope_def]
  congr 1
  have hx : x = lsResid V x + lsProj V x := (lsResid_add_lsProj V x).symm
  conv_rhs => rw [hx]
  rw [inner_add_left, inner_lsProj_lsResid, add_zero]

end HilbertRegressionDefs

/-! ### Pythagorean Decomposition, Subspace Projections, and $R^2$ Bounds -/

section ProjectionIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Equation `(\ref{firstsumsquares})`: Pythagorean decomposition
$\|y\|^2 = \|y - \hat{y}_W\|^2 + \|\hat{y}_W\|^2$. -/
theorem norm_sq_eq_norm_sq_lsResid_add_lsProj (W : Submodule ℝ E) (y : E) :
    ‖y‖ ^ 2 = ‖lsResid W y‖ ^ 2 + ‖lsProj W y‖ ^ 2 := by
  have hy : y = lsResid W y + lsProj W y := (lsResid_add_lsProj W y).symm
  conv_lhs => rw [hy]
  rw [norm_add_sq_real, inner_lsResid_lsProj]
  ring

theorem rSquared_le_one (W : Submodule ℝ E) (y : E) :
    rSquared W y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [rSquared_def]
  · have hypos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    rw [rSquared_def, div_le_one hypos]
    have hpyth := norm_sq_eq_norm_sq_lsResid_add_lsProj W y
    linarith [sq_nonneg ‖lsResid W y‖]

theorem rSquared_lt_one_of_notMem {W : Submodule ℝ E} {y : E} (hy : y ∉ W) :
    rSquared W y < 1 := by
  have hyne : y ≠ 0 := fun h ↦ hy (h ▸ W.zero_mem)
  have hypos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyne)
  have hres : lsResid W y ≠ 0 := mt lsResid_eq_zero_iff.mp hy
  have hrespos : 0 < ‖lsResid W y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hres)
  rw [rSquared_def, div_lt_one hypos]
  linarith [norm_sq_eq_norm_sq_lsResid_add_lsProj W y]

theorem rSquared_mono {V₁ V₂ : Submodule ℝ E} (hV : V₁ ≤ V₂) (y : E) :
    rSquared V₁ y ≤ rSquared V₂ y := by
  rw [rSquared_def, rSquared_def]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ‖y‖)
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact Submodule.norm_starProjection_le_of_le hV y)

/-- Additive projection splitting onto `W ⊔ residSubspace W U`:
$\hat{y}_{W, r(U; W)} = \hat{y}_W + \hat{y}_{r(U; W)}$. -/
theorem lsProj_sup_residSubspace_eq_add (W U : Submodule ℝ E) (y : E) :
    lsProj (W ⊔ residSubspace W U) y = lsProj W y + lsProj (residSubspace W U) y := by
  simp only [lsProj_def, (isOrtho_residSubspace W U).starProjection_sup, add_apply]

/-- Equation `(\ref{secondsumsquares})`: Pythagorean projection norm identity
$\|\hat{y}_{W, r(U; W)}\|^2 = \|\hat{y}_W\|^2 + \|\hat{y}_{r(U; W)}\|^2$. -/
theorem norm_sq_lsProj_sup_residSubspace (W U : Submodule ℝ E) (y : E) :
    ‖lsProj (W ⊔ residSubspace W U) y‖ ^ 2 =
      ‖lsProj W y‖ ^ 2 + ‖lsProj (residSubspace W U) y‖ ^ 2 := by
  rw [lsProj_sup_residSubspace_eq_add, norm_add_sq_real]
  have hortho : ⟪lsProj W y, lsProj (residSubspace W U) y⟫ = 0 := by
    rw [real_inner_comm]
    exact isOrtho_residSubspace W U (lsProj_mem W y) _ (lsProj_mem (residSubspace W U) y)
  rw [hortho]
  ring

/-- Equation `(\ref{rephrased})` key step: because $W \perp r(U; W)$, projecting $y$ onto $r(U; W)$
coincides with projecting the residual $r(y; W)$ onto $r(U; W)$. -/
theorem lsProj_residSubspace_eq_lsProj_lsResid (W U : Submodule ℝ E) (y : E) :
    lsProj (residSubspace W U) y = lsProj (residSubspace W U) (lsResid W y) := by
  have hzero : lsProj (residSubspace W U) (lsProj W y) = 0 := by
    rw [lsProj_eq_zero_iff]
    intro z hz
    exact isOrtho_residSubspace W U (lsProj_mem W y) z hz
  rw [lsResid_def, lsProj_sub, hzero, sub_zero]

/-- Double-residual identity: partialling out $W$ and then partialling out $r(U; W)$ produces the
exact same residual as partialling out $W \sqcup U$ directly:
$r(r(z; W); r(U; W)) = r(z; W \sqcup U)$. -/
theorem lsResid_lsResid_residSubspace (W U : Submodule ℝ E) (z : E) :
    lsResid (residSubspace W U) (lsResid W z) = lsResid (W ⊔ U) z := by
  have hsup : lsProj (W ⊔ U) z = lsProj (W ⊔ residSubspace W U) z := by
    rw [sup_residSubspace_eq_sup]
  calc
    lsResid (residSubspace W U) (lsResid W z)
        = lsResid W z - lsProj (residSubspace W U) (lsResid W z) := lsResid_def _ _
    _ = z - lsProj W z - lsProj (residSubspace W U) z := by
          rw [← lsProj_residSubspace_eq_lsProj_lsResid, lsResid_def]
    _ = z - (lsProj W z + lsProj (residSubspace W U) z) := by abel
    _ = z - lsProj (W ⊔ residSubspace W U) z := by rw [← lsProj_sup_residSubspace_eq_add]
    _ = lsResid (W ⊔ U) z := by rw [← hsup, ← lsResid_def]

end ProjectionIdentities

/-! ### Exact Bridges to Matrix Multiple OLS and Finite-Sample Empirical Correlation -/

section OLSAndCorrelationBridges

/-- Unique normal-equation characterization of `olsPartialSlope V x y`: when `x ∉ V`, the
orthogonal projection of `y` onto `ℝ ∙ x ⊔ V` decomposes uniquely as `b • x + v` with `v ∈ V`,
and that unique coefficient `b` equals `olsPartialSlope V x y`. -/
theorem olsPartialSlope_unique_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Submodule ℝ E} {x : E} (hx : x ∉ V) (y : E) :
    (∃ v ∈ V, lsProj (ℝ ∙ x ⊔ V) y = olsPartialSlope V x y • x + v) ∧
      ∀ b : ℝ, ∀ v ∈ V, lsProj (ℝ ∙ x ⊔ V) y = b • x + v → b = olsPartialSlope V x y := by
  have hspan : ℝ ∙ x ⊔ V = V ⊔ ℝ ∙ lsResid V x := by
    rw [sup_comm]
    apply le_antisymm
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      have hx_mem : lsResid V x + lsProj V x ∈ V ⊔ ℝ ∙ lsResid V x :=
        add_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_left (lsProj_mem V x))
      rwa [lsResid_add_lsProj] at hx_mem
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      rw [lsResid_def]
      exact sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
        (Submodule.mem_sup_left (lsProj_mem V x))
  have hortho : V ⟂ ℝ ∙ lsResid V x := by
    intro v hv z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [real_inner_smul_left, real_inner_comm, inner_lsProj_lsResid_aux hv, mul_zero]
  have hproj_span : lsProj (ℝ ∙ lsResid V x) y = olsPartialSlope V x y • lsResid V x := by
    rw [lsProj_def, Submodule.starProjection_singleton, olsPartialSlope_eq_inner_right_div]
    simp only [RCLike.ofReal_real_eq_id, id_eq, div_eq_inv_mul, mul_smul]
  have hdecomp : lsProj (ℝ ∙ x ⊔ V) y =
      olsPartialSlope V x y • x + (lsProj V y - olsPartialSlope V x y • lsProj V x) := by
    have hcongr : lsProj (ℝ ∙ x ⊔ V) y = lsProj (V ⊔ ℝ ∙ lsResid V x) y := by
      simp only [lsProj_def, hspan]
    rw [hcongr, lsProj_def, hortho.starProjection_sup, add_apply,
      ← lsProj_def, ← lsProj_def, hproj_span, lsResid_def, smul_sub]
    abel
  refine ⟨⟨lsProj V y - olsPartialSlope V x y • lsProj V x,
    sub_mem (lsProj_mem V y) (V.smul_mem _ (lsProj_mem V x)), hdecomp⟩, ?_⟩
  intro b v hv hb
  have heq : (b - olsPartialSlope V x y) • x =
      (lsProj V y - olsPartialSlope V x y • lsProj V x) - v := by
    have h0 : b • x + v =
        olsPartialSlope V x y • x + (lsProj V y - olsPartialSlope V x y • lsProj V x) :=
      hb.symm.trans hdecomp
    rw [sub_smul]
    calc
      b • x - olsPartialSlope V x y • x
          = (b • x + v) - olsPartialSlope V x y • x - v := by abel
      _ = (lsProj V y - olsPartialSlope V x y • lsProj V x) - v := by rw [h0]; abel
  by_contra hne
  have hsub_ne : b - olsPartialSlope V x y ≠ 0 := sub_ne_zero.mpr hne
  have hx_mem : x ∈ V := by
    have hsmul : (b - olsPartialSlope V x y) • x ∈ V := by
      rw [heq]
      exact sub_mem (sub_mem (lsProj_mem V y) (V.smul_mem _ (lsProj_mem V x))) hv
    simpa [inv_smul_smul₀ hsub_ne] using V.smul_mem (b - olsPartialSlope V x y)⁻¹ hsmul
  exact hx hx_mem
where
  inner_lsProj_lsResid_aux {v : E} (hv : v ∈ V) : ⟪v, lsResid V x⟫ = 0 :=
    (Submodule.mem_orthogonal V _).mp (lsResid_mem_orthogonal V x) v hv

/-- Matrix-OLS bridge on `EuclideanSpace ℝ (Fin n)`: given a full-column-rank design matrix
`X : Matrix (Fin n) (Fin (p + 1)) ℝ` whose column `0` is `x` and remaining columns span `V`,
coordinate `0` of `ProbabilityTheory.multipleOlsEstimate X y` equals `olsPartialSlope V x y`. -/
theorem olsPartialSlope_eq_multipleOlsEstimate_zero {n p : ℕ}
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (hX : Function.Injective X.mulVec)
    (y : Fin n → ℝ) :
    let toE : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
    let xE : EuclideanSpace ℝ (Fin n) := toE fun i ↦ X i 0
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Set.range fun j : Fin p ↦ toE fun i ↦ X i j.succ)
    olsPartialSlope V xE (toE y) = ProbabilityTheory.multipleOlsEstimate X y 0 := by
  intro toE xE V
  set βhat : Fin (p + 1) → ℝ := ProbabilityTheory.multipleOlsEstimate X y
  have hunit : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX
  have horth_mat : Xᵀ *ᵥ ProbabilityTheory.multipleOlsResidual X y = 0 :=
    ProbabilityTheory.transpose_mulVec_multipleOlsResidual hunit y
  set fitE : EuclideanSpace ℝ (Fin n) := toE (X *ᵥ βhat)
  set resE : EuclideanSpace ℝ (Fin n) := toE (ProbabilityTheory.multipleOlsResidual X y)
  have hy_split : toE y = fitE + resE := by
    ext i
    simp [toE, fitE, resE, ProbabilityTheory.multipleOlsResidual_apply, βhat]
  have hfit_split : fitE = βhat 0 • xE +
      ∑ j : Fin p, βhat j.succ • (toE fun i ↦ X i j.succ) := by
    ext i
    simp [fitE, xE, toE, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]
  have hv_mem : (∑ j : Fin p, βhat j.succ • (toE fun i ↦ X i j.succ)) ∈ V :=
    sum_mem fun j _ ↦ V.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfit_mem : fitE ∈ ℝ ∙ xE ⊔ V := by
    rw [hfit_split]
    exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨βhat 0, rfl⟩))
      (Submodule.mem_sup_right hv_mem)
  have hres_orth : resE ∈ (ℝ ∙ xE ⊔ V)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro z hz
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, w, hw, rfl⟩
    clear hz
    rw [inner_add_left]
    have hu0 : ⟪u, resE⟫ = 0 := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      have h0 := congrFun horth_mat 0
      rw [real_inner_smul_left]
      have hinner0 : ⟪xE, resE⟫ = 0 := by
        simpa [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          resE, xE, toE, mul_comm] using h0
      rw [hinner0, mul_zero]
    have hw0 : ⟪w, resE⟫ = 0 := by
      induction hw using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨j, rfl⟩ := hv
        have hj := congrFun horth_mat j.succ
        simpa [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          resE, toE, mul_comm] using hj
      | zero => simp
      | add v₁ v₂ _ _ hv₁ hv₂ => rw [inner_add_left, hv₁, hv₂, add_zero]
      | smul c v _ hv => rw [real_inner_smul_left, hv, mul_zero]
    rw [hu0, hw0, add_zero]
  have hproj_eq : lsProj (ℝ ∙ xE ⊔ V) (toE y) = fitE := by
    rw [lsProj_def]
    refine Submodule.eq_starProjection_of_mem_orthogonal hfit_mem ?_
    have hdiff : toE y - fitE = resE := by rw [hy_split, add_sub_cancel_left]
    rwa [hdiff]
  have hx_notMem : xE ∉ V := by
    intro hxV
    rw [Submodule.mem_span_range_iff_exists_fun] at hxV
    obtain ⟨c, hc⟩ := hxV
    let v : Fin (p + 1) → ℝ := Fin.cases (-1) c
    have hv0 : X *ᵥ v = 0 := by
      ext i
      have hci : (∑ j : Fin p, X i j.succ * c j) = X i 0 := by
        simpa [toE, xE, WithLp.ofLp_sum, mul_comm] using congrFun (congrArg WithLp.ofLp hc) i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v, Fin.cases_zero, Fin.cases_succ,
        Pi.zero_apply]
      linarith
    have hv_eq : v = 0 := hX (hv0.trans (Matrix.mulVec_zero X).symm)
    have hneg1 : (-1 : ℝ) = 0 := by simpa [v] using congrFun hv_eq 0
    norm_num at hneg1
  exact ((olsPartialSlope_unique_decomp hx_notMem (toE y)).2 (βhat 0) _ hv_mem
    (hproj_eq.trans hfit_split)).symm

/-- Bridge connecting `vecCorr` on `EuclideanSpace ℝ (Fin n)` to finite-sample
`ProbabilityTheory.empiricalCorrelation` for mean-zero sample vectors `a, b : Fin n → ℝ`. -/
theorem vecCorr_eq_empiricalCorrelation {n : ℕ} {a b : Fin n → ℝ}
    (ha : ProbabilityTheory.sampleMean a = 0)
    (hb : ProbabilityTheory.sampleMean b = 0) :
    vecCorr (WithLp.toLp 2 a) (WithLp.toLp 2 b) =
      ProbabilityTheory.empiricalCorrelation a b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have ha0 : WithLp.toLp 2 a = 0 := Subsingleton.elim _ _
    rw [ha0, vecCorr_zero_left]
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hca : ProbabilityTheory.centerVec a = a := by
      ext i
      rw [ProbabilityTheory.centerVec_apply, ha, sub_zero]
    have hcb : ProbabilityTheory.centerVec b = b := by
      ext i
      rw [ProbabilityTheory.centerVec_apply, hb, sub_zero]
    have hinner : ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫ =
        (n : ℝ) * ProbabilityTheory.sampleCovariance a b := by
      rw [ProbabilityTheory.sampleCovariance_eq_sum_centerVec, hca, hcb, Fintype.card_fin,
        mul_div_cancel₀ _ hn_ne, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    have hnorm_a : ‖WithLp.toLp 2 a‖ = √(n : ℝ) * ProbabilityTheory.sampleStdDev a := by
      have hsq : ‖WithLp.toLp 2 a‖ ^ 2 = (√(n : ℝ) * ProbabilityTheory.sampleStdDev a) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
          ProbabilityTheory.sampleStdDev_sq, ProbabilityTheory.sampleVariance_def,
          ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec, hca, Fintype.card_fin,
          mul_div_cancel₀ _ hn_ne]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      have hnonneg : 0 ≤ √(n : ℝ) * ProbabilityTheory.sampleStdDev a :=
        mul_nonneg (Real.sqrt_nonneg _) (ProbabilityTheory.sampleStdDev_nonneg a)
      nlinarith [norm_nonneg (WithLp.toLp 2 a)]
    have hnorm_b : ‖WithLp.toLp 2 b‖ = √(n : ℝ) * ProbabilityTheory.sampleStdDev b := by
      have hsq : ‖WithLp.toLp 2 b‖ ^ 2 = (√(n : ℝ) * ProbabilityTheory.sampleStdDev b) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
          ProbabilityTheory.sampleStdDev_sq, ProbabilityTheory.sampleVariance_def,
          ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec, hcb, Fintype.card_fin,
          mul_div_cancel₀ _ hn_ne]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      have hnonneg : 0 ≤ √(n : ℝ) * ProbabilityTheory.sampleStdDev b :=
        mul_nonneg (Real.sqrt_nonneg _) (ProbabilityTheory.sampleStdDev_nonneg b)
      nlinarith [norm_nonneg (WithLp.toLp 2 b)]
    rw [vecCorr_def, ProbabilityTheory.empiricalCorrelation_def, hinner, hnorm_a, hnorm_b]
    have hprod : (√(n : ℝ) * ProbabilityTheory.sampleStdDev a) *
        (√(n : ℝ) * ProbabilityTheory.sampleStdDev b) =
        (n : ℝ) * (ProbabilityTheory.sampleStdDev a * ProbabilityTheory.sampleStdDev b) := by
      calc
        (√(n : ℝ) * ProbabilityTheory.sampleStdDev a) *
            (√(n : ℝ) * ProbabilityTheory.sampleStdDev b)
          = (√(n : ℝ) * √(n : ℝ)) *
              (ProbabilityTheory.sampleStdDev a * ProbabilityTheory.sampleStdDev b) := by ring
        _ = (n : ℝ) * (ProbabilityTheory.sampleStdDev a * ProbabilityTheory.sampleStdDev b) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    rw [hprod, mul_div_mul_left _ _ hn_ne]

/-- Baseline slope identity: when `x ∉ W` and `y ∉ W`, the product of the residual norm ratio
`‖r(y; W)‖ / ‖r(x; W)‖` and the residual correlation `ρ(r(x; W), r(y; W))` equals the baseline
partial slope `olsPartialSlope W x y`. -/
theorem norm_div_norm_mul_vecCorr_lsResid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} {x y : E} (hx : x ∉ W) (hy : y ∉ W) :
    (‖lsResid W y‖ / ‖lsResid W x‖) * vecCorr (lsResid W x) (lsResid W y) =
      olsPartialSlope W x y := by
  have hxn : ‖lsResid W x‖ ≠ 0 := norm_ne_zero_iff.mpr (mt lsResid_eq_zero_iff.mp hx)
  have hyn : ‖lsResid W y‖ ≠ 0 := norm_ne_zero_iff.mpr (mt lsResid_eq_zero_iff.mp hy)
  rw [vecCorr_def, olsPartialSlope_def]
  field_simp [hxn, hyn]

/-- Bridge connecting the Euclidean norm ratio `‖b‖ / ‖a‖` to the ratio of finite-sample
standard deviations `ProbabilityTheory.sampleStdDev b / ProbabilityTheory.sampleStdDev a` for
mean-zero sample vectors `a, b : Fin n → ℝ` with `0 < n`. -/
theorem norm_div_norm_eq_sampleStdDev_div {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ}
    (ha : ProbabilityTheory.sampleMean a = 0)
    (hb : ProbabilityTheory.sampleMean b = 0) :
    ‖WithLp.toLp 2 b‖ / ‖WithLp.toLp 2 a‖ =
      ProbabilityTheory.sampleStdDev b / ProbabilityTheory.sampleStdDev a := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsqrt_ne : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  have hca : ProbabilityTheory.centerVec a = a := by
    ext i; rw [ProbabilityTheory.centerVec_apply, ha, sub_zero]
  have hcb : ProbabilityTheory.centerVec b = b := by
    ext i; rw [ProbabilityTheory.centerVec_apply, hb, sub_zero]
  have hnorm_eq (v : Fin n → ℝ) (hcv : ProbabilityTheory.centerVec v = v) :
      ‖WithLp.toLp 2 v‖ = √(n : ℝ) * ProbabilityTheory.sampleStdDev v := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = (√(n : ℝ) * ProbabilityTheory.sampleStdDev v) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        ProbabilityTheory.sampleStdDev_sq, ProbabilityTheory.sampleVariance_def,
        ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec, hcv, Fintype.card_fin,
        mul_div_cancel₀ _ hn_ne]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have hnonneg : 0 ≤ √(n : ℝ) * ProbabilityTheory.sampleStdDev v :=
      mul_nonneg (Real.sqrt_nonneg _) (ProbabilityTheory.sampleStdDev_nonneg v)
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  rw [hnorm_eq b hcb, hnorm_eq a hca, mul_div_mul_left _ _ hsqrt_ne]

end OLSAndCorrelationBridges

end Papers.arxiv_2508_08412
