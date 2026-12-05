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

public import Papers.arxiv_2508_08412.Projections

/-!
# Coefficients of Partial Determination, Partialling-Out Slopes, and $R^2$ Bounds

Formalization of Sections 2.2, 2.3, and 2.5 of Knaeble and Hughes (`arXiv:2508.08412v1`),
covering:

- standing monotonicity bounds on nested coefficients of determination
  $R^2_{W; y} \le R^2_{W \sqcup U; y}$;
- the Frisch--Waugh--Lovell partialling-out slope identity
  $\beta_{r(x; W).r(y; W) \mid r(U; W)} = \beta_{x.y \mid W, U}$ in finite-dimensional real inner
  product spaces and its exact correspondence with coordinate `0` of
  `ProbabilityTheory.multipleOlsEstimate` for full-column-rank design matrices;
- the decomposition of coefficients of partial determination
  $R^2_{r(U; W); r(y; W)} = (R^2_{W \sqcup U; y} - R^2_{W; y}) / (1 - R^2_{W; y})$ and the
  induced upper bounds under $R^2_{W \sqcup U; y} \le B_y < 1$;
- concrete Euclidean counterexamples documenting two notation discrepancies in Sections 2.1 and 2.2.

## Main declarations

- `Papers.arxiv_2508_08412.partialRSquaredUpperBound`: affine-fractional transformation
  $(B - R^2_{W; v}) / (1 - R^2_{W; v})$ mapping an upper bound $B$ on $R^2_{W \sqcup U; v}$ to
  the induced upper bound on $R^2_{r(U; W); r(v; W)}$.
- `Papers.arxiv_2508_08412.olsPartialSlope_residSubspace_eq`: partialling-out slope invariance
  `olsPartialSlope (residSubspace W U) (lsResid W x) (lsResid W y) = olsPartialSlope (W ⊔ U) x y`.
- `Papers.arxiv_2508_08412.olsPartialSlope_residSubspace_eq_multipleOlsEstimate_zero`:
  full-column-rank matrix OLS identification connecting
  `olsPartialSlope (residSubspace W U) (lsResid W x) (lsResid W y)` to coordinate `0` of
  `ProbabilityTheory.multipleOlsEstimate X y`.
- `Papers.arxiv_2508_08412.rSquared_residSubspace_lsResid`,
  `Papers.arxiv_2508_08412.rSquared_residSubspace_lsResid_symm`,
  `Papers.arxiv_2508_08412.rCoeff_residSubspace_lsResid`,
  `Papers.arxiv_2508_08412.rSquared_residSubspace_eq_zero_of_eq`: exact partial determination
  identities and zero-explanatory-power criterion.
- `Papers.arxiv_2508_08412.rSquared_standing_bounds`,
  `Papers.arxiv_2508_08412.partialRSquared_bounds_of_upperBound`: standing inequalities and
  transformed partial determination bounds under $R^2_{W \sqcup U; y} \le B_y < 1$.
- `Papers.arxiv_2508_08412.counterexample_unsquared_norm_ratio_ne_rSquared`,
  `Papers.arxiv_2508_08412.counterexample_cross_numerator_norm_ratio_ne_rSquared`,
  `Papers.arxiv_2508_08412.counterexample_upperbounds_repeated_response`: concrete Euclidean
  counterexamples for the Section 2.1 and Section 2.2 formula discrepancies.

## Source correspondence

From `main.tex` (`arXiv:2508.08412v1`, Sections 2.2, 2.3, 2.5):

- `\label{upperbounds}`: `rSquared_standing_bounds`, `partialRSquared_bounds_of_upperBound`,
  `counterexample_upperbounds_repeated_response`.
- `\label{Danny}`, `\label{slopeidentify}`: `olsPartialSlope_residSubspace_eq`,
  `olsPartialSlope_residSubspace_eq_multipleOlsEstimate_zero`.
- `\label{mainprop}`, `\label{partialR2}`: `partialRSquaredUpperBound`,
  `rSquared_residSubspace_lsResid`, `rSquared_residSubspace_lsResid_eq_partialRSquaredUpperBound`,
  `rSquared_residSubspace_lsResid_symm`, `rSquared_residSubspace_lsResid_pair`,
  `rCoeff_residSubspace_lsResid`, `rSquared_residSubspace_eq_zero_of_eq`.
- `\label{cor}`, `\label{algobounds}`: `partialRSquared_bounds_of_upperBound`,
  `corollary_partialRSquared_bounds_pair`.

## Formalization Notes

See `README.md#formalization-notes` for two statement discrepancies in `arXiv:2508.08412v1`:
(1) Section 2.1, p. 3 defines $R^2_{w,u;y}$ and $R^2_{w,u;x}$ using unsquared norms and places
$\hat{y}_{w,u}$ in the numerator of $R^2_{w,u;x}$; (2) Section 2.2, Eq. `(\ref{upperbounds})`
repeats $0 \le R^2_{w;y} \le R^2_{w,u;y} \le B_x < 1$ in its second conjunct instead of
$0 \le R^2_{w;x} \le R^2_{w,u;x} \le B_x < 1$.
-/

public section

namespace Papers.arxiv_2508_08412

open scoped RealInnerProductSpace Matrix

/-! ### Partial Determination Upper-Bound Transformation -/

section PartialRSquaredTransform

/-- Transformation $(B - R^2_{W; v}) / (1 - R^2_{W; v})$ mapping a baseline coefficient of
determination `r2W` and an upper bound `B` on the augmented coefficient of determination to the
induced upper bound on the coefficient of partial determination. -/
@[expose] noncomputable def partialRSquaredUpperBound (r2W B : ℝ) : ℝ :=
  (B - r2W) / (1 - r2W)

lemma partialRSquaredUpperBound_def (r2W B : ℝ) :
    partialRSquaredUpperBound r2W B = (B - r2W) / (1 - r2W) := rfl

@[simp, grind =]
lemma partialRSquaredUpperBound_apply (r2W B : ℝ) :
    partialRSquaredUpperBound r2W B = (B - r2W) / (1 - r2W) := rfl

lemma partialRSquaredUpperBound_self (r2W : ℝ) :
    partialRSquaredUpperBound r2W r2W = 0 := by
  simp

lemma partialRSquaredUpperBound_nonneg {r2W B : ℝ} (hB : r2W ≤ B) (hr : r2W < 1) :
    0 ≤ partialRSquaredUpperBound r2W B := by
  rw [partialRSquaredUpperBound_def]
  exact div_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hr.le)

lemma partialRSquaredUpperBound_mono {r2W B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (hr : r2W < 1) :
    partialRSquaredUpperBound r2W B₁ ≤ partialRSquaredUpperBound r2W B₂ := by
  rw [partialRSquaredUpperBound_def, partialRSquaredUpperBound_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hB r2W) (sub_nonneg.mpr hr.le)

lemma partialRSquaredUpperBound_lt_one {r2W B : ℝ} (hB : B < 1) (hr : r2W < 1) :
    partialRSquaredUpperBound r2W B < 1 := by
  rw [partialRSquaredUpperBound_def, div_lt_one (sub_pos.mpr hr)]
  exact sub_lt_sub_right hB r2W

end PartialRSquaredTransform

/-! ### Partialling-Out Slope Identity -/

section PartiallingOutSlope

/-- Partialling out `W` from `x`, `y`, and `U` before regressing `lsResid W y` on `lsResid W x`
controlling for `residSubspace W U` yields the exact same partial slope coefficient as regressing
`y` on `x` controlling for `W ⊔ U`. -/
theorem olsPartialSlope_residSubspace_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (W U : Submodule ℝ E) (x y : E) :
    olsPartialSlope (residSubspace W U) (lsResid W x) (lsResid W y) =
      olsPartialSlope (W ⊔ U) x y := by
  rw [olsPartialSlope_def, olsPartialSlope_def,
    lsResid_lsResid_residSubspace, lsResid_lsResid_residSubspace]

private def reindexColsEquiv (p q : ℕ) : Fin ((p + q) + 1) ≃ Fin (1 + p + q) where
  toFun := Fin.cases 0 (fun s ↦ ⟨1 + s.1, by omega⟩)
  invFun i := if h : i.1 = 0 then 0 else Fin.succ ⟨i.1 - 1, by omega⟩
  left_inv i := by
    refine Fin.cases ?_ ?_ i
    · simp
    · intro s
      simp
  right_inv i := by
    rcases i with ⟨_ | k, hk⟩
    · simp
    · simp
      omega

@[simp]
private lemma reindexColsEquiv_zero (p q : ℕ) :
    reindexColsEquiv p q 0 = 0 := rfl

private lemma reindexColsEquiv_succ_castAdd {p q : ℕ} (j : Fin p) :
    reindexColsEquiv p q (Fin.castAdd q j).succ = Fin.castAdd q (Fin.natAdd 1 j) := by
  ext
  simp [reindexColsEquiv, Fin.natAdd]

private lemma reindexColsEquiv_succ_natAdd {p q : ℕ} (k : Fin q) :
    reindexColsEquiv p q (Fin.natAdd p k).succ = Fin.natAdd (1 + p) k := by
  ext
  simp [reindexColsEquiv, Fin.natAdd]
  omega

private lemma submatrix_reindexColsEquiv_injective {n p q : ℕ}
    {X : Matrix (Fin n) (Fin (1 + p + q)) ℝ} (hX : Function.Injective X.mulVec) :
    Function.Injective (X.submatrix id (reindexColsEquiv p q)).mulVec := by
  let e := reindexColsEquiv p q
  intro u v huv
  have hmul : ∀ w : Fin ((p + q) + 1) → ℝ,
      (X.submatrix id e) *ᵥ w = X *ᵥ (w ∘ e.symm) := by
    intro w
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rw [← Equiv.sum_comp e (fun c ↦ X i c * w (e.symm c))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp
  rw [hmul u, hmul v] at huv
  have hcomp : u ∘ e.symm = v ∘ e.symm := hX huv
  ext s
  simpa using congrFun hcomp (e s)

private lemma span_submatrix_reindexColsEquiv_succ_eq_sup {n p q : ℕ}
    (X : Matrix (Fin n) (Fin (1 + p + q)) ℝ) :
    let toE : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
    let e := reindexColsEquiv p q
    Submodule.span ℝ (Set.range fun s : Fin (p + q) ↦
        toE fun i ↦ (X.submatrix id e) i s.succ) =
      Submodule.span ℝ (Set.range fun j : Fin p ↦
          toE fun i ↦ X i (Fin.castAdd q (Fin.natAdd 1 j))) ⊔
        Submodule.span ℝ (Set.range fun k : Fin q ↦
          toE fun i ↦ X i (Fin.natAdd (1 + p) k)) := by
  intro toE e
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    by_cases hs : s.1 < p
    · let j : Fin p := ⟨s.1, hs⟩
      have hs_eq : s = Fin.castAdd q j := by ext; rfl
      refine Submodule.mem_sup_left (Submodule.subset_span ⟨j, ?_⟩)
      simp only [Matrix.submatrix_apply, id_eq, hs_eq, e, reindexColsEquiv_succ_castAdd]
    · let k : Fin q := ⟨s.1 - p, by omega⟩
      have hs_eq : s = Fin.natAdd p k := by
        ext
        simp only [Fin.natAdd, k]
        omega
      refine Submodule.mem_sup_right (Submodule.subset_span ⟨k, ?_⟩)
      simp only [Matrix.submatrix_apply, id_eq, hs_eq, e, reindexColsEquiv_succ_natAdd]
  · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨Fin.castAdd q j, ?_⟩
      simp only [Matrix.submatrix_apply, id_eq, e, reindexColsEquiv_succ_castAdd]
    · rintro _ ⟨k, rfl⟩
      refine Submodule.subset_span ⟨Fin.natAdd p k, ?_⟩
      simp only [Matrix.submatrix_apply, id_eq, e, reindexColsEquiv_succ_natAdd]

private lemma multipleOlsEstimate_submatrix_reindexColsEquiv_zero {n p q : ℕ}
    {X : Matrix (Fin n) (Fin (1 + p + q)) ℝ} (hX : Function.Injective X.mulVec)
    (y : Fin n → ℝ) :
    ProbabilityTheory.multipleOlsEstimate
        (X.submatrix id (reindexColsEquiv p q)) y 0 =
      ProbabilityTheory.multipleOlsEstimate X y 0 := by
  let e := reindexColsEquiv p q
  let X' := X.submatrix id e
  have hX' : Function.Injective X'.mulVec := submatrix_reindexColsEquiv_injective hX
  have hunit : IsUnit (ProbabilityTheory.gramMatrix X).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hunit' : IsUnit (ProbabilityTheory.gramMatrix X').det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective X').mpr hX'
  set β := ProbabilityTheory.multipleOlsEstimate X y
  set β' := ProbabilityTheory.multipleOlsEstimate X' y
  have hnorm : ProbabilityTheory.gramMatrix X *ᵥ β = Xᵀ *ᵥ y :=
    ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate hunit y
  have hnorm' : ProbabilityTheory.gramMatrix X' *ᵥ β' = X'ᵀ *ᵥ y :=
    ProbabilityTheory.gramMatrix_mulVec_multipleOlsEstimate hunit' y
  have hcomp_norm : ProbabilityTheory.gramMatrix X' *ᵥ (β ∘ e) =
      ProbabilityTheory.gramMatrix X' *ᵥ β' := by
    rw [hnorm']
    ext s
    have hrow : (ProbabilityTheory.gramMatrix X' *ᵥ (β ∘ e)) s =
        (ProbabilityTheory.gramMatrix X *ᵥ β) (e s) := by
      simp only [ProbabilityTheory.gramMatrix_def, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Function.comp_apply, X']
      exact Equiv.sum_comp e (fun c ↦ (∑ i, X i (e s) * X i c) * β c)
    rw [hrow, hnorm]
    simp [Matrix.mulVec, dotProduct, X']
  have hsub0 : ProbabilityTheory.gramMatrix X' *ᵥ (β ∘ e - β') = 0 := by
    rw [Matrix.mulVec_sub, hcomp_norm, sub_self]
  have hx0 : X' *ᵥ (β ∘ e - β') = 0 :=
    (ProbabilityTheory.gramMatrix_mulVec_eq_zero_iff X' (β ∘ e - β')).mp hsub0
  have heq : β ∘ e = β' := sub_eq_zero.mp (hX' (hx0.trans (Matrix.mulVec_zero X').symm))
  simpa [e] using (congrFun heq 0).symm

/-- Full-column-rank matrix OLS identification: for `X : Matrix (Fin n) (Fin (1 + p + q)) ℝ`
with injective `X.mulVec`, where column `0` represents the treatment `x`, the next `p` columns
span `W`, and the last `q` columns span `U`, the partialling-out slope
`olsPartialSlope (residSubspace W U) (lsResid W x) (lsResid W y)` equals coordinate `0` of
`ProbabilityTheory.multipleOlsEstimate X y`. -/
theorem olsPartialSlope_residSubspace_eq_multipleOlsEstimate_zero {n p q : ℕ}
    (X : Matrix (Fin n) (Fin (1 + p + q)) ℝ) (hX : Function.Injective X.mulVec)
    (y : Fin n → ℝ) :
    let toE : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
    let xE : EuclideanSpace ℝ (Fin n) := toE fun i ↦ X i 0
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Set.range fun j : Fin p ↦
        toE fun i ↦ X i (Fin.castAdd q (Fin.natAdd 1 j)))
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Set.range fun k : Fin q ↦ toE fun i ↦ X i (Fin.natAdd (1 + p) k))
    olsPartialSlope (residSubspace W U) (lsResid W xE) (lsResid W (toE y)) =
      ProbabilityTheory.multipleOlsEstimate X y 0 := by
  intro toE xE W U
  let e := reindexColsEquiv p q
  let X' := X.submatrix id e
  have hX' : Function.Injective X'.mulVec := submatrix_reindexColsEquiv_injective hX
  have hbridge := olsPartialSlope_eq_multipleOlsEstimate_zero X' hX' y
  dsimp only at hbridge
  rw [olsPartialSlope_residSubspace_eq, ← span_submatrix_reindexColsEquiv_succ_eq_sup X]
  exact hbridge.trans (multipleOlsEstimate_submatrix_reindexColsEquiv_zero hX y)

end PartiallingOutSlope

/-! ### Decomposition of Coefficients of Partial Determination -/

section PartialDeterminationDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coefficient of partial determination identity: for `y ∉ W`,
$R^2_{r(U; W); r(y; W)} = (R^2_{W \sqcup U; y} - R^2_{W; y}) / (1 - R^2_{W; y})$. -/
theorem rSquared_residSubspace_lsResid {W : Submodule ℝ E} (U : Submodule ℝ E)
    {y : E} (hy : y ∉ W) :
    rSquared (residSubspace W U) (lsResid W y) =
      (rSquared (W ⊔ U) y - rSquared W y) / (1 - rSquared W y) := by
  have hy_ne : y ≠ 0 := fun h ↦ hy (h ▸ W.zero_mem)
  have hy_sq_ne : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy_ne)
  have hpyth₁ : ‖lsResid W y‖ ^ 2 = ‖y‖ ^ 2 - ‖lsProj W y‖ ^ 2 := by
    linarith [norm_sq_eq_norm_sq_lsResid_add_lsProj W y]
  have hpyth₂ : ‖lsProj (residSubspace W U) y‖ ^ 2 =
      ‖lsProj (W ⊔ residSubspace W U) y‖ ^ 2 - ‖lsProj W y‖ ^ 2 := by
    linarith [norm_sq_lsProj_sup_residSubspace W U y]
  have hsup : lsProj (W ⊔ residSubspace W U) y = lsProj (W ⊔ U) y := by
    simp only [lsProj_def, sup_residSubspace_eq_sup]
  calc
    rSquared (residSubspace W U) (lsResid W y)
        = ‖lsProj (residSubspace W U) (lsResid W y)‖ ^ 2 / ‖lsResid W y‖ ^ 2 := rSquared_def _ _
    _ = ‖lsProj (residSubspace W U) y‖ ^ 2 / ‖lsResid W y‖ ^ 2 := by
          rw [← lsProj_residSubspace_eq_lsProj_lsResid]
    _ = (‖lsProj (W ⊔ U) y‖ ^ 2 - ‖lsProj W y‖ ^ 2) / (‖y‖ ^ 2 - ‖lsProj W y‖ ^ 2) := by
          rw [hpyth₂, hsup, hpyth₁]
    _ = ((‖lsProj (W ⊔ U) y‖ ^ 2 - ‖lsProj W y‖ ^ 2) / ‖y‖ ^ 2) /
          ((‖y‖ ^ 2 - ‖lsProj W y‖ ^ 2) / ‖y‖ ^ 2) := by
          rw [div_div_div_cancel_right₀ hy_sq_ne]
    _ = (rSquared (W ⊔ U) y - rSquared W y) / (1 - rSquared W y) := by
          rw [rSquared_def, rSquared_def]
          simp only [sub_div, div_self hy_sq_ne]

/-- Expression of $R^2_{r(U; W); r(y; W)}$ in terms of `partialRSquaredUpperBound`. -/
theorem rSquared_residSubspace_lsResid_eq_partialRSquaredUpperBound
    {W : Submodule ℝ E} (U : Submodule ℝ E) {y : E} (hy : y ∉ W) :
    rSquared (residSubspace W U) (lsResid W y) =
      partialRSquaredUpperBound (rSquared W y) (rSquared (W ⊔ U) y) :=
  rSquared_residSubspace_lsResid U hy

/-- Symmetric partial determination identity for the explanatory vector `x ∉ W`:
$R^2_{r(U; W); r(x; W)} = (R^2_{W \sqcup U; x} - R^2_{W; x}) / (1 - R^2_{W; x})$. -/
theorem rSquared_residSubspace_lsResid_symm {W : Submodule ℝ E} (U : Submodule ℝ E)
    {x : E} (hx : x ∉ W) :
    rSquared (residSubspace W U) (lsResid W x) =
      (rSquared (W ⊔ U) x - rSquared W x) / (1 - rSquared W x) :=
  rSquared_residSubspace_lsResid U hx

/-- Joint partial determination identities for both response `y ∉ W` and explanatory vector
`x ∉ W`. -/
theorem rSquared_residSubspace_lsResid_pair {W : Submodule ℝ E} (U : Submodule ℝ E)
    {x y : E} (hx : x ∉ W) (hy : y ∉ W) :
    rSquared (residSubspace W U) (lsResid W y) =
        (rSquared (W ⊔ U) y - rSquared W y) / (1 - rSquared W y) ∧
      rSquared (residSubspace W U) (lsResid W x) =
        (rSquared (W ⊔ U) x - rSquared W x) / (1 - rSquared W x) :=
  ⟨rSquared_residSubspace_lsResid U hy, rSquared_residSubspace_lsResid U hx⟩

/-- Multiple partial correlation formula: for `y ∉ W`,
$R_{r(U; W); r(y; W)} = \sqrt{(R^2_{W \sqcup U; y} - R^2_{W; y}) / (1 - R^2_{W; y})}$. -/
theorem rCoeff_residSubspace_lsResid {W : Submodule ℝ E} (U : Submodule ℝ E)
    {y : E} (hy : y ∉ W) :
    rCoeff (residSubspace W U) (lsResid W y) =
      √((rSquared (W ⊔ U) y - rSquared W y) / (1 - rSquared W y)) := by
  rw [rCoeff_def, rSquared_residSubspace_lsResid U hy]

/-- Zero-explanatory-power criterion: if `y ∉ W` and adding `U` does not increase the coefficient
of determination ($R^2_{W \sqcup U; y} = R^2_{W; y}$), then $R^2_{r(U; W); r(y; W)} = 0$. -/
theorem rSquared_residSubspace_eq_zero_of_eq {W : Submodule ℝ E} (U : Submodule ℝ E)
    {y : E} (hy : y ∉ W) (heq : rSquared (W ⊔ U) y = rSquared W y) :
    rSquared (residSubspace W U) (lsResid W y) = 0 := by
  rw [rSquared_residSubspace_lsResid U hy, heq, sub_self, zero_div]

end PartialDeterminationDecomposition

/-! ### Standing Bounds and Transformed Partial Determination Bounds -/

section StandingAndCorollaryBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Standing coefficient of determination ordering:
$0 \le R^2_{W; y} \le R^2_{W \sqcup U; y}$. -/
theorem rSquared_standing_bounds (W U : Submodule ℝ E) (y : E) :
    0 ≤ rSquared W y ∧ rSquared W y ≤ rSquared (W ⊔ U) y :=
  ⟨rSquared_nonneg W y, rSquared_mono le_sup_left y⟩

/-- Transformed partial determination bounds: under `y ∉ W`, `rSquared (W ⊔ U) y ≤ By`, and
`By < 1`, the partial determination coefficient $R^2_{r(U; W); r(y; W)}$ lies in
$[0, \mathrm{partialRSquaredUpperBound}(R^2_{W; y}, B_y)] \subset [0, 1)$, and the multiple
partial correlation $R_{r(U; W); r(y; W)}$ is bounded above by
$\sqrt{\mathrm{partialRSquaredUpperBound}(R^2_{W; y}, B_y)}$. -/
theorem partialRSquared_bounds_of_upperBound {W : Submodule ℝ E} (U : Submodule ℝ E)
    {y : E} (hy : y ∉ W) {By : ℝ} (hBy : rSquared (W ⊔ U) y ≤ By) (hBy_lt : By < 1) :
    0 ≤ rSquared (residSubspace W U) (lsResid W y) ∧
      rSquared (residSubspace W U) (lsResid W y) ≤
        partialRSquaredUpperBound (rSquared W y) By ∧
      partialRSquaredUpperBound (rSquared W y) By < 1 ∧
      rCoeff (residSubspace W U) (lsResid W y) ≤
        √(partialRSquaredUpperBound (rSquared W y) By) := by
  have hrW_lt_one : rSquared W y < 1 := rSquared_lt_one_of_notMem hy
  have hle : rSquared (residSubspace W U) (lsResid W y) ≤
      partialRSquaredUpperBound (rSquared W y) By := by
    rw [rSquared_residSubspace_lsResid_eq_partialRSquaredUpperBound U hy]
    exact partialRSquaredUpperBound_mono hBy hrW_lt_one
  refine ⟨rSquared_nonneg _ _, hle, partialRSquaredUpperBound_lt_one hBy_lt hrW_lt_one, ?_⟩
  rw [rCoeff_def]
  exact Real.sqrt_le_sqrt hle

/-- Joint transformed partial determination bounds for both response `y ∉ W` and explanatory
vector `x ∉ W` under `rSquared (W ⊔ U) y ≤ By < 1` and `rSquared (W ⊔ U) x ≤ Bx < 1`. -/
theorem corollary_partialRSquared_bounds_pair {W : Submodule ℝ E} (U : Submodule ℝ E)
    {x y : E} (hx : x ∉ W) (hy : y ∉ W) {Bx By : ℝ}
    (hBy : rSquared (W ⊔ U) y ≤ By) (hBy_lt : By < 1)
    (hBx : rSquared (W ⊔ U) x ≤ Bx) (hBx_lt : Bx < 1) :
    (0 ≤ rSquared (residSubspace W U) (lsResid W y) ∧
        rSquared (residSubspace W U) (lsResid W y) ≤
          partialRSquaredUpperBound (rSquared W y) By ∧
        partialRSquaredUpperBound (rSquared W y) By < 1) ∧
      (0 ≤ rSquared (residSubspace W U) (lsResid W x) ∧
        rSquared (residSubspace W U) (lsResid W x) ≤
          partialRSquaredUpperBound (rSquared W x) Bx ∧
        partialRSquaredUpperBound (rSquared W x) Bx < 1) := by
  obtain ⟨hy1, hy2, hy3, _⟩ := partialRSquared_bounds_of_upperBound U hy hBy hBy_lt
  obtain ⟨hx1, hx2, hx3, _⟩ := partialRSquared_bounds_of_upperBound U hx hBx hBx_lt
  exact ⟨⟨hy1, hy2, hy3⟩, ⟨hx1, hx2, hx3⟩⟩

end StandingAndCorollaryBounds

/-! ### Counterexamples for Source Formula Discrepancies -/

section SourceErrataCounterexamples

private noncomputable def basisVec0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private noncomputable def basisVec1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 1

private lemma norm_basisVec0 : ‖basisVec0‖ = 1 := by
  simp [basisVec0, PiLp.norm_single]

private lemma norm_basisVec1 : ‖basisVec1‖ = 1 := by
  simp [basisVec1, PiLp.norm_single]

private lemma inner_basisVec0_basisVec1 : ⟪basisVec0, basisVec1⟫ = 0 := by
  simp [basisVec0, basisVec1, EuclideanSpace.inner_single_left]

private lemma lsProj_span_basisVec0 (v : EuclideanSpace ℝ (Fin 2)) :
    lsProj (ℝ ∙ basisVec0) v = ⟪basisVec0, v⟫ • basisVec0 := by
  rw [lsProj_def, Submodule.starProjection_singleton]
  simp [norm_basisVec0]

/-- Counterexample to the unsquared norm ratio formula for $R^2$: in `EuclideanSpace ℝ (Fin 2)`
with `V = ℝ ∙ basisVec0` and `y = basisVec0 + basisVec1`, we have `0 < ‖lsProj V y‖ < ‖y‖`,
`rSquared V y = 1 / 2`, and `‖lsProj V y‖ / ‖y‖ = 1 / √2 ≠ rSquared V y`. -/
theorem counterexample_unsquared_norm_ratio_ne_rSquared :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (y : EuclideanSpace ℝ (Fin 2)),
      0 < ‖lsProj V y‖ ∧ ‖lsProj V y‖ < ‖y‖ ∧
      rSquared V y = 1 / 2 ∧
      ‖lsProj V y‖ / ‖y‖ ≠ rSquared V y := by
  refine ⟨ℝ ∙ basisVec0, basisVec0 + basisVec1, ?_⟩
  have hproj : lsProj (ℝ ∙ basisVec0) (basisVec0 + basisVec1) = basisVec0 := by
    rw [lsProj_span_basisVec0, inner_add_right, real_inner_self_eq_norm_sq,
      norm_basisVec0, inner_basisVec0_basisVec1]
    simp
  have hnorm_y_sq : ‖basisVec0 + basisVec1‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_basisVec0, norm_basisVec1, inner_basisVec0_basisVec1]
    norm_num
  have hnorm_y : ‖basisVec0 + basisVec1‖ = √2 := by
    have h := congrArg Real.sqrt hnorm_y_sq
    simpa [Real.sqrt_sq (norm_nonneg _)] using h
  have hr2 : rSquared (ℝ ∙ basisVec0) (basisVec0 + basisVec1) = 1 / 2 := by
    rw [rSquared_def, hproj, norm_basisVec0, hnorm_y_sq]
    norm_num
  refine ⟨?_, ?_, hr2, ?_⟩
  · rw [hproj, norm_basisVec0]
    norm_num
  · rw [hproj, norm_basisVec0, hnorm_y]
    have h1 : (1 : ℝ) = √1 := Real.sqrt_one.symm
    rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hproj, norm_basisVec0, hnorm_y, hr2]
    intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Counterexample to the cross-numerator formula `‖lsProj V y‖ / ‖x‖` for $R^2_{V; x}$: in
`EuclideanSpace ℝ (Fin 2)` with `V = ℝ ∙ basisVec0`, `y = basisVec0 ∈ V`, and
`x = basisVec1 ∈ Vᗮ`, we have `rSquared V x = 0` whereas `‖lsProj V y‖ / ‖x‖ = 1`. -/
theorem counterexample_cross_numerator_norm_ratio_ne_rSquared :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (x y : EuclideanSpace ℝ (Fin 2)),
      y ∈ V ∧ x ∈ Vᗮ ∧
      rSquared V x = 0 ∧
      ‖lsProj V y‖ / ‖x‖ = 1 ∧
      ‖lsProj V y‖ / ‖x‖ ≠ rSquared V x := by
  refine ⟨ℝ ∙ basisVec0, basisVec1, basisVec0, Submodule.mem_span_singleton_self _, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [real_inner_smul_left, inner_basisVec0_basisVec1, mul_zero]
  · have hproj_x : lsProj (ℝ ∙ basisVec0) basisVec1 = 0 := by
      rw [lsProj_span_basisVec0, inner_basisVec0_basisVec1, zero_smul]
    have hproj_y : lsProj (ℝ ∙ basisVec0) basisVec0 = basisVec0 := by
      rw [lsProj_span_basisVec0, real_inner_self_eq_norm_sq, norm_basisVec0]
      simp
    have hr2_x : rSquared (ℝ ∙ basisVec0) basisVec1 = 0 := by
      rw [rSquared_def, hproj_x]
      simp
    have hratio : ‖lsProj (ℝ ∙ basisVec0) basisVec0‖ / ‖basisVec1‖ = 1 := by
      rw [hproj_y, norm_basisVec0, norm_basisVec1, div_one]
    exact ⟨hr2_x, hratio, by rw [hr2_x, hratio]; norm_num⟩

/-- Counterexample to the repeated-response second conjunct in Eq. `(\ref{upperbounds})`: in
`EuclideanSpace ℝ (Fin 2)` with `W = ℝ ∙ basisVec0`, `U = ⊥`, `y = basisVec0 + basisVec1`,
`x = basisVec1`, and `Bx = 1 / 4`, we have `rSquared W x = 0` and
`0 ≤ rSquared W x ∧ rSquared W x ≤ rSquared (W ⊔ U) x ∧ rSquared (W ⊔ U) x ≤ Bx ∧ Bx < 1`,
yet `rSquared W y = 1 / 2` so `¬ (rSquared (W ⊔ U) y ≤ Bx)`. -/
theorem counterexample_upperbounds_repeated_response :
    ∃ (W U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (x y : EuclideanSpace ℝ (Fin 2)) (Bx : ℝ),
      0 ≤ rSquared W x ∧
      rSquared W x ≤ rSquared (W ⊔ U) x ∧
      rSquared (W ⊔ U) x ≤ Bx ∧
      Bx < 1 ∧
      rSquared W y = 1 / 2 ∧
      ¬ (rSquared (W ⊔ U) y ≤ Bx) := by
  refine ⟨ℝ ∙ basisVec0, ⊥, basisVec1, basisVec0 + basisVec1, 1 / 4, ?_⟩
  have hsup : (ℝ ∙ basisVec0) ⊔ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = ℝ ∙ basisVec0 :=
    sup_bot_eq _
  have hproj_x : lsProj (ℝ ∙ basisVec0) basisVec1 = 0 := by
    rw [lsProj_span_basisVec0, inner_basisVec0_basisVec1, zero_smul]
  have hr2_x : rSquared (ℝ ∙ basisVec0) basisVec1 = 0 := by
    rw [rSquared_def, hproj_x]
    simp
  have hproj_y : lsProj (ℝ ∙ basisVec0) (basisVec0 + basisVec1) = basisVec0 := by
    rw [lsProj_span_basisVec0, inner_add_right, real_inner_self_eq_norm_sq,
      norm_basisVec0, inner_basisVec0_basisVec1]
    simp
  have hnorm_y_sq : ‖basisVec0 + basisVec1‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_basisVec0, norm_basisVec1, inner_basisVec0_basisVec1]
    norm_num
  have hr2_y : rSquared (ℝ ∙ basisVec0) (basisVec0 + basisVec1) = 1 / 2 := by
    rw [rSquared_def, hproj_y, norm_basisVec0, hnorm_y_sq]
    norm_num
  rw [hsup, hr2_x, hr2_y]
  norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2508_08412
