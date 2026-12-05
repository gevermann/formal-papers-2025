module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kacprzak, Francois Kamper, Michael
   W. Heiss, Gianluca Janka, Ann M. Dillner, Satoshi Takahama, "Scalable Approximate Algorithms
   for Optimal Transport Linear Models", arXiv:2504.04609 (v1),
   https://arxiv.org/abs/2504.04609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04609.Basic
public import PaperLib.Analysis.SpecialFunctions.LambertW

/-!
# Majorization–Minimization for Penalized Column-Span Projection

This module formalizes the majorization–minimization (MM) surrogate and closed-form coordinate
updates for the KL-penalized non-negative column-span projection subproblem in Optimal Transport
Linear Models (OTLM) from Kacprzak, Kamper, Heiss, Janka, Dillner, and Takahama
(`arXiv:2504.04609v1`, Section 4.1, Table 2, and Appendix A).

## Main declarations

- `spanProxObj` and `spanProxMajorizer`: the penalized column-span projection objective
  `V(w) = α R(w) + ε KL(X w ‖ y)` and its separable Jensen majorizer `G(w, w')`.
- `spanProxMajorizer_self`, `spanProxMajorizer_ge`, `spanProxObj_mm_descent`, and
  `convexOn_spanProxMajorizer`: tangency, global majorization via Jensen's inequality on
  `InformationTheory.klFun`, monotone descent of the MM step, and convexity in `w`.
- `colSum`, `mmLogStat`, `wMMNone`, `wMML1`, `wMML2`, and `wMMElasticNet`: the closed-form MM
  weight updates for the unpenalized, `ℓ₁` (LASSO), squared-`ℓ₂` (Ridge), and Elastic Net
  penalties, together with global optimality and uniqueness theorems (`isMinOn_spanProxMajorizer_*`,
  `eq_wMM*_of_le`).

## Source correspondence

- `otlm.tex`, Equations `eqn:prox_nnsx`, `eqn:obj_nnsx`, `eqn:obj_nnsx_majorized` (lines 267, 284,
  384): `spanProxObj`, `spanProxMajorizer`.
- `otlm.tex`, Section 4.1 (line 388): `spanProxMajorizer_self`, `spanProxMajorizer_ge`,
  `spanProxObj_mm_descent`, `convexOn_spanProxMajorizer`.
- `otlm.tex`, Table 2 `tab:prox_nnsx` (lines 325–356) & Appendix A `app:prox_nnsx` (lines
  674–740): `colSum`, `mmLogStat`, `wMMNone`, `wMML1`, `wMML2`, `wMMElasticNet`, and their
  uniqueness and optimality theorems.
-/

public section

namespace Papers.arxiv_2504_04609

open scoped Matrix BigOperators
open InformationTheory

section Majorizer

variable {ι μ : Type*}

/-- Penalized non-negative column-span projection objective
(`otlm.tex`, Equations `eqn:prox_nnsx` and `eqn:obj_nnsx`, lines 267 and 284):
`V(w) = α R(w) + ε KL(X w ‖ y)`. -/
@[expose] noncomputable def spanProxObj [Fintype ι] [Fintype μ]
    (X : Matrix ι μ ℝ) (R : (μ → ℝ) → ℝ) (ε α : ℝ) (y : ι → ℝ) (w : μ → ℝ) : ℝ :=
  α * R w + ε * generalizedKL (X *ᵥ w) y

theorem spanProxObj_def [Fintype ι] [Fintype μ]
    (X : Matrix ι μ ℝ) (R : (μ → ℝ) → ℝ) (ε α : ℝ) (y : ι → ℝ) (w : μ → ℝ) :
    spanProxObj X R ε α y w = α * R w + ε * generalizedKL (X *ᵥ w) y :=
  rfl

/-- Decoupled KL surrogate sum over `(i, j)` parameterized by normalized auxiliary weights `Z`. -/
@[expose] noncomputable def decoupledKLSurrogate [Fintype ι] [Fintype μ]
    (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (w : μ → ℝ) : ℝ :=
  ∑ i, ∑ j,
    (if X i j = 0 then 0
     else X i j * w j * Real.log (X i j * w j / (Z i j * y i)) -
       X i j * w j + Z i j * y i)

theorem decoupledKLSurrogate_def [Fintype ι] [Fintype μ]
    (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (w : μ → ℝ) :
    decoupledKLSurrogate X Z y w =
      ∑ i, ∑ j,
        (if X i j = 0 then 0
         else X i j * w j * Real.log (X i j * w j / (Z i j * y i)) -
           X i j * w j + Z i j * y i) :=
  rfl

/-- Separable Jensen majorizer `G(w, w')` for `spanProxObj` using `Z = mmAuxWeights X w'`
(`otlm.tex`, Equation `eqn:obj_nnsx_majorized`, line 384). -/
@[expose] noncomputable def spanProxMajorizer [Fintype ι] [Fintype μ]
    (X : Matrix ι μ ℝ) (R : (μ → ℝ) → ℝ) (ε α : ℝ) (y : ι → ℝ) (w w' : μ → ℝ) : ℝ :=
  ε * decoupledKLSurrogate X (mmAuxWeights X w') y w + α * R w

theorem spanProxMajorizer_def [Fintype ι] [Fintype μ]
    (X : Matrix ι μ ℝ) (R : (μ → ℝ) → ℝ) (ε α : ℝ) (y : ι → ℝ) (w w' : μ → ℝ) :
    spanProxMajorizer X R ε α y w w' =
      ε * ∑ i, ∑ j,
        (if X i j = 0 then 0
         else X i j * w j * Real.log (X i j * w j / (mmAuxWeights X w' i j * y i)) -
           X i j * w j + mmAuxWeights X w' i j * y i) +
      α * R w :=
  rfl

/-- Tangency of the MM majorizer along the diagonal: `G(w, w) = V(w)` (`otlm.tex`, line 388). -/
theorem spanProxMajorizer_self [Fintype ι] [Fintype μ]
    (X : Matrix ι μ ℝ) (R : (μ → ℝ) → ℝ) (ε α : ℝ) (y : ι → ℝ) {w : μ → ℝ}
    (hw : ∀ j, 0 < w j) (hXw : ∀ i, 0 < (X *ᵥ w) i) :
    spanProxMajorizer X R ε α y w w = spanProxObj X R ε α y w := by
  rw [spanProxMajorizer_def, spanProxObj_def, generalizedKL_def]
  have hsum :
      (∑ i, ∑ j,
        (if X i j = 0 then 0
         else X i j * w j * Real.log (X i j * w j / (mmAuxWeights X w i j * y i)) -
           X i j * w j + mmAuxWeights X w i j * y i)) =
      ∑ i, ((X *ᵥ w) i * Real.log ((X *ᵥ w) i / y i) - (X *ᵥ w) i + y i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (X *ᵥ w) i ≠ 0 := (hXw i).ne'
    have hrow :
        (∑ j,
          (if X i j = 0 then 0
           else X i j * w j * Real.log (X i j * w j / (mmAuxWeights X w i j * y i)) -
             X i j * w j + mmAuxWeights X w i j * y i)) =
        ∑ j, mmAuxWeights X w i j *
          ((X *ᵥ w) i * Real.log ((X *ᵥ w) i / y i) - (X *ᵥ w) i + y i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hx : X i j = 0
      · simp [hx]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, mmAuxWeights_apply]
        have hwj : w j ≠ 0 := (hw j).ne'
        have hdiv :
            X i j * w j / (X i j * w j / (X *ᵥ w) i * y i) = (X *ᵥ w) i / y i := by
          by_cases hyi : y i = 0
          · simp [hyi]
          · field_simp [hx, hwj, hi, hyi]
        rw [hdiv]
        field_simp [hi]
    rw [hrow, ← Finset.sum_mul, sum_mmAuxWeights_row hi, one_mul]
  rw [hsum]
  ring

/-- Global majorization `V(w) ≤ G(w, w')` via Jensen's inequality on `InformationTheory.klFun`
(`otlm.tex`, Section 4.1, line 388). -/
theorem spanProxMajorizer_ge [Fintype ι] [Fintype μ]
    (X : Matrix ι μ ℝ) (R : (μ → ℝ) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ)
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) {w w' : μ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hw : ∀ j, 0 ≤ w j)
    (hw' : ∀ j, 0 < w' j) (hXw' : ∀ i, 0 < (X *ᵥ w') i) :
    spanProxObj X R ε α y w ≤ spanProxMajorizer X R ε α y w w' := by
  rw [spanProxObj_def, spanProxMajorizer_def]
  suffices hkl :
      generalizedKL (X *ᵥ w) y ≤
        ∑ i, ∑ j,
          (if X i j = 0 then 0
           else X i j * w j * Real.log (X i j * w j / (mmAuxWeights X w' i j * y i)) -
             X i j * w j + mmAuxWeights X w' i j * y i) by
    have hmul := mul_le_mul_of_nonneg_left hkl hε
    linarith
  rw [generalizedKL_eq_sum_klFun hy]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hyi := hy i
  have hXw'i := hXw' i
  let Z := mmAuxWeights X w'
  let u : μ → ℝ := fun j ↦ if X i j = 0 then 0 else X i j * w j / (Z i j * y i)
  have hu_nonneg : ∀ j ∈ (Finset.univ : Finset μ), 0 ≤ u j := by
    intro j _
    dsimp only [u]
    split_ifs with hx
    · exact le_rfl
    · have hXpos : 0 < X i j := lt_of_le_of_ne (hX i j) (Ne.symm hx)
      have hZpos : 0 < Z i j := div_pos (mul_pos hXpos (hw' j)) hXw'i
      exact div_nonneg (mul_nonneg (hX i j) (hw j)) (mul_pos hZpos hyi).le
  have hZ_nonneg : ∀ j ∈ (Finset.univ : Finset μ), 0 ≤ Z i j :=
    fun j _ ↦ mmAuxWeights_nonneg hX (fun k ↦ (hw' k).le) i j
  have hZ_sum : ∑ j ∈ (Finset.univ : Finset μ), Z i j = 1 :=
    sum_mmAuxWeights_row hXw'i.ne'
  have hmean : ∑ j ∈ (Finset.univ : Finset μ), Z i j • u j = (X *ᵥ w) i / y i := by
    have hterm : ∀ j, Z i j • u j = X i j * w j / y i := by
      intro j
      simp only [smul_eq_mul, u]
      split_ifs with hx
      · simp [Z, hx]
      · have hXpos : 0 < X i j := lt_of_le_of_ne (hX i j) (Ne.symm hx)
        have hZne : Z i j ≠ 0 := (div_pos (mul_pos hXpos (hw' j)) hXw'i).ne'
        have hyne : y i ≠ 0 := hyi.ne'
        field_simp [hZne, hyne]
    simp_rw [hterm, ← Finset.sum_div, Matrix.mulVec, dotProduct]
  have hjensen := convexOn_klFun.map_sum_le hZ_nonneg hZ_sum hu_nonneg
  rw [hmean] at hjensen
  have hscaled := mul_le_mul_of_nonneg_left hjensen hyi.le
  rw [Finset.mul_sum] at hscaled
  refine hscaled.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [smul_eq_mul, u]
  split_ifs with hx
  · simp [Z, hx]
  · have hXpos : 0 < X i j := lt_of_le_of_ne (hX i j) (Ne.symm hx)
    have hZpos : 0 < Z i j := div_pos (mul_pos hXpos (hw' j)) hXw'i
    have hZy : Z i j * y i ≠ 0 := (mul_pos hZpos hyi).ne'
    rw [klFun_apply]
    field_simp [hZy]
    ring

/-- Monotone descent of a single MM step: if `wNext` minimizes `w ↦ G(w, wCurr)` on the positive
orthant, then `V(wNext) ≤ V(wCurr)` (`otlm.tex`, Section 4.1–4.2, lines 388–400). -/
theorem spanProxObj_mm_descent [Fintype ι] [Fintype μ]
    (X : Matrix ι μ ℝ) (R : (μ → ℝ) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ)
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) {wCurr wNext : μ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hwCurr : ∀ j, 0 < wCurr j)
    (hXwCurr : ∀ i, 0 < (X *ᵥ wCurr) i) (hwNext : ∀ j, 0 < wNext j)
    (hmin : IsMinOn (fun w ↦ spanProxMajorizer X R ε α y w wCurr)
      {w | ∀ j, 0 < w j} wNext) :
    spanProxObj X R ε α y wNext ≤ spanProxObj X R ε α y wCurr := by
  calc
    spanProxObj X R ε α y wNext
      ≤ spanProxMajorizer X R ε α y wNext wCurr :=
        spanProxMajorizer_ge X R hε α hy hX (fun j ↦ (hwNext j).le) hwCurr hXwCurr
    _ ≤ spanProxMajorizer X R ε α y wCurr wCurr := hmin hwCurr
    _ = spanProxObj X R ε α y wCurr := spanProxMajorizer_self X R ε α y hwCurr hXwCurr

/-- Convexity of the majorizer `w ↦ G(w, w')` on the positive orthant whenever `R` is convex
(`otlm.tex`, Section 4.1, line 388). -/
theorem convexOn_spanProxMajorizer [Fintype ι] [Fintype μ]
    (X : Matrix ι μ ℝ) {R : (μ → ℝ) → ℝ}
    (hR : ConvexOn ℝ {w : μ → ℝ | ∀ j, 0 < w j} R)
    {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 ≤ α)
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) {w' : μ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hw' : ∀ j, 0 < w' j) (hXw' : ∀ i, 0 < (X *ᵥ w') i) :
    ConvexOn ℝ {w : μ → ℝ | ∀ j, 0 < w j} (fun w ↦ spanProxMajorizer X R ε α y w w') := by
  let S : Set (μ → ℝ) := {w | ∀ j, 0 < w j}
  have hS : Convex ℝ S := hR.1
  have hsurr : ConvexOn ℝ S (fun w ↦ decoupledKLSurrogate X (mmAuxWeights X w') y w) := by
    refine ⟨hS, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [decoupledKLSurrogate_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hx : X i j = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hXpos : 0 < X i j := lt_of_le_of_ne (hX i j) (Ne.symm hx)
      have hZpos : 0 < mmAuxWeights X w' i j := div_pos (mul_pos hXpos (hw' j)) (hXw' i)
      let c : ℝ := mmAuxWeights X w' i j * y i
      have hc : 0 < c := mul_pos hZpos (hy i)
      have hcne : c ≠ 0 := hc.ne'
      have harg : X i j * (a * u j + b * v j) / c =
          a * (X i j * u j / c) + b * (X i j * v j / c) := by
        field_simp [hcne]
      have hkl := convexOn_klFun.2
        (div_nonneg (mul_nonneg (hX i j) (hu j).le) hc.le)
        (div_nonneg (mul_nonneg (hX i j) (hv j).le) hc.le) ha hb hab
      simp only [smul_eq_mul, klFun_apply] at hkl
      have hmul := mul_le_mul_of_nonneg_left hkl hc.le
      rw [← harg] at hmul
      calc
        X i j * (a * u j + b * v j) *
            Real.log (X i j * (a * u j + b * v j) / c) -
          X i j * (a * u j + b * v j) + c
          = c * (X i j * (a * u j + b * v j) / c *
              Real.log (X i j * (a * u j + b * v j) / c) + 1 -
              X i j * (a * u j + b * v j) / c) := by
            field_simp [hcne]
            ring
        _ ≤ c * (a * (X i j * u j / c * Real.log (X i j * u j / c) + 1 - X i j * u j / c) +
              b * (X i j * v j / c * Real.log (X i j * v j / c) + 1 - X i j * v j / c)) := hmul
        _ = a * (X i j * u j * Real.log (X i j * u j / c) - X i j * u j + c) +
              b * (X i j * v j * Real.log (X i j * v j / c) - X i j * v j + c) := by
            field_simp [hcne]
            ring
  have h1 := hsurr.smul hε
  have h2 := hR.smul hα
  exact (h1.add h2).congr fun w _ ↦ by
    simp only [Pi.add_apply, smul_eq_mul, spanProxMajorizer]

end Majorizer

section ClosedFormUpdates

variable {ι μ : Type*}

/-- Column sum `x_j = ∑ i, X_{ij}` (`otlm.tex`, Table 2 caption & Appendix A, line 695). -/
@[expose] def colSum [Fintype ι] (X : Matrix ι μ ℝ) (j : μ) : ℝ :=
  ∑ i, X i j

theorem colSum_def [Fintype ι] (X : Matrix ι μ ℝ) (j : μ) :
    colSum X j = ∑ i, X i j :=
  rfl

/-- Sufficient log-ratio statistic `∑ i, X_{ij} log (Z_{ij} y_i / X_{ij})` appearing in all four
closed-form MM updates (`otlm.tex`, Table 2 & Appendix A). -/
@[expose] noncomputable def mmLogStat [Fintype ι]
    (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (j : μ) : ℝ :=
  ∑ i, X i j * Real.log (Z i j * y i / X i j)

theorem mmLogStat_def [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (j : μ) :
    mmLogStat X Z y j = ∑ i, X i j * Real.log (Z i j * y i / X i j) :=
  rfl

/-- Coordinate decomposition of `decoupledKLSurrogate` on the positive orthant. -/
private theorem decoupledKLSurrogate_eq_sum_coords [Fintype ι] [Fintype μ]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {w : μ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hZ : ∀ i j, X i j ≠ 0 → 0 < Z i j)
    (hy : ∀ i, 0 < y i) (hw : ∀ j, 0 < w j) :
    decoupledKLSurrogate X Z y w =
      ∑ j, (colSum X j * (w j * Real.log (w j) - w j) - mmLogStat X Z y j * w j +
        ∑ i, (if X i j = 0 then 0 else Z i j * y i)) := by
  rw [decoupledKLSurrogate_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colSum_def, mmLogStat_def, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : X i j = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    have hXpos : 0 < X i j := lt_of_le_of_ne (hX i j) (Ne.symm hx)
    have hZy : 0 < Z i j * y i := mul_pos (hZ i j hx) (hy i)
    have hratio : 0 < Z i j * y i / X i j := div_pos hZy hXpos
    have hlog :
        Real.log (X i j * w j / (Z i j * y i)) =
          Real.log (w j) - Real.log (Z i j * y i / X i j) := by
      have heq : X i j * w j / (Z i j * y i) = w j / (Z i j * y i / X i j) := by
        field_simp [hx, hZy.ne']
      rw [heq, Real.log_div (hw j).ne' hratio.ne']
    rw [hlog]
    ring

/-- Exact Bregman-quadratic excess formula for a 1D logarithmic-quadratic coordinate objective
at a stationary point `tStar > 0`. -/
private theorem scalar_mm_quad_sub_eq
    {ε s d c₀ p q t tStar : ℝ} (ht : 0 < t) (htStar : 0 < tStar)
    (hstat : ε * (s * Real.log tStar - d) + p + q * tStar = 0) :
    (ε * (s * (t * Real.log t - t) - d * t + c₀) + p * t + (q / 2) * t ^ 2) -
      (ε * (s * (tStar * Real.log tStar - tStar) - d * tStar + c₀) +
        p * tStar + (q / 2) * tStar ^ 2) =
      ε * s * tStar * klFun (t / tStar) + (q / 2) * (t - tStar) ^ 2 := by
  rw [klFun_apply, Real.log_div ht.ne' htStar.ne']
  have h1 :
      ε * s * tStar * (t / tStar * (Real.log t - Real.log tStar) + 1 - t / tStar) =
        ε * s * (t * (Real.log t - Real.log tStar) + tStar - t) := by
    field_simp [htStar.ne']
  rw [h1]
  have hdp : ε * d - p = ε * s * Real.log tStar + q * tStar := by linarith
  calc
    (ε * (s * (t * Real.log t - t) - d * t + c₀) + p * t + (q / 2) * t ^ 2) -
        (ε * (s * (tStar * Real.log tStar - tStar) - d * tStar + c₀) +
          p * tStar + (q / 2) * tStar ^ 2)
      = ε * s * (t * Real.log t - t - (tStar * Real.log tStar - tStar)) -
          (ε * d - p) * (t - tStar) + (q / 2) * (t ^ 2 - tStar ^ 2) := by ring
    _ = ε * s * (t * Real.log t - t - (tStar * Real.log tStar - tStar)) -
          (ε * s * Real.log tStar + q * tStar) * (t - tStar) +
          (q / 2) * (t ^ 2 - tStar ^ 2) := by rw [hdp]
    _ = ε * s * (t * (Real.log t - Real.log tStar) + tStar - t) +
          (q / 2) * (t - tStar) ^ 2 := by ring

/-- Global optimality and uniqueness for any separable quadratic-plus-linear penalty
`p * ∑ j, w j + (q / 2) * ∑ j, w j ^ 2` with `q ≥ 0` from coordinate stationarity. -/
private theorem decoupled_quad_isMinOn_and_unique [Fintype ι] [Fintype μ]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε p q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q)
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hZ : ∀ i j, X i j ≠ 0 → 0 < Z i j) (hy : ∀ i, 0 < y i)
    {wStar : μ → ℝ} (hwStar : ∀ j, 0 < wStar j)
    (hstat : ∀ j,
      ε * (colSum X j * Real.log (wStar j) - mmLogStat X Z y j) + p + q * wStar j = 0) :
    IsMinOn
      (fun w ↦ ε * decoupledKLSurrogate X Z y w + (p * ∑ j, w j + (q / 2) * ∑ j, w j ^ 2))
      {w | ∀ j, 0 < w j} wStar ∧
    ∀ w : μ → ℝ, (∀ j, 0 < w j) →
      ε * decoupledKLSurrogate X Z y w + (p * ∑ j, w j + (q / 2) * ∑ j, w j ^ 2) ≤
        ε * decoupledKLSurrogate X Z y wStar +
          (p * ∑ j, wStar j + (q / 2) * ∑ j, wStar j ^ 2) →
      w = wStar := by
  have hexcess :
      ∀ w : μ → ℝ, (∀ j, 0 < w j) →
        (ε * decoupledKLSurrogate X Z y w + (p * ∑ j, w j + (q / 2) * ∑ j, w j ^ 2)) -
          (ε * decoupledKLSurrogate X Z y wStar +
            (p * ∑ j, wStar j + (q / 2) * ∑ j, wStar j ^ 2)) =
        ∑ j, (ε * colSum X j * wStar j * klFun (w j / wStar j) +
          (q / 2) * (w j - wStar j) ^ 2) := by
    intro w hw
    rw [decoupledKLSurrogate_eq_sum_coords hX hZ hy hw,
      decoupledKLSurrogate_eq_sum_coords hX hZ hy hwStar,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrew :
        (ε * (colSum X j * (w j * Real.log (w j) - w j) - mmLogStat X Z y j * w j +
            ∑ i, (if X i j = 0 then 0 else Z i j * y i)) +
          (p * w j + (q / 2) * w j ^ 2)) -
        (ε * (colSum X j * (wStar j * Real.log (wStar j) - wStar j) -
            mmLogStat X Z y j * wStar j +
            ∑ i, (if X i j = 0 then 0 else Z i j * y i)) +
          (p * wStar j + (q / 2) * wStar j ^ 2)) =
        (ε * (colSum X j * (w j * Real.log (w j) - w j) - mmLogStat X Z y j * w j +
            ∑ i, (if X i j = 0 then 0 else Z i j * y i)) +
          p * w j + (q / 2) * w j ^ 2) -
        (ε * (colSum X j * (wStar j * Real.log (wStar j) - wStar j) -
            mmLogStat X Z y j * wStar j +
            ∑ i, (if X i j = 0 then 0 else Z i j * y i)) +
          p * wStar j + (q / 2) * wStar j ^ 2) := by ring
    rw [hrew]
    exact scalar_mm_quad_sub_eq (hw j) (hwStar j) (hstat j)
  have hterm_nonneg :
      ∀ w : μ → ℝ, (∀ j, 0 < w j) → ∀ j ∈ (Finset.univ : Finset μ),
        0 ≤ ε * colSum X j * wStar j * klFun (w j / wStar j) +
          (q / 2) * (w j - wStar j) ^ 2 := by
    intro w hw j _
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg hε.le (hcol j).le) (hwStar j).le)
        (klFun_nonneg (div_nonneg (hw j).le (hwStar j).le))
    · exact mul_nonneg (by linarith) (sq_nonneg _)
  refine ⟨fun w hw ↦ ?_, fun w hw hle ↦ ?_⟩
  · dsimp only [Set.mem_ofPred_eq]
    have hw' : ∀ j, 0 < w j := hw
    have hsum_nonneg : 0 ≤ ∑ j, (ε * colSum X j * wStar j * klFun (w j / wStar j) +
        (q / 2) * (w j - wStar j) ^ 2) :=
      Finset.sum_nonneg (hterm_nonneg w hw')
    linarith [hexcess w hw']
  · have hsum_le : ∑ j, (ε * colSum X j * wStar j * klFun (w j / wStar j) +
        (q / 2) * (w j - wStar j) ^ 2) ≤ 0 := by
      linarith [hexcess w hw]
    have hsum_eq : ∑ j, (ε * colSum X j * wStar j * klFun (w j / wStar j) +
        (q / 2) * (w j - wStar j) ^ 2) = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg (hterm_nonneg w hw))
    rw [Finset.sum_eq_zero_iff_of_nonneg (hterm_nonneg w hw)] at hsum_eq
    ext j
    have hj := hsum_eq j (Finset.mem_univ j)
    have h1 : 0 ≤ ε * colSum X j * wStar j * klFun (w j / wStar j) :=
      mul_nonneg (mul_nonneg (mul_nonneg hε.le (hcol j).le) (hwStar j).le)
        (klFun_nonneg (div_nonneg (hw j).le (hwStar j).le))
    have h2 : 0 ≤ (q / 2) * (w j - wStar j) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hkl0 : ε * colSum X j * wStar j * klFun (w j / wStar j) = 0 := by linarith
    rcases mul_eq_zero.mp hkl0 with hpre | hkl
    · exact False.elim ((mul_pos (mul_pos hε (hcol j)) (hwStar j)).ne' hpre)
    · rw [klFun_eq_zero_iff (div_nonneg (hw j).le (hwStar j).le),
        div_eq_one_iff_eq (hwStar j).ne'] at hkl
      exact hkl

/-! ### Unpenalized (`R = 0`) MM Update -/

/-- Closed-form MM update for the unpenalized column-span projection (`otlm.tex`, Table 2, row 1):
`w_j = exp (mmLogStat(X, Z, y, j) / colSum(X, j))`. -/
@[expose] noncomputable def wMMNone [Fintype ι]
    (X Z : Matrix ι μ ℝ) (y : ι → ℝ) : μ → ℝ :=
  fun j ↦ Real.exp (mmLogStat X Z y j / colSum X j)

theorem wMMNone_def [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) :
    wMMNone X Z y = fun j ↦ Real.exp (mmLogStat X Z y j / colSum X j) :=
  rfl

@[simp]
theorem wMMNone_apply [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (j : μ) :
    wMMNone X Z y j = Real.exp (mmLogStat X Z y j / colSum X j) :=
  rfl

theorem wMMNone_pos [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (j : μ) :
    0 < wMMNone X Z y j :=
  Real.exp_pos _

/-- Global optimality of `wMMNone` on the positive orthant for the unpenalized decoupled
majorizer. -/
theorem isMinOn_decoupled_none [Fintype ι] [Fintype μ]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hZ : ∀ i j, X i j ≠ 0 → 0 < Z i j) (hy : ∀ i, 0 < y i) :
    IsMinOn (fun w ↦ ε * decoupledKLSurrogate X Z y w)
      {w | ∀ j, 0 < w j} (wMMNone X Z y) := by
  have h := (decoupled_quad_isMinOn_and_unique (p := 0) (q := 0) hε le_rfl
    hX hcol hZ hy (wMMNone_pos X Z y) fun j ↦ by
      simp only [wMMNone_apply, Real.log_exp]
      rw [mul_div_cancel₀ _ (hcol j).ne']
      ring).1
  intro w hw
  have hle := h hw
  simp only [zero_mul, zero_div, add_zero] at hle
  exact hle

/-- Uniqueness of `wMMNone` as global minimizer on the positive orthant. -/
theorem eq_wMMNone_of_le [Fintype ι] [Fintype μ]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hZ : ∀ i j, X i j ≠ 0 → 0 < Z i j) (hy : ∀ i, 0 < y i)
    {w : μ → ℝ} (hw : ∀ j, 0 < w j)
    (hle : ε * decoupledKLSurrogate X Z y w ≤
      ε * decoupledKLSurrogate X Z y (wMMNone X Z y)) :
    w = wMMNone X Z y := by
  have h := (decoupled_quad_isMinOn_and_unique (p := 0) (q := 0) hε le_rfl
    hX hcol hZ hy (wMMNone_pos X Z y) fun j ↦ by
      simp only [wMMNone_apply, Real.log_exp]
      rw [mul_div_cancel₀ _ (hcol j).ne']
      ring).2 w hw
  simp only [zero_mul, zero_div, add_zero] at h
  exact h hle

/-- Global optimality of `wMMNone` for `spanProxMajorizer` with `R = 0`. -/
theorem isMinOn_spanProxMajorizer_none [Fintype ι] [Fintype μ]
    {X : Matrix ι μ ℝ} {y : ι → ℝ} {ε : ℝ} (hε : 0 < ε) (α : ℝ) {w' : μ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hw' : ∀ j, 0 < w' j) (hXw' : ∀ i, 0 < (X *ᵥ w') i) (hy : ∀ i, 0 < y i) :
    IsMinOn (fun w ↦ spanProxMajorizer X (fun _ ↦ 0) ε α y w w')
      {w | ∀ j, 0 < w j} (wMMNone X (mmAuxWeights X w') y) := by
  have hZ : ∀ i j, X i j ≠ 0 → 0 < mmAuxWeights X w' i j := fun i j hx ↦
    div_pos (mul_pos (lt_of_le_of_ne (hX i j) (Ne.symm hx)) (hw' j)) (hXw' i)
  have h := isMinOn_decoupled_none hε hX hcol hZ hy
  intro w hw
  have hle := h hw
  dsimp only [Set.mem_ofPred_eq] at hle ⊢
  simp only [spanProxMajorizer]
  linarith

/-! ### `ℓ₁` / LASSO (`α * ∑ j, w j`) MM Update -/

/-- Closed-form MM update for the `ℓ₁` penalty `α * ∑ j, w j` (`otlm.tex`, Table 2 row 2 and
Appendix A line 689): `w_j = exp ((mmLogStat(X, Z, y, j) - α / ε) / colSum(X, j))`. -/
@[expose] noncomputable def wMML1 [Fintype ι]
    (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (ε α : ℝ) : μ → ℝ :=
  fun j ↦ Real.exp ((mmLogStat X Z y j - α / ε) / colSum X j)

theorem wMML1_def [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (ε α : ℝ) :
    wMML1 X Z y ε α = fun j ↦ Real.exp ((mmLogStat X Z y j - α / ε) / colSum X j) :=
  rfl

@[simp]
theorem wMML1_apply [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (ε α : ℝ) (j : μ) :
    wMML1 X Z y ε α j = Real.exp ((mmLogStat X Z y j - α / ε) / colSum X j) :=
  rfl

theorem wMML1_pos [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (ε α : ℝ) (j : μ) :
    0 < wMML1 X Z y ε α j :=
  Real.exp_pos _

/-- When column `j` of `X` sums to `1`, `wMML1` simplifies to
`exp (mmLogStat(X, Z, y, j) / colSum(X, j) - α / ε)`. -/
theorem wMML1_apply_of_colSum_eq_one [Fintype ι]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε α : ℝ} {j : μ} (hj : colSum X j = 1) :
    wMML1 X Z y ε α j = Real.exp (mmLogStat X Z y j / colSum X j - α / ε) := by
  simp [wMML1_apply, hj]

/-- Global optimality of `wMML1` on the positive orthant for the `ℓ₁`-penalized decoupled
majorizer. -/
theorem isMinOn_decoupled_l1 [Fintype ι] [Fintype μ]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε α : ℝ} (hε : 0 < ε)
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hZ : ∀ i j, X i j ≠ 0 → 0 < Z i j) (hy : ∀ i, 0 < y i) :
    IsMinOn (fun w ↦ ε * decoupledKLSurrogate X Z y w + α * ∑ j, w j)
      {w | ∀ j, 0 < w j} (wMML1 X Z y ε α) := by
  have h := (decoupled_quad_isMinOn_and_unique (p := α) (q := 0) hε le_rfl
    hX hcol hZ hy (wMML1_pos X Z y ε α) fun j ↦ by
      simp only [wMML1_apply, Real.log_exp]
      rw [mul_div_cancel₀ _ (hcol j).ne']
      field_simp [hε.ne']
      ring).1
  intro w hw
  have hle := h hw
  simp only [zero_div, zero_mul, add_zero] at hle
  exact hle

/-- Uniqueness of `wMML1` as global minimizer on the positive orthant. -/
theorem eq_wMML1_of_le [Fintype ι] [Fintype μ]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε α : ℝ} (hε : 0 < ε)
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hZ : ∀ i j, X i j ≠ 0 → 0 < Z i j) (hy : ∀ i, 0 < y i)
    {w : μ → ℝ} (hw : ∀ j, 0 < w j)
    (hle : ε * decoupledKLSurrogate X Z y w + α * ∑ j, w j ≤
      ε * decoupledKLSurrogate X Z y (wMML1 X Z y ε α) +
        α * ∑ j, wMML1 X Z y ε α j) :
    w = wMML1 X Z y ε α := by
  have h := (decoupled_quad_isMinOn_and_unique (p := α) (q := 0) hε le_rfl
    hX hcol hZ hy (wMML1_pos X Z y ε α) fun j ↦ by
      simp only [wMML1_apply, Real.log_exp]
      rw [mul_div_cancel₀ _ (hcol j).ne']
      field_simp [hε.ne']
      ring).2 w hw
  simp only [zero_div, zero_mul, add_zero] at h
  exact h hle

/-- Global optimality of `wMML1` for `spanProxMajorizer` with `R(w) = ∑ j, w j`. -/
theorem isMinOn_spanProxMajorizer_l1 [Fintype ι] [Fintype μ]
    {X : Matrix ι μ ℝ} {y : ι → ℝ} {ε : ℝ} (hε : 0 < ε) (α : ℝ) {w' : μ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hw' : ∀ j, 0 < w' j) (hXw' : ∀ i, 0 < (X *ᵥ w') i) (hy : ∀ i, 0 < y i) :
    IsMinOn (fun w ↦ spanProxMajorizer X (fun u ↦ ∑ j, u j) ε α y w w')
      {w | ∀ j, 0 < w j} (wMML1 X (mmAuxWeights X w') y ε α) := by
  have hZ : ∀ i j, X i j ≠ 0 → 0 < mmAuxWeights X w' i j := fun i j hx ↦
    div_pos (mul_pos (lt_of_le_of_ne (hX i j) (Ne.symm hx)) (hw' j)) (hXw' i)
  have h := isMinOn_decoupled_l1 (α := α) hε hX hcol hZ hy
  intro w hw
  have hle := h hw
  dsimp only [Set.mem_ofPred_eq] at hle ⊢
  simp only [spanProxMajorizer]
  linarith

/-! ### Squared-`ℓ₂` / Ridge (`(α / 2) * ∑ j, w j ^ 2`) MM Update -/

/-- Closed-form MM update for the squared-`ℓ₂` penalty `(α / 2) * ∑ j, w j ^ 2`
(`otlm.tex`, Appendix A, lines 691–714):
`w_j = (ε x_j / α) W₀((α / (ε x_j)) exp (mmLogStat(X, Z, y, j) / x_j))`. -/
@[expose] noncomputable def wMML2 [Fintype ι]
    (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (ε α : ℝ) : μ → ℝ :=
  fun j ↦ (ε * colSum X j / α) *
    Real.lambertW ((α / (ε * colSum X j)) * Real.exp (mmLogStat X Z y j / colSum X j))

theorem wMML2_def [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (ε α : ℝ) :
    wMML2 X Z y ε α =
      fun j ↦ (ε * colSum X j / α) *
        Real.lambertW ((α / (ε * colSum X j)) * Real.exp (mmLogStat X Z y j / colSum X j)) :=
  rfl

@[simp]
theorem wMML2_apply [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (ε α : ℝ) (j : μ) :
    wMML2 X Z y ε α j =
      (ε * colSum X j / α) *
        Real.lambertW ((α / (ε * colSum X j)) * Real.exp (mmLogStat X Z y j / colSum X j)) :=
  rfl

theorem wMML2_pos [Fintype ι] {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) {j : μ} (hj : 0 < colSum X j) :
    0 < wMML2 X Z y ε α j := by
  rw [wMML2_apply]
  refine mul_pos (div_pos (mul_pos hε hj) hα) (Real.lambertW_pos ?_)
  exact mul_pos (div_pos hα (mul_pos hε hj)) (Real.exp_pos _)

private theorem wMML2_stat [Fintype ι] {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) {j : μ} (hj : 0 < colSum X j) :
    ε * (colSum X j * Real.log (wMML2 X Z y ε α j) - mmLogStat X Z y j) +
      0 + α * wMML2 X Z y ε α j = 0 := by
  have hpos := wMML2_pos (X := X) (Z := Z) (y := y) hε hα hj
  have hiff := Real.lambertW_exp_mul_eq_iff hα (mul_pos hε hj) hpos
    (c := ε * mmLogStat X Z y j)
  have heq : wMML2 X Z y ε α j =
      (ε * colSum X j / α) *
        Real.lambertW ((α / (ε * colSum X j)) *
          Real.exp ((ε * mmLogStat X Z y j) / (ε * colSum X j))) := by
    rw [wMML2_apply, mul_div_mul_left _ _ hε.ne']
  have hlin := hiff.mpr heq
  linarith

/-- Global optimality of `wMML2` on the positive orthant for the squared-`ℓ₂`-penalized decoupled
majorizer (`0 < α`). -/
theorem isMinOn_decoupled_l2 [Fintype ι] [Fintype μ]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hZ : ∀ i j, X i j ≠ 0 → 0 < Z i j) (hy : ∀ i, 0 < y i) :
    IsMinOn (fun w ↦ ε * decoupledKLSurrogate X Z y w + (α / 2) * ∑ j, w j ^ 2)
      {w | ∀ j, 0 < w j} (wMML2 X Z y ε α) := by
  have h := (decoupled_quad_isMinOn_and_unique (p := 0) (q := α) hε hα.le
    hX hcol hZ hy (fun j ↦ wMML2_pos hε hα (hcol j))
    (fun j ↦ wMML2_stat hε hα (hcol j))).1
  intro w hw
  have hle := h hw
  simp only [zero_mul, zero_add] at hle
  exact hle

/-- Uniqueness of `wMML2` as global minimizer on the positive orthant (`0 < α`). -/
theorem eq_wMML2_of_le [Fintype ι] [Fintype μ]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hZ : ∀ i j, X i j ≠ 0 → 0 < Z i j) (hy : ∀ i, 0 < y i)
    {w : μ → ℝ} (hw : ∀ j, 0 < w j)
    (hle : ε * decoupledKLSurrogate X Z y w + (α / 2) * ∑ j, w j ^ 2 ≤
      ε * decoupledKLSurrogate X Z y (wMML2 X Z y ε α) +
        (α / 2) * ∑ j, wMML2 X Z y ε α j ^ 2) :
    w = wMML2 X Z y ε α := by
  have h := (decoupled_quad_isMinOn_and_unique (p := 0) (q := α) hε hα.le
    hX hcol hZ hy (fun j ↦ wMML2_pos hε hα (hcol j))
    (fun j ↦ wMML2_stat hε hα (hcol j))).2 w hw
  simp only [zero_mul, zero_add] at h
  exact h hle

/-- Global optimality of `wMML2` for `spanProxMajorizer` with `R(w) = (1 / 2) * ∑ j, w j ^ 2`. -/
theorem isMinOn_spanProxMajorizer_l2 [Fintype ι] [Fintype μ]
    {X : Matrix ι μ ℝ} {y : ι → ℝ} {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) {w' : μ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hw' : ∀ j, 0 < w' j) (hXw' : ∀ i, 0 < (X *ᵥ w') i) (hy : ∀ i, 0 < y i) :
    IsMinOn (fun w ↦ spanProxMajorizer X (fun u ↦ (1 / 2) * ∑ j, u j ^ 2) ε α y w w')
      {w | ∀ j, 0 < w j} (wMML2 X (mmAuxWeights X w') y ε α) := by
  have hZ : ∀ i j, X i j ≠ 0 → 0 < mmAuxWeights X w' i j := fun i j hx ↦
    div_pos (mul_pos (lt_of_le_of_ne (hX i j) (Ne.symm hx)) (hw' j)) (hXw' i)
  have h := isMinOn_decoupled_l2 hε hα hX hcol hZ hy
  intro w hw
  have hle := h hw
  dsimp only [Set.mem_ofPred_eq] at hle ⊢
  simp only [spanProxMajorizer]
  linarith

/-! ### Elastic Net (`α * ∑ j, w j + (β / 2) * ∑ j, w j ^ 2`) MM Update -/

/-- Closed-form MM update for the Elastic Net penalty `α * ∑ j, w j + (β / 2) * ∑ j, w j ^ 2`
(`otlm.tex`, Appendix A, lines 715–739):
`w_j = (ε x_j / β) W₀((β / (ε x_j)) exp (-(α / ε - mmLogStat(X, Z, y, j)) / x_j))`. -/
@[expose] noncomputable def wMMElasticNet [Fintype ι]
    (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (ε α β : ℝ) : μ → ℝ :=
  fun j ↦ (ε * colSum X j / β) *
    Real.lambertW ((β / (ε * colSum X j)) *
      Real.exp (-(α / ε - mmLogStat X Z y j) / colSum X j))

theorem wMMElasticNet_def [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (ε α β : ℝ) :
    wMMElasticNet X Z y ε α β =
      fun j ↦ (ε * colSum X j / β) *
        Real.lambertW ((β / (ε * colSum X j)) *
          Real.exp (-(α / ε - mmLogStat X Z y j) / colSum X j)) :=
  rfl

@[simp]
theorem wMMElasticNet_apply [Fintype ι] (X Z : Matrix ι μ ℝ) (y : ι → ℝ) (ε α β : ℝ) (j : μ) :
    wMMElasticNet X Z y ε α β j =
      (ε * colSum X j / β) *
        Real.lambertW ((β / (ε * colSum X j)) *
          Real.exp (-(α / ε - mmLogStat X Z y j) / colSum X j)) :=
  rfl

theorem wMMElasticNet_pos [Fintype ι] {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε β : ℝ}
    (hε : 0 < ε) (α : ℝ) (hβ : 0 < β) {j : μ} (hj : 0 < colSum X j) :
    0 < wMMElasticNet X Z y ε α β j := by
  rw [wMMElasticNet_apply]
  refine mul_pos (div_pos (mul_pos hε hj) hβ) (Real.lambertW_pos ?_)
  exact mul_pos (div_pos hβ (mul_pos hε hj)) (Real.exp_pos _)

private theorem wMMElasticNet_stat [Fintype ι] {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε β : ℝ}
    (hε : 0 < ε) (α : ℝ) (hβ : 0 < β) {j : μ} (hj : 0 < colSum X j) :
    ε * (colSum X j * Real.log (wMMElasticNet X Z y ε α β j) - mmLogStat X Z y j) +
      α + β * wMMElasticNet X Z y ε α β j = 0 := by
  have hpos := wMMElasticNet_pos (X := X) (Z := Z) (y := y) hε α hβ hj
  have hiff := Real.lambertW_exp_mul_eq_iff hβ (mul_pos hε hj) hpos
    (c := ε * mmLogStat X Z y j - α)
  have hdiv :
      (ε * mmLogStat X Z y j - α) / (ε * colSum X j) =
        -(α / ε - mmLogStat X Z y j) / colSum X j := by
    field_simp [hε.ne', hj.ne']
    ring
  have heq : wMMElasticNet X Z y ε α β j =
      (ε * colSum X j / β) *
        Real.lambertW ((β / (ε * colSum X j)) *
          Real.exp ((ε * mmLogStat X Z y j - α) / (ε * colSum X j))) := by
    rw [wMMElasticNet_apply, hdiv]
  have hlin := hiff.mpr heq
  linarith

/-- Global optimality of `wMMElasticNet` on the positive orthant for the Elastic-Net-penalized
decoupled majorizer (`0 ≤ α`, `0 < β`). -/
theorem isMinOn_decoupled_elasticNet [Fintype ι] [Fintype μ]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε α β : ℝ}
    (hε : 0 < ε) (_hα : 0 ≤ α) (hβ : 0 < β)
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hZ : ∀ i j, X i j ≠ 0 → 0 < Z i j) (hy : ∀ i, 0 < y i) :
    IsMinOn
      (fun w ↦ ε * decoupledKLSurrogate X Z y w + (α * ∑ j, w j + (β / 2) * ∑ j, w j ^ 2))
      {w | ∀ j, 0 < w j} (wMMElasticNet X Z y ε α β) :=
  (decoupled_quad_isMinOn_and_unique (p := α) (q := β) hε hβ.le
    hX hcol hZ hy (fun j ↦ wMMElasticNet_pos hε α hβ (hcol j))
    (fun j ↦ wMMElasticNet_stat hε α hβ (hcol j))).1

/-- Uniqueness of `wMMElasticNet` as global minimizer on the positive orthant (`0 ≤ α`, `0 < β`). -/
theorem eq_wMMElasticNet_of_le [Fintype ι] [Fintype μ]
    {X Z : Matrix ι μ ℝ} {y : ι → ℝ} {ε α β : ℝ}
    (hε : 0 < ε) (_hα : 0 ≤ α) (hβ : 0 < β)
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hZ : ∀ i j, X i j ≠ 0 → 0 < Z i j) (hy : ∀ i, 0 < y i)
    {w : μ → ℝ} (hw : ∀ j, 0 < w j)
    (hle : ε * decoupledKLSurrogate X Z y w + (α * ∑ j, w j + (β / 2) * ∑ j, w j ^ 2) ≤
      ε * decoupledKLSurrogate X Z y (wMMElasticNet X Z y ε α β) +
        (α * ∑ j, wMMElasticNet X Z y ε α β j +
          (β / 2) * ∑ j, wMMElasticNet X Z y ε α β j ^ 2)) :
    w = wMMElasticNet X Z y ε α β :=
  (decoupled_quad_isMinOn_and_unique (p := α) (q := β) hε hβ.le
    hX hcol hZ hy (fun j ↦ wMMElasticNet_pos hε α hβ (hcol j))
    (fun j ↦ wMMElasticNet_stat hε α hβ (hcol j))).2 w hw hle

/-- Global optimality of `wMMElasticNet` for `spanProxMajorizer` with Elastic Net penalty. -/
theorem isMinOn_spanProxMajorizer_elasticNet [Fintype ι] [Fintype μ]
    {X : Matrix ι μ ℝ} {y : ι → ℝ} {ε α β : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hβ : 0 < β) {w' : μ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hcol : ∀ j, 0 < colSum X j)
    (hw' : ∀ j, 0 < w' j) (hXw' : ∀ i, 0 < (X *ᵥ w') i) (hy : ∀ i, 0 < y i) :
    IsMinOn
      (fun w ↦ spanProxMajorizer X (fun u ↦ α * ∑ j, u j + (β / 2) * ∑ j, u j ^ 2) ε 1 y w w')
      {w | ∀ j, 0 < w j} (wMMElasticNet X (mmAuxWeights X w') y ε α β) := by
  have hZ : ∀ i j, X i j ≠ 0 → 0 < mmAuxWeights X w' i j := fun i j hx ↦
    div_pos (mul_pos (lt_of_le_of_ne (hX i j) (Ne.symm hx)) (hw' j)) (hXw' i)
  have h := isMinOn_decoupled_elasticNet hε hα hβ hX hcol hZ hy
  intro w hw
  have hle := h hw
  simp only [spanProxMajorizer, one_mul]
  exact hle

end ClosedFormUpdates

end Papers.arxiv_2504_04609
