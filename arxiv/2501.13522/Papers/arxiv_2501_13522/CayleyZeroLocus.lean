module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grebík, Christian Ikenmeyer,
   and Oleg Pikhurko, "Fractional divisibility of spheres with partially generic sets of
   rotations", arXiv:2501.13522v2, https://arxiv.org/abs/2501.13522v2 (also published in
   Fundamenta Mathematicae, 2026, https://doi.org/10.4064/fm250401-28-4). Original paper
   copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/
public import PaperLib.Geometry.Euclidean.CayleyTransform
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal

import PaperLib.Geometry.RealAlgebraic.LebesgueZero
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Meagerness and Haar Nullity of Proper Polynomial Zero Loci on $\mathrm{SO}(d)^\ell$

This module formalizes the geometric-measure-theoretic argument in Section 3 (Proof of Theorem 1.2)
of Grebík, Ikenmeyer, and Pikhurko (`arXiv:2501.13522v2`), proving that any multivariate real
polynomial in the matrix entries of an $\ell$-tuple $(\gamma_1, \dots, \gamma_\ell) \in
\mathrm{SO}(d)^\ell$ that does not vanish identically cuts out a closed, nowhere dense (hence
meager) subset of zero product Haar measure.

Rather than invoking external real-algebraic triangulation or differential-form Haar integration
theorems, we give an unconditional proof via translated orthogonal Cayley charts and the
$m$-dimensional Euclidean Hausdorff measure ($m = \ell \binom{d}{2}$) restricted to the Frobenius
embedding of $\mathrm{SO}(d)^\ell$.

## Main declarations

* `Papers.arxiv_2501_13522.soTupleEval`, `Papers.arxiv_2501_13522.soTupleEval_def`,
  `Papers.arxiv_2501_13522.continuous_soTupleEval`,
  `Papers.arxiv_2501_13522.isClosed_soTupleEval_eq_zero`: evaluation of a polynomial
  `P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ` on `Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ`
  and closedness of its zero locus.
* `Papers.arxiv_2501_13522.SkewCoord`, `Papers.arxiv_2501_13522.cayleyChartDomain`,
  `Papers.arxiv_2501_13522.isOpen_cayleyChartDomain`,
  `Papers.arxiv_2501_13522.self_mem_cayleyChartDomain`,
  `Papers.arxiv_2501_13522.cayleyChart`, `Papers.arxiv_2501_13522.cayleyChartHomeomorph`:
  translated Cayley charts around any basepoint
  `g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ`, providing homeomorphisms from
  `Fin ℓ × SkewCoord d → ℝ` onto open neighborhoods covering $\mathrm{SO}(d)^\ell$.
* `Papers.arxiv_2501_13522.cayleyDenomPoly`,
  `Papers.arxiv_2501_13522.eval_cayleyDenomPoly`,
  `Papers.arxiv_2501_13522.eval_cayleyDenomPoly_ne_zero`,
  `Papers.arxiv_2501_13522.cayleyPullbackPoly`,
  `Papers.arxiv_2501_13522.eval_cayleyPullbackPoly`,
  `Papers.arxiv_2501_13522.soTupleEval_cayleyChart_eq_zero_iff`: explicit denominator-cleared
  polynomial pullback along `cayleyChart g₀`.
* `Papers.arxiv_2501_13522.isNowhereDense_soTupleEval_eq_zero`,
  `Papers.arxiv_2501_13522.isMeagre_soTupleEval_eq_zero`,
  `Papers.arxiv_2501_13522.cayleyPullbackPoly_ne_zero`: nowhere density and meagerness of
  proper polynomial zero loci on $\mathrm{SO}(d)^\ell$ via path-connectedness of $\mathrm{SO}(d)$.
* `Papers.arxiv_2501_13522.measure_pi_haarProbMeasure_soTupleEval_eq_zero`,
  `Papers.arxiv_2501_13522.isMeagre_and_haar_null_soTupleEval_eq_zero`: product Haar nullity
  and combined meagerness/nullity of proper polynomial zero loci on $\mathrm{SO}(d)^\ell$, together
  with concrete $d = 3$, $\ell = 1$ coordinate witnesses
  (`Papers.arxiv_2501_13522.isMeagre_and_haar_null_entry_zero_fin_three`,
  `Papers.arxiv_2501_13522.nonempty_entry_zero_fin_three`).

## Source correspondence

* Section 3, proof of Theorem 1.2 (establishing that the closed polynomial zero set
  $Z_n \subsetneq \mathrm{SO}(d)^\ell$ is both Haar-null and meager):
  - Measurability/closedness of $Z_n$: `continuous_soTupleEval`, `isClosed_soTupleEval_eq_zero`.
  - Dimension $m = \binom{d}{2}\ell$ local coordinates and algebraic non-vanishing on charts:
    `SkewCoord`, `cayleyChartDomain`, `cayleyChart`, `cayleyChartHomeomorph`, `cayleyPullbackPoly`,
    `soTupleEval_cayleyChart_eq_zero_iff`, `cayleyPullbackPoly_ne_zero`.
  - Haar nullity of $Z_n$: `measure_pi_haarProbMeasure_soTupleEval_eq_zero`.
  - Meagerness of $Z_n$: `isNowhereDense_soTupleEval_eq_zero`, `isMeagre_soTupleEval_eq_zero`,
    `isMeagre_and_haar_null_soTupleEval_eq_zero`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix NNReal
open MeasureTheory Metric Set

namespace Papers.arxiv_2501_13522

open Matrix.SpecialOrthogonalGroup

/-! ### 1. Polynomial Evaluation on Tuples in $\mathrm{SO}(d)^\ell$ -/

section PolynomialEval

/-- Evaluates a multivariate polynomial `P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ` at the matrix
entries `(j, r, c) ↦ (γ j) r c` of `γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ`. -/
def soTupleEval {d ℓ : ℕ} (P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ)
    (γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) : ℝ :=
  MvPolynomial.eval (fun p ↦ (γ p.1 : Matrix (Fin d) (Fin d) ℝ) p.2.1 p.2.2) P

/-- Definitional unfolding of `soTupleEval`. -/
theorem soTupleEval_def {d ℓ : ℕ} (P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ)
    (γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    soTupleEval P γ =
      MvPolynomial.eval (fun p ↦ (γ p.1 : Matrix (Fin d) (Fin d) ℝ) p.2.1 p.2.2) P :=
  rfl

@[simp]
theorem soTupleEval_X {d ℓ : ℕ} (p : Fin ℓ × Fin d × Fin d)
    (γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    soTupleEval (MvPolynomial.X p) γ = (γ p.1 : Matrix (Fin d) (Fin d) ℝ) p.2.1 p.2.2 := by
  simp [soTupleEval]

/-- Polynomial evaluation `γ ↦ soTupleEval P γ` is continuous on $\mathrm{SO}(d)^\ell$. -/
@[continuity, fun_prop]
theorem continuous_soTupleEval {d ℓ : ℕ} (P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ) :
    Continuous (soTupleEval P) := by
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun p ↦ ?_)
  exact ((continuous_subtype_val.comp (continuous_apply p.1)).matrix_elem p.2.1 p.2.2)

/-- For any polynomial `P`, the zero locus `{γ | soTupleEval P γ = 0}` is closed in
$\mathrm{SO}(d)^\ell$. -/
theorem isClosed_soTupleEval_eq_zero {d ℓ : ℕ} (P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ) :
    IsClosed {γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ | soTupleEval P γ = 0} :=
  isClosed_singleton.preimage (continuous_soTupleEval P)

end PolynomialEval

/-! ### 2. Translated Cayley Charts on $\mathrm{SO}(d)^\ell$ -/

section CayleyCharts

/-- Strict upper-triangular index pairs `(r, c)` with `r < c` in `Fin d × Fin d`, parametrizing the
$\binom{d}{2}$ coordinates of $\mathfrak{so}(d)$. -/
abbrev SkewCoord (d : ℕ) : Type :=
  {p : Fin d × Fin d // p.1 < p.2}

private lemma card_skewCoord (d : ℕ) : Fintype.card (SkewCoord d) = d.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- The open Cayley chart domain around `g₀ ∈ SO(d)^ℓ`, consisting of tuples `γ` such that
`1 + (g₀ j)⁻¹ * γ j` is invertible in `Matrix (Fin d) (Fin d) ℝ` for every `j : Fin ℓ`. -/
def cayleyChartDomain {d ℓ : ℕ} (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Set (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  {γ | ∀ j : Fin ℓ, IsUnit (1 + (((g₀ j)⁻¹ * γ j :
    Matrix.specialOrthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))}

@[simp]
theorem mem_cayleyChartDomain_iff {d ℓ : ℕ}
    {g₀ γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ} :
    γ ∈ cayleyChartDomain g₀ ↔ ∀ j : Fin ℓ, IsUnit (1 + (((g₀ j)⁻¹ * γ j :
      Matrix.specialOrthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) := Iff.rfl

/-- The Cayley chart domain `cayleyChartDomain g₀` is open in $\mathrm{SO}(d)^\ell$. -/
theorem isOpen_cayleyChartDomain {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    IsOpen (cayleyChartDomain g₀) := by
  have heq : cayleyChartDomain g₀ =
      ⋂ j : Fin ℓ, {γ | (1 + (((g₀ j)⁻¹ * γ j :
        Matrix.specialOrthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0} := by
    ext γ
    simp only [cayleyChartDomain, Set.mem_ofPred_eq, Set.mem_iInter,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage ?_
  have hmul : Continuous fun γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ ↦
      (1 : Matrix (Fin d) (Fin d) ℝ) + (((g₀ j)⁻¹ * γ j :
        Matrix.specialOrthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
    fun_prop
  exact hmul.matrix_det

/-- Every basepoint `g₀` belongs to its own Cayley chart domain `cayleyChartDomain g₀`. -/
theorem self_mem_cayleyChartDomain {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    g₀ ∈ cayleyChartDomain g₀ := fun j ↦ by
  rw [inv_mul_cancel, OneMemClass.coe_one]
  simpa only [Matrix.orthCayley_zero] using Matrix.isUnit_one_add_orthCayley
    (Matrix.isUnit_one_add_of_mem_skewAdjoint (zero_mem (skewAdjoint (Matrix (Fin d) (Fin d) ℝ))))

/-- Translated Cayley parametrization `(Fin ℓ × SkewCoord d → ℝ) → (Fin ℓ → SO(d))` centered at
`g₀`, sending `v` in coordinate `j` to `g₀ j * Cay(ofStrictUpper (v (j, ·)))`. -/
def cayleyChart {d ℓ : ℕ} (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (v : Fin ℓ × SkewCoord d → ℝ) : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  fun j ↦ g₀ j * (Matrix.orthCayleyEquiv (Fin d)
    ((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm (fun p ↦ v (j, p)))).1

/-- Definitional formula for `cayleyChart`. -/
theorem cayleyChart_def {d ℓ : ℕ} (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (v : Fin ℓ × SkewCoord d → ℝ) :
    cayleyChart g₀ v = fun j ↦ g₀ j * (Matrix.orthCayleyEquiv (Fin d)
      ((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm (fun p ↦ v (j, p)))).1 := rfl

@[simp]
theorem cayleyChart_zero {d ℓ : ℕ} (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    cayleyChart g₀ 0 = g₀ := by
  funext j; apply Subtype.ext
  change (g₀ j : Matrix (Fin d) (Fin d) ℝ) *
    Matrix.orthCayley (((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm 0 :
      skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) = g₀ j
  rw [map_zero, ZeroMemClass.coe_zero, Matrix.orthCayley_zero, Matrix.mul_one]

/-- Every value of `cayleyChart g₀` lies in `cayleyChartDomain g₀`. -/
theorem cayleyChart_mem_cayleyChartDomain {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) (v : Fin ℓ × SkewCoord d → ℝ) :
    cayleyChart g₀ v ∈ cayleyChartDomain g₀ := fun j ↦ by
  dsimp only [cayleyChart]; rw [inv_mul_cancel_left]
  exact (Matrix.orthCayleyEquiv (Fin d)
    ((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm (fun p ↦ v (j, p)))).2

private lemma continuousOn_orthCayley {d : ℕ} :
    ContinuousOn (Matrix.orthCayley (n := Fin d))
      {M : Matrix (Fin d) (Fin d) ℝ | (1 + M).det ≠ 0} := by
  have heq : Set.EqOn (Matrix.orthCayley (n := Fin d))
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        (1 - M) * (((1 + M).det)⁻¹ • (1 + M).adjugate))
      {M | (1 + M).det ≠ 0} := fun M _ ↦ by
    rw [Matrix.orthCayley_def, Matrix.inv_def, Ring.inverse_eq_inv']
  refine ContinuousOn.congr ?_ heq
  have hdet : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ (1 + M).det :=
    (continuous_const.add continuous_id).matrix_det
  have hadj : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ (1 + M).adjugate :=
    (continuous_const.add continuous_id).matrix_adjugate
  exact (continuousOn_const.sub continuousOn_id).mul
    ((hdet.continuousOn.inv₀ fun _ hM ↦ hM).smul hadj.continuousOn)

/-- `cayleyChart g₀` defines a homeomorphism from `Fin ℓ × SkewCoord d → ℝ` onto the open
neighborhood `cayleyChartDomain g₀` in $\mathrm{SO}(d)^\ell$. -/
def cayleyChartHomeomorph {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (Fin ℓ × SkewCoord d → ℝ) ≃ₜ cayleyChartDomain g₀ where
  toFun v := ⟨cayleyChart g₀ v, cayleyChart_mem_cayleyChartDomain g₀ v⟩
  invFun γ := fun q ↦
    Matrix.skewStrictUpperLinearEquiv (Fin d)
      ((Matrix.orthCayleyEquiv (Fin d)).symm ⟨(g₀ q.1)⁻¹ * γ.1 q.1, γ.2 q.1⟩) q.2
  left_inv v := by
    funext ⟨j, p⟩
    dsimp only
    have hmul : (⟨(g₀ j)⁻¹ * cayleyChart g₀ v j,
        cayleyChart_mem_cayleyChartDomain g₀ v j⟩ :
        {Q : Matrix.specialOrthogonalGroup (Fin d) ℝ //
          IsUnit (1 + (Q : Matrix (Fin d) (Fin d) ℝ))}) =
        Matrix.orthCayleyEquiv (Fin d)
          ((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm (fun q ↦ v (j, q))) := by
      apply Subtype.ext
      dsimp only [cayleyChart]
      exact inv_mul_cancel_left (g₀ j) _
    rw [hmul, Equiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  right_inv γ := by
    apply Subtype.ext
    funext j
    dsimp only [cayleyChart]
    have hsym : ((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm fun p ↦
        (Matrix.skewStrictUpperLinearEquiv (Fin d))
          ((Matrix.orthCayleyEquiv (Fin d)).symm ⟨(g₀ j)⁻¹ * γ.1 j, γ.2 j⟩) p) =
        (Matrix.orthCayleyEquiv (Fin d)).symm ⟨(g₀ j)⁻¹ * γ.1 j, γ.2 j⟩ :=
      LinearEquiv.symm_apply_apply _ _
    rw [hsym, Equiv.apply_symm_apply]
    exact mul_inv_cancel_left (g₀ j) (γ.1 j)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    refine continuous_const.mul (Continuous.subtype_mk ?_ _)
    have hA : Continuous fun v : Fin ℓ × SkewCoord d → ℝ ↦
        (((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm (fun p ↦ v (j, p)) :
          skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) := by
      simp_rw [Matrix.skewStrictUpperLinearEquiv_symm_apply]
      refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
      simp_rw [Matrix.ofStrictUpper_apply]
      by_cases h₁ : r < c
      · simp only [h₁, ↓reduceDIte]
        exact continuous_apply (i := (j, (⟨(r, c), h₁⟩ : SkewCoord d)))
      · by_cases h₂ : c < r
        · simp only [h₁, h₂, ↓reduceDIte]
          exact (continuous_apply (i := (j, (⟨(c, r), h₂⟩ : SkewCoord d)))).neg
        · simp only [h₁, h₂, ↓reduceDIte]
          exact continuous_const
    exact continuousOn_orthCayley.comp_continuous hA fun v ↦
      Matrix.det_one_add_ne_zero_of_mem_skewAdjoint
        ((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm (fun p ↦ v (j, p))).2
  continuous_invFun := by
    refine continuous_pi fun ⟨j, p⟩ ↦ ?_
    simp only [Matrix.skewStrictUpperLinearEquiv_apply, Matrix.orthCayleyEquiv_symm_apply,
      Matrix.orthCayleyInv_eq_orthCayley]
    have hγj : Continuous fun γ : cayleyChartDomain g₀ ↦ (g₀ j)⁻¹ * γ.1 j :=
      continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
    have hQ : Continuous fun γ : cayleyChartDomain g₀ ↦
        (((g₀ j)⁻¹ * γ.1 j : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ) :=
      continuous_subtype_val.comp hγj
    have hcay : Continuous fun γ : cayleyChartDomain g₀ ↦
        Matrix.orthCayley (((g₀ j)⁻¹ * γ.1 j : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ) :=
      continuousOn_orthCayley.comp_continuous hQ fun γ ↦
        ((Matrix.isUnit_iff_isUnit_det _).mp (γ.2 j)).ne_zero
    exact hcay.matrix_elem p.1.1 p.1.2

@[simp]
theorem coe_cayleyChartHomeomorph_apply {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) (v : Fin ℓ × SkewCoord d → ℝ) :
    (cayleyChartHomeomorph g₀ v : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) =
      cayleyChart g₀ v := rfl

/-- The image of `cayleyChart g₀` is precisely `cayleyChartDomain g₀`. -/
theorem range_cayleyChart {d ℓ : ℕ} (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Set.range (cayleyChart g₀) = cayleyChartDomain g₀ := by
  ext γ
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ cayleyChart_mem_cayleyChartDomain g₀ v, fun hγ ↦ ?_⟩
  exact ⟨(cayleyChartHomeomorph g₀).symm ⟨γ, hγ⟩,
    congrArg Subtype.val ((cayleyChartHomeomorph g₀).apply_symm_apply ⟨γ, hγ⟩)⟩

/-- Continuity of the translated Cayley chart `cayleyChart g₀`. -/
@[continuity, fun_prop]
theorem continuous_cayleyChart {d ℓ : ℕ} (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Continuous (cayleyChart g₀) :=
  continuous_subtype_val.comp (cayleyChartHomeomorph g₀).continuous

end CayleyCharts

/-! ### 3. Denominator-Cleared Polynomial Pullback on Cayley Charts -/

section PolynomialPullback

/-- Generic `d × d` skew-symmetric matrix over `MvPolynomial (Fin ℓ × SkewCoord d) ℝ` for the `j`-th
factor of $\mathrm{SO}(d)^\ell$. -/
def skewVarMatrix {d ℓ : ℕ} (j : Fin ℓ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin ℓ × SkewCoord d) ℝ) :=
  Matrix.ofStrictUpper fun p ↦ MvPolynomial.X (j, p)

/-- Definitional formula for `skewVarMatrix`. -/
theorem skewVarMatrix_def {d ℓ : ℕ} (j : Fin ℓ) :
    skewVarMatrix (d := d) j = Matrix.ofStrictUpper fun p ↦ MvPolynomial.X (j, p) := rfl

/-- Determinant polynomial $\det(1 + A_j)$ of the `j`-th generic skew-symmetric matrix. -/
def cayleyDenomPoly {d ℓ : ℕ} (j : Fin ℓ) :
    MvPolynomial (Fin ℓ × SkewCoord d) ℝ :=
  (1 + skewVarMatrix (d := d) j).det

/-- Definitional formula for `cayleyDenomPoly`. -/
theorem cayleyDenomPoly_def {d ℓ : ℕ} (j : Fin ℓ) :
    cayleyDenomPoly (d := d) j = (1 + skewVarMatrix (d := d) j).det := rfl

/-- Polynomial numerator matrix $g_{0,j} (1 - A_j) \mathrm{adj}(1 + A_j)$ of the `j`-th Cayley chart
factor. -/
def cayleyNumerMatrix {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) (j : Fin ℓ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin ℓ × SkewCoord d) ℝ) :=
  (g₀ j : Matrix (Fin d) (Fin d) ℝ).map MvPolynomial.C *
    (1 - skewVarMatrix j) * (1 + skewVarMatrix j).adjugate

/-- Definitional formula for `cayleyNumerMatrix`. -/
theorem cayleyNumerMatrix_def {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) (j : Fin ℓ) :
    cayleyNumerMatrix g₀ j =
      (g₀ j : Matrix (Fin d) (Fin d) ℝ).map MvPolynomial.C *
        (1 - skewVarMatrix j) * (1 + skewVarMatrix j).adjugate := rfl

private lemma eval_skewVarMatrix {d ℓ : ℕ} (v : Fin ℓ × SkewCoord d → ℝ) (j : Fin ℓ) :
    (MvPolynomial.eval v).mapMatrix (skewVarMatrix j) =
      Matrix.ofStrictUpper (fun p ↦ v (j, p)) := by
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, skewVarMatrix_def,
    Matrix.ofStrictUpper_apply]
  split_ifs <;> simp

/-- Evaluating `cayleyDenomPoly j` at `v` yields $\det(1 + A_j(v))$. -/
theorem eval_cayleyDenomPoly {d ℓ : ℕ} (v : Fin ℓ × SkewCoord d → ℝ) (j : Fin ℓ) :
    MvPolynomial.eval v (cayleyDenomPoly (d := d) j) =
      (1 + Matrix.ofStrictUpper (fun p ↦ v (j, p))).det := by
  rw [cayleyDenomPoly_def, RingHom.map_det, map_add, map_one, eval_skewVarMatrix]

/-- `cayleyDenomPoly j` evaluates to a nonzero scalar at every `v : Fin ℓ × SkewCoord d → ℝ`. -/
theorem eval_cayleyDenomPoly_ne_zero {d ℓ : ℕ} (v : Fin ℓ × SkewCoord d → ℝ) (j : Fin ℓ) :
    MvPolynomial.eval v (cayleyDenomPoly (d := d) j) ≠ 0 := by
  rw [eval_cayleyDenomPoly]
  exact Matrix.det_one_add_ne_zero_of_mem_skewAdjoint
    (Matrix.mem_skewAdjoint_matrix_iff.mpr (Matrix.transpose_ofStrictUpper _))

private lemma cayleyChart_entry_eq {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (v : Fin ℓ × SkewCoord d → ℝ) (j : Fin ℓ) (r c : Fin d) :
    (cayleyChart g₀ v j : Matrix (Fin d) (Fin d) ℝ) r c =
      (MvPolynomial.eval v (cayleyDenomPoly j))⁻¹ *
        MvPolynomial.eval v (cayleyNumerMatrix g₀ j r c) := by
  let A := Matrix.ofStrictUpper (fun p : SkewCoord d ↦ v (j, p))
  have hmap_g : (MvPolynomial.eval v).mapMatrix
      ((g₀ j : Matrix (Fin d) (Fin d) ℝ).map MvPolynomial.C) =
      (g₀ j : Matrix (Fin d) (Fin d) ℝ) := by
    ext a b
    simp
  have hmap_N : (MvPolynomial.eval v).mapMatrix (cayleyNumerMatrix g₀ j) =
      (g₀ j : Matrix (Fin d) (Fin d) ℝ) * (1 - A) * (1 + A).adjugate := by
    rw [cayleyNumerMatrix_def, map_mul, map_mul, hmap_g, map_sub, map_one,
      RingHom.map_adjugate, map_add, map_one, eval_skewVarMatrix]
  have hchart : (cayleyChart g₀ v j : Matrix (Fin d) (Fin d) ℝ) =
      ((1 + A).det)⁻¹ • ((g₀ j : Matrix (Fin d) (Fin d) ℝ) * (1 - A) * (1 + A).adjugate) := by
    change (g₀ j : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.orthCayley (((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm (fun p ↦ v (j, p)) :
        skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) = _
    rw [Matrix.skewStrictUpperLinearEquiv_symm_apply, Matrix.orthCayley_def, Matrix.inv_def,
      Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [eval_cayleyDenomPoly, hchart, Matrix.smul_apply, smul_eq_mul]
  congr 2
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply] using
    congrFun (congrFun hmap_N.symm r) c

/-- Total degree of a monomial `s` in the indeterminates belonging to the `j`-th matrix factor. -/
def coordDeg {d ℓ : ℕ}
    (s : (Fin ℓ × Fin d × Fin d) →₀ ℕ) (j : Fin ℓ) : ℕ :=
  ∑ p : Fin ℓ × Fin d × Fin d, if p.1 = j then s p else 0

/-- Definitional formula for `coordDeg`. -/
theorem coordDeg_def {d ℓ : ℕ}
    (s : (Fin ℓ × Fin d × Fin d) →₀ ℕ) (j : Fin ℓ) :
    coordDeg s j = ∑ p : Fin ℓ × Fin d × Fin d, if p.1 = j then s p else 0 := rfl

private lemma coordDeg_le_totalDegree {d ℓ : ℕ}
    {P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ}
    {s : (Fin ℓ × Fin d × Fin d) →₀ ℕ} (hs : s ∈ P.support) (j : Fin ℓ) :
    coordDeg s j ≤ P.totalDegree := by
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  rw [coordDeg_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs <;> omega

/-- Explicit denominator-cleared polynomial pullback of `P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ`
along `cayleyChart g₀`, obtained by multiplying each monomial of `P` by
`∏ j, det(1 + A_j)^(P.totalDegree - deg_j(s))`. -/
def cayleyPullbackPoly {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ) :
    MvPolynomial (Fin ℓ × SkewCoord d) ℝ :=
  ∑ s ∈ P.support,
    MvPolynomial.C (P.coeff s) *
      (∏ j : Fin ℓ, cayleyDenomPoly j ^ (P.totalDegree - coordDeg s j)) *
      ∏ p : Fin ℓ × Fin d × Fin d, (cayleyNumerMatrix g₀ p.1 p.2.1 p.2.2) ^ s p

/-- Definitional formula for `cayleyPullbackPoly`. -/
theorem cayleyPullbackPoly_def {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ) :
    cayleyPullbackPoly g₀ P =
      ∑ s ∈ P.support,
        MvPolynomial.C (P.coeff s) *
          (∏ j : Fin ℓ, cayleyDenomPoly j ^ (P.totalDegree - coordDeg s j)) *
          ∏ p : Fin ℓ × Fin d × Fin d, (cayleyNumerMatrix g₀ p.1 p.2.1 p.2.2) ^ s p := rfl

/-- Evaluating `cayleyPullbackPoly g₀ P` at `v` equals `soTupleEval P (cayleyChart g₀ v)` scaled by
the strictly nonzero product `∏ j, det(1 + A_j)^P.totalDegree`. -/
theorem eval_cayleyPullbackPoly {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ) (v : Fin ℓ × SkewCoord d → ℝ) :
    MvPolynomial.eval v (cayleyPullbackPoly g₀ P) =
      (∏ j : Fin ℓ, MvPolynomial.eval v (cayleyDenomPoly j) ^ P.totalDegree) *
        soTupleEval P (cayleyChart g₀ v) := by
  classical
  rw [cayleyPullbackPoly, map_sum, soTupleEval, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow]
  have hprod_s :
      (∏ p : Fin ℓ × Fin d × Fin d,
          (cayleyChart g₀ v p.1 : Matrix (Fin d) (Fin d) ℝ) p.2.1 p.2.2 ^ s p) =
        (∏ j : Fin ℓ, (MvPolynomial.eval v (cayleyDenomPoly j))⁻¹ ^ coordDeg s j) *
          ∏ p : Fin ℓ × Fin d × Fin d,
            MvPolynomial.eval v (cayleyNumerMatrix g₀ p.1 p.2.1 p.2.2) ^ s p := by
    simp_rw [cayleyChart_entry_eq, mul_pow, Finset.prod_mul_distrib]
    congr 1
    have h1 : (∏ p : Fin ℓ × Fin d × Fin d, (MvPolynomial.eval v (cayleyDenomPoly p.1))⁻¹ ^ s p) =
        ∏ p : Fin ℓ × Fin d × Fin d, ∏ j : Fin ℓ,
          (MvPolynomial.eval v (cayleyDenomPoly j))⁻¹ ^ (if p.1 = j then s p else 0) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Finset.prod_eq_single p.1]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum]; rfl
  have hcancel :
      (∏ j : Fin ℓ, MvPolynomial.eval v (cayleyDenomPoly j) ^ (P.totalDegree - coordDeg s j)) =
        (∏ j : Fin ℓ, MvPolynomial.eval v (cayleyDenomPoly j) ^ P.totalDegree) *
          (∏ j : Fin ℓ, (MvPolynomial.eval v (cayleyDenomPoly j))⁻¹ ^ coordDeg s j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hle := coordDeg_le_totalDegree hs j
    have hne := eval_cayleyDenomPoly_ne_zero v j
    calc MvPolynomial.eval v (cayleyDenomPoly j) ^ (P.totalDegree - coordDeg s j)
        = MvPolynomial.eval v (cayleyDenomPoly j) ^ (P.totalDegree - coordDeg s j) *
            (MvPolynomial.eval v (cayleyDenomPoly j) ^ coordDeg s j *
              (MvPolynomial.eval v (cayleyDenomPoly j))⁻¹ ^ coordDeg s j) := by
          rw [← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
      _ = MvPolynomial.eval v (cayleyDenomPoly j) ^ P.totalDegree *
            (MvPolynomial.eval v (cayleyDenomPoly j))⁻¹ ^ coordDeg s j := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [hprod_s, hcancel]; ring

/-- On any Cayley chart `cayleyChart g₀`, vanishing of `soTupleEval P` is equivalent to vanishing of
the multivariate polynomial `cayleyPullbackPoly g₀ P`. -/
theorem soTupleEval_cayleyChart_eq_zero_iff {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ)
    (v : Fin ℓ × SkewCoord d → ℝ) :
    soTupleEval P (cayleyChart g₀ v) = 0 ↔ MvPolynomial.eval v (cayleyPullbackPoly g₀ P) = 0 := by
  rw [eval_cayleyPullbackPoly]
  have hprod_ne : (∏ j : Fin ℓ, MvPolynomial.eval v (cayleyDenomPoly j) ^ P.totalDegree) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (eval_cayleyDenomPoly_ne_zero v j)
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hprod_ne⟩

end PolynomialPullback

/-! ### 4. Connectedness, Nowhere Density, and Meagerness of Proper Zero Loci -/

section Meagerness

/-- **Nowhere density of proper polynomial zero loci on $\mathrm{SO}(d)^\ell$**: if `P` does not
vanish identically on `Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ`, then its zero locus has
empty interior (and is closed, hence nowhere dense). -/
theorem isNowhereDense_soTupleEval_eq_zero {d ℓ : ℕ}
    {P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ}
    (hP : ∃ γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ, soTupleEval P γ ≠ 0) :
    IsNowhereDense
      {γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ | soTupleEval P γ = 0} := by
  let Z : Set (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) := {γ | soTupleEval P γ = 0}
  let W : Set (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) := interior Z
  rw [(isClosed_soTupleEval_eq_zero P).isNowhereDense_iff]
  change W = ∅
  have hcl : IsClosed W := by
    refine isClosed_of_closure_subset fun g₀ hg₀ ↦ ?_
    by_contra hg₀W
    have hv₀ : soTupleEval P (cayleyChart g₀ 0) ≠ 0 := by
      intro h0
      have hchart_sub : cayleyChartDomain g₀ ⊆ Z := by
        rintro γ hγ
        obtain ⟨v, rfl⟩ : ∃ v, cayleyChart g₀ v = γ := by
          rw [← Set.mem_range, range_cayleyChart]
          exact hγ
        by_contra hv_ne
        let U : Set (Fin ℓ × SkewCoord d → ℝ) := cayleyChart g₀ ⁻¹' W
        have hUo : IsOpen U := isOpen_interior.preimage (continuous_cayleyChart g₀)
        obtain ⟨y, hyD, hyW⟩ := mem_closure_iff.mp hg₀ (cayleyChartDomain g₀)
          (isOpen_cayleyChartDomain g₀) (self_mem_cayleyChartDomain g₀)
        obtain ⟨u, rfl⟩ : ∃ u, cayleyChart g₀ u = y := by
          rw [← Set.mem_range, range_cayleyChart]
          exact hyD
        have hUne : U.Nonempty := ⟨u, hyW⟩
        have hQne : ∃ w, MvPolynomial.eval w (cayleyPullbackPoly g₀ P) ≠ 0 :=
          ⟨v, mt (soTupleEval_cayleyChart_eq_zero_iff g₀ P v).mpr hv_ne⟩
        obtain ⟨x, hxU, hx_ne⟩ := MvPolynomial.nonempty_sdiff_setOf_eval_eq_zero hUo hUne hQne
        have hxZ : soTupleEval P (cayleyChart g₀ x) = 0 := interior_subset hxU
        exact hx_ne ((soTupleEval_cayleyChart_eq_zero_iff g₀ P x).mp hxZ)
      exact hg₀W (mem_interior.mpr ⟨cayleyChartDomain g₀, hchart_sub,
        isOpen_cayleyChartDomain g₀, self_mem_cayleyChartDomain g₀⟩)
    have hg₀Z : g₀ ∈ Z := closure_minimal interior_subset (isClosed_soTupleEval_eq_zero P) hg₀
    rw [cayleyChart_zero] at hv₀
    exact hv₀ hg₀Z
  have hclopen : IsClopen W := ⟨hcl, isOpen_interior⟩
  rcases isClopen_iff.mp hclopen with hW_emp | hW_univ
  · exact hW_emp
  · obtain ⟨γ₀, hγ₀⟩ := hP
    have hmem : γ₀ ∈ W := hW_univ ▸ Set.mem_univ γ₀
    exact (hγ₀ (interior_subset hmem)).elim

/-- **Meagerness of proper polynomial zero loci on $\mathrm{SO}(d)^\ell$**: if `P` takes a nonzero
value at some tuple in $\mathrm{SO}(d)^\ell$, then `{γ | soTupleEval P γ = 0}` is meager. -/
theorem isMeagre_soTupleEval_eq_zero {d ℓ : ℕ}
    {P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ}
    (hP : ∃ γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ, soTupleEval P γ ≠ 0) :
    IsMeagre {γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ | soTupleEval P γ = 0} :=
  (isNowhereDense_soTupleEval_eq_zero hP).isMeagre

/-- For every basepoint `g₀ ∈ SO(d)^ℓ`, if `P` does not vanish identically on $\mathrm{SO}(d)^\ell$,
then the Cayley pullback polynomial `cayleyPullbackPoly g₀ P` is nonzero. -/
theorem cayleyPullbackPoly_ne_zero {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ}
    (hP : ∃ γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ, soTupleEval P γ ≠ 0) :
    cayleyPullbackPoly g₀ P ≠ 0 := by
  intro hzero
  have hsub : cayleyChartDomain g₀ ⊆ {γ | soTupleEval P γ = 0} := by
    rintro γ hγ
    obtain ⟨v, rfl⟩ : ∃ v, cayleyChart g₀ v = γ := by
      rw [← Set.mem_range, range_cayleyChart]
      exact hγ
    rw [Set.mem_ofPred_eq, soTupleEval_cayleyChart_eq_zero_iff, hzero, map_zero]
  have hmem : g₀ ∈ interior {γ | soTupleEval P γ = 0} :=
    mem_interior.mpr ⟨cayleyChartDomain g₀, hsub,
      isOpen_cayleyChartDomain g₀, self_mem_cayleyChartDomain g₀⟩
  have hemp : interior {γ | soTupleEval P γ = 0} = ∅ := by
    simpa only [(isClosed_soTupleEval_eq_zero P).isNowhereDense_iff] using
      isNowhereDense_soTupleEval_eq_zero hP
  rw [hemp] at hmem
  exact hmem

end Meagerness

/-! ### 5. Product Haar Nullity via Frobenius Hausdorff Measure and $C^1$ Cayley Charts -/

section HaarNullity

private def frobEmbed {d ℓ : ℕ} (γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin ℓ × Fin d × Fin d) :=
  WithLp.toLp 2 fun p ↦ (γ p.1 : Matrix (Fin d) (Fin d) ℝ) p.2.1 p.2.2

private lemma isClosedEmbedding_frobEmbed {d ℓ : ℕ} :
    Topology.IsClosedEmbedding (frobEmbed (d := d) (ℓ := ℓ)) := by
  refine Continuous.isClosedEmbedding ?_ fun γ₁ γ₂ h ↦ ?_
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
      (continuous_subtype_val.comp (continuous_apply p.1)).matrix_elem p.2.1 p.2.2)
  · funext j; apply Subtype.ext; ext r c
    simpa [frobEmbed] using congrArg (fun v ↦ v.ofLp (j, r, c)) h

private def leftMulFrob {d ℓ : ℕ} (g : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin ℓ × Fin d × Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ℓ × Fin d × Fin d) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦
        ∑ k : Fin d, (g p.1 : Matrix (Fin d) (Fin d) ℝ) p.2.1 k * x.ofLp (p.1, k, p.2.2)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2; funext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        apply WithLp.ofLp_injective 2; funext p; simp [mul_left_comm, Finset.mul_sum] }
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    conv_rhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ x.ofLp (j, k, c)
    have hv := (toLinearIsometryEquiv (g j)).norm_map v
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq] at hv
    simpa [v, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct] using hv

private lemma leftMulFrob_frobEmbed {d ℓ : ℕ}
    (g γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    leftMulFrob g (frobEmbed γ) = frobEmbed (g * γ) := by
  apply WithLp.ofLp_injective 2; funext ⟨j, r, c⟩
  simp [leftMulFrob, frobEmbed, Matrix.mul_apply]

private def frobHaarMeasure (d ℓ : ℕ) :
    Measure (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  (μH[(ℓ * d.choose 2 : ℕ)].restrict (Set.range (frobEmbed (d := d) (ℓ := ℓ)))).comap frobEmbed

private lemma frobHaarMeasure_apply {d ℓ : ℕ}
    (s : Set (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)) :
    frobHaarMeasure d ℓ s = μH[(ℓ * d.choose 2 : ℕ)] (frobEmbed '' s) := by
  rw [frobHaarMeasure, isClosedEmbedding_frobEmbed.measurableEmbedding.comap_apply,
    Measure.restrict_apply' isClosedEmbedding_frobEmbed.isClosed_range.measurableSet,
    Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _)]

private instance instIsMulLeftInvariantFrobHaarMeasure (d ℓ : ℕ) :
    (frobHaarMeasure d ℓ).IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul g) hs, frobHaarMeasure_apply, frobHaarMeasure_apply]
    have hpre : (g * ·) ⁻¹' s = (g⁻¹ * ·) '' s := by ext x; simp
    have hcomp : (frobEmbed ∘ (g⁻¹ * ·)) = (leftMulFrob g⁻¹ ∘ frobEmbed) :=
      funext fun γ ↦ (leftMulFrob_frobEmbed g⁻¹ γ).symm
    rw [hpre, ← Set.image_comp, hcomp, Set.image_comp]
    exact (leftMulFrob g⁻¹).isometry.hausdorffMeasure_image (Or.inl (by positivity)) _

private lemma exists_lipschitzOnWith_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} {r : ℝ}
    (hf : ∀ x ∈ closedBall x₀ r, ContDiffAt ℝ 1 f x) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall x₀ r) := by
  have hconv : Convex ℝ (closedBall x₀ r) := convex_closedBall x₀ r
  have hcont : ContinuousOn (fun x ↦ fderiv ℝ f x) (closedBall x₀ r) :=
    fun x hx ↦ ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hcont
  refine ⟨Real.toNNReal C, hconv.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ (hf x hx).differentiableAt one_ne_zero) (fun x hx ↦ ?_)⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal', coe_nnNorm]
  exact (hC x hx).trans (le_max_left C 0)

private lemma contDiffAt_matrix_inv {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {n : WithTop ℕ∞} {M : E → Matrix ι ι ℝ} {x₀ : E}
    (hM : ∀ i j, ContDiff ℝ n fun x ↦ M x i j) (hdet : (M x₀).det ≠ 0) (r c : ι) :
    ContDiffAt ℝ n (fun x ↦ (M x)⁻¹ r c) x₀ := by
  have hdet_cd : ContDiff ℝ n fun x ↦ (M x).det := ContDiff.matrix_det hM
  have hadj_cd : ContDiff ℝ n fun x ↦ (M x).adjugate r c := by
    simp_rw [Matrix.adjugate_apply]
    refine ContDiff.matrix_det fun i j ↦ ?_
    by_cases hi : i = c
    · subst hi
      simp [contDiff_const]
    · simp only [Matrix.updateRow_ne hi]
      exact hM i j
  have heq : (fun x ↦ (M x)⁻¹ r c) =ᶠ[nhds x₀]
      fun x ↦ ((M x).det)⁻¹ * (M x).adjugate r c := by
    filter_upwards [hdet_cd.continuous.continuousAt.eventually_ne hdet] with x hx
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_of_isUnit hx.isUnit]
    simp
  exact ((hdet_cd.contDiffAt.inv hdet).mul hadj_cd.contDiffAt).congr_of_eventuallyEq heq

private def frobCayleyChart {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin ℓ × SkewCoord d)) :
    EuclideanSpace ℝ (Fin ℓ × Fin d × Fin d) :=
  frobEmbed (cayleyChart g₀ x.ofLp)

private lemma contDiffAt_frobCayleyChart {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin ℓ × SkewCoord d)) :
    ContDiffAt ℝ 1 (frobCayleyChart g₀) x₀ := by
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin ℓ × Fin d × Fin d ↦ ℝ)).symm.contDiff.contDiffAt.comp x₀ (contDiffAt_pi.mpr ?_)
  rintro ⟨j, r, c⟩
  let A : EuclideanSpace ℝ (Fin ℓ × SkewCoord d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x ↦ Matrix.ofStrictUpper (fun p ↦ x.ofLp (j, p))
  have hA : ∀ a b : Fin d, ContDiff ℝ 1 fun x ↦ A x a b := fun a b ↦ by
    simp_rw [A, Matrix.ofStrictUpper_apply]
    by_cases h₁ : a < b
    · simp only [h₁, ↓reduceDIte]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (j, (⟨(a, b), h₁⟩ : SkewCoord d))).contDiff
    · by_cases h₂ : b < a
      · simp only [h₁, h₂, ↓reduceDIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (j, (⟨(b, a), h₂⟩ : SkewCoord d))).contDiff.neg
      · simp only [h₁, h₂, ↓reduceDIte]
        exact contDiff_const
  have h1pA : ∀ a b : Fin d, ContDiff ℝ 1 fun x ↦ (1 + A x) a b := fun a b ↦
    contDiff_const.add (hA a b)
  have hdet : (1 + A x₀).det ≠ 0 :=
    Matrix.det_one_add_ne_zero_of_mem_skewAdjoint
      (Matrix.mem_skewAdjoint_matrix_iff.mpr (Matrix.transpose_ofStrictUpper _))
  have hinv : ∀ a b : Fin d, ContDiffAt ℝ 1 (fun x ↦ (1 + A x)⁻¹ a b) x₀ := fun a b ↦
    contDiffAt_matrix_inv h1pA hdet a b
  have hcay : ∀ a b : Fin d, ContDiffAt ℝ 1 (fun x ↦ Matrix.orthCayley (A x) a b) x₀ := fun a b ↦ by
    simp_rw [Matrix.orthCayley_def, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ ↦
      (contDiffAt_const.sub (hA a k).contDiffAt).mul (hinv k b)
  have hentry : (fun x : EuclideanSpace ℝ (Fin ℓ × SkewCoord d) ↦
        (frobCayleyChart g₀ x).ofLp (j, r, c)) =
      fun x ↦ ∑ k : Fin d, (g₀ j : Matrix (Fin d) (Fin d) ℝ) r k *
        Matrix.orthCayley (A x) k c := by
    funext x
    change ((g₀ j : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.orthCayley (((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm
        (fun p ↦ x.ofLp (j, p)) : skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ)) r c = _
    rw [Matrix.skewStrictUpperLinearEquiv_symm_apply, Matrix.mul_apply]
  change ContDiffAt ℝ 1 (fun x ↦ (frobCayleyChart g₀ x).ofLp (j, r, c)) x₀
  rw [hentry]
  exact ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul (hcay k c)

private lemma exists_lipschitzOnWith_frobCayleyChart {d ℓ : ℕ}
    (g₀ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (frobCayleyChart g₀) (closedBall 0 R) :=
  exists_lipschitzOnWith_of_contDiffAt fun x _ ↦ contDiffAt_frobCayleyChart g₀ x

private def frobCayleyInv {d ℓ : ℕ}
    (y : EuclideanSpace ℝ (Fin ℓ × Fin d × Fin d)) :
    EuclideanSpace ℝ (Fin ℓ × SkewCoord d) :=
  WithLp.toLp 2 fun q ↦
    Matrix.orthCayley (Matrix.of fun r c ↦ y.ofLp (q.1, r, c)) q.2.1.1 q.2.1.2

private lemma frobCayleyInv_frobCayleyChart_one {d ℓ : ℕ}
    (x : EuclideanSpace ℝ (Fin ℓ × SkewCoord d)) :
    frobCayleyInv (frobCayleyChart 1 x) = x := by
  apply WithLp.ofLp_injective 2
  funext ⟨j, p⟩
  let A := Matrix.ofStrictUpper (fun q : SkewCoord d ↦ x.ofLp (j, q))
  have hA : A ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.mem_skewAdjoint_matrix_iff.mpr (Matrix.transpose_ofStrictUpper _)
  have hmat : (Matrix.of fun r c ↦ (frobCayleyChart 1 x).ofLp (j, r, c)) =
      Matrix.orthCayley A := by
    ext r c
    change ((1 : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.orthCayley (((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm
        (fun q ↦ x.ofLp (j, q)) : skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ)) r c = _
    rw [Matrix.skewStrictUpperLinearEquiv_symm_apply, Matrix.one_mul]
  change Matrix.orthCayley (Matrix.of fun r c ↦ (frobCayleyChart 1 x).ofLp (j, r, c))
    p.1.1 p.1.2 = x.ofLp (j, p)
  rw [hmat, ← Matrix.orthCayleyInv_eq_orthCayley,
    Matrix.orthCayleyInv_orthCayley (Matrix.isUnit_one_add_of_mem_skewAdjoint hA)]
  exact Matrix.ofStrictUpper_apply_of_lt _ p

private lemma exists_closedBall_lipschitz_frobCayleyInv (d ℓ : ℕ) :
    ∃ r > (0 : ℝ), ∃ K : ℝ≥0,
      LipschitzOnWith K (frobCayleyInv (d := d) (ℓ := ℓ))
        (closedBall (frobEmbed 1) r) := by
  let M : Fin ℓ → EuclideanSpace ℝ (Fin ℓ × Fin d × Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun j y ↦ 1 + Matrix.of fun r c ↦ y.ofLp (j, r, c)
  have hM_cd : ∀ j r c, ContDiff ℝ 1 fun y ↦ M j y r c := fun j r c ↦
    contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (j, r, c)).contDiff
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin ℓ × Fin d × Fin d) |
      ∀ j : Fin ℓ, (M j y).det ≠ 0} := by
    have heq : {y | ∀ j : Fin ℓ, (M j y).det ≠ 0} =
        ⋂ j : Fin ℓ, {y | (M j y).det ≠ 0} := by
      ext y
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_ne.preimage (ContDiff.matrix_det (hM_cd j)).continuous
  have hmem1 : frobEmbed (1 : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) ∈
      {y | ∀ j : Fin ℓ, (M j y).det ≠ 0} := by
    intro j
    have hM1 : M j (frobEmbed 1) = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext r c
      simp only [M, frobEmbed, Pi.one_apply, OneMemClass.coe_one,
        Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hrc : r = c
      · subst hrc
        norm_num
      · simp [Matrix.one_apply_ne hrc]
    rw [hM1, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ two_ne_zero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (frobEmbed 1) hmem1
  have hr : 0 < ε / 2 := half_pos hε
  have hsub : closedBall (frobEmbed 1) (ε / 2) ⊆ {y | ∀ j : Fin ℓ, (M j y).det ≠ 0} :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨ε / 2, hr, exists_lipschitzOnWith_of_contDiffAt fun y hy ↦ ?_⟩
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin ℓ × SkewCoord d ↦ ℝ)).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr ?_)
  rintro ⟨j, p⟩
  have hdet_y : (M j y).det ≠ 0 := hsub hy j
  have hinv : ∀ a b : Fin d, ContDiffAt ℝ 1 (fun z ↦ (M j z)⁻¹ a b) y := fun a b ↦
    contDiffAt_matrix_inv (hM_cd j) hdet_y a b
  change ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin ℓ × Fin d × Fin d) ↦
    Matrix.orthCayley (Matrix.of fun r c ↦ z.ofLp (j, r, c)) p.1.1 p.1.2) y
  simp_rw [Matrix.orthCayley_def, Matrix.mul_apply]
  refine ContDiffAt.sum fun k _ ↦ ?_
  have hsub_entry : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin ℓ × Fin d × Fin d) ↦
      (1 - Matrix.of fun r c ↦ z.ofLp (j, r, c)) p.1.1 k) y :=
    contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (j, p.1.1, k)).contDiff.contDiffAt
  exact hsub_entry.mul (hinv k p.1.2)

private def cayleyUnitBall {d ℓ : ℕ}
    (g : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Set (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  cayleyChart g '' ((WithLp.ofLp (p := 2)) '' ball
    (0 : EuclideanSpace ℝ (Fin ℓ × SkewCoord d)) 1)

private lemma exists_finite_cayleyUnitBall_cover (d ℓ : ℕ) :
    ∃ t : Finset (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ),
      Set.univ ⊆ ⋃ g ∈ t, cayleyUnitBall g := by
  have hU_open : ∀ g : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ,
      IsOpen (cayleyUnitBall g) := fun g ↦ by
    have hb_open : IsOpen ((WithLp.ofLp (p := 2)) '' ball
        (0 : EuclideanSpace ℝ (Fin ℓ × SkewCoord d)) 1) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ℓ × SkewCoord d ↦ ℝ)).isOpenMap _ isOpen_ball
    have himg : cayleyUnitBall g = Subtype.val '' ((cayleyChartHomeomorph g) ''
        ((WithLp.ofLp (p := 2)) '' ball 0 1)) := by
      ext γ
      simp only [cayleyUnitBall, Set.mem_image, Subtype.exists]
      refine ⟨fun ⟨v, hv, hγ⟩ ↦ ⟨cayleyChart g v, cayleyChart_mem_cayleyChartDomain g v,
        ⟨v, hv, rfl⟩, hγ⟩, fun ⟨_, _, ⟨v, hv, h1⟩, h2⟩ ↦
          ⟨v, hv, (congrArg Subtype.val h1).trans h2⟩⟩
    rw [himg]
    exact (isOpen_cayleyChartDomain g).isOpenMap_subtype_val _
      ((cayleyChartHomeomorph g).isOpenMap _ hb_open)
  have hU_cov : Set.univ ⊆ ⋃ g, cayleyUnitBall (d := d) (ℓ := ℓ) g := fun g _ ↦
    Set.mem_iUnion.mpr ⟨g, 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩, cayleyChart_zero g⟩
  exact isCompact_univ.elim_finite_subcover cayleyUnitBall hU_open hU_cov

private lemma finrank_euclideanSpace_skewCoord (d ℓ : ℕ) :
    (ℓ * d.choose 2 : ℕ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin ℓ × SkewCoord d)) := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, card_skewCoord]

private lemma frobHaarMeasure_univ_lt_top (d ℓ : ℕ) :
    frobHaarMeasure d ℓ Set.univ < ⊤ := by
  obtain ⟨t, ht⟩ := exists_finite_cayleyUnitBall_cover d ℓ
  have hle : frobHaarMeasure d ℓ Set.univ ≤ ∑ g ∈ t, frobHaarMeasure d ℓ (cayleyUnitBall g) :=
    (measure_mono ht).trans (measure_biUnion_finset_le t cayleyUnitBall)
  refine lt_of_le_of_lt hle (ENNReal.sum_lt_top.mpr fun g _ ↦ ?_)
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_frobCayleyChart g 1
  have himg_sub : frobEmbed '' cayleyUnitBall g ⊆ frobCayleyChart g '' closedBall 0 1 := by
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, ball_subset_closedBall hx, rfl⟩
  rw [frobHaarMeasure_apply]
  refine lt_of_le_of_lt ((measure_mono himg_sub).trans
    (hK.hausdorffMeasure_image_le (Nat.cast_nonneg (ℓ * d.choose 2)))) ?_
  rw [ENNReal.rpow_natCast]
  refine ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ?_
  rw [finrank_euclideanSpace_skewCoord d ℓ]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin ℓ × SkewCoord d)) 1).measure_lt_top

private lemma frobHaarMeasure_univ_pos (d ℓ : ℕ) :
    0 < frobHaarMeasure d ℓ Set.univ := by
  obtain ⟨r, hr, K, hK⟩ := exists_closedBall_lipschitz_frobCayleyInv d ℓ
  have hcont : Continuous (frobCayleyChart (d := d) (ℓ := ℓ) 1) :=
    isClosedEmbedding_frobEmbed.continuous.comp
      ((continuous_cayleyChart 1).comp (PiLp.continuous_ofLp 2 _))
  have hf0 : frobCayleyChart (d := d) (ℓ := ℓ) 1 0 = frobEmbed 1 := by
    change frobEmbed (cayleyChart 1 0) = frobEmbed 1
    rw [cayleyChart_zero]
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.mp hcont.continuousAt r hr
  let B := ball (0 : EuclideanSpace ℝ (Fin ℓ × SkewCoord d)) δ
  have hB_img_sub : frobCayleyChart 1 '' B ⊆ closedBall (frobEmbed 1) r := by
    rintro _ ⟨x, hx, rfl⟩
    exact le_of_lt (by simpa [hf0] using hδ_sub hx)
  have hB_recover : B ⊆ frobCayleyInv '' (frobCayleyChart 1 '' B) := fun x hx ↦
    ⟨frobCayleyChart 1 x, ⟨x, hx, rfl⟩, frobCayleyInv_frobCayleyChart_one x⟩
  have hB_pos : 0 < μH[(ℓ * d.choose 2 : ℕ)] B := by
    rw [finrank_euclideanSpace_skewCoord d ℓ]
    exact isOpen_ball.measure_pos _ (nonempty_ball.mpr hδ)
  have hle : μH[(ℓ * d.choose 2 : ℕ)] B ≤
      (K : ℝ≥0∞) ^ ((ℓ * d.choose 2 : ℕ) : ℝ) *
        μH[(ℓ * d.choose 2 : ℕ)] (frobCayleyChart 1 '' B) :=
    (measure_mono hB_recover).trans
      ((hK.mono hB_img_sub).hausdorffMeasure_image_le (Nat.cast_nonneg (ℓ * d.choose 2)))
  have hchart_pos : 0 < μH[(ℓ * d.choose 2 : ℕ)] (frobCayleyChart 1 '' B) :=
    (ENNReal.mul_pos_iff.mp (lt_of_lt_of_le hB_pos hle)).2
  have hsub_univ : frobCayleyChart 1 '' B ⊆ frobEmbed '' Set.univ := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨cayleyChart 1 x.ofLp, Set.mem_univ _, rfl⟩
  rw [frobHaarMeasure_apply]
  exact lt_of_lt_of_le hchart_pos (measure_mono hsub_univ)

private lemma smul_frobHaarMeasure_eq_pi_haarProbMeasure (d ℓ : ℕ) :
    (frobHaarMeasure d ℓ Set.univ)⁻¹ • frobHaarMeasure d ℓ =
      Measure.pi (fun _ : Fin ℓ ↦ haarProbMeasure d) := by
  let ν := (frobHaarMeasure d ℓ Set.univ)⁻¹ • frobHaarMeasure d ℓ
  have hleft : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul g) hs, smul_apply, smul_apply,
      ← Measure.map_apply (measurable_const_mul g) hs, map_mul_left_eq_self]⟩
  refine @Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ _ _ _ _ _
    ν (Measure.pi (fun _ : Fin ℓ ↦ haarProbMeasure d)) hleft inferInstance inferInstance ?_
  rw [smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (frobHaarMeasure_univ_pos d ℓ).ne'
      (frobHaarMeasure_univ_lt_top d ℓ).ne,
    measure_univ]

private lemma hausdorffMeasure_eval_eq_zero {d ℓ : ℕ}
    {Q : MvPolynomial (Fin ℓ × SkewCoord d) ℝ} (hQ : Q ≠ 0) :
    μH[(ℓ * d.choose 2 : ℕ)]
      {x : EuclideanSpace ℝ (Fin ℓ × SkewCoord d) | MvPolynomial.eval x.ofLp Q = 0} = 0 := by
  have hvol : volume {v : Fin ℓ × SkewCoord d → ℝ | MvPolynomial.eval v Q = 0} = 0 :=
    MvPolynomial.volume_setOf_eval_eq_zero hQ
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ℓ × SkewCoord d ↦ ℝ)
  have hqmp := L.toContinuousAddEquiv.quasiMeasurePreserving_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin ℓ × SkewCoord d)))
    (volume : Measure (Fin ℓ × SkewCoord d → ℝ))
  have hzero : (volume : Measure (EuclideanSpace ℝ (Fin ℓ × SkewCoord d)))
      {x : EuclideanSpace ℝ (Fin ℓ × SkewCoord d) | MvPolynomial.eval x.ofLp Q = 0} = 0 :=
    hqmp.preimage_null hvol
  rw [finrank_euclideanSpace_skewCoord d ℓ]
  exact Measure.absolutelyContinuous_isAddHaarMeasure _
    (volume : Measure (EuclideanSpace ℝ (Fin ℓ × SkewCoord d))) hzero

/-- **Product Haar nullity of proper polynomial zero loci on $\mathrm{SO}(d)^\ell$**: if `P` does
not vanish identically on `Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ`, then its zero locus
has measure `0` with respect to the product Haar probability measure
`Measure.pi (fun _ ↦ haarProbMeasure d)`. -/
theorem measure_pi_haarProbMeasure_soTupleEval_eq_zero {d ℓ : ℕ}
    {P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ}
    (hP : ∃ γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ, soTupleEval P γ ≠ 0) :
    Measure.pi (fun _ : Fin ℓ ↦ haarProbMeasure d)
      {γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ | soTupleEval P γ = 0} = 0 := by
  let Z : Set (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) := {γ | soTupleEval P γ = 0}
  rw [← smul_frobHaarMeasure_eq_pi_haarProbMeasure d ℓ, smul_apply, smul_eq_mul]
  suffices hZ : frobHaarMeasure d ℓ Z = 0 by
    rw [hZ, mul_zero]
  obtain ⟨t, ht⟩ := exists_finite_cayleyUnitBall_cover d ℓ
  have hZ_cov : Z ⊆ ⋃ g ∈ t, Z ∩ cayleyUnitBall g := fun γ hγ ↦ by
    obtain ⟨g, hg_mem, hgU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ γ))
    exact Set.mem_iUnion₂.mpr ⟨g, hg_mem, hγ, hgU⟩
  refine measure_mono_null hZ_cov ((measure_biUnion_null_iff t.countable_toSet).mpr fun g _ ↦ ?_)
  rw [frobHaarMeasure_apply]
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_frobCayleyChart g 1
  let S : Set (EuclideanSpace ℝ (Fin ℓ × SkewCoord d)) :=
    closedBall 0 1 ∩ {x | MvPolynomial.eval x.ofLp (cayleyPullbackPoly g P) = 0}
  have himg_sub : frobEmbed '' (Z ∩ cayleyUnitBall g) ⊆ frobCayleyChart g '' S := by
    rintro _ ⟨γ, ⟨hγZ, _, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨x, ⟨ball_subset_closedBall hx, ?_⟩, rfl⟩
    exact (soTupleEval_cayleyChart_eq_zero_iff g P x.ofLp).mp hγZ
  have hS_null : μH[(ℓ * d.choose 2 : ℕ)] S = 0 :=
    measure_mono_null Set.inter_subset_right
      (hausdorffMeasure_eval_eq_zero (cayleyPullbackPoly_ne_zero g hP))
  have hlip_S : LipschitzOnWith K (frobCayleyChart g) S := hK.mono Set.inter_subset_left
  exact nonpos_iff_eq_zero.mp <|
    (measure_mono himg_sub).trans ((hlip_S.hausdorffMeasure_image_le
      (Nat.cast_nonneg (ℓ * d.choose 2))).trans_eq (by rw [hS_null, mul_zero]))

/-- **Combined meagerness and Haar nullity of proper polynomial zero loci**:
every polynomial `P` in the matrix entries on $\mathrm{SO}(d)^\ell$ that does not vanish
identically cuts out a closed subset that is both meager and null with respect to the product Haar
probability measure. -/
theorem isMeagre_and_haar_null_soTupleEval_eq_zero {d ℓ : ℕ}
    {P : MvPolynomial (Fin ℓ × Fin d × Fin d) ℝ}
    (hP : ∃ γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ, soTupleEval P γ ≠ 0) :
    IsClosed {γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ | soTupleEval P γ = 0} ∧
      IsMeagre {γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ | soTupleEval P γ = 0} ∧
      Measure.pi (fun _ : Fin ℓ ↦ haarProbMeasure d)
        {γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ | soTupleEval P γ = 0} = 0 :=
  ⟨isClosed_soTupleEval_eq_zero P, isMeagre_soTupleEval_eq_zero hP,
    measure_pi_haarProbMeasure_soTupleEval_eq_zero hP⟩

end HaarNullity

/-! ### 6. Concrete Non-Vacuity Witnesses on $\mathrm{SO}(3)$ -/

section Witnesses

/-- Concrete witness for $d = 3$, $\ell = 1$: the hypersurface of rotations in $\mathrm{SO}(3)$
whose $(0, 0)$ matrix entry vanishes is closed, meager, and has zero Haar measure. -/
theorem isMeagre_and_haar_null_entry_zero_fin_three :
    IsClosed {γ : Fin 1 → Matrix.specialOrthogonalGroup (Fin 3) ℝ |
        soTupleEval (MvPolynomial.X (0, 0, 0)) γ = 0} ∧
      IsMeagre {γ : Fin 1 → Matrix.specialOrthogonalGroup (Fin 3) ℝ |
        soTupleEval (MvPolynomial.X (0, 0, 0)) γ = 0} ∧
      Measure.pi (fun _ : Fin 1 ↦ haarProbMeasure 3)
        {γ : Fin 1 → Matrix.specialOrthogonalGroup (Fin 3) ℝ |
          soTupleEval (MvPolynomial.X (0, 0, 0)) γ = 0} = 0 :=
  isMeagre_and_haar_null_soTupleEval_eq_zero ⟨1, by simp⟩

/-- Non-emptiness witness complementing `isMeagre_and_haar_null_entry_zero_fin_three`: the $(0, 0)$
entry zero locus on $\mathrm{SO}(3)$ is nonempty (witnessed by a planar $\pi/2$ rotation). -/
theorem nonempty_entry_zero_fin_three :
    {γ : Fin 1 → Matrix.specialOrthogonalGroup (Fin 3) ℝ |
      soTupleEval (MvPolynomial.X (0, 0, 0)) γ = 0}.Nonempty := by
  refine ⟨fun _ ↦ stabilizerEmb (m := 2) (d := 3) (by decide) (so2Rotation (Real.pi / 2)), ?_⟩
  simp [stabilizerEmb_apply]

end Witnesses

end Papers.arxiv_2501_13522

end
