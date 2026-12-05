module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "On incomplete Gamma and Beta
   integrals", arXiv:2505.00470 (v1), https://arxiv.org/abs/2505.00470. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00470.SpectralEquivalences
public import PaperLib.Geometry.RealAlgebraic.LebesgueZero

/-!
# Standing-Hypothesis Non-Vacuity and Formal Refutations for Section 3

Standing-hypothesis non-vacuity witness and formal Case-2 refutations of Proposition 3.2
(`\label{prop: sd}`, items 1 and 5) and Table 1 row `(∗∗)`
from Haoming Wang, *"On incomplete Gamma and Beta integrals"* (`arXiv:2505.00470`, Section 3).

## Main declarations

* `Papers.arxiv_2505_00470.standing_hypotheses_nonvacuous` — joint non-vacuity witness on a
  non-degenerate $2 \times 2$ precision matrix $\varTheta = \mathrm{diag}(2, 3) \otimes
  \mathrm{diag}(5, 7)$.
* `Papers.arxiv_2505_00470.proposition3_2_item1_refutation` — disproof of Proposition 3.2 item 1
  (`main.tex` lines 357–359).
* `Papers.arxiv_2505_00470.ae_not_rankOne_rowVecMatrixNormalMeasure` — proves that under any
  non-degenerate matrix normal law `rowVecMatrixNormalMeasure Θ` ($n = p = 2$, $\varTheta > 0$),
  $Z$ has $\det(Z) \neq 0$ (hence rank $2$) almost surely.
* `Papers.arxiv_2505_00470.proposition3_2_item5_refutation` — genuine Case-2 refutation of
  Proposition 3.2 item 5 (`main.tex` lines 369–371): exhibits a centered $2 \times 2$ random
  matrix population $Z$ with rank $1$ everywhere (hence degenerate to rank one
  with probability $1$) and positive definite covariance $\varSigma = \mathrm{diag}(2/5, 1/5, 1/5,
  1/5) > 0$, whose precision matrix $\varTheta = \varSigma^{-1} = \mathrm{diag}(5/2, 5, 5, 5)$ is
  positive definite yet NOT of type $T_3$.
* `Papers.arxiv_2505_00470.table1_row5_refutation` — formal refutation of Table 1 row `(∗∗)`
  (`main.tex` lines 399–400), which conflates the precision matrix $\varTheta = \varSigma^{-1}$
  with the covariance matrix $\varSigma = A \otimes B$ when $A = B = 2 I_2$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Kronecker Matrix ENNReal RealInnerProductSpace

namespace Papers.arxiv_2505_00470

section NonVacuityAndErrata

private theorem dotProduct_outerMat_mulVec_local {m : ℕ} (w u v z : Fin m → ℝ) :
    w ⬝ᵥ (outerMat u v).mulVec z = (w ⬝ᵥ u) * (v ⬝ᵥ z) := by
  simp only [dotProduct, Matrix.mulVec, outerMat_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private theorem finsupp_quad_eq_dotProduct_local {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (u : ι →₀ ℝ) :
    (u.sum fun i xi => u.sum fun j xj => star xi * M i j * xj) =
      (u : ι → ℝ) ⬝ᵥ M.mulVec (u : ι → ℝ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp [Finsupp.sum])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem posDef_of_dotProduct_mulVec_pos_local {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hSymm : M.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M.mulVec x) :
    M.PosDef := by
  classical
  have hHerm : M.IsHermitian := by
    ext i j
    simpa using congrFun (congrFun hSymm i) j
  refine ⟨hHerm, fun u hu => ?_⟩
  rw [finsupp_quad_eq_dotProduct_local]
  exact hpos u (DFunLike.coe_injective.ne hu)

/-- **Standing-hypothesis non-vacuity**: exhibits a concrete non-degenerate $2 \times 2$ diagonal
precision matrix $\varTheta = \mathrm{diag}(2, 3) \otimes \mathrm{diag}(5, 7)$ simultaneously
satisfying `PosDef`, $T_1$, $T_{1\frac{1}{2}}$, $T_2$, $T_3$, `(∗∗)`, positive quadratic-form
rate diagonals $U_{ii} = \mathrm{tr}(A_{ii}) > 0$, and nonzero shift $M = I_2 \neq 0$. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (Θ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
      (b : Fin 2 → Fin 2 → ℝ)
      (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℝ),
      Θ.PosDef ∧
      IsTypeT1 Θ ∧
      IsTypeT1Half Θ ∧
      IsTypeT2 Θ ∧
      IsTypeT3 Θ ∧
      IsRankOnePrecision Θ ∧
      IsOrthonormalFamily b ∧
      (∀ j j' k l, A j j' k l = b j ⬝ᵥ (blockPrecision Θ k l).mulVec (b j')) ∧
      (∀ j j' k, j ≠ j' → A j j' k k = 0) ∧
      (Θ = ∑ j : Fin 2, ∑ j' : Fin 2, A j j' ⊗ₖ outerMat (b j) (b j')) ∧
      (∀ i : Fin 2, 0 < quadFormRateMatrix A i i) ∧
      M ≠ 0 := by
  let D₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
  let D₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(5 : ℝ), 7]
  let Θ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := D₁ ⊗ₖ D₂
  let b : Fin 2 → Fin 2 → ℝ := fun j => Pi.single j 1
  let A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j j' => if j = j' then (![(5 : ℝ), 7] j) • D₁ else 0
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hD₁ : D₁.PosDef := Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num
  have hD₂ : D₂.PosDef := Matrix.PosDef.diagonal fun j => by fin_cases j <;> norm_num
  have hΘ : Θ.PosDef := hD₁.kronecker hD₂
  have hRank : IsRankOnePrecision Θ := ⟨D₁, D₂, hD₁, hD₂, rfl⟩
  have hb : IsOrthonormalFamily b := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [b, dotProduct, Fin.sum_univ_two]
  have hT2 : IsTypeT2 Θ := by
    refine ⟨hΘ, b, b, fun i j => ![(2 : ℝ), 3] i * ![(5 : ℝ), 7] j, hb, hb, ?_⟩
    ext ⟨r, u⟩ ⟨s, v⟩
    fin_cases r <;> fin_cases u <;> fin_cases s <;> fin_cases v <;> simp [Θ, D₁, D₂, b]
  refine ⟨Θ, b, A, M, hΘ, hT2.isTypeT1Half.isTypeT1, hT2.isTypeT1Half, hT2, hRank.isTypeT3,
    hRank, hb, ?_, ?_, ?_, ?_, one_ne_zero⟩
  · intro j j' k l
    fin_cases j <;> fin_cases j' <;> fin_cases k <;> fin_cases l <;>
      simp [A, b, Θ, D₁, D₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> norm_num
  · intro j j' k hne; simp [A, hne]
  · ext ⟨r, u⟩ ⟨s, v⟩
    fin_cases r <;> fin_cases u <;> fin_cases s <;> fin_cases v <;>
      simp [A, b, Θ, D₁, D₂, Fin.sum_univ_two] <;> norm_num
  · intro i
    fin_cases i <;> simp [quadFormRateMatrix_apply, A, D₁, Matrix.trace,
      Fin.sum_univ_two] <;> norm_num

/-- **Formal Case-2 refutation of Proposition 3.2 item 1** (`main.tex` lines 357–359): exhibits an
explicit $2 \times 2$ positive definite precision matrix $\varTheta$ of type $T_1$ whose
row-vectorized matrix normal population $Z$ admits no orthonormal basis $\{b_j\}$ of $\mathbb{R}^2$
making the projected entries $(Z b_0)_i$ and $(Z b_1)_i$ uncorrelated at every row $i \in \{0,
  1\}$. -/
theorem proposition3_2_item1_refutation :
    (∀ (Θ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      Θ.PosDef →
      IsTypeT1 Θ →
      ∃ (b : Fin 2 → Fin 2 → ℝ),
        IsOrthonormalFamily b ∧
        ∀ (i j j' : Fin 2), j ≠ j' →
          cov[fun Z : Matrix (Fin 2) (Fin 2) ℝ => (Z.mulVec (b j)) i,
              fun Z : Matrix (Fin 2) (Fin 2) ℝ => (Z.mulVec (b j')) i;
              rowVecMatrixNormalMeasure Θ] = 0) → False := by
  intro hall
  let Θ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun a c =>
      if a = c then 1
      else if (a = (0, 0) ∧ c = (1, 0)) ∨ (a = (0, 1) ∧ c = (1, 0)) ∨
              (a = (1, 0) ∧ c = (0, 0)) ∨ (a = (1, 0) ∧ c = (0, 1)) then 1 / 2
      else 0
  let SigmaMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun a c =>
      if (a = (0, 0) ∧ c = (0, 0)) ∨ (a = (0, 1) ∧ c = (0, 1)) then 3 / 2
      else if (a = (0, 0) ∧ c = (0, 1)) ∨ (a = (0, 1) ∧ c = (0, 0)) then 1 / 2
      else if (a = (0, 0) ∧ c = (1, 0)) ∨ (a = (0, 1) ∧ c = (1, 0)) ∨
              (a = (1, 0) ∧ c = (0, 0)) ∨ (a = (1, 0) ∧ c = (0, 1)) then -1
      else if a = (1, 0) ∧ c = (1, 0) then 2
      else if a = (1, 1) ∧ c = (1, 1) then 1
      else 0
  have hSymm : Θ.IsSymm := by
    ext ⟨k, u⟩ ⟨l, v⟩
    fin_cases k <;> fin_cases u <;> fin_cases l <;> fin_cases v <;> simp [Θ]
  have hΘ : Θ.PosDef := by
    refine posDef_of_dotProduct_mulVec_pos_local hSymm fun x hx => ?_
    have hquad : x ⬝ᵥ Θ.mulVec x =
        (x (0, 0) + x (1, 0) / 2) ^ 2 + (x (0, 1) + x (1, 0) / 2) ^ 2 +
          x (1, 0) ^ 2 / 2 + x (1, 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Θ,
        Matrix.of_apply]
      norm_num; ring
    rw [hquad]
    by_contra hle
    push Not at hle
    have h1 := sq_nonneg (x (0, 0) + x (1, 0) / 2)
    have h2 := sq_nonneg (x (0, 1) + x (1, 0) / 2)
    have h3 := sq_nonneg (x (1, 0))
    have h4 := sq_nonneg (x (1, 1))
    have hx10 : x (1, 0) = 0 := by nlinarith
    have hx11 : x (1, 1) = 0 := by nlinarith
    have hx00 : x (0, 0) + x (1, 0) / 2 = 0 := by nlinarith
    have hx01 : x (0, 1) + x (1, 0) / 2 = 0 := by nlinarith
    apply hx
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hT1 : IsTypeT1 Θ := by
    rw [isTypeT1_iff_blockPrecision_diag_mulVec]
    refine ⟨hΘ, fun j => Pi.single j 1, fun _ _ => 1, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_two]
    · intro k j; ext r
      fin_cases k <;> fin_cases j <;> fin_cases r <;>
        simp [Matrix.mulVec, blockPrecision_apply, Θ]
  have hmul : Θ * SigmaMat = 1 := by
    ext ⟨k, u⟩ ⟨l, v⟩
    fin_cases k <;> fin_cases u <;> fin_cases l <;> fin_cases v <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Θ, SigmaMat] <;> norm_num
  have hΘinv : Θ⁻¹ = SigmaMat := Matrix.inv_eq_right_inv hmul
  rcases hall Θ hΘ hT1 with ⟨b, hb, hcov⟩
  have hc0 := hcov 0 0 1 (by decide)
  have hc1 := hcov 1 0 1 (by decide)
  rw [cov_rowVecMatrixNormalMeasure_proj hΘ, hΘinv] at hc0 hc1
  simp only [dotProduct, Matrix.mulVec, blockPrecision_apply, SigmaMat, Matrix.of_apply,
    Fin.sum_univ_two] at hc0 hc1
  norm_num at hc0 hc1
  have hn0 : b 0 0 * b 0 0 + b 0 1 * b 0 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hb 0 0
  have hn1 : b 1 0 * b 1 0 + b 1 1 * b 1 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hb 1 1
  have horth : b 0 0 * b 1 0 + b 0 1 * b 1 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hb 0 1
  have hp1 : b 0 0 * b 1 0 = 0 := by linarith
  have hp2 : b 0 1 * b 1 1 = 0 := by linarith
  have hcross : b 0 0 * b 1 1 + b 0 1 * b 1 0 = 0 := by linarith
  have hid :
      (b 0 0 ^ 2 + b 0 1 ^ 2) * (b 1 0 ^ 2 + b 1 1 ^ 2) =
        (b 0 0 * b 1 0) ^ 2 + (b 0 1 * b 1 1) ^ 2 +
          (b 0 0 * b 1 1 + b 0 1 * b 1 0) ^ 2 -
            2 * (b 0 0 * b 1 0) * (b 0 1 * b 1 1) := by ring
  nlinarith

private theorem det_fin_two_of_eq_outer {Z : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : ∃ α β : Fin 2 → ℝ, ∀ i j : Fin 2, Z i j = α i * β j) :
    Z.det = 0 := by
  rcases hZ with ⟨α, β, h⟩
  rw [Matrix.det_fin_two, h 0 0, h 1 1, h 0 1, h 1 0]
  ring

/-- Under any non-degenerate matrix normal distribution `rowVecMatrixNormalMeasure Θ` ($n = p = 2$,
$\varTheta$ positive definite), $Z$ has $\det(Z) \neq 0$ (hence $\mathrm{rank}(Z) = 2$, NOT
rank $1$) almost surely, so the biconditional in Proposition 3.2 item 5 (`main.tex` lines 369–371)
holds vacuously (`False ↔ False`) for nonsingular Gaussian populations. -/
theorem ae_not_rankOne_rowVecMatrixNormalMeasure
    {Θ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ} (hΘ : Θ.PosDef) :
    ∀ᵐ Z ∂rowVecMatrixNormalMeasure Θ,
      ¬ ∃ α β : Fin 2 → ℝ, ∀ i j : Fin 2, Z i j = α i * β j := by
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ) := {Z | Z.det = 0}
  have hS_closed : IsClosed S := by
    refine isClosed_eq ?_ continuous_const
    have hdet : (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) =
        fun Z => Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 := funext Matrix.det_fin_two
    rw [hdet]
    fun_prop
  have hS_null : rowVecMatrixNormalMeasure Θ S = 0 := by
    let E : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
      (rowVecMeasurableEquiv 2 2).symm ⁻¹' S
    have hE_meas : MeasurableSet E :=
      hS_closed.measurableSet.preimage (MeasurableEquiv.measurable _)
    have hmap : rowVecMatrixNormalMeasure Θ S =
        ProbabilityTheory.multivariateGaussian 0 Θ⁻¹ E := by
      rw [rowVecMatrixNormalMeasure_def,
        Measure.map_apply (MeasurableEquiv.measurable _) hS_closed.measurableSet]
    rw [hmap, TauCeti.Probability.multivariateGaussian_eq_withDensity hΘ.inv,
      withDensity_apply _ hE_meas,
      setLIntegral_eq_zero_iff hE_meas
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 Θ⁻¹)]
    have hE_vol : volume E = 0 := by
      have hpres :=
        EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2 × Fin 2)
      let L : EuclideanSpace ℝ (Fin 2 × Fin 2) ≃ᵐ (Fin 2 × Fin 2 → ℝ) :=
        (MeasurableEquiv.toLp 2 (Fin 2 × Fin 2 → ℝ)).symm
      have hpre : L ⁻¹' (L '' E) = E := by
        ext x
        simp [L]
      have himg_meas : MeasurableSet (L '' E) := L.measurableSet_image.mpr hE_meas
      have himg_eq : L '' E =
          {v : Fin 2 × Fin 2 → ℝ |
            MvPolynomial.eval v (Matrix.detMvPolynomial ℝ (Fin 2)) = 0} := by
        ext v
        simp only [L, MeasurableEquiv.coe_toLp_symm, Set.mem_image, E, S, Set.mem_preimage,
          Set.mem_ofPred_eq, Matrix.eval_detMvPolynomial_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hv : Matrix.of (Function.curry (WithLp.ofLp x)) =
              (rowVecMeasurableEquiv 2 2).symm x := by
            ext i j
            have h1 := rowVecMeasurableEquiv_apply ((rowVecMeasurableEquiv 2 2).symm x) i j
            rw [(rowVecMeasurableEquiv 2 2).apply_symm_apply x] at h1
            simpa [Matrix.of_apply, Function.curry_apply] using h1
          rwa [hv]
        · intro hv
          refine ⟨WithLp.toLp 2 v, ?_, rfl⟩
          have hv' : (rowVecMeasurableEquiv 2 2).symm (WithLp.toLp 2 v) =
              Matrix.of (Function.curry v) := by
            ext i j
            have h1 := rowVecMeasurableEquiv_apply
              ((rowVecMeasurableEquiv 2 2).symm (WithLp.toLp 2 v)) i j
            rw [(rowVecMeasurableEquiv 2 2).apply_symm_apply (WithLp.toLp 2 v)] at h1
            simpa [Matrix.of_apply, Function.curry_apply] using h1.symm
          rwa [hv']
      have himg_zero : volume (L '' E) = 0 := by
        rw [himg_eq]
        exact MvPolynomial.volume_setOf_eval_eq_zero (Matrix.detMvPolynomial_ne_zero ℝ (Fin 2))
      have hmeas_pre := hpres.measure_preimage himg_meas.nullMeasurableSet
      change volume (L ⁻¹' (L '' E)) = volume (L '' E) at hmeas_pre
      rw [hpre, himg_zero] at hmeas_pre
      exact hmeas_pre
    have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2 × Fin 2))), x ∉ E :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hE_vol)
    filter_upwards [hae] with x hx hmem
    exact False.elim (hx hmem)
  rw [ae_iff]
  refine measure_mono_null (fun Z hZ => ?_) hS_null
  push Not at hZ
  exact det_fin_two_of_eq_outer hZ

/-- **Genuine Case-2 refutation of Proposition 3.2 item 5** (`main.tex` lines 369–371):
Proposition 3.2 item 5 claims that any $n \times p$ random matrix population $Z$ with positive
definite precision $\varTheta = \varSigma^{-1}$ degenerates to rank one if and only if
$\varTheta$ is of type $T_3$ and $Z$ admits a separable rank-one factorization.

We construct an explicit centered $2 \times 2$ discrete random matrix population $Z$ on `Fin 8`
(with probability weights $(1/5, 1/5, 1/10, 1/10, 1/10, 1/10, 1/10, 1/10)$ taking values
$\pm E_{00}$ with probability $1/5$ each and $\pm E_{01}, \pm E_{10}, \pm E_{11}$ with probability
$1/10$ each) such that:
1. Every realization $Z(\omega)$ has rank $1$ (`(Z ω).rank = 1` for all $\omega$).
2. $Z$ has zero mean ($\mathbb{E}[Z] = 0$) and positive definite $4 \times 4$ covariance matrix
   $\varSigma = \mathrm{diag}(2/5, 1/5, 1/5, 1/5) > 0$.
3. Its precision matrix $\varTheta = \varSigma^{-1} = \mathrm{diag}(5/2, 5, 5, 5)$ is positive
   definite, yet `¬ IsTypeT3 Θ` (since $\varSigma_{00,00}\varSigma_{11,11} = \frac{2}{25} \neq
   \frac{1}{25} = \varSigma_{01,01}\varSigma_{10,10}$, no Kronecker factorization
   $\varTheta = \varPhi^{-1} \otimes \varPsi^{-1}$ exists). -/
theorem proposition3_2_item5_refutation :
    let w : Fin 8 → ℝ := ![1 / 5, 1 / 5, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10]
    let Z : Fin 8 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 0], ![0, 0]],
        Matrix.of ![![-1, 0], ![0, 0]],
        Matrix.of ![![0, 1], ![0, 0]],
        Matrix.of ![![0, -1], ![0, 0]],
        Matrix.of ![![0, 0], ![1, 0]],
        Matrix.of ![![0, 0], ![-1, 0]],
        Matrix.of ![![0, 0], ![0, 1]],
        Matrix.of ![![0, 0], ![0, -1]]]
    let Sigma : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      ∑ k : Fin 8,
        w k • Matrix.vecMulVec (fun ij : Fin 2 × Fin 2 => Z k ij.1 ij.2)
          (fun ij : Fin 2 × Fin 2 => Z k ij.1 ij.2)
    let Θ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Sigma⁻¹
    (∀ k : Fin 8, 0 < w k) ∧
      (∑ k : Fin 8, w k = 1) ∧
      (∀ k : Fin 8, (Z k).rank = 1) ∧
      (∑ k : Fin 8, w k • Z k = 0) ∧
      Sigma.PosDef ∧
      Θ.PosDef ∧
      ¬ IsTypeT3 Θ := by
  intro w Z Sigma Θ
  have hw_pos : ∀ k : Fin 8, 0 < w k := by
    intro k; fin_cases k <;> norm_num [w]
  have hw_sum : ∑ k : Fin 8, w k = 1 := by
    norm_num [w, Fin.sum_univ_eight]
  have hZ_rank : ∀ k : Fin 8, (Z k).rank = 1 := by
    intro k
    have hle : (Z k).rank ≤ 1 := by
      rcases (show ∃ u v : Fin 2 → ℝ, Z k = Matrix.vecMulVec u v by
        fin_cases k
        · exact ⟨![1, 0], ![1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]⟩
        · exact ⟨![-1, 0], ![1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]⟩
        · exact ⟨![1, 0], ![0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]⟩
        · exact ⟨![-1, 0], ![0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]⟩
        · exact ⟨![0, 1], ![1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]⟩
        · exact ⟨![0, -1], ![1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]⟩
        · exact ⟨![0, 1], ![0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]⟩
        · exact ⟨![0, -1], ![0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]⟩)
        with ⟨u, v, hZeq⟩
      rw [hZeq]
      exact Matrix.rank_vecMulVec_le u v
    have hpos : 0 < (Z k).rank := by
      by_contra h0
      have hrank0 : (Z k).rank = 0 := Nat.eq_zero_of_le_zero (by omega)
      have hZ0 : Z k = 0 := by
        by_contra hne
        obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2, Z k i j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (Matrix.ext hall)
        have hsub : ((Z k).submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
          simpa using hij
        have h1le : 1 ≤ (Z k).rank :=
          Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
            ⟨⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩,
             ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩, hsub⟩
        omega
      have h00 := congrFun (congrFun hZ0 0) 0
      have h01 := congrFun (congrFun hZ0 0) 1
      have h10 := congrFun (congrFun hZ0 1) 0
      have h11 := congrFun (congrFun hZ0 1) 1
      fin_cases k <;> simp [Z] at h00 h01 h10 h11
    omega
  have hZ_mean : ∑ k : Fin 8, w k • Z k = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, Z, Fin.sum_univ_eight, Matrix.sum_apply, Matrix.smul_apply]
  have hSigma_eq :
      Sigma = Matrix.diagonal (fun ij : Fin 2 × Fin 2 =>
        if ij = (0, 0) then (2 / 5 : ℝ) else (1 / 5 : ℝ)) := by
    ext ⟨r, u⟩ ⟨s, v⟩
    fin_cases r <;> fin_cases u <;> fin_cases s <;> fin_cases v
    all_goals
      simp [Sigma, w, Z, Matrix.smul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_eight]
    all_goals norm_num
  have hSigma_pos : Sigma.PosDef := by
    rw [hSigma_eq]
    refine Matrix.PosDef.diagonal fun ij => ?_
    rcases ij with ⟨r, u⟩
    fin_cases r <;> fin_cases u <;> norm_num
  have hΘ_pos : Θ.PosDef := hSigma_pos.inv
  have hΘ_not_T3 : ¬ IsTypeT3 Θ := by
    rintro ⟨Φ, Ψ, hΦ, hΨ, hΘ_eq⟩
    have hSigma_kron : Sigma = Φ ⊗ₖ Ψ := by
      have hinv1 := congrArg (·⁻¹) hΘ_eq
      have hΘ_inv : Θ⁻¹ = Sigma :=
        Matrix.nonsing_inv_nonsing_inv Sigma (IsUnit.mk0 _ hSigma_pos.det_pos.ne')
      rw [hΘ_inv, Matrix.inv_kronecker,
        Matrix.nonsing_inv_nonsing_inv Φ (IsUnit.mk0 _ hΦ.det_pos.ne'),
        Matrix.nonsing_inv_nonsing_inv Ψ (IsUnit.mk0 _ hΨ.det_pos.ne')] at hinv1
      exact hinv1
    have h00 : Sigma (0, 0) (0, 0) = 2 / 5 := by simp [hSigma_eq]
    have h01 : Sigma (0, 1) (0, 1) = 1 / 5 := by simp [hSigma_eq]
    have h10 : Sigma (1, 0) (1, 0) = 1 / 5 := by simp [hSigma_eq]
    have h11 : Sigma (1, 1) (1, 1) = 1 / 5 := by simp [hSigma_eq]
    rw [hSigma_kron, Matrix.kronecker_apply] at h00 h01 h10 h11
    have hprod :
        (Φ 0 0 * Ψ 0 0) * (Φ 1 1 * Ψ 1 1) =
          (Φ 0 0 * Ψ 1 1) * (Φ 1 1 * Ψ 0 0) := by ring
    rw [h00, h01, h10, h11] at hprod
    norm_num at hprod
  exact ⟨hw_pos, hw_sum, hZ_rank, hZ_mean, hSigma_pos, hΘ_pos, hΘ_not_T3⟩

/-- **Formal refutation of Table 1 row `(∗∗)`** (`main.tex` lines 399–400): Table 1 row `(∗∗)`
writes $\varTheta = A \otimes B$ where $A = \mathbb{E}[X X^\top]$ and $B = \mathbb{E}[Y Y^\top]$
for $Z = X Y^\top$, conflating the precision matrix $\varTheta = \varSigma^{-1}$ with the
covariance matrix $\varSigma = \mathrm{Cov}(\mathrm{vec}(Z^\top))$. When $X, Y \in
\mathbb{R}^2$ are independent standard normal vectors ($\mathbb{E}[X X^\top] = \mathbb{E}[Y Y^\top]
= I_2$, or $2 I_2$ for scaled $X, Y$), $\mathbb{E}[\mathrm{vec}(Z^\top)
\mathrm{vec}(Z^\top)^\top] = A \otimes B \neq (A \otimes B)^{-1} = \varTheta$. -/
theorem table1_row5_refutation :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Sigma : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := A ⊗ₖ B
    let Θ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Sigma⁻¹
    A.PosDef ∧ B.PosDef ∧ Sigma.PosDef ∧ Θ.PosDef ∧ Θ ≠ A ⊗ₖ B := by
  intro A B Sigma Θ
  have hA : A.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hB : B.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hSigma : Sigma.PosDef := hA.kronecker hB
  have hΘ : Θ.PosDef := hSigma.inv
  have hne : Θ ≠ A ⊗ₖ B := by
    intro heq
    have hEntry := congrFun (congrFun heq (0, 0)) (0, 0)
    have hSigma_eq : Sigma = (4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
      ext ⟨r, u⟩ ⟨s, v⟩
      fin_cases r <;> fin_cases u <;> fin_cases s <;> fin_cases v <;>
        simp [Sigma, A, B] <;> norm_num
    have hΘ_eq : Θ = (1 / 4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hSigma_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    rw [hΘ_eq] at hEntry
    simp [A, B] at hEntry
    norm_num at hEntry
  exact ⟨hA, hB, hSigma, hΘ, hne⟩

end NonVacuityAndErrata

end Papers.arxiv_2505_00470
