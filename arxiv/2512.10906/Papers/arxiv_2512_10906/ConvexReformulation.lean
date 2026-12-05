module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar,
   "Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity Sets",
   arXiv:2512.10906, https://arxiv.org/abs/2512.10906. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10906.Dynamics
public import PaperLib.Analysis.Matrix.SchattenDuality
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.Compact

/-!
# Moment-Based Ambiguity Sets, Minimax Lemma, and Convex Reformulation

Formalization of Sections 2.2–3.2 and Appendix A.1–A.2 of Feras Al Taha and Eilyan Bitar,
*Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity Sets*
(`arXiv:2512.10906`) under standard Lean axioms:

1. **Moments & Ambiguity Set (`Formulation.tex` §2.2, `Reformulation.tex` §3.1)**:
   `HasSecondMoment`, `distMean`, `distCov`, `expectedRegret_affinePolicy`,
   `exists_hasSecondMoment_mean_cov`, `momentAmbiguitySet`, `shiftedPsdSchattenBall`,
   `isGreatest_expectedRegret_momentAmbiguitySet`,
   `isGreatest_expectedRegret_momentAmbiguitySet_zero`.
2. **Nonconvex Quadratic Maximization over a Ball (`Lemma 1`, `Appendix.tex` A.1)**:
   `isGreatest_quad_ball`, `lower_bound_quad_ball`, `minimax_quad_ball_eq`.
3. **Shifted PSD Dual Attainment & Convex Reformulation (`Theorem 2`, §3.2, A.2)**:
   `shiftedCovarianceDualMaximizer`, `shiftedCovarianceDualMaximizer_mem_shiftedPsdSchattenBall`,
   `trace_shiftedCovarianceDualMaximizer_mul`, `primalRegularizedObj`,
   `continuous_primalRegularizedObj`, `convexOn_primalRegularizedObj`,
   `exists_isMinOn_primalRegularizedObj`, `optimalDrroPolicy`,
   `optimalDrroPolicy_mem_admissiblePolicies`, `optimalDrroPolicy_isMinimaxOptimal`,
   `expectedLqCost_linearPolicy_eq`, `isGreatest_exPostRegret_unitBall`,
   `primalRegularizedObj_one`, `primalRegularizedObj_top`, `finTwo_drro_nonvacuity`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2512_10906

/-! ### Part 1: Moments, Expected Regret Decomposition, and Moment Ambiguity Set -/

section Moments

variable {n : Type*} [Fintype n]

/-- A Borel probability measure on `EuclideanSpace ℝ n` with finite second moment
`∫ w, ‖w‖ ^ 2 ∂P < ∞`. -/
@[expose] def HasSecondMoment (P : MeasureTheory.Measure (EuclideanSpace ℝ n)) : Prop :=
  MeasureTheory.IsProbabilityMeasure P ∧ MeasureTheory.Integrable (fun w ↦ ‖w‖ ^ 2) P
@[simp, grind =] theorem hasSecondMoment_iff (P : MeasureTheory.Measure (EuclideanSpace ℝ n)) :
    HasSecondMoment P ↔
      MeasureTheory.IsProbabilityMeasure P ∧ MeasureTheory.Integrable (fun w ↦ ‖w‖ ^ 2) P :=
  Iff.rfl

/-- Mean vector `μ = ∫ w, w ∂P` of a distribution `P` on `EuclideanSpace ℝ n`. -/
@[expose] noncomputable def distMean (P : MeasureTheory.Measure (EuclideanSpace ℝ n)) :
    EuclideanSpace ℝ n := ∫ w, w ∂P
theorem distMean_def (P : MeasureTheory.Measure (EuclideanSpace ℝ n)) :
    distMean P = ∫ w, w ∂P := rfl

/-- Covariance matrix `S = ∫ w, (w - μ)(w - μ)ᵀ ∂P` of a distribution `P`
on `EuclideanSpace ℝ n`. -/
@[expose] noncomputable def distCov (P : MeasureTheory.Measure (EuclideanSpace ℝ n)) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦
    ∫ w, (w.ofLp i - (distMean P).ofLp i) * (w.ofLp j - (distMean P).ofLp j) ∂P
@[simp, grind =] theorem distCov_apply (P : MeasureTheory.Measure (EuclideanSpace ℝ n)) (i j : n) :
    distCov P i j =
      ∫ w, (w.ofLp i - (distMean P).ofLp i) * (w.ofLp j - (distMean P).ofLp j) ∂P := rfl

private lemma integrable_finset_sum {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {P : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    MeasureTheory.Integrable (fun w ↦ ∑ i ∈ s, f i w) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : MeasureTheory.Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    (∫ w, ∑ i ∈ s, f i w ∂P) = ∑ i ∈ s, ∫ w, f i w ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int := hf a (Finset.mem_insert_self a s)
      have hs_int := integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add ha_int hs_int,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → MeasureTheory.Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (s : Finset ι) (μ : ι → MeasureTheory.Measure α) (f : α → E)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable f (μ i)) :
    MeasureTheory.Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add_measure
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (μ : ι → MeasureTheory.Measure α)
    (f : α → E) (hf : ∀ i ∈ s, MeasureTheory.Integrable f (μ i)) :
    (∫ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int := hf a (Finset.mem_insert_self a s)
      have hs_int := integrable_finset_sum_measure s μ f
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, MeasureTheory.integral_add_measure ha_int hs_int,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integrable_id_of_hasSecondMoment {P : MeasureTheory.Measure (EuclideanSpace ℝ n)}
    (hP : HasSecondMoment P) : MeasureTheory.Integrable (fun w : EuclideanSpace ℝ n ↦ w) P := by
  let _ : MeasureTheory.IsProbabilityMeasure P := hP.1
  refine MeasureTheory.Integrable.mono' ((MeasureTheory.integrable_const (1 : ℝ)).add hP.2)
    continuous_id.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [Pi.add_apply]; nlinarith [norm_nonneg w]

private lemma integrable_ofLp_of_hasSecondMoment {P : MeasureTheory.Measure (EuclideanSpace ℝ n)}
    (hP : HasSecondMoment P) (i : n) :
    MeasureTheory.Integrable (fun w : EuclideanSpace ℝ n ↦ w.ofLp i) P :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (integrable_id_of_hasSecondMoment hP)

private lemma ofLp_distMean_of_hasSecondMoment {P : MeasureTheory.Measure (EuclideanSpace ℝ n)}
    (hP : HasSecondMoment P) (i : n) :
    (distMean P).ofLp i = ∫ w : EuclideanSpace ℝ n, w.ofLp i ∂P :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (integrable_id_of_hasSecondMoment hP)).symm

private lemma integrable_ofLp_mul_of_hasSecondMoment
    {P : MeasureTheory.Measure (EuclideanSpace ℝ n)}
    (hP : HasSecondMoment P) (i j : n) :
    MeasureTheory.Integrable (fun w : EuclideanSpace ℝ n ↦ w.ofLp i * w.ofLp j) P := by
  refine MeasureTheory.Integrable.mono' hP.2
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  have hi : |w.ofLp i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
  have hj : |w.ofLp j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
  rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (w.ofLp i), abs_nonneg (w.ofLp j)]

private lemma integrable_centered_mul_of_hasSecondMoment
    {P : MeasureTheory.Measure (EuclideanSpace ℝ n)} (hP : HasSecondMoment P) (i j : n) :
    MeasureTheory.Integrable (fun w : EuclideanSpace ℝ n ↦
      (w.ofLp i - (distMean P).ofLp i) * (w.ofLp j - (distMean P).ofLp j)) P := by
  let _ : MeasureTheory.IsProbabilityMeasure P := hP.1
  have hrew : (fun w : EuclideanSpace ℝ n ↦
      (w.ofLp i - (distMean P).ofLp i) * (w.ofLp j - (distMean P).ofLp j)) =
      fun w ↦ w.ofLp i * w.ofLp j - (distMean P).ofLp i * w.ofLp j -
        w.ofLp i * (distMean P).ofLp j + (distMean P).ofLp i * (distMean P).ofLp j := by ext w; ring
  rw [hrew]; exact (((integrable_ofLp_mul_of_hasSecondMoment hP i j).sub
    ((integrable_ofLp_of_hasSecondMoment hP j).const_mul _)).sub
    ((integrable_ofLp_of_hasSecondMoment hP i).mul_const _)).add (MeasureTheory.integrable_const _)

/-- Symmetry of the covariance matrix `distCov P`. -/
theorem isSymm_distCov (P : MeasureTheory.Measure (EuclideanSpace ℝ n)) : (distCov P).IsSymm := by
  ext i j; simp [distCov_apply, mul_comm]

/-- Positive semidefiniteness of `distCov P` whenever `HasSecondMoment P`. -/
theorem posSemidef_distCov {P : MeasureTheory.Measure (EuclideanSpace ℝ n)}
    (hP : HasSecondMoment P) : (distCov P).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_distCov P)) fun x ↦ ?_
  rw [star_trivial]; let μ := distMean P
  have hint (i j : n) : MeasureTheory.Integrable (fun w : EuclideanSpace ℝ n ↦
      x i * ((w.ofLp i - μ.ofLp i) * (w.ofLp j - μ.ofLp j)) * x j) P := by
    simpa [mul_assoc] using
      ((integrable_centered_mul_of_hasSecondMoment hP i j).const_mul (x i)).mul_const (x j)
  have hsum : x ⬝ᵥ (distCov P *ᵥ x) =
      ∫ w : EuclideanSpace ℝ n, (∑ i : n, x i * (w.ofLp i - μ.ofLp i)) ^ 2 ∂P := by
    calc x ⬝ᵥ (distCov P *ᵥ x)
        = ∑ i : n, ∑ j : n, ∫ w : EuclideanSpace ℝ n,
            x i * ((w.ofLp i - μ.ofLp i) * (w.ofLp j - μ.ofLp j)) * x j ∂P := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [distCov_apply, ← mul_assoc, ← MeasureTheory.integral_const_mul,
            ← MeasureTheory.integral_mul_const]
      _ = ∑ i : n, ∫ w : EuclideanSpace ℝ n,
            ∑ j : n, x i * ((w.ofLp i - μ.ofLp i) * (w.ofLp j - μ.ofLp j)) * x j ∂P :=
          Finset.sum_congr rfl fun i _ ↦ (integral_finset_sum _ fun j _ ↦ hint i j).symm
      _ = ∫ w : EuclideanSpace ℝ n,
            ∑ i : n, ∑ j : n, x i * ((w.ofLp i - μ.ofLp i) * (w.ofLp j - μ.ofLp j)) * x j ∂P :=
          (integral_finset_sum _ fun i _ ↦ integrable_finset_sum _ fun j _ ↦ hint i j).symm
      _ = ∫ w : EuclideanSpace ℝ n, (∑ i : n, x i * (w.ofLp i - μ.ofLp i)) ^ 2 ∂P := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; exact MeasureTheory.integral_nonneg fun w ↦ sq_nonneg _

private lemma integrable_symmDiracPair {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (w : ℝ≥0∞) (hw : w ≠ ⊤) (x₁ x₂ : α) (f : α → E) :
    MeasureTheory.Integrable f (w • MeasureTheory.Measure.dirac x₁ +
      w • MeasureTheory.Measure.dirac x₂) :=
  ((MeasureTheory.integrable_dirac (by simp)).smul_measure hw).add_measure
    ((MeasureTheory.integrable_dirac (by simp)).smul_measure hw)

private lemma integral_symmDiracMixture {ι α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {c : ℝ} (hc : 0 ≤ c) (x₁ x₂ : ι → α) (f : α → E) :
    (∫ x, f x ∂(∑ k ∈ s, (ENNReal.ofReal c • MeasureTheory.Measure.dirac (x₁ k) +
      ENNReal.ofReal c • MeasureTheory.Measure.dirac (x₂ k)))) =
      ∑ k ∈ s, (c • f (x₁ k) + c • f (x₂ k)) := by
  rw [integral_finset_sum_measure s _ f fun k _ ↦
    integrable_symmDiracPair _ ENNReal.ofReal_ne_top _ _ f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_add_measure
    ((MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac, ENNReal.toReal_ofReal hc]

/-- **Moment realizability**: every pair `(μ, S₀)` with `S₀ ⪰ 0` is realized as
`(distMean P, distCov P)` by a finite Dirac mixture `P` satisfying `HasSecondMoment P`. -/
theorem exists_hasSecondMoment_mean_cov (μ : EuclideanSpace ℝ n) {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) :
    ∃ P : MeasureTheory.Measure (EuclideanSpace ℝ n),
      HasSecondMoment P ∧ distMean P = μ ∧ distCov P = S₀ := by
  classical
  open MeasureTheory in
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hcard | hcard
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Measure.dirac μ, ⟨inferInstance, integrable_dirac (by simp)⟩,
      by simp [distMean_def], by ext i; exact isEmptyElim i⟩
  · let N : ℕ := Fintype.card n; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hcard
    let b := hS₀.isHermitian.eigenvectorBasis; let lam : n → ℝ := hS₀.isHermitian.eigenvalues
    let vPos : n → EuclideanSpace ℝ n := fun k ↦ μ + Real.sqrt (N * lam k) • b k
    let vNeg : n → EuclideanSpace ℝ n := fun k ↦ μ - Real.sqrt (N * lam k) • b k
    let c : ℝ := 1 / (2 * (N : ℝ)); have hc_nn : 0 ≤ c := by positivity
    let w : ℝ≥0∞ := ENNReal.ofReal c
    let P : Measure (EuclideanSpace ℝ n) :=
      ∑ k : n, (w • Measure.dirac (vPos k) + w • Measure.dirac (vNeg k))
    have hP_prob : IsProbabilityMeasure P := ⟨by
      dsimp only [P]; rw [measure_finset_sum_apply]
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one, Finset.sum_const,
        Finset.card_univ]
      rw [← ENNReal.ofReal_add hc_nn hc_nn, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      have hval : (N : ℝ) * (c + c) = 1 := by dsimp only [c, N]; field_simp [hN_pos.ne']; norm_num
      rw [hval, ENNReal.ofReal_one]⟩
    have hmean : distMean P = μ := by
      rw [distMean_def, integral_symmDiracMixture Finset.univ hc_nn]
      have hpair (k : n) : c • vPos k + c • vNeg k = (2 * c) • μ := by
        dsimp only [vPos, vNeg]; apply WithLp.ofLp_injective 2; ext i; simp; ring
      simp_rw [hpair, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hval : (Fintype.card n : ℝ) * (2 * c) = 1 := by
        dsimp only [c, N]; field_simp [hN_pos.ne']
      rw [hval, one_smul]
    refine ⟨P, ⟨hP_prob, integrable_finset_sum_measure Finset.univ _ _ fun k _ ↦
      integrable_symmDiracPair w ENNReal.ofReal_ne_top _ _ _⟩, hmean, ?_⟩
    ext i j; rw [distCov_apply, hmean, integral_symmDiracMixture Finset.univ hc_nn]
    have hterm (k : n) :
        c • (((vPos k).ofLp i - μ.ofLp i) * ((vPos k).ofLp j - μ.ofLp j)) +
          c • (((vNeg k).ofLp i - μ.ofLp i) * ((vNeg k).ofLp j - μ.ofLp j)) =
          lam k * (b k).ofLp i * (b k).ofLp j := by
      simp only [vPos, vNeg, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, sub_sub_cancel_left,
        neg_mul_neg]
      have hsq := Real.mul_self_sqrt (mul_nonneg hN_pos.le (hS₀.eigenvalues_nonneg k))
      have hval : 2 * c * (N : ℝ) = 1 := by dsimp only [c]; field_simp [hN_pos.ne']
      linear_combination (2 * c * (b k).ofLp i * (b k).ofLp j) * hsq +
        (lam k * (b k).ofLp i * (b k).ofLp j) * hval
    simp_rw [hterm]; let ej : EuclideanSpace ℝ n := EuclideanSpace.single j 1
    have hej_repr : ej = ∑ k : n, (b k).ofLp j • b k := by
      rw [← b.sum_repr ej]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; rw [b.repr_apply_apply]; simp [ej, PiLp.inner_apply, PiLp.single_apply]
    have hS_apply : S₀.toEuclideanLin ej = ∑ k : n, ((b k).ofLp j * lam k) • b k := by
      rw [hej_repr, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heig : S₀.toEuclideanLin (b k) = lam k • b k := by
        apply WithLp.ofLp_injective 2
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          hS₀.isHermitian.mulVec_eigenvectorBasis k
      rw [map_smul, heig, smul_smul]
    have hS_ij : S₀ i j = (S₀.toEuclideanLin ej).ofLp i := by
      simp [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hS_ij, hS_apply, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma isCompact_meanBall (μHat : EuclideanSpace ℝ n) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) :
    IsCompact {μ : EuclideanSpace ℝ n | ‖μ - μHat‖ ^ 2 ≤ r₁} := by
  have heq : {μ : EuclideanSpace ℝ n | ‖μ - μHat‖ ^ 2 ≤ r₁} =
      Metric.closedBall μHat (Real.sqrt r₁) := by
    ext μ; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsq : ‖μ - μHat‖ ^ 2 ≤ Real.sqrt r₁ ^ 2 := by simpa [Real.sq_sqrt hr₁] using h
      nlinarith [norm_nonneg (μ - μHat), Real.sqrt_nonneg r₁]
    · have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2; simpa [Real.sq_sqrt hr₁] using hsq
  rw [heq]; exact isCompact_closedBall μHat (Real.sqrt r₁)

end Moments

section SharedQuadraticHelpers

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := by simpa using congr_fun (congr_fun hM i) j
  rw [hij]; ring

private lemma inner_toEuclideanLin_adj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) (u : EuclideanSpace ℝ m)
    (v : EuclideanSpace ℝ n) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_mul_toEuclideanLin_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (z : EuclideanSpace ℝ n) :
    ⟪C.toEuclideanLin z, D.toEuclideanLin (C.toEuclideanLin z)⟫_ℝ =
      ⟪z, (Cᵀ * D * C).toEuclideanLin z⟫_ℝ := by
  rw [real_inner_comm _ (C.toEuclideanLin z), inner_toEuclideanLin_adj C, real_inner_comm z]
  refine congr_arg (⟪z, ·⟫_ℝ) ?_
  apply WithLp.ofLp_injective 2
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_posDef_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {D : Matrix m m ℝ} (hD : D.PosDef) (u : EuclideanSpace ℝ m) :
    0 ≤ ⟪u, D.toEuclideanLin u⟫_ℝ := by
  have heq : ⟪u, D.toEuclideanLin u⟫_ℝ = star u.ofLp ⬝ᵥ (D *ᵥ u.ofLp) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [heq]; exact hD.posSemidef.dotProduct_mulVec_nonneg u.ofLp

private lemma quad_convex_comb_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.PosDef) (u₁ u₂ : EuclideanSpace ℝ ι)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ⟪a • u₁ + b • u₂, D.toEuclideanLin (a • u₁ + b • u₂)⟫_ℝ ≤
      a * ⟪u₁, D.toEuclideanLin u₁⟫_ℝ + b * ⟪u₂, D.toEuclideanLin u₂⟫_ℝ := by
  have hdiff_nn := mul_nonneg (mul_nonneg ha hb) (inner_posDef_nonneg hD (u₁ - u₂))
  have hexpand : a * ⟪u₁, D.toEuclideanLin u₁⟫_ℝ + b * ⟪u₂, D.toEuclideanLin u₂⟫_ℝ -
      ⟪a • u₁ + b • u₂, D.toEuclideanLin (a • u₁ + b • u₂)⟫_ℝ =
      (a * b) * ⟪u₁ - u₂, D.toEuclideanLin (u₁ - u₂)⟫_ℝ := by
    rw [map_add, map_smul, map_smul, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      inner_toEuclideanLin_symm hD.isHermitian.isSymm u₂ u₁]
    linear_combination -(a * ⟪u₁, D.toEuclideanLin u₁⟫_ℝ + b * ⟪u₂, D.toEuclideanLin u₂⟫_ℝ) * hab
  linarith

end SharedQuadraticHelpers

section ExpectedRegretAndAmbiguitySet

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma integrable_quadratic_of_hasSecondMoment (M : Matrix n n ℝ)
    (b : EuclideanSpace ℝ n) (c : ℝ) {P : MeasureTheory.Measure (EuclideanSpace ℝ n)}
    (hP : HasSecondMoment P) :
    MeasureTheory.Integrable (fun w : EuclideanSpace ℝ n ↦
      ⟪w, M.toEuclideanLin w⟫_ℝ + ⟪b, w⟫_ℝ + c) P := by
  let _ : MeasureTheory.IsProbabilityMeasure P := hP.1
  have hfn : (fun w : EuclideanSpace ℝ n ↦ ⟪w, M.toEuclideanLin w⟫_ℝ + ⟪b, w⟫_ℝ + c) =
      fun w ↦ (∑ i : n, ∑ j : n, M i j * (w.ofLp i * w.ofLp j)) +
        (∑ i : n, b.ofLp i * w.ofLp i) + c := by
    ext w; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hfn]
  exact ((integrable_finset_sum Finset.univ fun i _ ↦ integrable_finset_sum Finset.univ fun j _ ↦
      (integrable_ofLp_mul_of_hasSecondMoment hP i j).const_mul (M i j)).add
    (integrable_finset_sum Finset.univ fun i _ ↦
      (integrable_ofLp_of_hasSecondMoment hP i).const_mul (b.ofLp i))).add
    (MeasureTheory.integrable_const c)

private lemma integrable_exPostRegret_affinePolicy (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {P : MeasureTheory.Measure (EuclideanSpace ℝ n)} (hP : HasSecondMoment P)
    (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    MeasureTheory.Integrable (fun w ↦ exPostRegret F G Q R (affinePolicy K v w) w) P := by
  let Δ := K - noncausalGain F G Q R; let D := regretWeight F Q R
  let C := regretMatrix D (noncausalGain F G Q R) K
  have hD_symm : D.IsSymm := isSymm_regretWeight F hQ.isHermitian.isSymm hR.isHermitian.isSymm
  have hrew : (fun w ↦ exPostRegret F G Q R (affinePolicy K v w) w) =
      fun w ↦ ⟪w, C.toEuclideanLin w⟫_ℝ +
        ⟪(2 : ℝ) • Δᵀ.toEuclideanLin (D.toEuclideanLin v), w⟫_ℝ + ⟪v, D.toEuclideanLin v⟫_ℝ := by
    ext w
    rw [exPostRegret_affinePolicy F G hQ hR K v w]
    change ⟪Δ.toEuclideanLin w + v, D.toEuclideanLin (Δ.toEuclideanLin w + v)⟫_ℝ =
      ⟪w, C.toEuclideanLin w⟫_ℝ +
        ⟪(2 : ℝ) • Δᵀ.toEuclideanLin (D.toEuclideanLin v), w⟫_ℝ + ⟪v, D.toEuclideanLin v⟫_ℝ
    have h1 : ⟪Δ.toEuclideanLin w + v, D.toEuclideanLin (Δ.toEuclideanLin w + v)⟫_ℝ =
        ⟪Δ.toEuclideanLin w, D.toEuclideanLin (Δ.toEuclideanLin w)⟫_ℝ +
          (2 : ℝ) * ⟪Δᵀ.toEuclideanLin (D.toEuclideanLin v), w⟫_ℝ +
          ⟪v, D.toEuclideanLin v⟫_ℝ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        inner_toEuclideanLin_symm hD_symm (Δ.toEuclideanLin w) v,
        inner_toEuclideanLin_adj D v (Δ.toEuclideanLin w), hD_symm.eq,
        inner_toEuclideanLin_adj Δ (D.toEuclideanLin v) w]
      ring
    have h2 : ⟪Δ.toEuclideanLin w, D.toEuclideanLin (Δ.toEuclideanLin w)⟫_ℝ =
        ⟪w, C.toEuclideanLin w⟫_ℝ := inner_mul_toEuclideanLin_eq Δ D w
    rw [h1, h2, real_inner_smul_left]
  rw [hrew]; exact integrable_quadratic_of_hasSecondMoment C _ _ hP

/-- **Expected regret decomposition for affine policies** (`Reformulation.tex`, Section 3.1):
for `Q ⪰ 0`, `R ≻ 0`, and `HasSecondMoment P`,
`𝔼_P[R(K w + v, w)] = ⟪(K - K^o) μ + v, D ((K - K^o) μ + v)⟫ + Tr(S C(K))`. -/
theorem expectedRegret_affinePolicy {F : Matrix n m ℝ} {G : Matrix n n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {P : MeasureTheory.Measure (EuclideanSpace ℝ n)} (hP : HasSecondMoment P)
    (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    ∫ w, exPostRegret F G Q R (affinePolicy K v w) w ∂P =
      ⟪(K - noncausalGain F G Q R).toEuclideanLin (distMean P) + v,
        (regretWeight F Q R).toEuclideanLin
          ((K - noncausalGain F G Q R).toEuclideanLin (distMean P) + v)⟫_ℝ +
        (distCov P * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace := by
  let Δ := K - noncausalGain F G Q R; let D := regretWeight F Q R
  let C : Matrix n n ℝ := regretMatrix D (noncausalGain F G Q R) K
  have hD_symm : D.IsSymm := isSymm_regretWeight F hQ.isHermitian.isSymm hR.isHermitian.isSymm
  have hC_symm : C.IsSymm := isSymm_regretMatrix hD_symm _ K
  let μ := distMean P; let a := Δ.toEuclideanLin μ + v
  let cVec := Δᵀ.toEuclideanLin (D.toEuclideanLin a)
  have hquad_term (w : EuclideanSpace ℝ n) :
      ⟪Δ.toEuclideanLin (w - μ), D.toEuclideanLin (Δ.toEuclideanLin (w - μ))⟫_ℝ =
        ∑ i : n, ∑ j : n, C i j * ((w.ofLp i - μ.ofLp i) * (w.ofLp j - μ.ofLp j)) := by
    rw [inner_mul_toEuclideanLin_eq]; change ⟪w - μ, C.toEuclideanLin (w - μ)⟫_ℝ = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      WithLp.ofLp_sub, Pi.sub_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : C j i = C i j := by simpa using congr_fun (congr_fun hC_symm i) j
    rw [hij]; ring
  have hpointwise (w : EuclideanSpace ℝ n) :
      exPostRegret F G Q R (affinePolicy K v w) w =
        ⟪a, D.toEuclideanLin a⟫_ℝ +
          (2 : ℝ) * (∑ i : n, cVec.ofLp i * (w.ofLp i - μ.ofLp i)) +
          ∑ i : n, ∑ j : n, C i j * ((w.ofLp i - μ.ofLp i) * (w.ofLp j - μ.ofLp j)) := by
    rw [exPostRegret_affinePolicy F G hQ hR K v w]
    have hdecomp : Δ.toEuclideanLin w + v = a + Δ.toEuclideanLin (w - μ) := by
      dsimp only [a]; rw [add_right_comm, ← map_add, add_sub_cancel]
    have hcross : ⟪a, D.toEuclideanLin (Δ.toEuclideanLin (w - μ))⟫_ℝ =
        ∑ i : n, cVec.ofLp i * (w.ofLp i - μ.ofLp i) := by
      rw [inner_toEuclideanLin_adj, inner_toEuclideanLin_adj, hD_symm.eq]
      simp [cVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hdecomp, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_toEuclideanLin_symm hD_symm (Δ.toEuclideanLin (w - μ)) a, hcross, hquad_term]; ring
  have : MeasureTheory.IsProbabilityMeasure P := hP.1
  have hint_c (i : n) : MeasureTheory.Integrable
      (fun w : EuclideanSpace ℝ n ↦ cVec.ofLp i * (w.ofLp i - μ.ofLp i)) P :=
    ((integrable_ofLp_of_hasSecondMoment hP i).sub (MeasureTheory.integrable_const _)).const_mul _
  have hint_q (i j : n) : MeasureTheory.Integrable
      (fun w : EuclideanSpace ℝ n ↦ C i j * ((w.ofLp i - μ.ofLp i) * (w.ofLp j - μ.ofLp j))) P :=
    (integrable_centered_mul_of_hasSecondMoment hP i j).const_mul _
  have hint_cross : MeasureTheory.Integrable
      (fun w : EuclideanSpace ℝ n ↦ (2 : ℝ) * (∑ i : n, cVec.ofLp i * (w.ofLp i - μ.ofLp i))) P :=
    (integrable_finset_sum Finset.univ fun i _ ↦ hint_c i).const_mul _
  have hint_quad : MeasureTheory.Integrable
      (fun w : EuclideanSpace ℝ n ↦
        ∑ i : n, ∑ j : n, C i j * ((w.ofLp i - μ.ofLp i) * (w.ofLp j - μ.ofLp j))) P :=
    integrable_finset_sum Finset.univ fun i _ ↦
      integrable_finset_sum Finset.univ fun j _ ↦ hint_q i j
  have hint1 : MeasureTheory.Integrable
      (fun _ : EuclideanSpace ℝ n ↦ ⟪a, D.toEuclideanLin a⟫_ℝ) P := MeasureTheory.integrable_const _
  have hint12 : MeasureTheory.Integrable
      (fun w : EuclideanSpace ℝ n ↦
        ⟪a, D.toEuclideanLin a⟫_ℝ + (2 : ℝ) * (∑ i : n, cVec.ofLp i * (w.ofLp i - μ.ofLp i))) P :=
    hint1.add hint_cross
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpointwise),
    MeasureTheory.integral_add hint12 hint_quad, MeasureTheory.integral_add hint1 hint_cross,
    MeasureTheory.integral_const_mul,
    integral_finset_sum Finset.univ
      (f := fun i (w : EuclideanSpace ℝ n) ↦ cVec.ofLp i * (w.ofLp i - μ.ofLp i))
      (fun i _ ↦ hint_c i),
    integral_finset_sum Finset.univ
      (f := fun i (w : EuclideanSpace ℝ n) ↦
        ∑ j : n, C i j * ((w.ofLp i - μ.ofLp i) * (w.ofLp j - μ.ofLp j)))
      (fun i _ ↦ integrable_finset_sum Finset.univ fun j _ ↦ hint_q i j)]
  simp_rw [integral_finset_sum Finset.univ
    (f := fun j (w : EuclideanSpace ℝ n) ↦
      C _ j * ((w.ofLp _ - μ.ofLp _) * (w.ofLp j - μ.ofLp j)))
    (fun j _ ↦ hint_q _ j), MeasureTheory.integral_const_mul]
  have hzero : (∑ i : n, cVec.ofLp i * ∫ w : EuclideanSpace ℝ n, (w.ofLp i - μ.ofLp i) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MeasureTheory.integral_sub
      (integrable_ofLp_of_hasSecondMoment hP i) (MeasureTheory.integrable_const _),
      ← ofLp_distMean_of_hasSecondMoment hP i]
    simp [μ, MeasureTheory.Measure.real, MeasureTheory.measure_univ]
  rw [hzero, mul_zero, add_zero]
  simp only [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real,
    MeasureTheory.measure_univ, ENNReal.toReal_one, one_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, distCov_apply, μ]
  congr 1; refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
  have hij : C j i = C i j := by simpa using congr_fun (congr_fun hC_symm i) j
  change C i j * _ = _ * C j i; rw [hij, mul_comm]

/-- Moment-based ambiguity set (`Formulation.tex` Section 2.2, eq. (8)):
`𝒫 = {P | HasSecondMoment P ∧ ‖distMean P - μHat‖ ^ 2 ≤ r₁ ∧`
`schattenLPNorm p (distCov P - SHat) ≤ r₂}`. -/
@[expose] def momentAmbiguitySet (μHat : EuclideanSpace ℝ n) (SHat : Matrix n n ℝ)
    (p : ℝ≥0∞) (r₁ r₂ : ℝ) : Set (MeasureTheory.Measure (EuclideanSpace ℝ n)) :=
  {P | HasSecondMoment P ∧ ‖distMean P - μHat‖ ^ 2 ≤ r₁ ∧
    Matrix.schattenLPNorm p (distCov P - SHat) ≤ r₂}

@[simp, grind =]
theorem mem_momentAmbiguitySet_iff {μHat : EuclideanSpace ℝ n} {SHat : Matrix n n ℝ}
    {p : ℝ≥0∞} {r₁ r₂ : ℝ} {P : MeasureTheory.Measure (EuclideanSpace ℝ n)} :
    P ∈ momentAmbiguitySet μHat SHat p r₁ r₂ ↔
      HasSecondMoment P ∧ ‖distMean P - μHat‖ ^ 2 ≤ r₁ ∧
        Matrix.schattenLPNorm p (distCov P - SHat) ≤ r₂ := Iff.rfl

/-- Shifted positive-semidefinite covariance ball
`{S₀ | S₀.PosSemidef ∧ schattenLPNorm p (S₀ - SHat) ≤ r₂}`. -/
@[expose] def shiftedPsdSchattenBall (SHat : Matrix n n ℝ) (p : ℝ≥0∞) (r₂ : ℝ) :
    Set (Matrix n n ℝ) :=
  {S₀ : Matrix n n ℝ | S₀.PosSemidef ∧ Matrix.schattenLPNorm p (S₀ - SHat) ≤ r₂}

theorem shiftedPsdSchattenBall_def (SHat : Matrix n n ℝ) (p : ℝ≥0∞) (r₂ : ℝ) :
    shiftedPsdSchattenBall SHat p r₂ =
      {S₀ : Matrix n n ℝ | S₀.PosSemidef ∧ Matrix.schattenLPNorm p (S₀ - SHat) ≤ r₂} := rfl

@[simp, grind =]
theorem mem_shiftedPsdSchattenBall_iff {SHat S₀ : Matrix n n ℝ} {p : ℝ≥0∞} {r₂ : ℝ} :
    S₀ ∈ shiftedPsdSchattenBall SHat p r₂ ↔
      S₀.PosSemidef ∧ Matrix.schattenLPNorm p (S₀ - SHat) ≤ r₂ := Iff.rfl

private lemma continuous_meanRegretTerm (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    Continuous (fun μ : EuclideanSpace ℝ n ↦
      ⟪(K - noncausalGain F G Q R).toEuclideanLin μ + v,
        (regretWeight F Q R).toEuclideanLin
          ((K - noncausalGain F G Q R).toEuclideanLin μ + v)⟫_ℝ) :=
  ((K - noncausalGain F G Q R).toEuclideanLin.toContinuousLinearMap.continuous.add
    continuous_const).inner
    ((regretWeight F Q R).toEuclideanLin.toContinuousLinearMap.continuous.comp
      ((K - noncausalGain F G Q R).toEuclideanLin.toContinuousLinearMap.continuous.add
        continuous_const))

/-- **Separable worst-case expected regret attainment** (`Reformulation.tex`, eq. (10)):
over `momentAmbiguitySet μHat SHat p r₁ r₂`, the expected regret of `affinePolicy K v` attains
the sum of the separate supremum over the mean ball and the supremum over the shifted PSD
covariance ball. -/
theorem isGreatest_expectedRegret_momentAmbiguitySet {F : Matrix n m ℝ} {G : Matrix n n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {μHat : EuclideanSpace ℝ n} {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    IsGreatest
      ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ n) ↦
          ∫ w, exPostRegret F G Q R (affinePolicy K v w) w ∂P) ''
        momentAmbiguitySet μHat SHat p r₁ r₂)
      (sSup ((fun μ : EuclideanSpace ℝ n ↦
          ⟪(K - noncausalGain F G Q R).toEuclideanLin μ + v,
            (regretWeight F Q R).toEuclideanLin
              ((K - noncausalGain F G Q R).toEuclideanLin μ + v)⟫_ℝ) ''
          {μ | ‖μ - μHat‖ ^ 2 ≤ r₁}) +
        sSup ((fun S₀ : Matrix n n ℝ ↦
          (S₀ * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace) ''
          shiftedPsdSchattenBall SHat p r₂)) := by
  let meanFn : EuclideanSpace ℝ n → ℝ := fun μ ↦
    ⟪(K - noncausalGain F G Q R).toEuclideanLin μ + v,
      (regretWeight F Q R).toEuclideanLin ((K - noncausalGain F G Q R).toEuclideanLin μ + v)⟫_ℝ
  let covFn : Matrix n n ℝ → ℝ := fun S₀ ↦
    (S₀ * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace
  obtain ⟨μStar, hμStar_mem, hμStar_max⟩ := (isCompact_meanBall μHat hr₁).exists_isMaxOn
    ⟨μHat, by simp [hr₁]⟩ (continuous_meanRegretTerm F G Q R K v).continuousOn
  have hmean_greatest : IsGreatest (meanFn '' {μ | ‖μ - μHat‖ ^ 2 ≤ r₁}) (meanFn μStar) :=
    ⟨⟨μStar, hμStar_mem, rfl⟩, by rintro _ ⟨μ, hμ, rfl⟩; exact hμStar_max hμ⟩
  have hC := posSemidef_regretMatrix_of_posDef (posDef_regretWeight F hQ hR)
    (noncausalGain F G Q R) K
  have hcov_greatest : IsGreatest (covFn '' shiftedPsdSchattenBall SHat p r₂)
      ((SHat * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace +
        r₂ * Matrix.schattenLPNorm p.conjExponent
          (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K)) :=
    Matrix.isGreatest_trace_mul_shiftedPsdSchattenBall hSHat hC
      (ENNReal.HolderConjugate.conjExponent hp) hr₂
  have hcov_sup := hcov_greatest.csSup_eq
  rcases hcov_greatest with ⟨⟨SStar, ⟨hSStar_psd, hSStar_norm⟩, hSStar_val⟩, hcov_ub⟩
  rw [hmean_greatest.csSup_eq, hcov_sup, ← hSStar_val]
  refine ⟨?_, ?_⟩
  · obtain ⟨PStar, hPStar_mom, hPStar_mean, hPStar_cov⟩ :=
      exists_hasSecondMoment_mean_cov μStar hSStar_psd
    exact ⟨PStar, ⟨hPStar_mom, by simpa [hPStar_mean] using hμStar_mem,
      by simpa [hPStar_cov] using hSStar_norm⟩, by
      dsimp only; rw [expectedRegret_affinePolicy hQ hR hPStar_mom K v, hPStar_mean, hPStar_cov]⟩
  · rintro _ ⟨P, ⟨hP_mom, hP_mean, hP_cov⟩, rfl⟩
    dsimp only; rw [expectedRegret_affinePolicy hQ hR hP_mom K v]
    exact add_le_add (hμStar_max hP_mean)
      (hSStar_val.symm ▸ hcov_ub ⟨distCov P, ⟨posSemidef_distCov hP_mom, hP_cov⟩, rfl⟩)

/-- Ambiguity-free specialization (`r₁ = r₂ = 0`, Remark 1 of `Formulation.tex`): the worst-case
expected regret collapses to the nominal expected regret at `(μHat, SHat)`. -/
theorem isGreatest_expectedRegret_momentAmbiguitySet_zero {F : Matrix n m ℝ} {G : Matrix n n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {μHat : EuclideanSpace ℝ n} {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    IsGreatest
      ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ n) ↦
          ∫ w, exPostRegret F G Q R (affinePolicy K v w) w ∂P) ''
        momentAmbiguitySet μHat SHat p 0 0)
      (⟪(K - noncausalGain F G Q R).toEuclideanLin μHat + v,
          (regretWeight F Q R).toEuclideanLin
            ((K - noncausalGain F G Q R).toEuclideanLin μHat + v)⟫_ℝ +
        (SHat * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨P₀, hP₀_mom, hP₀_mean, hP₀_cov⟩ := exists_hasSecondMoment_mean_cov μHat hSHat
    exact ⟨P₀, ⟨hP₀_mom, by simp [hP₀_mean], by simp [hP₀_cov]⟩, by
      dsimp only; rw [expectedRegret_affinePolicy hQ hR hP₀_mom K v, hP₀_mean, hP₀_cov]⟩
  · rintro _ ⟨P, ⟨hP_mom, hP_mean, hP_cov⟩, rfl⟩
    have h0 : ‖distMean P - μHat‖ ^ 2 ≤ 0 := hP_mean
    have hμ : distMean P = μHat :=
      sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (distMean P - μHat)]))
    have hS : distCov P = SHat := sub_eq_zero.mp ((Matrix.schattenLPNorm_eq_zero_iff hp).mp
      (le_antisymm hP_cov (Matrix.schattenLPNorm_nonneg p _)))
    dsimp only; rw [expectedRegret_affinePolicy hQ hR hP_mom K v, hμ, hS]

end ExpectedRegretAndAmbiguitySet

/-! ### Part 2: Nonconvex Quadratic Maximization over a Euclidean Ball (Lemma 1) -/

section MinimaxQuadBall

private lemma posSemidef_transpose_mul_mul_of_posDef {m n : Type*} [Fintype m] [Finite n]
    (C : Matrix m n ℝ) {D : Matrix m m ℝ} (hD : D.PosDef) : (Cᵀ * D * C).PosSemidef := by
  cases nonempty_fintype n
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.posSemidef.conjTranspose_mul_mul_same C

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Upper-bound attainment at `x* = -C y₀`** (`Lemma 1`, `Reformulation.tex` eq. (19)):
`max_{‖y - y₀‖² ≤ r} (-C y₀ + C y)ᵀ D (-C y₀ + C y) = r * ‖Cᵀ D C‖_∞`. -/
theorem isGreatest_quad_ball {r : ℝ} (hr : 0 ≤ r) (y₀ : EuclideanSpace ℝ n)
    (C : Matrix m n ℝ) {D : Matrix m m ℝ} (hD : D.PosDef) :
    IsGreatest
      ((fun y ↦ ⟪-(C.toEuclideanLin y₀) + C.toEuclideanLin y,
        D.toEuclideanLin (-(C.toEuclideanLin y₀) + C.toEuclideanLin y)⟫_ℝ) ''
        {y | ‖y - y₀‖ ^ 2 ≤ r})
      (r * Matrix.schattenLPNorm ⊤ (Cᵀ * D * C)) := by
  have hCDC : (Cᵀ * D * C).PosSemidef := posSemidef_transpose_mul_mul_of_posDef C hD
  have hrew (y : EuclideanSpace ℝ n) :
      ⟪-(C.toEuclideanLin y₀) + C.toEuclideanLin y,
        D.toEuclideanLin (-(C.toEuclideanLin y₀) + C.toEuclideanLin y)⟫_ℝ =
        ⟪y - y₀, (Cᵀ * D * C).toEuclideanLin (y - y₀)⟫_ℝ := by
    have h1 : -(C.toEuclideanLin y₀) + C.toEuclideanLin y = C.toEuclideanLin (y - y₀) := by
      rw [map_sub]; abel
    rw [h1, inner_mul_toEuclideanLin_eq]
  rcases isEmpty_or_nonempty n with hempty | hne
  · have hCDC0 : Cᵀ * D * C = 0 := Subsingleton.elim _ _
    refine ⟨⟨y₀, by simp [hr], by dsimp only; rw [hrew]; simp [hCDC0]⟩, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    have hy : y = y₀ := Subsingleton.elim _ _; dsimp only; rw [hrew]; simp [hy, hCDC0]
  · refine ⟨?_, ?_⟩
    · obtain ⟨ξ, hξ_norm, _, hξ_inner⟩ := hCDC.exists_unit_eigenvector_schattenLPNorm_top
      exact ⟨y₀ + Real.sqrt r • ξ,
        by simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r), hξ_norm, Real.sq_sqrt hr], by
        dsimp only; rw [hrew, add_sub_cancel_left, map_smul, real_inner_smul_left,
          real_inner_smul_right, hξ_inner, ← mul_assoc, Real.mul_self_sqrt hr]⟩
    · rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [hrew]
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · have h0 : ‖y - y₀‖ ^ 2 ≤ 0 := hy
        have hz : y - y₀ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (y - y₀)])
        simp [hz]
      · set s := Real.sqrt r; have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
        set v : EuclideanSpace ℝ n := (1 / s) • (y - y₀)
        have hv_norm : ‖v‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          have hsq : ‖y - y₀‖ ^ 2 ≤ s ^ 2 := by simpa [s, Real.sq_sqrt hr] using hy
          have hle : ‖y - y₀‖ ≤ s := by nlinarith [norm_nonneg (y - y₀), hs_pos]
          rw [one_div, inv_mul_le_iff₀ hs_pos]; linarith
        have hrayleigh := hCDC.isGreatest_rayleigh_unitBall.2 ⟨v, hv_norm, rfl⟩
        have hscale : ⟪y - y₀, (Cᵀ * D * C).toEuclideanLin (y - y₀)⟫_ℝ =
            r * ⟪v, (Cᵀ * D * C).toEuclideanLin v⟫_ℝ := by
          dsimp only [v]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]
          have h1 : (s * s) * ((1 / s) * ((1 / s) *
              ⟪y - y₀, (Cᵀ * D * C).toEuclideanLin (y - y₀)⟫_ℝ)) =
              ⟪y - y₀, (Cᵀ * D * C).toEuclideanLin (y - y₀)⟫_ℝ := by field_simp [hs_pos.ne']
          conv_lhs => rw [← h1, Real.mul_self_sqrt hr]
        rw [hscale]; exact mul_le_mul_of_nonneg_left hrayleigh hr

/-- **Uniform minimax lower bound** (`Lemma 1`, `Appendix.tex` lines 31–40): for every `x`,
`r * ‖Cᵀ D C‖_∞ ≤ sup_{‖y - y₀‖² ≤ r} (x + C y)ᵀ D (x + C y)`. -/
theorem lower_bound_quad_ball {r : ℝ} (hr : 0 ≤ r) (y₀ : EuclideanSpace ℝ n)
    (C : Matrix m n ℝ) {D : Matrix m m ℝ} (hD : D.PosDef) (x : EuclideanSpace ℝ m) :
    r * Matrix.schattenLPNorm ⊤ (Cᵀ * D * C) ≤
      sSup ((fun y ↦ ⟪x + C.toEuclideanLin y, D.toEuclideanLin (x + C.toEuclideanLin y)⟫_ℝ) ''
        {y | ‖y - y₀‖ ^ 2 ≤ r}) := by
  have hCDC : (Cᵀ * D * C).PosSemidef := posSemidef_transpose_mul_mul_of_posDef C hD
  let obj : EuclideanSpace ℝ n → ℝ := fun y ↦
    ⟪x + C.toEuclideanLin y, D.toEuclideanLin (x + C.toEuclideanLin y)⟫_ℝ
  have h1 : Continuous (fun y : EuclideanSpace ℝ n ↦ x + C.toEuclideanLin y) :=
    continuous_const.add C.toEuclideanLin.toContinuousLinearMap.continuous
  have hbdd : BddAbove (obj '' {y | ‖y - y₀‖ ^ 2 ≤ r}) := (isCompact_meanBall y₀ hr).bddAbove_image
    (h1.inner (D.toEuclideanLin.toContinuousLinearMap.continuous.comp h1)).continuousOn
  rcases isEmpty_or_nonempty n with hempty | hne
  · have hCDC0 : Cᵀ * D * C = 0 := Subsingleton.elim _ _
    rw [hCDC0, Matrix.schattenLPNorm_zero, mul_zero]
    exact (inner_posDef_nonneg hD (x + C.toEuclideanLin y₀)).trans
      (le_csSup hbdd ⟨y₀, by simp [hr], rfl⟩)
  · obtain ⟨ξ, hξ_norm, _, hξ_inner⟩ := hCDC.exists_unit_eigenvector_schattenLPNorm_top
    let u := x + C.toEuclideanLin y₀; let cross := ⟪u, D.toEuclideanLin (C.toEuclideanLin ξ)⟫_ℝ
    let α : ℝ := if 0 ≤ cross then Real.sqrt r else -Real.sqrt r; let yStar := y₀ + α • ξ
    have hyStar_mem : yStar ∈ {y | ‖y - y₀‖ ^ 2 ≤ r} := by
      have hα_sq : α ^ 2 = r := by dsimp only [α]; split_ifs <;> simp [Real.sq_sqrt hr]
      simp [yStar, norm_smul, Real.norm_eq_abs, sq_abs, hξ_norm, hα_sq]
    have hdecomp : x + C.toEuclideanLin yStar = u + α • C.toEuclideanLin ξ := by
      dsimp only [yStar, u]; rw [map_add, map_smul]; abel
    have hcross_nonneg : 0 ≤ 2 * α * cross := by
      dsimp only [α]; split_ifs with hsign
      · exact mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg r)) hsign
      · push Not at hsign; nlinarith [Real.sqrt_nonneg r]
    have hval : obj yStar =
        ⟪u, D.toEuclideanLin u⟫_ℝ + 2 * α * cross + r * Matrix.schattenLPNorm ⊤ (Cᵀ * D * C) := by
      dsimp only [obj]
      rw [hdecomp, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        inner_toEuclideanLin_symm hD.isHermitian.isSymm (C.toEuclideanLin ξ) u,
        inner_mul_toEuclideanLin_eq, hξ_inner]
      have hα_sq : α * α = r := by dsimp only [α]; split_ifs <;> simp [Real.mul_self_sqrt hr]
      linear_combination Matrix.schattenLPNorm ⊤ (Cᵀ * D * C) * hα_sq
    exact (by linarith [inner_posDef_nonneg hD u] :
      r * Matrix.schattenLPNorm ⊤ (Cᵀ * D * C) ≤ obj yStar).trans
      (le_csSup hbdd ⟨yStar, hyStar_mem, rfl⟩)

/-- **Minimax quadratic lemma** (`Lemma 1`, `Reformulation.tex` eq. (19)):
`⨅ x, sSup_{‖y - y₀‖² ≤ r} (x + C y)ᵀ D (x + C y) = r * ‖Cᵀ D C‖_∞`. -/
theorem minimax_quad_ball_eq {r : ℝ} (hr : 0 ≤ r) (y₀ : EuclideanSpace ℝ n)
    (C : Matrix m n ℝ) {D : Matrix m m ℝ} (hD : D.PosDef) :
    (⨅ x : EuclideanSpace ℝ m,
      sSup ((fun y ↦ ⟪x + C.toEuclideanLin y, D.toEuclideanLin (x + C.toEuclideanLin y)⟫_ℝ) ''
        {y | ‖y - y₀‖ ^ 2 ≤ r})) =
      r * Matrix.schattenLPNorm ⊤ (Cᵀ * D * C) :=
  IsLeast.csInf_eq
    ⟨⟨-(C.toEuclideanLin y₀), (isGreatest_quad_ball hr y₀ C hD).csSup_eq⟩,
      by rintro _ ⟨x, rfl⟩; exact lower_bound_quad_ball hr y₀ C hD x⟩

end MinimaxQuadBall

/-! ### Part 3: Shifted PSD Dual Maximizer, Theorem 2, and Regularization Identities -/

section DualMaximizerHelpers

private lemma posSemidef_vecMulVec_self {n : Type*} [Finite n] (v : n → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  classical
  cases nonempty_fintype n
  let M : Matrix n Unit ℝ := Matrix.of fun i _ ↦ v i
  have hM : M * Mᵀ = Matrix.vecMulVec v v := by
    ext i j; simp [M, Matrix.mul_apply, Matrix.vecMulVec]
  rw [← hM]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    (Matrix.PosSemidef.one (n := Unit) (R := ℝ)).mul_mul_conjTranspose_same M

private lemma isHermitian_eq_eigenvectorUnitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h

private lemma spectral_schattenLPNorm_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) (hC0 : C ≠ 0) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hqt : q ≠ ⊤) :
    0 < Matrix.schattenLPNorm q C ∧
      (Matrix.schattenLPNorm q C) ^ q.toReal =
        ∑ i : n, (hC.isHermitian.eigenvalues i) ^ q.toReal := by
  have hQ0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hqt
  let d : n → ℝ := hC.isHermitian.eigenvalues
  have hS_norm : Matrix.schattenLPNorm q C = ‖WithLp.toLp q d‖ := by
    rw [isHermitian_eq_eigenvectorUnitary_conj hC.isHermitian,
      Matrix.schattenLPNorm_orthogonal_conj_diagonal hq1 hC.isHermitian.eigenvectorUnitary.2]
  refine ⟨lt_of_le_of_ne (Matrix.schattenLPNorm_nonneg q C)
    (Ne.symm ((Matrix.schattenLPNorm_eq_zero_iff hq1).not.mpr hC0)), ?_⟩
  rw [hS_norm, PiLp.norm_eq_sum hQ0, ← Real.rpow_mul
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) q.toReal),
    one_div_mul_cancel hQ0.ne', Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [PiLp.toLp_apply, Real.norm_of_nonneg (hC.eigenvalues_nonneg i)]

private lemma posSemidef_trace_mul_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  let U : Matrix n n ℝ := hA.isHermitian.eigenvectorUnitary
  let d : n → ℝ := hA.isHermitian.eigenvalues
  have hB' : (Uᵀ * B * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hB.mul_mul_conjTranspose_same Uᵀ
  have htr : (A * B).trace = ∑ i : n, d i * (Uᵀ * B * U) i i := by
    calc (A * B).trace
        = ((U * Matrix.diagonal d * Uᵀ) * B).trace := by
          rw [isHermitian_eq_eigenvectorUnitary_conj hA.isHermitian]
      _ = (B * (U * Matrix.diagonal d * Uᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (Uᵀ * (B * (U * Matrix.diagonal d))).trace := by
          simpa only [← Matrix.mul_assoc] using Matrix.trace_mul_comm (B * U * Matrix.diagonal d) Uᵀ
      _ = ((Uᵀ * B * U) * Matrix.diagonal d).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ i : n, d i * (Uᵀ * B * U) i i := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal, mul_comm]
  rw [htr]; refine Finset.sum_nonneg fun i _ ↦ ?_
  let ei : n → ℝ := fun k ↦ if k = i then 1 else 0
  have hdiag : (Uᵀ * B * U) i i = star ei ⬝ᵥ ((Uᵀ * B * U) *ᵥ ei) := by
    simp [ei, dotProduct, Matrix.mulVec]
  rw [hdiag]; exact mul_nonneg (hA.eigenvalues_nonneg i) (hB'.dotProduct_mulVec_nonneg ei)

private lemma continuous_regretMatrix {m n : Type*} [Fintype m]
    (D : Matrix m m ℝ) (Ko : Matrix m n ℝ) :
    Continuous (fun K : Matrix m n ℝ ↦ regretMatrix D Ko K) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [regretMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]; fun_prop

private lemma frobenius_norm_sq_eq_sum_col {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖A‖ ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num; simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]; rw [Finset.sum_comm]

private lemma posDef_quad_lower_bound {m : Type*} [Fintype m]
    {D : Matrix m m ℝ} (hD : D.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : EuclideanSpace ℝ m, c * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (D *ᵥ u.ofLp) := by
  classical
  rcases isEmpty_or_nonempty m with hempty | hne
  · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩; have hu : u = 0 := Subsingleton.elim _ _; simp [hu]
  · let e₀ : EuclideanSpace ℝ m :=
      WithLp.toLp 2 (fun k : m ↦ if k = Classical.arbitrary m then (1 : ℝ) else 0)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ m) 1).exists_isMinOn
      ⟨e₀, by simp [e₀, EuclideanSpace.norm_eq]⟩
      (continuous_id.inner (𝕜 := ℝ) D.toEuclideanLin.toContinuousLinearMap.continuous).continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h ↦ by
      have : u₀ = 0 := WithLp.ofLp_injective 2 h; simp [this] at hu₀_norm
    have hinner_eq (u : EuclideanSpace ℝ m) :
        ⟪u, D.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (D *ᵥ u.ofLp) := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct, mul_comm]
    refine ⟨⟪u₀, D.toEuclideanLin u₀⟫_ℝ,
      by rw [hinner_eq]; simpa using hD.dotProduct_mulVec_pos hu₀_ne, fun u ↦ ?_⟩
    rw [← hinner_eq]; rcases eq_or_ne u 0 with rfl | hu_ne
    · simp
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let v : EuclideanSpace ℝ m := (1 / ‖u‖) • u
      have hmin : ⟪u₀, D.toEuclideanLin u₀⟫_ℝ ≤ ⟪v, D.toEuclideanLin v⟫_ℝ :=
        hu₀_min (by simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne'])
      have hscale : ⟪v, D.toEuclideanLin v⟫_ℝ = (1 / ‖u‖ ^ 2) * ⟪u, D.toEuclideanLin u⟫_ℝ := by
        dsimp only [v]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hscale, one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hmin
      exact hmin

private lemma eventually_cocompact_of_quad_lower_bound {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (f : E → ℝ) (x₀ : E) (L : Set E) {alpha : ℝ} (halpha : 0 < alpha)
    (hlower : ∀ x : E, alpha * ‖x - x₀‖ ^ 2 ≤ f x) :
    ∀ᶠ x in Filter.cocompact E ⊓ Filter.principal L, f 0 ≤ f x := by
  rw [Filter.eventually_inf_principal]; let B : ℝ := max 0 (f 0)
  refine Filter.mem_of_superset
    (isCompact_closedBall (0 : E) (‖x₀‖ + Real.sqrt (B / alpha) + 1)).compl_mem_cocompact
    fun x hx_compl _ ↦ ?_
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx_compl
  have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
  have hsq_lt : B / alpha < ‖x - x₀‖ ^ 2 := by
    have h1 := pow_lt_pow_left₀ (by linarith : Real.sqrt (B / alpha) < ‖x - x₀‖)
      (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg (le_max_left _ _) halpha.le)] at h1
  have h1 : B < alpha * ‖x - x₀‖ ^ 2 := by rwa [div_lt_iff₀ halpha, mul_comm] at hsq_lt
  exact (le_max_right 0 (f 0)).trans (h1.le.trans (hlower x))

private lemma exists_isMinOn_trace_quad_submodule {m n : Type*} [Fintype m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosDef) (KoS : Matrix m n ℝ)
    (L' : Submodule ℝ (Matrix m n ℝ)) :
    ∃ MStar ∈ L', IsMinOn
      (fun M : Matrix m n ℝ ↦ ((M - KoS)ᵀ * D * (M - KoS)).trace) L' MStar := by
  open scoped Matrix.Norms.Frobenius in
  let obj : Matrix m n ℝ → ℝ := fun M ↦ ((M - KoS)ᵀ * D * (M - KoS)).trace
  have htr : Continuous (fun X : Matrix n n ℝ ↦ X.trace) := by
    simp only [Matrix.trace, Matrix.diag]; fun_prop
  obtain ⟨c, hc_pos, hc_bound⟩ := posDef_quad_lower_bound hD
  refine (htr.comp (continuous_regretMatrix D KoS)).continuousOn.exists_isMinOn'
    L'.isClosed_of_finiteDimensional L'.zero_mem
    (eventually_cocompact_of_quad_lower_bound obj KoS L' hc_pos fun M ↦ ?_)
  rw [frobenius_norm_sq_eq_sum_col, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦
    (hc_bound (WithLp.toLp 2 (fun i : m ↦ (M - KoS) i j))).trans (le_of_eq ?_)
  simp only [dotProduct, Matrix.mulVec, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

end DualMaximizerHelpers

section MainTheoremAndRegularization

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Explicit closed-form covariance dual maximizer `S⋆` (`Appendix.tex` lines 62–68):
- `SHat` when `C = 0`;
- `SHat + r₂ ξ ξᵀ` when `p = 1` (`q = ⊤`), for a leading unit eigenvector `ξ` of `C`;
- `SHat + r₂ I` when `p = ⊤` (`q = 1`);
- `SHat + r₂ ‖C‖_q^{-(q - 1)} C^{q - 1}` when `1 < p < ⊤` (`1 < q < ⊤`). -/
@[expose] noncomputable def shiftedCovarianceDualMaximizer (SHat : Matrix n n ℝ)
    {C : Matrix n n ℝ} (hC : C.PosSemidef) (p q : ℝ≥0∞) (r₂ : ℝ) : Matrix n n ℝ :=
  if hC0 : C = 0 then SHat
  else if p = 1 then
    have : Nonempty n := by
      by_contra! hempty; let _ : IsEmpty n := hempty; exact hC0 (Subsingleton.elim C 0)
    let ξ := Classical.choose hC.exists_unit_eigenvector_schattenLPNorm_top
    SHat + r₂ • Matrix.vecMulVec ξ.ofLp ξ.ofLp
  else if q = 1 then
    SHat + r₂ • (1 : Matrix n n ℝ)
  else
    let U : Matrix n n ℝ := hC.isHermitian.eigenvectorUnitary
    let d : n → ℝ := hC.isHermitian.eigenvalues
    SHat + (r₂ * (Matrix.schattenLPNorm q C) ^ (-(q.toReal - 1))) •
      (U * Matrix.diagonal (fun i ↦ d i ^ (q.toReal - 1)) * Uᵀ)

/-- Feasibility of `shiftedCovarianceDualMaximizer` in `shiftedPsdSchattenBall SHat p r₂`. -/
theorem shiftedCovarianceDualMaximizer_mem_shiftedPsdSchattenBall
    {SHat C : Matrix n n ℝ} (hSHat : SHat.PosSemidef) (hC : C.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    shiftedCovarianceDualMaximizer SHat hC p q r₂ ∈ shiftedPsdSchattenBall SHat p r₂ := by
  have hp1 : 1 ≤ p := hpq.one_le; have hq1 : 1 ≤ q := hpq.symm.one_le
  have hne_of_ne0 (hC0 : C ≠ 0) : Nonempty n := by
    by_contra! hempty; let _ : IsEmpty n := hempty; exact hC0 (Subsingleton.elim C 0)
  dsimp only [shiftedCovarianceDualMaximizer]; split_ifs with hC0 hp_one hq_one
  · exact ⟨hSHat, by simp [hr₂]⟩
  · have : Nonempty n := hne_of_ne0 hC0
    set ξ := Classical.choose hC.exists_unit_eigenvector_schattenLPNorm_top
    obtain ⟨hξ_norm, -, -⟩ := Classical.choose_spec hC.exists_unit_eigenvector_schattenLPNorm_top
    let Δ := r₂ • Matrix.vecMulVec ξ.ofLp ξ.ofLp
    have hΔ_psd : Δ.PosSemidef := (posSemidef_vecMulVec_self ξ.ofLp).smul hr₂
    refine ⟨hSHat.add hΔ_psd, ?_⟩
    rw [hp_one, add_sub_cancel_left, hΔ_psd.schattenLPNorm_one_eq_trace]
    have hsum : ∑ i : n, ξ.ofLp i * ξ.ofLp i = 1 := by
      have h1 : ‖ξ‖ ^ 2 = 1 := by rw [hξ_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Real.norm_eq_abs, sq_abs, sq] using h1
    simp [Δ, Matrix.trace, Matrix.vecMulVec, ← Finset.mul_sum, hsum]
  · have : Nonempty n := hne_of_ne0 hC0
    have hΔ_psd : (r₂ • (1 : Matrix n n ℝ)).PosSemidef :=
      (Matrix.PosSemidef.one (n := n) (R := ℝ)).smul hr₂
    refine ⟨hSHat.add hΔ_psd, ?_⟩
    rw [hpq.eq_top_iff_eq_one.mpr hq_one, add_sub_cancel_left]
    have hdiag : (r₂ • (1 : Matrix n n ℝ)) = Matrix.diagonal (Function.const n r₂) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag, Matrix.schattenLPNorm_diagonal le_top, PiLp.norm_toLp_const' r₂]
    simp [Real.norm_of_nonneg hr₂]
  · have hqt : q ≠ ⊤ := fun h ↦ hp_one (hpq.symm.eq_top_iff_eq_one.mp h)
    have hpt : p ≠ ⊤ := fun h ↦ hq_one (hpq.eq_top_iff_eq_one.mp h)
    have hpq_real : p.toReal.HolderConjugate q.toReal := hpq.toReal_of_ne_top hpt hqt
    set P := p.toReal; set Q := q.toReal; set S := Matrix.schattenLPNorm q C
    have hP0 : 0 < P := hpq_real.pos; have hQP : (Q - 1) * P = Q := hpq_real.symm.sub_one_mul_conj
    obtain ⟨hS_pos, hSq⟩ := spectral_schattenLPNorm_rpow hC hC0 hq1 hqt
    let U : Matrix n n ℝ := hC.isHermitian.eigenvectorUnitary
    let d : n → ℝ := hC.isHermitian.eigenvalues
    let w : n → ℝ := fun i ↦ (r₂ * S ^ (-(Q - 1))) * d i ^ (Q - 1)
    have hw_nn (i : n) : 0 ≤ w i := mul_nonneg
      (mul_nonneg hr₂ (Real.rpow_nonneg hS_pos.le _)) (Real.rpow_nonneg (hC.eigenvalues_nonneg i) _)
    have hΔ_eq : (r₂ * S ^ (-(Q - 1))) • (U * Matrix.diagonal (fun i ↦ d i ^ (Q - 1)) * Uᵀ) =
        U * Matrix.diagonal w * Uᵀ := by
      ext i j; simp [w, Matrix.mul_apply, Matrix.diagonal, Finset.mul_sum]; ring
    rw [hΔ_eq]
    have hΔ_psd : (U * Matrix.diagonal w * Uᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.PosSemidef.diagonal hw_nn).mul_mul_conjTranspose_same U
    refine ⟨hSHat.add hΔ_psd, ?_⟩
    rw [add_sub_cancel_left,
      Matrix.schattenLPNorm_orthogonal_conj_diagonal hp1 hC.isHermitian.eigenvectorUnitary.2,
      PiLp.norm_eq_sum hP0]
    have hterm (i : n) : ‖(WithLp.toLp p w) i‖ ^ P = (r₂ ^ P / S ^ Q) * d i ^ Q := by
      rw [PiLp.toLp_apply, Real.norm_of_nonneg (hw_nn i)]; dsimp only [w]
      rw [Real.mul_rpow (mul_nonneg hr₂ (Real.rpow_nonneg hS_pos.le _))
          (Real.rpow_nonneg (hC.eigenvalues_nonneg i) _),
        Real.mul_rpow hr₂ (Real.rpow_nonneg hS_pos.le _),
        ← Real.rpow_mul hS_pos.le, ← Real.rpow_mul (hC.eigenvalues_nonneg i), hQP,
        neg_mul, hQP, Real.rpow_neg hS_pos.le]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, ← hSq,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos Q).ne',
      ← Real.rpow_mul hr₂, mul_one_div_cancel hP0.ne', Real.rpow_one]

/-- Exact dual trace attainment for `shiftedCovarianceDualMaximizer` (`Appendix.tex` line 69). -/
theorem trace_shiftedCovarianceDualMaximizer_mul
    {SHat C : Matrix n n ℝ} (hC : C.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r₂ : ℝ} :
    (shiftedCovarianceDualMaximizer SHat hC p q r₂ * C).trace =
      (SHat * C).trace + r₂ * Matrix.schattenLPNorm q C := by
  have hq1 : 1 ≤ q := hpq.symm.one_le
  dsimp only [shiftedCovarianceDualMaximizer]; split_ifs with hC0 hp_one hq_one
  · simp [hC0]
  · have : Nonempty n := by
      by_contra! hempty; let _ : IsEmpty n := hempty; exact hC0 (Subsingleton.elim C 0)
    set ξ := Classical.choose hC.exists_unit_eigenvector_schattenLPNorm_top
    obtain ⟨-, -, hξ_inner⟩ := Classical.choose_spec hC.exists_unit_eigenvector_schattenLPNorm_top
    rw [hpq.symm.eq_top_iff_eq_one.mpr hp_one, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
    congr 2; have hC_symm : C.IsSymm := hC.isHermitian.isSymm
    calc ((Matrix.vecMulVec ξ.ofLp ξ.ofLp) * C).trace
        = ∑ i : n, ∑ j : n, ξ.ofLp i * (C i j * ξ.ofLp j) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : C i j = C j i := by simpa using congr_fun (congr_fun hC_symm j) i
          rw [← hij]; ring
      _ = ⟪ξ, C.toEuclideanLin ξ⟫_ℝ := by
          simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
      _ = Matrix.schattenLPNorm ⊤ C := hξ_inner
  · rw [hq_one, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul, hC.schattenLPNorm_one_eq_trace]
  · have hqt : q ≠ ⊤ := fun h ↦ hp_one (hpq.symm.eq_top_iff_eq_one.mp h)
    have hpt : p ≠ ⊤ := fun h ↦ hq_one (hpq.eq_top_iff_eq_one.mp h)
    have hpq_real : p.toReal.HolderConjugate q.toReal := hpq.toReal_of_ne_top hpt hqt
    set Q := q.toReal; set S := Matrix.schattenLPNorm q C
    have hQ0 : 0 < Q := hpq_real.symm.pos; have hQ1_pos : 0 < Q - 1 := hpq_real.symm.sub_one_pos
    obtain ⟨hS_pos, hSq⟩ := spectral_schattenLPNorm_rpow hC hC0 hq1 hqt
    set U : Matrix n n ℝ := ↑hC.isHermitian.eigenvectorUnitary with hU_def
    have hUl : Uᵀ * U = 1 :=
      (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hC.isHermitian.eigenvectorUnitary.2
    set d : n → ℝ := hC.isHermitian.eigenvalues with hd_def
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
    have htr : ((U * Matrix.diagonal (fun i ↦ d i ^ (Q - 1)) * Uᵀ) * C).trace =
        ∑ i : n, d i ^ Q := by
      calc ((U * Matrix.diagonal (fun i ↦ d i ^ (Q - 1)) * Uᵀ) * C).trace
          = (((U * Matrix.diagonal (fun i ↦ d i ^ (Q - 1)) * Uᵀ) *
              (U * Matrix.diagonal d)) * Uᵀ).trace := by
            rw [isHermitian_eq_eigenvectorUnitary_conj hC.isHermitian, ← hU_def, ← hd_def]
            simp only [Matrix.mul_assoc]
        _ = (Uᵀ * ((U * Matrix.diagonal (fun i ↦ d i ^ (Q - 1)) * Uᵀ) *
              (U * Matrix.diagonal d))).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i ↦ d i ^ (Q - 1)) * Matrix.diagonal d).trace := by
            simp only [← Matrix.mul_assoc, hUl, Matrix.one_mul]
            rw [Matrix.mul_assoc (Matrix.diagonal _) Uᵀ U, hUl, Matrix.mul_one]
        _ = ∑ i : n, d i ^ Q := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rcases eq_or_lt_of_le (hC.eigenvalues_nonneg i) with hdi | hdi
            · rw [← hd_def] at hdi
              rw [← hdi, Real.zero_rpow hQ1_pos.ne', Real.zero_rpow hQ0.ne', zero_mul]
            · rw [← hd_def] at hdi; conv_lhs => rhs; rw [← Real.rpow_one (d i)]
              rw [← Real.rpow_add hdi]; ring_nf
    have hpow : S ^ (-(Q - 1)) * S ^ Q = S := by
      rw [← Real.rpow_add hS_pos]; ring_nf; exact Real.rpow_one S
    rw [htr, ← hSq, mul_assoc]; exact congr_arg (r₂ * ·) hpow

/-- Primal regularized objective (`Reformulation.tex`, eq. (35)):
`f(K) = Tr(SHat C(K)) + r₁ ‖C(K)‖_∞ + r₂ ‖C(K)‖_q`. -/
@[expose] noncomputable def primalRegularizedObj (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (SHat : Matrix n n ℝ)
    (q : ℝ≥0∞) (r₁ r₂ : ℝ) (K : Matrix m n ℝ) : ℝ :=
  (SHat * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace +
    r₁ * Matrix.schattenLPNorm ⊤ (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K) +
    r₂ * Matrix.schattenLPNorm q (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K)

theorem primalRegularizedObj_def (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (SHat : Matrix n n ℝ)
    (q : ℝ≥0∞) (r₁ r₂ : ℝ) (K : Matrix m n ℝ) :
    primalRegularizedObj F G Q R SHat q r₁ r₂ K =
      (SHat * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace +
        r₁ * Matrix.schattenLPNorm ⊤ (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K) +
        r₂ * Matrix.schattenLPNorm q
          (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K) := rfl

/-- Continuity of `primalRegularizedObj F G Q R SHat q r₁ r₂` for `1 ≤ q`. -/
theorem continuous_primalRegularizedObj (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (SHat : Matrix n n ℝ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (r₁ r₂ : ℝ) :
    Continuous (primalRegularizedObj F G Q R SHat q r₁ r₂) := by
  have hreg := continuous_regretMatrix (regretWeight F Q R) (noncausalGain F G Q R)
  have htr : Continuous (fun M : Matrix n n ℝ ↦ (SHat * M).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; fun_prop
  exact ((htr.comp hreg).add (continuous_const.mul ((Matrix.continuous_schattenLPNorm le_top).comp
    hreg))).add (continuous_const.mul ((Matrix.continuous_schattenLPNorm hq).comp hreg))

private lemma primalRegularizedObj_eq_sSup_zero_mean {F : Matrix n m ℝ} {G : Matrix n n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (K : Matrix m n ℝ) :
    primalRegularizedObj F G Q R SHat q r₁ r₂ K =
      sSup ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ n) ↦
          ∫ w, exPostRegret F G Q R (affinePolicy K 0 w) w ∂P) ''
        momentAmbiguitySet 0 SHat p r₁ r₂) := by
  have hD : (regretWeight F Q R).PosDef := posDef_regretWeight F hQ hR
  have hC := posSemidef_regretMatrix_of_posDef hD (noncausalGain F G Q R) K
  have h1 := (isGreatest_expectedRegret_momentAmbiguitySet
    (F := F) (G := G) (μHat := 0) hQ hR hSHat hpq.one_le hr₁ hr₂ K 0).csSup_eq
  have hmean : sSup ((fun μ : EuclideanSpace ℝ n ↦
      ⟪(K - noncausalGain F G Q R).toEuclideanLin μ + 0,
        (regretWeight F Q R).toEuclideanLin
          ((K - noncausalGain F G Q R).toEuclideanLin μ + 0)⟫_ℝ) '' {μ | ‖μ - 0‖ ^ 2 ≤ r₁}) =
      r₁ * Matrix.schattenLPNorm ⊤
        (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K) := by
    simpa [regretMatrix_def] using
      (isGreatest_quad_ball hr₁ (0 : EuclideanSpace ℝ n) (K - noncausalGain F G Q R) hD).csSup_eq
  rw [h1, shiftedPsdSchattenBall_def, hmean,
    (Matrix.isGreatest_trace_mul_shiftedPsdSchattenBall hSHat hC hpq hr₂).csSup_eq,
    primalRegularizedObj_def]; ring

/-- Convexity of `primalRegularizedObj F G Q R SHat q r₁ r₂` on `Set.univ`. -/
theorem convexOn_primalRegularizedObj {F : Matrix n m ℝ} {G : Matrix n n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    ConvexOn ℝ Set.univ (primalRegularizedObj F G Q R SHat q r₁ r₂) := by
  let p := q.conjExponent
  have hpq : p.HolderConjugate q := (ENNReal.HolderConjugate.conjExponent hq).symm
  have hD : (regretWeight F Q R).PosDef := posDef_regretWeight F hQ hR
  refine ⟨convex_univ, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
  rw [primalRegularizedObj_eq_sSup_zero_mean hQ hR hSHat hpq hr₁ hr₂ (a • K₁ + b • K₂)]
  have hne : ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ n) ↦
      ∫ w, exPostRegret F G Q R (affinePolicy (a • K₁ + b • K₂) 0 w) w ∂P) ''
      momentAmbiguitySet 0 SHat p r₁ r₂).Nonempty := by
    obtain ⟨P₀, hP₀_mom, hP₀_mean, hP₀_cov⟩ := exists_hasSecondMoment_mean_cov 0 hSHat
    exact ⟨_, ⟨P₀, ⟨hP₀_mom, by simp [hP₀_mean, hr₁], by simp [hP₀_cov, hr₂]⟩, rfl⟩⟩
  refine csSup_le hne ?_; rintro _ ⟨P, hP_mem, rfl⟩; dsimp only
  have hP : HasSecondMoment P := hP_mem.1; let Ko := noncausalGain F G Q R
  have hpoint (w : EuclideanSpace ℝ n) :
      exPostRegret F G Q R (affinePolicy (a • K₁ + b • K₂) 0 w) w ≤
        a * exPostRegret F G Q R (affinePolicy K₁ 0 w) w +
          b * exPostRegret F G Q R (affinePolicy K₂ 0 w) w := by
    rw [exPostRegret_affinePolicy F G hQ hR, exPostRegret_affinePolicy F G hQ hR,
      exPostRegret_affinePolicy F G hQ hR]
    have hmat : a • K₁ + b • K₂ - Ko = a • (K₁ - Ko) + b • (K₂ - Ko) := by
      calc a • K₁ + b • K₂ - Ko = a • K₁ + b • K₂ - (a + b) • Ko := by rw [hab, one_smul]
        _ = a • (K₁ - Ko) + b • (K₂ - Ko) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hcomb : (a • K₁ + b • K₂ - Ko).toEuclideanLin w + 0 =
        a • ((K₁ - Ko).toEuclideanLin w) + b • ((K₂ - Ko).toEuclideanLin w) := by
      rw [add_zero, hmat, map_add, map_smul, map_smul]; rfl
    rw [hcomb, add_zero, add_zero]; exact quad_convex_comb_sub hD _ _ ha hb hab
  have hint1 := integrable_exPostRegret_affinePolicy F G hQ hR hP K₁ 0
  have hint2 := integrable_exPostRegret_affinePolicy F G hQ hR hP K₂ 0
  have hle_obj (K' : Matrix m n ℝ) : (∫ w, exPostRegret F G Q R (affinePolicy K' 0 w) w ∂P) ≤
      primalRegularizedObj F G Q R SHat q r₁ r₂ K' := by
    rw [primalRegularizedObj_eq_sSup_zero_mean hQ hR hSHat hpq hr₁ hr₂ K']
    exact le_csSup
      (isGreatest_expectedRegret_momentAmbiguitySet hQ hR hSHat hpq.one_le hr₁ hr₂ K' 0).bddAbove
      ⟨P, hP_mem, rfl⟩
  calc (∫ w, exPostRegret F G Q R (affinePolicy (a • K₁ + b • K₂) 0 w) w ∂P)
      ≤ ∫ w, (a * exPostRegret F G Q R (affinePolicy K₁ 0 w) w +
          b * exPostRegret F G Q R (affinePolicy K₂ 0 w) w) ∂P :=
        MeasureTheory.integral_mono
          (integrable_exPostRegret_affinePolicy F G hQ hR hP (a • K₁ + b • K₂) 0)
          ((hint1.const_mul a).add (hint2.const_mul b)) hpoint
    _ = a * (∫ w, exPostRegret F G Q R (affinePolicy K₁ 0 w) w ∂P) +
          b * (∫ w, exPostRegret F G Q R (affinePolicy K₂ 0 w) w ∂P) := by
        rw [MeasureTheory.integral_add (hint1.const_mul a) (hint2.const_mul b),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ a * primalRegularizedObj F G Q R SHat q r₁ r₂ K₁ +
          b * primalRegularizedObj F G Q R SHat q r₁ r₂ K₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (hle_obj K₁) ha)
          (mul_le_mul_of_nonneg_left (hle_obj K₂) hb)

/-- **Existence of an optimal gain `K⋆ ∈ L`** minimizing `primalRegularizedObj` over any linear
subspace `L` (`Theorem 2`, `Reformulation.tex` eq. (35)). -/
theorem exists_isMinOn_primalRegularizedObj {F : Matrix n m ℝ} {G : Matrix n n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (L : Submodule ℝ (Matrix m n ℝ)) :
    ∃ KStar ∈ L, IsMinOn (primalRegularizedObj F G Q R SHat q r₁ r₂) L KStar := by
  have hD : (regretWeight F Q R).PosDef := posDef_regretWeight F hQ hR
  let Ko := noncausalGain F G Q R
  rcases eq_or_lt_of_le (add_nonneg hr₁ hr₂) with hr_zero | hr_pos
  · have hr₁0 : r₁ = 0 := by linarith
    have hr₂0 : r₂ = 0 := by linarith
    subst hr₁0 hr₂0
    let U : Matrix n n ℝ := hSHat.isHermitian.eigenvectorUnitary
    let d : n → ℝ := hSHat.isHermitian.eigenvalues
    let S : Matrix n n ℝ := U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Uᵀ
    have hS_symm : Sᵀ = S := by
      simp [S, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    have hSS : S * S = SHat := by
      have hUl : Uᵀ * U = 1 :=
        (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hSHat.isHermitian.eigenvectorUnitary.2
      have hdiag_sq : Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (d i)) = Matrix.diagonal d := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
        exact Real.mul_self_sqrt (hSHat.eigenvalues_nonneg i)
      dsimp only [S]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ, hUl, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
        hdiag_sq, ← Matrix.mul_assoc U]
      exact (isHermitian_eq_eigenvectorUnitary_conj hSHat.isHermitian).symm
    have hobj_eq (K : Matrix m n ℝ) : primalRegularizedObj F G Q R SHat q 0 0 K =
        ((K * S - Ko * S)ᵀ * regretWeight F Q R * (K * S - Ko * S)).trace := by
      simp only [primalRegularizedObj_def, zero_mul, add_zero, regretMatrix_def]
      calc (SHat * ((K - Ko)ᵀ * regretWeight F Q R * (K - Ko))).trace
          = ((S * ((K - Ko)ᵀ * regretWeight F Q R * (K - Ko))) * S).trace := by
              rw [← hSS, Matrix.mul_assoc]; exact Matrix.trace_mul_comm _ _
        _ = ((K * S - Ko * S)ᵀ * regretWeight F Q R * (K * S - Ko * S)).trace := by
              simp only [← Matrix.mul_assoc]
              rw [← Matrix.sub_mul, Matrix.transpose_mul, hS_symm, Matrix.mul_assoc]
    let Φ : L →ₗ[ℝ] Matrix m n ℝ :=
      { toFun := fun K ↦ (K : Matrix m n ℝ) * S
        map_add' := fun K₁ K₂ ↦ Matrix.add_mul _ _ _
        map_smul' := fun c K ↦ Matrix.smul_mul _ _ _ }
    obtain ⟨MStar, ⟨KStar, rfl⟩, hMStar_min⟩ :=
      exists_isMinOn_trace_quad_submodule hD (Ko * S) (LinearMap.range Φ)
    exact ⟨KStar.1, KStar.2, fun K hK ↦ by
      change primalRegularizedObj F G Q R SHat q 0 0 KStar.1 ≤
        primalRegularizedObj F G Q R SHat q 0 0 K
      rw [hobj_eq KStar.1, hobj_eq K]; exact hMStar_min ⟨⟨K, hK⟩, rfl⟩⟩
  · open scoped Matrix.Norms.Frobenius in
    let obj := primalRegularizedObj F G Q R SHat q r₁ r₂
    obtain ⟨c, hc_pos, hc_bound⟩ := posDef_quad_lower_bound hD
    rcases isEmpty_or_nonempty n with hempty | hne
    · refine ⟨0, L.zero_mem, fun K _ ↦ ?_⟩; have hK0 : K = 0 := Subsingleton.elim K 0; simp [hK0]
    · have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hlower (K : Matrix m n ℝ) :
          ((r₁ + r₂) * c / (Fintype.card n : ℝ)) * ‖K - Ko‖ ^ 2 ≤ obj K := by
        have hC := posSemidef_regretMatrix_of_posDef hD Ko K
        have htr_nn := posSemidef_trace_mul_nonneg hSHat hC
        have hq_ge := Matrix.schattenLPNorm_top_le_schattenLPNorm hq
          (regretMatrix (regretWeight F Q R) Ko K)
        have hobj_ge : (r₁ + r₂) *
            Matrix.schattenLPNorm ⊤ (regretMatrix (regretWeight F Q R) Ko K) ≤ obj K := by
          dsimp only [obj]; rw [primalRegularizedObj_def]
          nlinarith [mul_le_mul_of_nonneg_left hq_ge hr₂]
        have hcol (j : n) : c * ‖WithLp.toLp 2 (fun i : m ↦ (K - Ko) i j)‖ ^ 2 ≤
            Matrix.schattenLPNorm ⊤ (regretMatrix (regretWeight F Q R) Ko K) := by
          let ej : EuclideanSpace ℝ n := EuclideanSpace.single j 1
          have hray := hC.isGreatest_rayleigh_unitBall.2 ⟨ej, by simp [ej], rfl⟩
          have hej_col : (K - Ko).toEuclideanLin ej =
              WithLp.toLp 2 (fun i : m ↦ (K - Ko) i j) := by
            apply WithLp.ofLp_injective 2; ext i
            simp [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          have hquad : ⟪ej, (regretMatrix (regretWeight F Q R) Ko K).toEuclideanLin ej⟫_ℝ =
              (WithLp.toLp 2 (fun i : m ↦ (K - Ko) i j)).ofLp ⬝ᵥ
                (regretWeight F Q R *ᵥ (WithLp.toLp 2 (fun i : m ↦ (K - Ko) i j)).ofLp) := by
            rw [regretMatrix_def, ← inner_mul_toEuclideanLin_eq, hej_col]
            simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply, dotProduct, mul_comm]
          exact (hc_bound _).trans (hquad ▸ hray)
        have hsum_le : c * ‖K - Ko‖ ^ 2 ≤ (Fintype.card n : ℝ) *
            Matrix.schattenLPNorm ⊤ (regretMatrix (regretWeight F Q R) Ko K) := by
          rw [frobenius_norm_sq_eq_sum_col, Finset.mul_sum]
          exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans (by simp)
        rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]; nlinarith [add_nonneg hr₁ hr₂, hN_pos.le]
      exact (continuous_primalRegularizedObj F G Q R SHat hq r₁ r₂).continuousOn.exists_isMinOn'
        L.isClosed_of_finiteDimensional L.zero_mem
        (eventually_cocompact_of_quad_lower_bound obj Ko L
          (div_pos (mul_pos hr_pos hc_pos) hN_pos) hlower)

/-- Optimal DRRO feedback-feedforward policy (`Theorem 2`, `Reformulation.tex` eq. (33)):
`φ⋆(w) = K⋆ (w - μHat) + K^o μHat = K⋆ w + (K^o - K⋆) μHat`. -/
@[expose] noncomputable def optimalDrroPolicy (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (KStar : Matrix m n ℝ)
    (μHat : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  affinePolicy KStar ((noncausalGain F G Q R - KStar).toEuclideanLin μHat) w

@[simp, grind =]
theorem optimalDrroPolicy_apply (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (KStar : Matrix m n ℝ)
    (μHat : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ n) :
    optimalDrroPolicy F G Q R KStar μHat w =
      KStar.toEuclideanLin (w - μHat) + (noncausalGain F G Q R).toEuclideanLin μHat := by
  dsimp only [optimalDrroPolicy]
  rw [affinePolicy_apply, map_sub, LinearMap.sub_apply, map_sub]; abel

/-- Admissibility of `optimalDrroPolicy F G Q R KStar μHat` whenever `KStar ∈ L`. -/
theorem optimalDrroPolicy_mem_admissiblePolicies (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) {L : Submodule ℝ (Matrix m n ℝ)}
    {KStar : Matrix m n ℝ} (hK : KStar ∈ L) (μHat : EuclideanSpace ℝ n) :
    optimalDrroPolicy F G Q R KStar μHat ∈ admissiblePolicies L :=
  affinePolicy_mem_admissiblePolicies hK _

/-- **Main Theorem (Theorem 2, `thm:main_result`)**: for `KStar ∈ L` minimizing
`primalRegularizedObj F G Q R SHat q r₁ r₂` over `L`, `φ⋆ = optimalDrroPolicy F G Q R KStar μHat`
minimizes worst-case expected regret over all `φ ∈ admissiblePolicies L`, achieving
`primalRegularizedObj F G Q R SHat q r₁ r₂ KStar`. -/
theorem optimalDrroPolicy_isMinimaxOptimal {F : Matrix n m ℝ} {G : Matrix n n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {μHat : EuclideanSpace ℝ n} {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {L : Submodule ℝ (Matrix m n ℝ)} {KStar : Matrix m n ℝ}
    (hKStar : IsMinOn (primalRegularizedObj F G Q R SHat q r₁ r₂) L KStar) :
    IsMinOn (fun φ : EuclideanSpace ℝ n → EuclideanSpace ℝ m ↦
        sSup ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ n) ↦
            ∫ w, exPostRegret F G Q R (φ w) w ∂P) '' momentAmbiguitySet μHat SHat p r₁ r₂))
      (admissiblePolicies L) (optimalDrroPolicy F G Q R KStar μHat) ∧
      sSup ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ n) ↦
          ∫ w, exPostRegret F G Q R (optimalDrroPolicy F G Q R KStar μHat w) w ∂P) ''
        momentAmbiguitySet μHat SHat p r₁ r₂) =
        primalRegularizedObj F G Q R SHat q r₁ r₂ KStar := by
  have hD : (regretWeight F Q R).PosDef := posDef_regretWeight F hQ hR
  let meanSup (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) : ℝ :=
    sSup ((fun μ : EuclideanSpace ℝ n ↦
      ⟪(K - noncausalGain F G Q R).toEuclideanLin μ + v,
        (regretWeight F Q R).toEuclideanLin
          ((K - noncausalGain F G Q R).toEuclideanLin μ + v)⟫_ℝ) '' {μ | ‖μ - μHat‖ ^ 2 ≤ r₁})
  have hworst_affine (K : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
      sSup ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ n) ↦
          ∫ w, exPostRegret F G Q R (affinePolicy K v w) w ∂P) ''
        momentAmbiguitySet μHat SHat p r₁ r₂) = meanSup K v +
        ((SHat * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace +
          r₂ * Matrix.schattenLPNorm q
            (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K)) := by
    have h1 := (isGreatest_expectedRegret_momentAmbiguitySet
      (F := F) (G := G) (μHat := μHat) hQ hR hSHat hpq.one_le hr₁ hr₂ K v).csSup_eq
    have hC := posSemidef_regretMatrix_of_posDef hD (noncausalGain F G Q R) K
    rw [h1, shiftedPsdSchattenBall_def,
      (Matrix.isGreatest_trace_mul_shiftedPsdSchattenBall hSHat hC hpq hr₂).csSup_eq]
  have hstar_val :
      sSup ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ n) ↦
          ∫ w, exPostRegret F G Q R (optimalDrroPolicy F G Q R KStar μHat w) w ∂P) ''
        momentAmbiguitySet μHat SHat p r₁ r₂) =
        primalRegularizedObj F G Q R SHat q r₁ r₂ KStar := by
    have hopt_fn : optimalDrroPolicy F G Q R KStar μHat =
        affinePolicy KStar ((noncausalGain F G Q R - KStar).toEuclideanLin μHat) := rfl
    rw [hopt_fn, hworst_affine]
    have hv : (noncausalGain F G Q R - KStar).toEuclideanLin μHat =
        -((KStar - noncausalGain F G Q R).toEuclideanLin μHat) := by
      apply WithLp.ofLp_injective 2; ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hmean : meanSup KStar ((noncausalGain F G Q R - KStar).toEuclideanLin μHat) =
        r₁ * Matrix.schattenLPNorm ⊤
          (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) KStar) := by
      dsimp only [meanSup]
      simp_rw [hv, add_comm _ (-((KStar - noncausalGain F G Q R).toEuclideanLin μHat))]
      rw [(isGreatest_quad_ball hr₁ μHat (KStar - noncausalGain F G Q R) hD).csSup_eq,
        regretMatrix_def]
    rw [hmean, primalRegularizedObj_def]; ring
  refine ⟨?_, hstar_val⟩; rintro φ ⟨v, K, hK, rfl⟩
  change sSup ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ n) ↦
      ∫ w, exPostRegret F G Q R (optimalDrroPolicy F G Q R KStar μHat w) w ∂P) ''
    momentAmbiguitySet μHat SHat p r₁ r₂) ≤
    sSup ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ n) ↦
        ∫ w, exPostRegret F G Q R (affinePolicy K v w) w ∂P) ''
      momentAmbiguitySet μHat SHat p r₁ r₂)
  rw [hstar_val, hworst_affine]
  have hlb : r₁ * Matrix.schattenLPNorm ⊤
      (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K) ≤ meanSup K v := by
    dsimp only [meanSup]; simp_rw [add_comm _ v, regretMatrix_def]
    exact lower_bound_quad_ball hr₁ μHat (K - noncausalGain F G Q R) hD v
  exact (hKStar hK).trans (by rw [primalRegularizedObj_def]; linarith)

/-! ### Section 3.2: Controller Regularization and Interpolation Identities -/

/-- Nominal expected LQ cost identity (`Reformulation.tex`, Section 3.2, line 47):
for any zero-mean distribution `P` with covariance `SHat`,
`𝔼_P[J(K w, w)] = Tr(SHat C(K)) + 𝔼_P[J(K^o w, w)]`. -/
theorem expectedLqCost_linearPolicy_eq {F : Matrix n m ℝ} {G : Matrix n n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {SHat : Matrix n n ℝ} {P : MeasureTheory.Measure (EuclideanSpace ℝ n)}
    (hP : HasSecondMoment P) (hMean : distMean P = 0) (hCov : distCov P = SHat)
    (K : Matrix m n ℝ) :
    ∫ w, lqCost F G Q R (K.toEuclideanLin w) w ∂P =
      (SHat * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace +
        ∫ w, lqCost F G Q R (noncausalPolicy F G Q R w) w ∂P := by
  let Ko := noncausalGain F G Q R
  let M : Matrix n n ℝ := (F * Ko + G)ᵀ * Q * (F * Ko + G) + Koᵀ * R * Ko
  have hopt_quad (w : EuclideanSpace ℝ n) :
      lqCost F G Q R (noncausalPolicy F G Q R w) w =
        ⟪w, M.toEuclideanLin w⟫_ℝ + ⟪(0 : EuclideanSpace ℝ n), w⟫_ℝ + 0 := by
    rw [lqCost_def, noncausalPolicy_def, inner_zero_left, add_zero, add_zero]
    have h1 : F.toEuclideanLin (Ko.toEuclideanLin w) + G.toEuclideanLin w =
        (F * Ko + G).toEuclideanLin w := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [h1, inner_mul_toEuclideanLin_eq, inner_mul_toEuclideanLin_eq, ← inner_add_right]
    congr 1; apply WithLp.ofLp_injective 2
    simp only [M, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.mul_assoc]
    rfl
  have hsplit (w : EuclideanSpace ℝ n) : lqCost F G Q R (K.toEuclideanLin w) w =
      exPostRegret F G Q R (K.toEuclideanLin w) w +
        lqCost F G Q R (noncausalPolicy F G Q R w) w := by
    rw [exPostRegret_def]; ring
  simp_rw [hsplit]
  rw [MeasureTheory.integral_add
    (by simpa [affinePolicy_def] using integrable_exPostRegret_affinePolicy F G hQ hR hP K 0)
    (by simp_rw [hopt_quad]; exact integrable_quadratic_of_hasSecondMoment M 0 0 hP)]
  simpa [affinePolicy_apply, hMean, hCov] using expectedRegret_affinePolicy hQ hR hP K 0

/-- Worst-case unit-ball regret identity (`Reformulation.tex`, eq. (54)):
`max_{‖w‖ ≤ 1} R(K w, w) = ‖C(K)‖_∞`. -/
theorem isGreatest_exPostRegret_unitBall [Nonempty n] {F : Matrix n m ℝ} {G : Matrix n n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix m n ℝ) :
    IsGreatest
      ((fun w : EuclideanSpace ℝ n ↦ exPostRegret F G Q R (K.toEuclideanLin w) w) ''
        {w | ‖w‖ ≤ 1})
      (Matrix.schattenLPNorm ⊤ (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K)) := by
  have hC := posSemidef_regretMatrix_of_posDef (posDef_regretWeight F hQ hR)
    (noncausalGain F G Q R) K
  have hfun : ((fun w : EuclideanSpace ℝ n ↦ exPostRegret F G Q R (K.toEuclideanLin w) w) ''
      {w | ‖w‖ ≤ 1}) =
      ((fun w : EuclideanSpace ℝ n ↦
        ⟪w, (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).toEuclideanLin w⟫_ℝ) ''
        {w | ‖w‖ ≤ 1}) := by ext x; simp [exPostRegret_linearPolicy F G hQ hR K]
  rw [hfun]; exact hC.isGreatest_rayleigh_unitBall

/-- Nuclear covariance ball specialization (`p = 1`, `q = ⊤`, `Reformulation.tex` line 59):
the two regularization terms combine into `(r₁ + r₂) * ‖C(K)‖_∞`. -/
theorem primalRegularizedObj_one (F : Matrix n m ℝ) (G : Matrix n n ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (SHat : Matrix n n ℝ)
    (r₁ r₂ : ℝ) (K : Matrix m n ℝ) :
    primalRegularizedObj F G Q R SHat ⊤ r₁ r₂ K =
      (SHat * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace +
        (r₁ + r₂) * Matrix.schattenLPNorm ⊤
          (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K) := by
  rw [primalRegularizedObj_def]; ring

/-- Spectral covariance ball specialization (`p = ⊤`, `q = 1`, `Reformulation.tex` line 60):
the covariance regularization term reduces to `r₂ * Tr(C(K))`. -/
theorem primalRegularizedObj_top {F : Matrix n m ℝ} {G : Matrix n n ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (SHat : Matrix n n ℝ) (r₁ r₂ : ℝ) (K : Matrix m n ℝ) :
    primalRegularizedObj F G Q R SHat 1 r₁ r₂ K =
      (SHat * regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace +
        r₁ * Matrix.schattenLPNorm ⊤ (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K) +
        r₂ * (regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K).trace := by
  rw [primalRegularizedObj_def, (posSemidef_regretMatrix_of_posDef
    (posDef_regretWeight F hQ hR) (noncausalGain F G Q R) K).schattenLPNorm_one_eq_trace]

end MainTheoremAndRegularization

/-! ### Concrete `Fin 2` Non-Vacuity Verification -/

section NonVacuity

private lemma posDef_one_finTwo : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx; rw [Matrix.one_mulVec, star_trivial, dotProduct]
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))

/-- Concrete `Fin 2` non-vacuity witness jointly instantiating `momentAmbiguitySet`,
`minimax_quad_ball_eq`, `primalRegularizedObj`, and `optimalDrroPolicy_isMinimaxOptimal`. -/
theorem finTwo_drro_nonvacuity :
    ∃ (F G Q R SHat : Matrix (Fin 2) (Fin 2) ℝ) (μHat : EuclideanSpace ℝ (Fin 2))
      (KStar : Matrix (Fin 2) (Fin 2) ℝ),
      Q.PosSemidef ∧ R.PosDef ∧ SHat.PosSemidef ∧
      (momentAmbiguitySet μHat SHat 2 1 1).Nonempty ∧
      (⨅ x : EuclideanSpace ℝ (Fin 2), sSup ((fun y ↦ ⟪x + F.toEuclideanLin y,
        (regretWeight F Q R).toEuclideanLin (x + F.toEuclideanLin y)⟫_ℝ) ''
        {y | ‖y - μHat‖ ^ 2 ≤ 1})) =
        1 * Matrix.schattenLPNorm ⊤ (Fᵀ * regretWeight F Q R * F) ∧
      optimalDrroPolicy F G Q R KStar μHat ∈ admissiblePolicies ⊤ ∧
      IsMinOn (fun φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
        sSup ((fun P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) ↦
            ∫ w, exPostRegret F G Q R (φ w) w ∂P) ''
          momentAmbiguitySet μHat SHat 2 1 1))
        (admissiblePolicies ⊤) (optimalDrroPolicy F G Q R KStar μHat) := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ (i.1 + 1 : ℝ))
  have hR : I₂.PosDef := posDef_one_finTwo; have hQ : I₂.PosSemidef := hR.posSemidef
  have hpq : (2 : ℝ≥0∞).HolderConjugate 2 := by
    rw [ENNReal.holderConjugate_iff]; exact ENNReal.inv_two_add_inv_two
  obtain ⟨KStar, hKStar_mem, hKStar_min⟩ := exists_isMinOn_primalRegularizedObj (F := I₂) (G := I₂)
    hQ hR hQ (by norm_num : (1 : ℝ≥0∞) ≤ 2) zero_le_one zero_le_one ⊤
  obtain ⟨P₀, hP₀_mom, hP₀_mean, hP₀_cov⟩ := exists_hasSecondMoment_mean_cov μHat hQ
  exact ⟨I₂, I₂, I₂, I₂, I₂, μHat, KStar, hQ, hR, hQ,
    ⟨P₀, ⟨hP₀_mom, by simp [hP₀_mean], by simp [hP₀_cov]⟩⟩,
    minimax_quad_ball_eq zero_le_one μHat I₂ (posDef_regretWeight I₂ hQ hR),
    optimalDrroPolicy_mem_admissiblePolicies I₂ I₂ I₂ I₂ hKStar_mem μHat,
    (optimalDrroPolicy_isMinimaxOptimal hQ hR hQ hpq zero_le_one zero_le_one hKStar_min).1⟩

end NonVacuity

end Papers.arxiv_2512_10906
