module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17697.GeneralVariationalLaplace
public import Papers.arxiv_2507_17697.GeneralVariationalLaplaceCounterexample

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.StrongLaw

/-!
# Note 3 Disproof of Theorem `varlaptheorem` Part 2

Constructs `ceLogPrior`, `ceBlockHess`, and Borel-measurable global maximizer `μ_ce` for `pJoint`,
verifies all standing and local hypotheses of literal Theorem `varlaptheorem` (Parts 1 and 2) in
Janis Keck, *Frequentist Asymptotics of Variational Laplace* (`arXiv:2507.17697`,
`thesis.tex:1015-1033, 1981-1999`), including `I(0) = -E_{P₀}[∂²_θ log pJoint(0)] = 1` and both
literal and intended `fisherconditions`, proves super-efficiency `√n • (μ_ce^{(n)} - 0) = o_P(1)`,
and refutes asymptotic convergence to `N(0, I(0)⁻¹)`.

## Main declarations

* `Papers.arxiv_2507_17697.ceLogPrior`, `ceBlock`, `ceBlockHess`: quadratic log-prior,
  single-block partition on `Fin 1`, and exact second-derivative Hessian.
* `Papers.arxiv_2507_17697.μ_ce`, `measurable_μ_ce`, `penalizedLogLik_le_μ_ce`: Borel-measurable
  global MAP / Variational Laplace maximizer.
* `Papers.arxiv_2507_17697.varlaptheorem_ce_standing_witness`: joint standing-hypothesis
  witness.
* `Papers.arxiv_2507_17697.isLittleOP_sqrt_μ_ce`: super-efficiency
  `√n • (μ_ce^{(n)} - 0) = o_P(1)`.
* `Papers.arxiv_2507_17697.erratum_varlaptheorem_part2_counterexample`: Note 3 disproof.
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 1. Quadratic Log-Prior, Block Partition, and 1×1 Second-Derivative Hessian -/

/-- Standard-normal quadratic log-prior `θ ↦ -2⁻¹ * (θ 0) ^ 2` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def ceLogPrior (θ : EuclideanSpace ℝ (Fin 1)) : ℝ := -2⁻¹ * (θ 0) ^ 2

/-- Unfolding lemma for `ceLogPrior`. -/
theorem ceLogPrior_def (θ : EuclideanSpace ℝ (Fin 1)) :
    ceLogPrior θ = -2⁻¹ * (θ 0) ^ 2 := by rfl

/-- `ceLogPrior` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_ceLogPrior : ContDiff ℝ ⊤ ceLogPrior := by
  rw [show ceLogPrior = fun θ : EuclideanSpace ℝ (Fin 1) ↦
      (-2⁻¹ : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) θ) ^ 2 from
    funext ceLogPrior_def]
  exact contDiff_const.mul ((ContinuousLinearMap.contDiff _).pow 2)

/-- Exact Fréchet gradient `HasGradientAt ceLogPrior (-θ) θ`. -/
theorem hasGradientAt_ceLogPrior (θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt ceLogPrior (-θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : HasDerivAt (fun t : ℝ ↦ -2⁻¹ * t ^ 2) (-(θ 0)) (θ 0) :=
    ((hasDerivAt_pow 2 (θ 0)).const_mul (-2⁻¹ : ℝ)).congr_deriv (by ring)
  rw [show ceLogPrior =
      (fun t : ℝ ↦ -2⁻¹ * t ^ 2) ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) from rfl]
  refine (hd.hasFDerivAt.comp θ
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
  ext h; simp [PiLp.inner_apply]

/-- Evaluation `gradient ceLogPrior θ = -θ`. -/
@[simp] theorem gradient_ceLogPrior (θ : EuclideanSpace ℝ (Fin 1)) :
    gradient ceLogPrior θ = -θ :=
  (hasGradientAt_ceLogPrior θ).gradient

/-- Trivial single-block partition `Fin 1 → Fin 1`. -/
def ceBlock : Fin 1 → Fin 1 := fun _ ↦ 0

/-- Unfolding lemma for `ceBlock`. -/
theorem ceBlock_def (a : Fin 1) : ceBlock a = 0 := by rfl

/-- Exact 1×1 second-derivative Hessian block `H_{L_y}^{\theta_k}(θ)` of the log-joint density. -/
noncomputable def ceBlockHess (n : ℕ) (ω : ℕ → ℝ × ℝ) (_ : Fin 1)
    (θ : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ (∑ i ∈ Finset.range n, deriv (fun t ↦ ceScore t (ω i)) (θ 0)) - 1

/-- Unfolding lemma for `ceBlockHess`. -/
theorem ceBlockHess_def (n : ℕ) (ω : ℕ → ℝ × ℝ) (k : Fin 1)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    ceBlockHess n ω k θ =
      fun _ _ ↦ (∑ i ∈ Finset.range n, deriv (fun t ↦ ceScore t (ω i)) (θ 0)) - 1 := by rfl

/-- Coordinate evaluation of `ceBlockHess`. -/
theorem ceBlockHess_apply (n : ℕ) (ω : ℕ → ℝ × ℝ) (k : Fin 1)
    (θ : EuclideanSpace ℝ (Fin 1)) (i j : Fin 1) :
    ceBlockHess n ω k θ i j =
      (∑ m ∈ Finset.range n, deriv (fun t ↦ ceScore t (ω m)) (θ 0)) - 1 := by rfl

/-- Global differentiability of `θ ↦ ((ceBlockHess n ω k μ)⁻¹ * ceBlockHess n ω k θ).trace`. -/
theorem differentiableAt_trace_ceBlockHess (n : ℕ) (ω : ℕ → ℝ × ℝ)
    (μ : EuclideanSpace ℝ (Fin 1)) (k : Fin 1) :
    DifferentiableAt ℝ (fun θ ↦ ((ceBlockHess n ω k μ)⁻¹ * ceBlockHess n ω k θ).trace) μ := by
  have heq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      ((ceBlockHess n ω k μ)⁻¹ * ceBlockHess n ω k θ).trace) = fun θ ↦
      ((ceBlockHess n ω k μ)⁻¹ 0 0) * ((∑ m ∈ Finset.range n,
        (-1 + ceDG (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) θ) (ω m).1)) - 1) := by
    ext θ
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
      ceBlockHess_apply, EuclideanSpace.coe_proj]
    congr 2; exact Finset.sum_congr rfl fun m _ ↦ (hasDerivAt_ceScore (θ 0) (ω m)).deriv
  rw [heq]
  have hd_sum : Differentiable ℝ (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ∑ m ∈ Finset.range n,
      (-1 + ceDG (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) θ) (ω m).1)) :=
    Differentiable.fun_sum fun m _ ↦ (differentiable_const _).add
      ((differentiable_ceDG (ω m).1).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiable)
  exact ((hd_sum.sub_const 1).const_mul _).differentiableAt

private lemma gradient_log_pJoint_eq (θ : EuclideanSpace ℝ (Fin 1)) (yz : ℝ × ℝ) :
    gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log (pJoint (θ' 0) yz)) θ =
      WithLp.toLp 2 ![ceScore (θ 0) yz] := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine ((hasDerivAt_log_pJoint (θ 0) yz).hasFDerivAt.comp θ
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
  ext h; simp [PiLp.inner_apply]

private lemma gradient_sum_log_pJoint_eq (n : ℕ) (ω : ℕ → ℝ × ℝ)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
        ∑ i ∈ Finset.range n, Real.log (pJoint (θ' 0) (ω i))) θ =
      WithLp.toLp 2 ![∑ i ∈ Finset.range n, ceScore (θ 0) (ω i)] := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  have hd_sum : HasDerivAt (fun t : ℝ ↦ ∑ i ∈ Finset.range n, Real.log (pJoint t (ω i)))
      (∑ i ∈ Finset.range n, ceScore (θ 0) (ω i)) (θ 0) :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_log_pJoint (θ 0) (ω i)
  refine (hd_sum.hasFDerivAt.comp θ
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
  ext h; simp [PiLp.inner_apply]

private lemma differentiableAt_log_pJoint_vec (yz : ℝ × ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log (pJoint (θ' 0) yz)) θ := by
  rw [show (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log (pJoint (θ' 0) yz)) =
      (fun t : ℝ ↦ Real.log (pJoint t yz)) ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) from rfl]
  exact ((hasDerivAt_log_pJoint (θ 0) yz).hasFDerivAt.comp θ
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).differentiableAt

private lemma differentiableAt_sum_log_pJoint (n : ℕ) (ω : ℕ → ℝ × ℝ)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
      ∑ i ∈ Finset.range n, Real.log (pJoint (θ' 0) (ω i))) θ :=
  DifferentiableAt.fun_sum fun i _ ↦ differentiableAt_log_pJoint_vec (ω i) θ

/-! ### 2. Measurable Global MAP / Variational Laplace Maximizer `μ_ce` -/

private noncomputable def ceLogJoint (n : ℕ) (ω : ℕ → ℝ × ℝ) (t : ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, Real.log (pJoint t (ω i))) - 2⁻¹ * t ^ 2

private noncomputable def ceRadius (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
  √(2 * max 0 ((n : ℝ) * Real.log 4 - ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i))))

private lemma ceRadius_nonneg (n : ℕ) (ω : ℕ → ℝ × ℝ) : 0 ≤ ceRadius n ω := Real.sqrt_nonneg _

private lemma measurable_ceLogJoint_comp (n : ℕ) {g : (ℕ → ℝ × ℝ) → ℝ} (hg : Measurable g) :
    Measurable (fun ω ↦ ceLogJoint n ω (g ω)) :=
  (Finset.measurable_sum _ fun i _ ↦ Real.measurable_log.comp
    (measurable_uncurry_pJoint.comp (hg.prodMk (measurable_pi_apply i)))).sub
    ((hg.pow_const 2).const_mul 2⁻¹)

private lemma measurable_ceRadius (n : ℕ) : Measurable (ceRadius n) :=
  (((continuous_const.max (continuous_const.sub continuous_id)).measurable.comp
    (Finset.measurable_sum _ fun i _ ↦ (Real.measurable_log.comp (measurable_pJoint 0)).comp
      (measurable_pi_apply i))).const_mul 2).sqrt

private lemma continuous_ceLogJoint (n : ℕ) (ω : ℕ → ℝ × ℝ) : Continuous (ceLogJoint n ω) :=
  ((Differentiable.fun_sum fun i _ ↦
    (contDiff_log_pJoint (ω i)).differentiable (by norm_num)).continuous).sub
    (continuous_const.mul (continuous_id.pow 2))

private lemma sum_log_pJoint_le (n : ℕ) (ω : ℕ → ℝ × ℝ) (t : ℝ) :
    ∑ i ∈ Finset.range n, Real.log (pJoint t (ω i)) ≤ (n : ℝ) * Real.log 4 :=
  (Finset.sum_le_sum fun i _ ↦ Real.log_le_log (pJoint_pos t (ω i))
    (pJoint_le_four t (ω i))).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])

private lemma ceLogJoint_le_log_four (n : ℕ) (ω : ℕ → ℝ × ℝ) (t : ℝ) :
    ceLogJoint n ω t ≤ (n : ℝ) * Real.log 4 := by
  dsimp only [ceLogJoint]; linarith [sum_log_pJoint_le n ω t, sq_nonneg t]

private lemma measurable_ciSup_real {ι : Type*} [Countable ι] [Nonempty ι]
    {f : ι → (ℕ → ℝ × ℝ) → ℝ} (hf : ∀ i, Measurable (f i))
    (hbdd : ∀ ω, BddAbove (Set.range fun i ↦ f i ω)) :
    Measurable (fun ω ↦ ⨆ i, f i ω) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hpre : (fun ω ↦ ⨆ i, f i ω) ⁻¹' Set.Ioi c = ⋃ i, {ω | c < f i ω} := by
    ext ω; simp [lt_ciSup_iff (hbdd ω)]
  rw [hpre]; exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (hf i)

private abbrev Q01 : Type := {q : ℚ // (0 : ℚ) ≤ q ∧ q ≤ 1}
private instance : Nonempty Q01 := ⟨⟨0, le_rfl, zero_le_one⟩⟩

private noncomputable def supOnCe (n : ℕ) (ω : ℕ → ℝ × ℝ) (a b : ℝ) : ℝ :=
  ⨆ q : Q01, ceLogJoint n ω (ceRadius n ω * (a + (q.1 : ℝ) * (b - a)))

private lemma measurable_supOnCe (n : ℕ) (a b : ℝ) : Measurable (fun ω ↦ supOnCe n ω a b) :=
  measurable_ciSup_real (fun _ ↦ measurable_ceLogJoint_comp n
    ((measurable_ceRadius n).mul (measurable_const.add (measurable_const.mul measurable_const))))
    fun ω ↦ ⟨(n : ℝ) * Real.log 4, by rintro _ ⟨q, rfl⟩; exact ceLogJoint_le_log_four n ω _⟩

private lemma supOnCe_ge_of_mem_Icc (n : ℕ) (ω : ℕ → ℝ × ℝ) {a b u : ℝ} (hab : a ≤ b)
    (hu : u ∈ Set.Icc a b) : ceLogJoint n ω (ceRadius n ω * u) ≤ supOnCe n ω a b := by
  have hbdd : BddAbove (Set.range fun q : Q01 ↦
      ceLogJoint n ω (ceRadius n ω * (a + (q.1 : ℝ) * (b - a)))) :=
    ⟨(n : ℝ) * Real.log 4, by rintro _ ⟨q, rfl⟩; exact ceLogJoint_le_log_four n ω _⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hu_eq : u = a := le_antisymm hu.2 hu.1
    subst hu_eq; simp [supOnCe]
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (fun v : ℝ ↦ ceLogJoint n ω (ceRadius n ω * v)) u :=
      ((continuous_ceLogJoint n ω).comp (continuous_const.mul continuous_id)).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    have hba : 0 < b - a := sub_pos.mpr hlt
    let t := (u - a) / (b - a)
    let η := min (1 / 2 : ℝ) (δ / (b - a))
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu.1) hba.le
    have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hu.2 a)
    have hη : 0 < η := lt_min (by norm_num) (div_pos hδ_pos hba)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (0 : ℝ) (t - η) < min (1 : ℝ) (t + η) by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hq_mem : (0 : ℚ) ≤ q ∧ q ≤ 1 :=
      ⟨by exact_mod_cast (le_max_left (0 : ℝ) _).trans hq1.le,
       by exact_mod_cast hq2.le.trans (min_le_left (1 : ℝ) _)⟩
    have hdist : dist (a + (q : ℝ) * (b - a)) u < δ := by
      have htq : |(q : ℝ) - t| < η := abs_lt.mpr
        ⟨by linarith [lt_of_le_of_lt (le_max_right (0 : ℝ) (t - η)) hq1],
         by linarith [lt_of_lt_of_le hq2 (min_le_right (1 : ℝ) (t + η))]⟩
      rw [Real.dist_eq, show a + (q : ℝ) * (b - a) - u = ((q : ℝ) - t) * (b - a) by
        dsimp [t]; field_simp [hba.ne']; ring, abs_mul, abs_of_pos hba]
      exact (mul_lt_mul_of_pos_right htq hba).trans_le
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) hba.le).trans_eq
          (div_mul_cancel₀ δ hba.ne'))
    have hval := hδ hdist; rw [Real.dist_eq, abs_lt] at hval
    have hle : ceLogJoint n ω (ceRadius n ω * (a + (q : ℝ) * (b - a))) ≤ supOnCe n ω a b :=
      le_ciSup hbdd ⟨q, hq_mem⟩
    linarith

private lemma exists_mem_Icc_eq_supOnCe (n : ℕ) (ω : ℕ → ℝ × ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∃ u ∈ Set.Icc a b, ceLogJoint n ω (ceRadius n ω * u) = supOnCe n ω a b := by
  have hcont : Continuous (fun u : ℝ ↦ ceLogJoint n ω (ceRadius n ω * u)) :=
    (continuous_ceLogJoint n ω).comp (continuous_const.mul continuous_id)
  obtain ⟨u, hu_mem, hu_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hcont.continuousOn
  refine ⟨u, hu_mem, le_antisymm (supOnCe_ge_of_mem_Icc n ω hab hu_mem) (ciSup_le fun q ↦ ?_)⟩
  have hq0 : (0 : ℝ) ≤ q.1 := by exact_mod_cast q.2.1
  have hq1 : (q.1 : ℝ) ≤ 1 := by exact_mod_cast q.2.2
  exact hu_max ⟨by nlinarith [sub_nonneg.mpr hab], by nlinarith [sub_nonneg.mpr hab]⟩

private noncomputable def uStarCe (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
  sSup {u ∈ Set.Icc (-1 : ℝ) 1 | ceLogJoint n ω (ceRadius n ω * u) = supOnCe n ω (-1) 1}

private lemma uStarCe_mem (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    uStarCe n ω ∈ Set.Icc (-1 : ℝ) 1 ∧
      ceLogJoint n ω (ceRadius n ω * uStarCe n ω) = supOnCe n ω (-1) 1 := by
  have hcont : Continuous (fun u : ℝ ↦ ceLogJoint n ω (ceRadius n ω * u)) :=
    (continuous_ceLogJoint n ω).comp (continuous_const.mul continuous_id)
  obtain ⟨u, hu1, hu2⟩ := exists_mem_Icc_eq_supOnCe n ω (by norm_num : (-1 : ℝ) ≤ 1)
  exact (isClosed_Icc.inter (isClosed_eq hcont continuous_const)).csSup_mem
    ⟨u, hu1, hu2⟩ ⟨1, fun _ h ↦ h.1.2⟩

private lemma measurable_uStarCe (n : ℕ) : Measurable (uStarCe n) := by
  refine measurable_of_Ici fun t ↦ ?_
  by_cases ht1 : t ≤ -1
  · rw [show (uStarCe n) ⁻¹' Set.Ici t = Set.univ from
      Set.eq_univ_iff_forall.mpr fun ω ↦ ht1.trans (uStarCe_mem n ω).1.1]; exact .univ
  · by_cases ht2 : 1 < t
    · rw [show (uStarCe n) ⁻¹' Set.Ici t = ∅ from Set.eq_empty_of_forall_notMem fun ω hω ↦
        by linarith [(uStarCe_mem n ω).1.2, show t ≤ uStarCe n ω from hω]]; exact .empty
    · push Not at ht1 ht2
      have hpre : (uStarCe n) ⁻¹' Set.Ici t = {ω | supOnCe n ω (-1) 1 ≤ supOnCe n ω t 1} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
        refine ⟨fun hω ↦ (uStarCe_mem n ω).2.symm.trans_le
            (supOnCe_ge_of_mem_Icc n ω ht2 ⟨hω, (uStarCe_mem n ω).1.2⟩), fun hsup ↦ ?_⟩
        obtain ⟨u, hu_mem, hu_eq⟩ := exists_mem_Icc_eq_supOnCe n ω ht2
        have hu_le : ceLogJoint n ω (ceRadius n ω * u) ≤ supOnCe n ω (-1) 1 :=
          supOnCe_ge_of_mem_Icc n ω (by norm_num) ⟨by linarith [hu_mem.1], hu_mem.2⟩
        exact hu_mem.1.trans (le_csSup ⟨1, fun _ h ↦ h.1.2⟩
          ⟨⟨by linarith [hu_mem.1], hu_mem.2⟩, le_antisymm hu_le (hsup.trans_eq hu_eq.symm)⟩)
      rw [hpre]; exact measurableSet_le (measurable_supOnCe n (-1) 1) (measurable_supOnCe n t 1)

/-- Borel-measurable global MAP / Variational Laplace maximizer `μ_ce` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def μ_ce (n : ℕ) (ω : ℕ → ℝ × ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![ceRadius n ω * uStarCe n ω]

/-- `μ_ce n` is Borel-measurable for every sample size `n : ℕ`. -/
theorem measurable_μ_ce (n : ℕ) : Measurable (μ_ce n) := by
  have heq : μ_ce n = fun ω ↦ WithLp.toLp 2 ![ceRadius n ω * uStarCe n ω] := rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i; exact (measurable_ceRadius n).mul (measurable_uStarCe n)

private lemma ceLogJoint_le_μ_ce (n : ℕ) (ω : ℕ → ℝ × ℝ) (t : ℝ) :
    ceLogJoint n ω t ≤ ceLogJoint n ω (μ_ce n ω 0) := by
  have hμ0 : μ_ce n ω 0 = ceRadius n ω * uStarCe n ω := rfl
  rw [show ceLogJoint n ω (μ_ce n ω 0) = supOnCe n ω (-1) 1 from hμ0 ▸ (uStarCe_mem n ω).2]
  by_cases ht : |t| ≤ ceRadius n ω
  · by_cases hR : ceRadius n ω = 0
    · have ht0 : t = 0 := abs_nonpos_iff.mp (hR ▸ ht); subst ht0
      simpa [hR] using supOnCe_ge_of_mem_Icc n ω (by norm_num : (-1 : ℝ) ≤ 1)
        (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1) 1)
    · have hR_pos : 0 < ceRadius n ω := lt_of_le_of_ne (ceRadius_nonneg n ω) (Ne.symm hR)
      have hu_mem : t / ceRadius n ω ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hR_pos, div_le_one hR_pos]; exact ht
      simpa [mul_div_cancel₀ t hR_pos.ne'] using
        supOnCe_ge_of_mem_Icc n ω (by norm_num : (-1 : ℝ) ≤ 1) hu_mem
  · push Not at ht
    have hsq : (ceRadius n ω) ^ 2 < t ^ 2 := by
      rw [← sq_abs t]; exact pow_lt_pow_left₀ ht (ceRadius_nonneg n ω) (by norm_num)
    have hRsq : (ceRadius n ω) ^ 2 = 2 * max 0
        ((n : ℝ) * Real.log 4 - ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i))) := by
      rw [ceRadius, Real.sq_sqrt (mul_nonneg (by norm_num) (le_max_left _ _))]
    have h0_le : ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i)) ≤ supOnCe n ω (-1) 1 := by
      simpa [ceLogJoint, mul_zero] using supOnCe_ge_of_mem_Icc n ω (by norm_num)
        (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1) 1)
    have h1 : ceLogJoint n ω t ≤ (n : ℝ) * Real.log 4 - 2⁻¹ * t ^ 2 := by
      dsimp only [ceLogJoint]; linarith [sum_log_pJoint_le n ω t]
    linarith [le_max_right 0
      ((n : ℝ) * Real.log 4 - ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i)))]

/-- Global penalized log-likelihood optimality of `μ_ce n ω`. -/
theorem penalizedLogLik_le_μ_ce (n : ℕ) (ω : ℕ → ℝ × ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    (∑ i ∈ Finset.range n, Real.log (pJoint (θ 0) (ω i))) + ceLogPrior θ ≤
      (∑ i ∈ Finset.range n, Real.log (pJoint (μ_ce n ω 0) (ω i))) +
        ceLogPrior (μ_ce n ω) := by
  have h := ceLogJoint_le_μ_ce n ω (θ 0)
  simpa only [ceLogJoint, ceLogPrior_def, sub_eq_add_neg, neg_mul] using h

private lemma isLocalMax_vlFixedPointEnergy_μ_ce (n : ℕ) (ω : ℕ → ℝ × ℝ) (j : Fin 1) :
    IsLocalMax (vlFixedPointEnergy ceBlock ceLogPrior (ceBlockHess n ω)
      (fun θ ↦ ∑ i ∈ Finset.range n, Real.log (pJoint (θ 0) (ω i))) (μ_ce n ω) j)
      (μ_ce n ω) := by
  refine Eventually.of_forall fun θ ↦ ?_
  have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
  have hupd : blockUpdate ceBlock (μ_ce n ω) 0 θ = θ := by
    ext a; fin_cases a; simp [ceBlock_def]
  have her : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by decide
  simp only [vlFixedPointEnergy_def, hupd, blockUpdate_self, her, Finset.sum_empty,
    mul_zero, sub_zero]
  exact penalizedLogLik_le_μ_ce n ω θ

private lemma vlRemainder_μ_ce (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    vlRemainder ceBlock ceLogPrior (ceBlockHess n ω) n (μ_ce n ω) = (n : ℝ)⁻¹ • μ_ce n ω := by
  ext a; fin_cases a; simp [vlRemainder_apply, ceBlock_def]

private lemma isLittleOP_vlRemainder_μ_ce :
    IsLittleOP P0_inf
      (fun n ω ↦ vlRemainder ceBlock ceLogPrior (ceBlockHess n ω) n (μ_ce n ω)) := by
  have h_ae_le : ∀ n : ℕ, 1 ≤ n → ∀ ω, ‖(n : ℝ)⁻¹ • μ_ce n ω‖ ^ 2 ≤
      2 * (n : ℝ)⁻¹ * max 0 (Real.log 4 -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i))) := fun n hn ω ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnorm : ‖μ_ce n ω‖ = |μ_ce n ω 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hopt := ceLogJoint_le_μ_ce n ω 0
    have hbd := sum_log_pJoint_le n ω (μ_ce n ω 0)
    have hsq : (μ_ce n ω 0) ^ 2 ≤ 2 * max 0
        ((n : ℝ) * Real.log 4 - ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i))) := by
      simp only [ceLogJoint, zero_pow two_ne_zero, mul_zero, sub_zero] at hopt
      linarith [le_max_right 0
        ((n : ℝ) * Real.log 4 - ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i)))]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), hnorm, mul_pow, sq_abs]
    have hm : (n : ℝ)⁻¹ * max 0 ((n : ℝ) * Real.log 4 -
        ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i))) = max 0 (Real.log 4 -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i))) := by
      rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hn_pos.le), mul_zero, mul_sub]
      congr 2; field_simp [hn_pos.ne']
    calc ((n : ℝ)⁻¹) ^ 2 * (μ_ce n ω 0) ^ 2
        ≤ ((n : ℝ)⁻¹) ^ 2 * (2 * max 0 ((n : ℝ) * Real.log 4 -
            ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i)))) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by rw [← hm]; ring
  let L0 : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ Real.log (pJoint 0 (ω k))
  obtain ⟨hL_indep, hL_ident, hL0_law⟩ := iid_proj_P0_inf (μ := P0_single) measurable_id (by simp)
  have hlog_meas : Measurable (fun yz : ℝ × ℝ ↦ Real.log (pJoint 0 yz)) :=
    Real.measurable_log.comp (measurable_pJoint 0)
  have hslln := ProbabilityTheory.strong_law_ae_real L0
    (hL0_law.integrable_comp (integrable_log_pJoint_P0_single 0))
    (fun i j hij ↦ (hL_indep hij).comp hlog_meas hlog_meas) (fun k ↦ (hL_ident k).comp hlog_meas)
  have hmap_eq : P0_inf.map (fun ω : ℕ → ℝ × ℝ ↦ ω 0) = P0_single := by
    simpa only [id_eq] using hL0_law.map_eq
  have hmean : ∫ ω, L0 0 ω ∂P0_inf = ∫ yz : ℝ × ℝ, Real.log (pJoint 0 yz) ∂P0_single := by
    rw [← hmap_eq, integral_map (measurable_pi_apply 0).aemeasurable
      (by rw [hmap_eq]; exact (integrable_log_pJoint_P0_single 0).aestronglyMeasurable)]
  have hae : ∀ᵐ ω ∂P0_inf, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • μ_ce n ω) atTop (𝓝 0) := by
    filter_upwards [hslln] with ω hω
    rw [hmean] at hω
    have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i)))
        atTop (𝓝 (∫ yz : ℝ × ℝ, Real.log (pJoint 0 yz) ∂P0_single)) := by
      simpa only [div_eq_inv_mul, L0] using hω
    have hmul_lim : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)⁻¹ * max 0 (Real.log 4 -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (pJoint 0 (ω i)))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero, zero_mul] using
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul 2).mul
          ((tendsto_const_nhds (x := (0 : ℝ))).max
            ((tendsto_const_nhds (x := Real.log 4)).sub hdiv))
    have hsq_lim := squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_ge_atTop 1).mono fun n hn ↦ h_ae_le n hn ω) hmul_lim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_lim.sqrt)
  have hm_smul (n : ℕ) : AEStronglyMeasurable (fun ω ↦ (n : ℝ)⁻¹ • μ_ce n ω) P0_inf :=
    ((measurable_μ_ce n).const_smul (n : ℝ)⁻¹).aestronglyMeasurable
  have hop : IsLittleOP P0_inf (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ • μ_ce n ω) := by
    simpa only [sub_zero] using isLittleOP_sub_const_of_ae_tendsto hm_smul hae
  exact hop.congr' (Eventually.of_forall fun n ↦ funext fun ω ↦ (vlRemainder_μ_ce n ω).symm)

private lemma isLittleOP_μ_ce : IsLittleOP P0_inf (fun n ω ↦ μ_ce n ω - 0) := by
  have h0 : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := rfl
  refine varlaptheorem_consistency (P_obs := P0_inf) ceBlock
    (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ceModel (θ 0)) Set.univ 0
    (fun n ω θ ↦ ∑ i ∈ Finset.range n, Real.log (pJoint (θ 0) (ω i))) ceLogPrior
    ceBlockHess μ_ce (fun _ _ ↦ by simp)
    (fun n ω ↦ differentiableAt_sum_log_pJoint n ω (μ_ce n ω))
    (fun n ω ↦ (contDiff_ceLogPrior.differentiable (by norm_num)) (μ_ce n ω))
    (fun n ω k ↦ differentiableAt_trace_ceBlockHess n ω (μ_ce n ω) k)
    isLocalMax_vlFixedPointEnergy_μ_ce isLittleOP_vlRemainder_μ_ce
    (fun δ hδ ↦ by dsimp only; rw [h0]; exact tendsto_uniform_ceScore_sub_klDiv_vec δ hδ)
    (fun ε hε ↦ by dsimp only; rw [h0]; exact wellSeparated_neg_gradient_klDiv_ceModel_vec ε hε)

private lemma isLittleOP_sqrt_vlRemainder_μ_ce :
    IsLittleOP P0_inf (fun (n : ℕ) ω ↦
      √(n : ℝ) • vlRemainder ceBlock ceLogPrior (ceBlockHess n ω) n (μ_ce n ω)) := by
  refine isLittleOP_of_norm_le isLittleOP_μ_ce ?_
  filter_upwards [eventually_ge_atTop 1] with n hn ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  rw [vlRemainder_μ_ce, smul_smul, norm_smul, sub_zero]
  have hmul : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
    calc √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = (√(n : ℝ))⁻¹ := by field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
  rw [hmul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hsq)

/-! ### 3. Standing-Hypothesis Witness -/

/-- Joint witness showing `(ceModel, P0_single, P0_inf, ceLogPrior, ceBlock, ceBlockHess, μ_ce)`
satisfies all standing and local hypotheses of Theorem `varlaptheorem` (Parts 1–2),
`I(0) = -E_{P₀}[∂²_θ log pJoint(0)] = 1`, and both literal and intended `fisherconditions`. -/
theorem varlaptheorem_ce_standing_witness :
    (∀ θ, IsProbabilityMeasure (ceModel θ)) ∧ ceModel 0 = P0_single ∧
    (∀ θ : ℝ, θ ≠ 0 → ceModel θ ≠ P0_single) ∧
    (∀ yz : ℝ × ℝ, ContDiff ℝ 3 (fun θ ↦ pJoint θ yz)) ∧ ContDiff ℝ ⊤ ceLogPrior ∧
    (∀ n, AEMeasurable (μ_ce n) P0_inf) ∧
    (∀ n ω, μ_ce n ω ∈ interior (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) ∧
    (∀ n ω (j : Fin 1), IsLocalMax (vlFixedPointEnergy ceBlock ceLogPrior (ceBlockHess n ω)
      (fun θ ↦ ∑ i ∈ Finset.range n, Real.log (pJoint (θ 0) (ω i))) (μ_ce n ω) j) (μ_ce n ω)) ∧
    IsLittleOP P0_inf (fun n ω ↦ vlRemainder ceBlock ceLogPrior (ceBlockHess n ω) n (μ_ce n ω)) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P0_inf.real {ω : ℕ → ℝ × ℝ | ∃ θ ∈ (Set.univ :
        Set (EuclideanSpace ℝ (Fin 1))), δ ≤ ‖(n : ℝ)⁻¹ •
        gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          ∑ i ∈ Finset.range n, Real.log (pJoint (θ' 0) (ω i))) θ +
        gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ‖}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))), ε ≤ ‖θ - 0‖ →
        δ ≤ ‖-gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ‖) ∧
    (∀ θ : EuclideanSpace ℝ (Fin 1),
      -gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ =
        ∫ yz : ℝ × ℝ, gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          Real.log (pJoint (θ' 0) yz)) θ ∂P0_single) ∧
    IsLittleOP P0_inf (fun n ω ↦ μ_ce n ω - 0) ∧
    IsLittleOP P0_inf (fun (n : ℕ) ω ↦
      √(n : ℝ) • vlRemainder ceBlock ceLogPrior (ceBlockHess n ω) n (μ_ce n ω)) ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = ∫ yz : ℝ × ℝ, (ceScore 0 yz) ^ 2 ∂P0_single ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
      -∫ yz : ℝ × ℝ, deriv (fun t ↦ ceScore t yz) 0 ∂P0_single ∧
    (∀ θ : ℝ, HasDerivAt (fun θ' ↦ ∫ yz : ℝ × ℝ, pJoint θ' yz)
      (∫ yz : ℝ × ℝ, deriv (fun t ↦ pJoint t yz) θ) θ) ∧
    (∀ θ : ℝ, HasDerivAt (fun t ↦ ∫ yz : ℝ × ℝ, deriv (fun s ↦ pJoint s yz) t)
        (∫ yz : ℝ × ℝ, deriv (fun t ↦ deriv (fun s ↦ pJoint s yz) t) θ) θ ∧
      deriv (fun t ↦ deriv (fun s ↦ ∫ yz : ℝ × ℝ, pJoint s yz) t) θ =
        ∫ yz : ℝ × ℝ, deriv (fun t ↦ deriv (fun s ↦ pJoint s yz) t) θ ∧
      deriv (fun t ↦ deriv (fun s ↦ ∫ yz : ℝ × ℝ, pJoint s yz) t) θ =
        deriv (fun t ↦ ∫ yz : ℝ × ℝ, deriv (fun s ↦ pJoint s yz) t) θ) := by
  refine ⟨fun _ ↦ inferInstance, ceModel_zero_eq_P0_single, fun _ h ↦ ceModel_ne_P0_single h,
    contDiff_pJoint, contDiff_ceLogPrior, fun n ↦ (measurable_μ_ce n).aemeasurable,
    fun _ _ ↦ by simp, isLocalMax_vlFixedPointEnergy_μ_ce, isLittleOP_vlRemainder_μ_ce,
    tendsto_uniform_ceScore_sub_klDiv_vec, wellSeparated_neg_gradient_klDiv_ceModel_vec,
    fun θ ↦ ?_, isLittleOP_μ_ce, isLittleOP_sqrt_vlRemainder_μ_ce, Matrix.PosDef.one,
    by simpa using integral_sq_ceScore_zero_eq_one.symm,
    by simpa using (congrArg Neg.neg integral_deriv_ceScore_zero_eq_neg_one).symm,
    fisherconditions_first, fisherconditions_second⟩
  simp_rw [gradient_log_pJoint_eq, neg_gradient_klDiv_ceModel_vec]
  rw [show (fun yz : ℝ × ℝ ↦ (WithLp.toLp 2 ![ceScore (θ 0) yz] : EuclideanSpace ℝ (Fin 1))) =
      fun yz ↦ ceScore (θ 0) yz • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from by
    ext yz i; fin_cases i; simp, integral_smul_const, integral_ceScore_P0_single (θ 0)]
  ext i; fin_cases i; simp

/-! ### 4. Super-Efficiency `√n • (μ_ce^{(n)} - 0) = o_P(1)` and Note 3 Disproof -/

private lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma three_mul_rpow_two_mul_le {r : ℝ} (hr : 0 ≤ r) :
    3 * (2 * r) ^ (3 / 2 : ℝ) ≤ 9 * r ^ (3 / 2 : ℝ) := by
  rw [rpow_three_halves (mul_nonneg (by norm_num) hr), rpow_three_halves hr,
    Real.sqrt_mul (by norm_num)]
  have hsqrt8 : 2 * √2 ≤ 3 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hrr : 0 ≤ r * √r := mul_nonneg hr (Real.sqrt_nonneg r)
  calc 3 * (2 * r * (√2 * √r)) = 3 * (2 * √2) * (r * √r) := by ring
    _ ≤ 3 * 3 * (r * √r) := by gcongr
    _ = 9 * (r * √r) := by ring

private lemma gaussianReal_std_measureReal_Ioo_le {b : ℝ} (hb : 0 ≤ b) :
    (gaussianReal 0 1).real (Set.Ioo 0 b) ≤ b := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def, Measure.real,
    withDensity_apply _ measurableSet_Ioo]
  have hle : ∫⁻ y in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (gaussianPDFReal 0 1 y) ≤
      ∫⁻ _ in Set.Ioo (0 : ℝ) b, (1 : ℝ≥0∞) :=
    setLIntegral_mono' measurableSet_Ioo fun y _ ↦
      ENNReal.ofReal_le_one.mpr (gaussianPDFReal_le_one_std 0 y)
  have h1 : (∫⁻ _ in Set.Ioo (0 : ℝ) b, (1 : ℝ≥0∞)) = ENNReal.ofReal b := by
    simp [Real.volume_Ioo, sub_zero]
  exact ENNReal.toReal_le_of_le_ofReal hb (hle.trans_eq h1)

private noncomputable def ceDelta (n : ℕ) (s : ℝ) (ω : ℕ → ℝ × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG s (ω i).1 - ∫ y : ℝ, ceG s y ∂gaussianReal 0 1

private noncomputable def ceZBar (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ω i).2

private lemma ce_fixedPoint_drift_le {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → ℝ × ℝ)
    (ht0 : μ_ce n ω 0 ≠ 0) (ht1 : |μ_ce n ω 0| ≤ 1 / 20000) :
    (3 / 4000000 : ℝ) * √|μ_ce n ω 0| ≤ |ceDelta n (μ_ce n ω 0) ω| + |ceZBar n ω| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfp := grad_logLik_eq_vlRemainder_of_isLocalMax ceBlock ceLogPrior (ceBlockHess n ω)
    (fun θ' ↦ ∑ i ∈ Finset.range n, Real.log (pJoint (θ' 0) (ω i))) n
    (differentiableAt_sum_log_pJoint n ω (μ_ce n ω))
    ((contDiff_ceLogPrior.differentiable (by norm_num)) _)
    (fun k ↦ differentiableAt_trace_ceBlockHess n ω (μ_ce n ω) k)
    (fun j ↦ isLocalMax_vlFixedPointEnergy_μ_ce n ω j)
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hfp
  rw [PiLp.smul_apply, smul_eq_mul, gradient_sum_log_pJoint_eq, vlRemainder_μ_ce,
    PiLp.smul_apply, smul_eq_mul] at hcoord
  simp only [Matrix.cons_val_zero] at hcoord
  set t := μ_ce n ω 0
  have hsum : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceScore t (ω i) =
      ceZBar n ω - t + (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ceG t (ω i).1 := by
    simp_rw [ceScore_eq_add_ceG t, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, mul_sub]
    have hmul : (n : ℝ)⁻¹ * ((n : ℝ) * t) = t := by field_simp [hn_pos.ne']
    rw [hmul]; dsimp [ceZBar]
  have hid : (1 + (n : ℝ)⁻¹) * t - ∫ y : ℝ, ceG t y ∂gaussianReal 0 1 =
      ceZBar n ω + ceDelta n t ω := by
    dsimp [ceDelta]; linarith
  have h1n_pos : 0 < 1 + (n : ℝ)⁻¹ := by positivity
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hge := le_integral_ceG_of_neg_ge hneg (by linarith [(abs_le.mp ht1).1])
    have ht_neg : (1 + (n : ℝ)⁻¹) * t < 0 := mul_neg_of_pos_of_neg h1n_pos hneg
    rw [abs_of_neg hneg]
    have hle1 : (3 / 4000000 : ℝ) * √(-t) ≤ -(ceZBar n ω + ceDelta n t ω) := by linarith
    have hle2 : -(ceZBar n ω + ceDelta n t ω) ≤ |ceDelta n t ω| + |ceZBar n ω| := by
      linarith [neg_le_abs (ceZBar n ω), neg_le_abs (ceDelta n t ω)]
    exact hle1.trans hle2
  · have hle := integral_ceG_le_of_pos_le hpos (by linarith [(abs_le.mp ht1).2])
    have ht_pos : 0 < (1 + (n : ℝ)⁻¹) * t := mul_pos h1n_pos hpos
    rw [abs_of_pos hpos]
    have hle1 : (3 / 4000000 : ℝ) * √t ≤ ceZBar n ω + ceDelta n t ω := by linarith
    have hle2 : ceZBar n ω + ceDelta n t ω ≤ |ceDelta n t ω| + |ceZBar n ω| := by
      linarith [le_abs_self (ceZBar n ω), le_abs_self (ceDelta n t ω)]
    exact hle1.trans hle2

private lemma prob_avg_proj_ge_le {n : ℕ} (hn : 1 ≤ n) {proj : ℝ × ℝ → ℝ}
    (hp_meas : Measurable proj) (hp_map : P0_single.map proj = gaussianReal 0 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_lp : MemLp f 2 (gaussianReal 0 1))
    {c : ℝ} (hc : 0 < c) :
    P0_inf.real {ω : ℕ → ℝ × ℝ |
      c ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (proj (ω i)) - ∫ y, f y ∂gaussianReal 0 1|} ≤
      Var[f; gaussianReal 0 1] / ((n : ℝ) * c ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf_int : Integrable f (gaussianReal 0 1) := hf_lp.integrable one_le_two
  obtain ⟨h_indep, h_ident, h0_law⟩ := iid_proj_P0_inf hp_meas hp_map
  let X : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ f (proj (ω i))
  have hX_indep : Pairwise (fun i j ↦ IndepFun (X i) (X j) P0_inf) :=
    fun i j hij ↦ (h_indep hij).comp hf_meas hf_meas
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P0_inf P0_inf := fun i ↦ (h_ident i).comp hf_meas
  have hXi_lp : ∀ i, MemLp (X i) 2 P0_inf :=
    fun i ↦ (hX_ident i).memLp_iff.mpr (h0_law.memLp_comp hf_lp)
  let Avg : (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω
  have hAvg_lp : MemLp Avg 2 P0_inf :=
    (memLp_finsetSum (Finset.range n) fun i _ ↦ hXi_lp i).const_mul (n : ℝ)⁻¹
  have hX0_mean : ∫ ω, X 0 ω ∂P0_inf = ∫ y, f y ∂gaussianReal 0 1 := by
    change ∫ ω, f (proj (ω 0)) ∂P0_inf = _
    rw [← integral_map h0_law.aemeasurable (h0_law.map_eq.symm ▸ hf_int.aestronglyMeasurable),
      h0_law.map_eq]
  have hAvg_mean : ∫ ω, Avg ω ∂P0_inf = ∫ y, f y ∂gaussianReal 0 1 := by
    dsimp [Avg]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hXi_lp i).integrable one_le_two]
    simp_rw [fun i ↦ (hX_ident i).integral_eq, hX0_mean]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne',
      one_mul]
  have hX0_var : Var[X 0; P0_inf] = Var[f; gaussianReal 0 1] := by
    rw [show X 0 = f ∘ (fun ω : ℕ → ℝ × ℝ ↦ proj (ω 0)) from rfl,
      ← variance_map (h0_law.map_eq.symm ▸ hf_meas.aemeasurable) h0_law.aemeasurable, h0_law.map_eq]
  have hAvg_var : Var[Avg; P0_inf] = (n : ℝ)⁻¹ * Var[f; gaussianReal 0 1] := by
    have heq_sum : (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = ∑ i ∈ Finset.range n, X i := by
      ext ω; exact (Finset.sum_apply ω (Finset.range n) X).symm
    have hvar_sum : Var[∑ i ∈ Finset.range n, X i; P0_inf] =
        ∑ i ∈ Finset.range n, Var[X i; P0_inf] :=
      IndepFun.variance_sum (fun i _ ↦ hXi_lp i) (fun i _ j _ hij ↦ hX_indep hij)
    rw [show Avg = fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω from rfl,
      variance_const_mul, heq_sum, hvar_sum]
    simp_rw [fun i ↦ (hX_ident i).variance_eq, hX0_var, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hAvg_lp hc
  rw [hAvg_mean, hAvg_var] at hcheb
  have heq_rhs : ((n : ℝ)⁻¹ * Var[f; gaussianReal 0 1]) / c ^ 2 =
      Var[f; gaussianReal 0 1] / ((n : ℝ) * c ^ 2) := by field_simp [hn_pos.ne', hc.ne']
  rw [heq_rhs] at hcheb
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (variance_nonneg _ _) (by positivity)) hcheb

private lemma prob_avg_fst_ge_le {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf_meas : Measurable f)
    {B : ℝ} (hB : ∀ y, |f y| ≤ B) {c : ℝ} (hc : 0 < c) :
    P0_inf.real {ω : ℕ → ℝ × ℝ |
      c ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (ω i).1 - ∫ y, f y ∂gaussianReal 0 1|} ≤
      (∫ y, f y ^ 2 ∂gaussianReal 0 1) / ((n : ℝ) * c ^ 2) := by
  have hf_lp : MemLp f 2 (gaussianReal 0 1) :=
    MemLp.of_bound hf_meas.aestronglyMeasurable B
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB y)
  have h := prob_avg_proj_ge_le hn measurable_fst
    (by rw [P0_single_def, Measure.map_fst_prod]; simp) hf_meas hf_lp hc
  have hvar : Var[f; gaussianReal 0 1] ≤ ∫ y, f y ^ 2 ∂gaussianReal 0 1 := by
    rw [variance_eq_sub hf_lp]; exact sub_le_self _ (sq_nonneg _)
  exact h.trans (div_le_div_of_nonneg_right hvar (by positivity))

private lemma prob_ceZBar_ge_le {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    P0_inf.real {ω : ℕ → ℝ × ℝ | c ≤ |ceZBar n ω|} ≤ ((n : ℝ) * c ^ 2)⁻¹ := by
  have h := prob_avg_proj_ge_le hn measurable_snd
    (by rw [P0_single_def, Measure.map_snd_prod]; simp) measurable_id
    (memLp_id_gaussianReal 2) hc
  simp only [id_eq, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal, NNReal.coe_one,
    one_div] at h
  exact h

private def gridM : ℕ := 20000000000

private noncomputable def gridPt (r : ℝ) (g : Bool × Fin gridM) : ℝ :=
  (if g.1 then (1 : ℝ) else -1) * (r + ((g.2 : ℝ) / (gridM : ℝ)) * r)

private lemma gridPt_mem_shell {r : ℝ} (hr : 0 < r) (g : Bool × Fin gridM) :
    r ≤ |gridPt r g| ∧ |gridPt r g| ≤ 2 * r := by
  have hg0 : (0 : ℝ) ≤ (g.2 : ℝ) / (gridM : ℝ) := by positivity
  have hg1 : (g.2 : ℝ) / (gridM : ℝ) ≤ 1 := by
    rw [div_le_one (by norm_num [gridM])]
    exact_mod_cast g.2.isLt.le
  have hpos : 0 < r + ((g.2 : ℝ) / (gridM : ℝ)) * r := by nlinarith
  have hsgn : |if g.1 then (1 : ℝ) else -1| = 1 := by cases g.1 <;> simp
  rw [gridPt, abs_mul, hsgn, one_mul, abs_of_pos hpos]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma exists_gridPt_close {r t : ℝ} (hr : 0 < r) (ht1 : r ≤ |t|) (ht2 : |t| ≤ 2 * r) :
    ∃ g : Bool × Fin gridM,
      ((0 ≤ t ∧ r ≤ gridPt r g ∧ gridPt r g ≤ 2 * r) ∨
       (t < 0 ∧ -2 * r ≤ gridPt r g ∧ gridPt r g ≤ -r)) ∧
      |t - gridPt r g| ≤ r / (gridM : ℝ) := by
  let x : ℝ := (|t| - r) / r
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht1) hr.le
  have hx1 : x ≤ 1 := (div_le_one hr).mpr (by linarith)
  have hM_pos : (0 : ℝ) < (gridM : ℝ) := by norm_num [gridM]
  let k : ℕ := if x = 1 then gridM - 1 else ⌊(gridM : ℝ) * x⌋₊
  have hk_lt : k < gridM := by
    dsimp only [k]; split_ifs with hx
    · norm_num [gridM]
    · exact Nat.floor_lt (mul_nonneg hM_pos.le hx0) |>.mpr
        (by nlinarith [lt_of_le_of_ne hx1 hx])
  have hkx : |x - (k : ℝ) / (gridM : ℝ)| ≤ (gridM : ℝ)⁻¹ := by
    dsimp only [k]; split_ifs with hx
    · rw [hx, show ((gridM - 1 : ℕ) : ℝ) = (gridM : ℝ) - 1 by norm_num [gridM],
        show 1 - ((gridM : ℝ) - 1) / (gridM : ℝ) = (gridM : ℝ)⁻¹ by
          field_simp [hM_pos.ne']; ring, abs_of_nonneg (by positivity)]
    · have h1 : (⌊(gridM : ℝ) * x⌋₊ : ℝ) ≤ (gridM : ℝ) * x :=
        Nat.floor_le (mul_nonneg hM_pos.le hx0)
      have h2 : (gridM : ℝ) * x < (⌊(gridM : ℝ) * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_le]; constructor
      · have hle : (⌊(gridM : ℝ) * x⌋₊ : ℝ) / (gridM : ℝ) ≤ x :=
          (div_le_iff₀ hM_pos).mpr (h1.trans_eq (mul_comm _ _))
        linarith [neg_nonpos.mpr (inv_nonneg.mpr hM_pos.le)]
      · calc x - (⌊(gridM : ℝ) * x⌋₊ : ℝ) / (gridM : ℝ)
            = ((gridM : ℝ) * x - (⌊(gridM : ℝ) * x⌋₊ : ℝ)) / (gridM : ℝ) := by
              field_simp [hM_pos.ne']
          _ ≤ 1 / (gridM : ℝ) := div_le_div_of_nonneg_right (by linarith) hM_pos.le
          _ = (gridM : ℝ)⁻¹ := one_div _
  let b : Bool := decide (0 ≤ t)
  let j : Fin gridM := ⟨k, hk_lt⟩
  refine ⟨(b, j), ?_, ?_⟩
  · have hbd := gridPt_mem_shell hr (b, j)
    rcases le_or_gt 0 t with ht0 | ht0
    · left; have hb : b = true := decide_eq_true ht0
      have hg_pos : 0 ≤ gridPt r (b, j) := by rw [gridPt, hb]; dsimp; positivity
      rw [abs_of_nonneg hg_pos] at hbd; exact ⟨ht0, hbd⟩
    · right; have hb : b = false := decide_eq_false (not_le.mpr ht0)
      have hg_neg : gridPt r (b, j) ≤ 0 := by
        rw [gridPt, hb]; dsimp; linarith [show 0 ≤ r + ((j : ℝ) / (gridM : ℝ)) * r by positivity]
      rw [abs_of_nonpos hg_neg] at hbd; exact ⟨ht0, by linarith, by linarith⟩
  · have habs_diff : |(|t| - (r + ((j : ℝ) / (gridM : ℝ)) * r))| ≤ r / (gridM : ℝ) := by
      rw [show |t| - (r + ((j : ℝ) / (gridM : ℝ)) * r) = r * (x - (k : ℝ) / (gridM : ℝ)) by
        dsimp [x, j]; field_simp [hr.ne']; ring, abs_mul, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left hkx hr.le).trans_eq (div_eq_mul_inv r (gridM : ℝ)).symm
    rcases le_or_gt 0 t with ht0 | ht0
    · have hb : b = true := decide_eq_true ht0
      rw [gridPt, hb]; dsimp; rwa [one_mul, ← abs_of_nonneg ht0]
    · have hb : b = false := decide_eq_false (not_le.mpr ht0)
      rw [gridPt, hb]; dsimp
      rwa [show t - (-1) * (r + ((j : ℝ) / (gridM : ℝ)) * r) =
        -(|t| - (r + ((j : ℝ) / (gridM : ℝ)) * r)) by rw [abs_of_neg ht0]; ring, abs_neg]

private lemma abs_ceDelta_sub_gridPt_le {n : ℕ} (hn : 1 ≤ n) {r t : ℝ} (hr : 0 < r)
    (ht1 : r ≤ |t|) (ht2 : |t| ≤ 2 * r) (ω : ℕ → ℝ × ℝ) :
    ∃ g : Bool × Fin gridM,
      |ceDelta n t ω - ceDelta n (gridPt r g) ω| ≤
        (120 / ((gridM : ℝ) * r)) *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              (Set.Ioo (0 : ℝ) (9 * r ^ (3 / 2 : ℝ))).indicator (fun _ ↦ (1 : ℝ)) (ω i).1 +
            (gaussianReal 0 1).real (Set.Ioo (0 : ℝ) (9 * r ^ (3 / 2 : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨g, hsgn, hclose⟩ := exists_gridPt_close hr ht1 ht2
  set s := gridPt r g
  have hs_bd := gridPt_mem_shell hr g
  set I := Set.Ioo (0 : ℝ) (9 * r ^ (3 / 2 : ℝ))
  have hpt : ∀ y : ℝ, |ceG t y - ceG s y| ≤ (120 / ((gridM : ℝ) * r)) * I.indicator (fun _ ↦ 1) y :=
    fun y ↦ by
      by_cases hy : y ∈ I
      · rw [Set.indicator_of_mem hy, mul_one]
        rcases eq_or_ne t s with rfl | hne
        · simp only [sub_self, abs_zero]; positivity
        · have hmvt {a b : ℝ} (hab : a < b) :
              ∃ c ∈ Set.Ioo a b, ceG b y - ceG a y = ceDG c y * (b - a) := by
            obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun u ↦ ceG u y) (fun u ↦ ceDG u y)
              hab (fun u _ ↦ (hasDerivAt_ceG u y).continuousAt.continuousWithinAt)
              (fun u _ ↦ hasDerivAt_ceG u y)
            rw [eq_div_iff (sub_pos.mpr hab).ne'] at hsl; exact ⟨c, hc, hsl.symm⟩
          have hc_ex : ∃ c : ℝ, r ≤ |c| ∧ ceG t y - ceG s y = ceDG c y * (t - s) := by
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · obtain ⟨c, hc, heq⟩ := hmvt hlt; refine ⟨c, ?_, by linarith⟩
              rcases hsgn with ⟨ht0, _, _⟩ | ⟨_, _, hs_le⟩
              · rw [abs_of_nonneg ht0] at ht1; rw [abs_of_pos (by linarith [hc.1])]; linarith [hc.1]
              · rw [abs_of_neg (by linarith [hc.2])]; linarith [hc.2]
            · obtain ⟨c, hc, heq⟩ := hmvt hlt; refine ⟨c, ?_, by linarith⟩
              rcases hsgn with ⟨_, hs_ge, _⟩ | ⟨ht0, _, _⟩
              · rw [abs_of_pos (by linarith [hc.1])]; linarith [hc.1]
              · rw [abs_of_neg ht0] at ht1; rw [abs_of_neg (by linarith [hc.2])]; linarith [hc.2]
          obtain ⟨c, hrc, heq⟩ := hc_ex
          have hc_ne : c ≠ 0 := by rintro rfl; simp at hrc; linarith
          have hinv : (c ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
            inv_anti₀ (sq_pos_of_pos hr) (by rw [← sq_abs c]; exact pow_le_pow_left₀ hr.le hrc 2)
          have hdg : |ceDG c y| ≤ 120 * (r ^ 2)⁻¹ :=
            (abs_ceDG_le_inv_sq hc_ne y).trans (mul_le_mul_of_nonneg_left hinv (by norm_num))
          rw [heq, abs_mul]
          exact (mul_le_mul hdg hclose (abs_nonneg _) (by positivity)).trans_eq
            (by field_simp [hr.ne', (by norm_num [gridM] : (gridM : ℝ) ≠ 0)])
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hy2 : y ∉ Set.Ioo (0 : ℝ) (3 * (2 * r) ^ (3 / 2 : ℝ)) := fun h ↦
          hy ⟨h.1, h.2.trans_le (three_mul_rpow_two_mul_le hr.le)⟩
        rw [ceG_eq_zero_of_notMem_Ioo_scale (by positivity : 0 < 2 * r) ht2 hy2,
          ceG_eq_zero_of_notMem_Ioo_scale (by positivity : 0 < 2 * r) hs_bd.2 hy2, sub_self,
          abs_zero]
  refine ⟨g, ?_⟩
  have hdiff_eq : ceDelta n t ω - ceDelta n s ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ceG t (ω i).1 - ceG s (ω i).1) -
        ∫ y, (ceG t y - ceG s y) ∂gaussianReal 0 1 := by
    dsimp [ceDelta]; rw [Finset.sum_sub_distrib, integral_sub (integrable_ceG t) (integrable_ceG s)]
    ring
  have h_emp : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ceG t (ω i).1 - ceG s (ω i).1)| ≤
      (120 / ((gridM : ℝ) * r)) *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, I.indicator (fun _ ↦ 1) (ω i).1) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, (ceG t (ω i).1 - ceG s (ω i).1)|
        ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            ((120 / ((gridM : ℝ) * r)) * I.indicator (fun _ ↦ 1) (ω i).1) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hpt (ω i).1))
            (inv_nonneg.mpr hn_pos.le)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hint_ind : Integrable
      (fun y : ℝ ↦ (120 / ((gridM : ℝ) * r)) * I.indicator (fun _ ↦ (1 : ℝ)) y)
      (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).const_mul _
  have h_int : |∫ y, (ceG t y - ceG s y) ∂gaussianReal 0 1| ≤
      (120 / ((gridM : ℝ) * r)) * (gaussianReal 0 1).real I := by
    calc |∫ y, (ceG t y - ceG s y) ∂gaussianReal 0 1|
        ≤ ∫ y, |ceG t y - ceG s y| ∂gaussianReal 0 1 := abs_integral_le_integral_abs
      _ ≤ ∫ y, (120 / ((gridM : ℝ) * r)) * I.indicator (fun _ ↦ (1 : ℝ)) y ∂gaussianReal 0 1 :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_ind
            (Eventually.of_forall hpt)
      _ = (120 / ((gridM : ℝ) * r)) * (gaussianReal 0 1).real I := by
          rw [integral_const_mul, integral_indicator measurableSet_Ioo, setIntegral_const,
            smul_eq_mul, mul_one]
  rw [hdiff_eq]
  exact (abs_sub _ _).trans (by linarith)

private noncomputable def ceShellConst : ℝ :=
  1 / 9 + 2 * (gridM : ℝ) * (9 / ((3 / 4000000 : ℝ) / 4) ^ 2)

private lemma prob_ceShell_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    P0_inf.real {ω : ℕ → ℝ × ℝ |
      r ≤ |μ_ce n ω 0| ∧ |μ_ce n ω 0| ≤ 2 * r ∧
        ((3 / 4000000 : ℝ) / 2) * √r ≤ |ceDelta n (μ_ce n ω 0) ω|} ≤
      ceShellConst / ((n : ℝ) * r ^ (3 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set c₀ : ℝ := 3 / 4000000
  set I : Set ℝ := Set.Ioo (0 : ℝ) (9 * r ^ (3 / 2 : ℝ))
  set p_r : ℝ := (gaussianReal 0 1).real I
  let N_r : (ℕ → ℝ × ℝ) → ℝ := fun ω ↦
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, I.indicator (fun _ ↦ (1 : ℝ)) (ω i).1
  have hp_le : p_r ≤ 9 * r ^ (3 / 2 : ℝ) := gaussianReal_std_measureReal_Ioo_le (by positivity)
  have hsub : {ω : ℕ → ℝ × ℝ |
      r ≤ |μ_ce n ω 0| ∧ |μ_ce n ω 0| ≤ 2 * r ∧ (c₀ / 2) * √r ≤ |ceDelta n (μ_ce n ω 0) ω|} ⊆
      {ω | 9 * r ^ (3 / 2 : ℝ) ≤ |N_r ω - p_r|} ∪
        ⋃ g : Bool × Fin gridM, {ω | (c₀ / 4) * √r ≤ |ceDelta n (gridPt r g) ω|} := by
    rintro ω ⟨ht1, ht2, hdel⟩
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra! hgood
    obtain ⟨hN_lt, hg_lt⟩ := hgood
    have hN_le : N_r ω ≤ 18 * r ^ (3 / 2 : ℝ) := by
      linarith [(abs_lt.mp hN_lt).2]
    obtain ⟨g, hdiff⟩ := abs_ceDelta_sub_gridPt_le hn hr ht1 ht2 ω
    have hconst_prod : (120 / ((gridM : ℝ) * r)) * (27 * r ^ (3 / 2 : ℝ)) =
        (3240 / (gridM : ℝ)) * √r := by
      rw [rpow_three_halves hr.le]; field_simp [hr.ne', (by norm_num [gridM] : (gridM : ℝ) ≠ 0)]
      ring
    have hgrid_bd : (3240 / (gridM : ℝ)) ≤ c₀ / 4 := by norm_num [gridM, c₀]
    have hdiff_le : |ceDelta n (μ_ce n ω 0) ω - ceDelta n (gridPt r g) ω| ≤ (c₀ / 4) * √r :=
      calc |ceDelta n (μ_ce n ω 0) ω - ceDelta n (gridPt r g) ω|
          ≤ (120 / ((gridM : ℝ) * r)) * (N_r ω + p_r) := hdiff
        _ ≤ (120 / ((gridM : ℝ) * r)) * (27 * r ^ (3 / 2 : ℝ)) := by
            gcongr; linarith
        _ = (3240 / (gridM : ℝ)) * √r := hconst_prod
        _ ≤ (c₀ / 4) * √r := mul_le_mul_of_nonneg_right hgrid_bd (Real.sqrt_nonneg r)
    have htri : |ceDelta n (μ_ce n ω 0) ω| ≤
        |ceDelta n (μ_ce n ω 0) ω - ceDelta n (gridPt r g) ω| + |ceDelta n (gridPt r g) ω| := by
      simpa [sub_add_cancel] using abs_add_le
        (ceDelta n (μ_ce n ω 0) ω - ceDelta n (gridPt r g) ω) (ceDelta n (gridPt r g) ω)
    linarith [hg_lt g]
  have h1 : P0_inf.real {ω | 9 * r ^ (3 / 2 : ℝ) ≤ |N_r ω - p_r|} ≤
      (1 / 9 : ℝ) / ((n : ℝ) * r ^ (3 / 2 : ℝ)) := by
    have hp_eq : p_r = ∫ y, I.indicator (fun _ ↦ (1 : ℝ)) y ∂gaussianReal 0 1 := by
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one]
    have hsq_eq : ∫ y, (I.indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 ∂gaussianReal 0 1 = p_r := by
      rw [hp_eq]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ I <;> simp [hy]
    have hch := prob_avg_fst_ge_le hn (f := I.indicator (fun _ ↦ (1 : ℝ)))
      (measurable_const.indicator measurableSet_Ioo) (B := 1)
      (fun y ↦ by by_cases hy : y ∈ I <;> simp [hy]) (by positivity : 0 < 9 * r ^ (3 / 2 : ℝ))
    rw [← hp_eq] at hch
    rw [hsq_eq] at hch
    have hr32_pos : 0 < r ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
    calc P0_inf.real {ω | 9 * r ^ (3 / 2 : ℝ) ≤ |N_r ω - p_r|}
        ≤ p_r / ((n : ℝ) * (9 * r ^ (3 / 2 : ℝ)) ^ 2) := hch
      _ ≤ (9 * r ^ (3 / 2 : ℝ)) / ((n : ℝ) * (9 * r ^ (3 / 2 : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_right hp_le (by positivity)
      _ = (1 / 9 : ℝ) / ((n : ℝ) * r ^ (3 / 2 : ℝ)) := by
          field_simp [hn_pos.ne', hr32_pos.ne']
  have h2 (g : Bool × Fin gridM) :
      P0_inf.real {ω | (c₀ / 4) * √r ≤ |ceDelta n (gridPt r g) ω|} ≤
        (9 / (c₀ / 4) ^ 2) / ((n : ℝ) * r ^ (3 / 2 : ℝ)) := by
    have hg_bd := gridPt_mem_shell hr g
    have hg_ne : gridPt r g ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hg_bd; linarith [hg_bd.1]
    have hpt_sq : ∀ y : ℝ, (ceG (gridPt r g) y) ^ 2 ≤
        (r⁻¹) ^ 2 * I.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      by_cases hy : y ∈ I
      · rw [Set.indicator_of_mem hy, mul_one, ← sq_abs]
        have hinv : |gridPt r g|⁻¹ ≤ r⁻¹ := inv_anti₀ hr hg_bd.1
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_ceG_le_inv_abs hg_ne y).trans hinv) 2
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hy2 : y ∉ Set.Ioo (0 : ℝ) (3 * (2 * r) ^ (3 / 2 : ℝ)) := fun h ↦
          hy ⟨h.1, h.2.trans_le (three_mul_rpow_two_mul_le hr.le)⟩
        rw [ceG_eq_zero_of_notMem_Ioo_scale (by positivity : 0 < 2 * r) hg_bd.2 hy2,
          zero_pow two_ne_zero]
    have hint_rhs : Integrable (fun y : ℝ ↦ (r⁻¹) ^ 2 * I.indicator (fun _ ↦ (1 : ℝ)) y)
        (gaussianReal 0 1) :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).const_mul _
    have hint_sq : ∫ y, (ceG (gridPt r g) y) ^ 2 ∂gaussianReal 0 1 ≤
        (r⁻¹) ^ 2 * (9 * r ^ (3 / 2 : ℝ)) := by
      calc ∫ y, (ceG (gridPt r g) y) ^ 2 ∂gaussianReal 0 1
          ≤ ∫ y, (r⁻¹) ^ 2 * I.indicator (fun _ ↦ (1 : ℝ)) y ∂gaussianReal 0 1 :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_rhs
              (Eventually.of_forall hpt_sq)
        _ = (r⁻¹) ^ 2 * p_r := by
            rw [integral_const_mul, integral_indicator measurableSet_Ioo, setIntegral_const,
              smul_eq_mul, mul_one]
        _ ≤ (r⁻¹) ^ 2 * (9 * r ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hp_le (sq_nonneg _)
    have hc_pos : 0 < (c₀ / 4) * √r := mul_pos (by norm_num [c₀]) (Real.sqrt_pos.mpr hr)
    have hch := prob_avg_fst_ge_le hn (measurable_ceG (gridPt r g))
      (abs_ceG_le_inv_abs hg_ne) hc_pos
    calc P0_inf.real {ω | (c₀ / 4) * √r ≤ |ceDelta n (gridPt r g) ω|}
        ≤ (∫ y, (ceG (gridPt r g) y) ^ 2 ∂gaussianReal 0 1) / ((n : ℝ) * ((c₀ / 4) * √r) ^ 2) :=
          hch
      _ ≤ ((r⁻¹) ^ 2 * (9 * r ^ (3 / 2 : ℝ))) / ((n : ℝ) * ((c₀ / 4) * √r) ^ 2) :=
          div_le_div_of_nonneg_right hint_sq (by positivity)
      _ = (9 / (c₀ / 4) ^ 2) / ((n : ℝ) * r ^ (3 / 2 : ℝ)) := by
          rw [rpow_three_halves hr.le, mul_pow, Real.sq_sqrt hr.le]
          field_simp [hn_pos.ne', hr.ne', (Real.sqrt_pos.mpr hr).ne',
            (by norm_num [c₀] : (c₀ / 4 : ℝ) ≠ 0)]
          rw [Real.sq_sqrt hr.le]
  have hsum_2 : P0_inf.real
      (⋃ g : Bool × Fin gridM, {ω | (c₀ / 4) * √r ≤ |ceDelta n (gridPt r g) ω|}) ≤
      (2 * (gridM : ℝ) * (9 / (c₀ / 4) ^ 2)) / ((n : ℝ) * r ^ (3 / 2 : ℝ)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun g _ ↦ h2 g).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h_un :
      P0_inf.real {ω : ℕ → ℝ × ℝ |
        r ≤ |μ_ce n ω 0| ∧ |μ_ce n ω 0| ≤ 2 * r ∧ (c₀ / 2) * √r ≤ |ceDelta n (μ_ce n ω 0) ω|} ≤
      P0_inf.real {ω | 9 * r ^ (3 / 2 : ℝ) ≤ |N_r ω - p_r|} +
        P0_inf.real (⋃ g : Bool × Fin gridM, {ω | (c₀ / 4) * √r ≤ |ceDelta n (gridPt r g) ω|}) :=
    (measureReal_mono (μ := P0_inf) hsub).trans (measureReal_union_le _ _)
  refine h_un.trans (by
    calc P0_inf.real {ω | 9 * r ^ (3 / 2 : ℝ) ≤ |N_r ω - p_r|} +
          P0_inf.real (⋃ g : Bool × Fin gridM, {ω | (c₀ / 4) * √r ≤ |ceDelta n (gridPt r g) ω|})
        ≤ (1 / 9 : ℝ) / ((n : ℝ) * r ^ (3 / 2 : ℝ)) +
            (2 * (gridM : ℝ) * (9 / (c₀ / 4) ^ 2)) / ((n : ℝ) * r ^ (3 / 2 : ℝ)) :=
          add_le_add h1 hsum_2
      _ = ceShellConst / ((n : ℝ) * r ^ (3 / 2 : ℝ)) := by
          dsimp [ceShellConst, c₀]; ring)

/-- **Super-efficiency of `μ_ce`**: `√n • (μ_ce^{(n)} - 0) = o_P(1)` under `P0_inf`. -/
theorem isLittleOP_sqrt_μ_ce :
    IsLittleOP P0_inf (fun (n : ℕ) ω ↦ √(n : ℝ) • (μ_ce n ω - 0)) := by
  intro η hη
  let c₀ : ℝ := 3 / 4000000
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  have hz_lim : Tendsto (fun n : ℕ ↦ ((c₀ / 2) ^ 2 * η)⁻¹ * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hsh_lim :
      Tendsto (fun n : ℕ ↦ 2 * ceShellConst * (η * √η)⁻¹ * (√(√(n : ℝ)))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
  have htot_lim : Tendsto (fun n : ℕ ↦
      P0_inf.real {ω | 1 / 20000 ≤ ‖μ_ce n ω - 0‖} +
        (((c₀ / 2) ^ 2 * η)⁻¹ * (√(n : ℝ))⁻¹ +
          2 * ceShellConst * (η * √η)⁻¹ * (√(√(n : ℝ)))⁻¹)) atTop (𝓝 0) := by
    simpa only [add_zero] using (isLittleOP_μ_ce (1 / 20000) (by norm_num)).add (hz_lim.add hsh_lim)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htot_lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let ε_n : ℝ := η * (√(n : ℝ))⁻¹
  have hε_pos : 0 < ε_n := mul_pos hη (inv_pos.mpr hsqn_pos)
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * ε_n
  obtain ⟨K_n, hK_n⟩ : ∃ K : ℕ, 1 / 20000 ≤ (2 : ℝ) ^ K * ε_n := by
    obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop ((1 / 20000) / ε_n))).exists
    refine ⟨K, ?_⟩
    calc 1 / 20000 = ((1 / 20000) / ε_n) * ε_n := by field_simp [hε_pos.ne']
      _ ≤ (2 : ℝ) ^ K * ε_n := mul_le_mul_of_nonneg_right hK hε_pos.le
  let A : Set (ℕ → ℝ × ℝ) := {ω | 1 / 20000 ≤ ‖μ_ce n ω - 0‖}
  let B : Set (ℕ → ℝ × ℝ) := {ω | (c₀ / 2) * √ε_n ≤ |ceZBar n ω|}
  let Sh : ℕ → Set (ℕ → ℝ × ℝ) := fun k ↦ {ω |
    r k ≤ |μ_ce n ω 0| ∧ |μ_ce n ω 0| ≤ 2 * r k ∧ (c₀ / 2) * √(r k) ≤ |ceDelta n (μ_ce n ω 0) ω|}
  have hsub : {ω : ℕ → ℝ × ℝ | η ≤ ‖√(n : ℝ) • (μ_ce n ω - 0)‖} ⊆
      A ∪ (B ∪ ⋃ k ∈ Finset.range K_n, Sh k) := by
    intro ω hω
    have hnorm_mu : ‖μ_ce n ω - 0‖ = |μ_ce n ω 0| := by
      rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hnorm_sc : ‖√(n : ℝ) • (μ_ce n ω - 0)‖ = √(n : ℝ) * |μ_ce n ω 0| := by
      rw [norm_smul, Real.norm_of_nonneg hsqn_pos.le, hnorm_mu]
    have hε_le : ε_n ≤ |μ_ce n ω 0| := by
      change η ≤ ‖√(n : ℝ) • (μ_ce n ω - 0)‖ at hω
      rw [hnorm_sc] at hω
      dsimp [ε_n]; rw [← div_eq_mul_inv, div_le_iff₀ hsqn_pos]; linarith
    by_cases hA : 1 / 20000 ≤ |μ_ce n ω 0|
    · exact Or.inl (by change 1 / 20000 ≤ ‖μ_ce n ω - 0‖; rw [hnorm_mu]; exact hA)
    · push Not at hA
      by_cases hB : (c₀ / 2) * √ε_n ≤ |ceZBar n ω|
      · exact Or.inr (Or.inl hB)
      · push Not at hB
        refine Or.inr (Or.inr ?_)
        have ht_ne : μ_ce n ω 0 ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hε_le; linarith
        have hdrift := ce_fixedPoint_drift_le hn ω ht_ne hA.le
        have hzbar_lt : |ceZBar n ω| < (c₀ / 2) * √|μ_ce n ω 0| :=
          hB.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε_le) (by positivity))
        have hdel_ge : (c₀ / 2) * √|μ_ce n ω 0| ≤ |ceDelta n (μ_ce n ω 0) ω| := by
          dsimp [c₀] at hdrift hzbar_lt ⊢; linarith
        have hK_pos : 0 < K_n := by
          by_contra hK0
          have h0 : K_n = 0 := Nat.eq_zero_of_not_pos hK0
          subst h0; simp only [pow_zero, one_mul] at hK_n; linarith
        let S : Finset ℕ := (Finset.range K_n).filter (fun k ↦ r k ≤ |μ_ce n ω 0|)
        have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hK_pos, by simpa [r] using hε_le⟩⟩
        let k := S.max' hS_ne
        have hk_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
        have hk_lt : k < K_n := Finset.mem_range.mp hk_mem.1
        have hrk_le : r k ≤ |μ_ce n ω 0| := hk_mem.2
        have hrk1_gt : |μ_ce n ω 0| < 2 * r k := by
          have hrk1 : 2 * r k = r (k + 1) := by dsimp [r]; rw [pow_succ']; ring
          rw [hrk1]
          by_cases hk1 : k + 1 < K_n
          · by_contra hle; push Not at hle
            have hmem1 : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, hle⟩
            have hle_max := Finset.le_max' S (k + 1) hmem1
            omega
          · have hk1_eq : k + 1 = K_n := by omega
            rw [hk1_eq]
            exact hA.trans_le hK_n
        have hdel_rk : (c₀ / 2) * √(r k) ≤ |ceDelta n (μ_ce n ω 0) ω| :=
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrk_le) (by positivity)).trans hdel_ge
        exact Set.mem_biUnion (Finset.mem_range.mpr hk_lt) ⟨hrk_le, hrk1_gt.le, hdel_rk⟩
  have hB_bd : P0_inf.real B ≤ ((c₀ / 2) ^ 2 * η)⁻¹ * (√(n : ℝ))⁻¹ := by
    have hch := prob_ceZBar_ge_le hn (mul_pos (half_pos hc₀) (Real.sqrt_pos.mpr hε_pos))
    refine hch.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hε_pos.le]
    dsimp [ε_n]
    field_simp [hn_pos.ne', hsqn_pos.ne', (Real.mul_self_sqrt hn_pos.le).symm, hc₀.ne', hη.ne']
    rw [Real.sq_sqrt hn_pos.le]
  have hSh_bd : ∑ k ∈ Finset.range K_n, P0_inf.real (Sh k) ≤
      2 * ceShellConst * (η * √η)⁻¹ * (√(√(n : ℝ)))⁻¹ := by
    have hk_bd (k : ℕ) :
        P0_inf.real (Sh k) ≤ ceShellConst * (η * √η)⁻¹ * (√(√(n : ℝ)))⁻¹ * (1 / 2 : ℝ) ^ k := by
      have hrk_pos : 0 < r k := by dsimp [r]; positivity
      have hsh := prob_ceShell_le hn hrk_pos
      have hsqrt_ge : 1 ≤ √((2 : ℝ) ^ k) :=
        Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hrpow_ge : (2 : ℝ) ^ k * (ε_n * √ε_n) ≤ (r k) ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves hrk_pos.le]
        dsimp [r]
        rw [show √((2 : ℝ) ^ k * ε_n) = √((2 : ℝ) ^ k) * √ε_n from Real.sqrt_mul (by positivity) _]
        calc (2 : ℝ) ^ k * (ε_n * √ε_n)
            ≤ (2 : ℝ) ^ k * √((2 : ℝ) ^ k) * (ε_n * √ε_n) :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (by positivity) hsqrt_ge) (by positivity)
          _ = (2 : ℝ) ^ k * ε_n * (√((2 : ℝ) ^ k) * √ε_n) := by ring
      have hden_ge : (2 : ℝ) ^ k * (η * √η * √(√(n : ℝ))) ≤ (n : ℝ) * (r k) ^ (3 / 2 : ℝ) := by
        have hε_n_eq : (n : ℝ) * (ε_n * √ε_n) = η * √η * √(√(n : ℝ)) := by
          dsimp [ε_n]
          rw [Real.sqrt_mul hη.le, Real.sqrt_inv]
          have hsq4 : √(√(n : ℝ)) ^ 4 = (n : ℝ) := by
            calc √(√(n : ℝ)) ^ 4 = (√(√(n : ℝ)) ^ 2) ^ 2 := by ring
              _ = (√(n : ℝ)) ^ 2 := by rw [Real.sq_sqrt hsqn_pos.le]
              _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have hsq2 : √(√(n : ℝ)) ^ 2 = √(n : ℝ) := Real.sq_sqrt hsqn_pos.le
          have h4_pos : 0 < √(√(n : ℝ)) := Real.sqrt_pos.mpr hsqn_pos
          calc (n : ℝ) * (η * (√(n : ℝ))⁻¹ * (√η * (√(√(n : ℝ)))⁻¹))
              = (√(√(n : ℝ)) ^ 4) * (η * (√(√(n : ℝ)) ^ 2)⁻¹ * (√η * (√(√(n : ℝ)))⁻¹)) := by
                  rw [hsq4, hsq2]
            _ = η * √η * √(√(n : ℝ)) := by field_simp [h4_pos.ne']
        calc (2 : ℝ) ^ k * (η * √η * √(√(n : ℝ)))
            = (n : ℝ) * ((2 : ℝ) ^ k * (ε_n * √ε_n)) := by rw [← hε_n_eq]; ring
          _ ≤ (n : ℝ) * (r k) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow_ge hn_pos.le
      have hsc_nn : 0 ≤ ceShellConst := by dsimp [ceShellConst]; positivity
      have hden_pos : 0 < (2 : ℝ) ^ k * (η * √η * √(√(n : ℝ))) := by
        have h4 : 0 < √(√(n : ℝ)) := Real.sqrt_pos.mpr hsqn_pos
        positivity
      calc P0_inf.real (Sh k) ≤ ceShellConst / ((n : ℝ) * (r k) ^ (3 / 2 : ℝ)) := hsh
        _ ≤ ceShellConst / ((2 : ℝ) ^ k * (η * √η * √(√(n : ℝ)))) :=
            div_le_div_of_nonneg_left hsc_nn hden_pos hden_ge
        _ = ceShellConst * (η * √η)⁻¹ * (√(√(n : ℝ)))⁻¹ * (1 / 2 : ℝ) ^ k := by
            rw [one_div, inv_pow]; ring
    have hgeom : ∑ k ∈ Finset.range K_n, (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num) K_n,
        show ((1 / 2 : ℝ) ^ K_n - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K_n by ring]
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ K_n := by positivity
      linarith
    have hpref_nn : 0 ≤ ceShellConst * (η * √η)⁻¹ * (√(√(n : ℝ)))⁻¹ := by
      dsimp [ceShellConst]; positivity
    calc ∑ k ∈ Finset.range K_n, P0_inf.real (Sh k)
        ≤ ceShellConst * (η * √η)⁻¹ * (√(√(n : ℝ)))⁻¹ * ∑ k ∈ Finset.range K_n, (1 / 2 : ℝ) ^ k :=
          (Finset.sum_le_sum fun k _ ↦ hk_bd k).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ ceShellConst * (η * √η)⁻¹ * (√(√(n : ℝ)))⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left hgeom hpref_nn
      _ = 2 * ceShellConst * (η * √η)⁻¹ * (√(√(n : ℝ)))⁻¹ := by ring
  have h_un : P0_inf.real {ω : ℕ → ℝ × ℝ | η ≤ ‖√(n : ℝ) • (μ_ce n ω - 0)‖} ≤
      P0_inf.real A + (P0_inf.real B + ∑ k ∈ Finset.range K_n, P0_inf.real (Sh k)) := by
    refine (measureReal_mono (μ := P0_inf) hsub).trans ((measureReal_union_le _ _).trans ?_)
    gcongr; exact (measureReal_union_le _ _).trans
      (by gcongr; exact measureReal_biUnion_finset_le (μ := P0_inf) (Finset.range K_n) Sh)
  linarith

/-- **Note 3 disproof of literal Theorem `varlaptheorem` Part 2** (`thesis.tex:1028-1033`,
`1981-1999`): `(ceModel, P0_single, P0_inf, ceLogPrior, ceBlock, ceBlockHess, μ_ce)` satisfies
every standing and local hypothesis of Theorem `varlaptheorem` Parts 1 and 2 with Fisher
information `I(0) = -E_{P₀}[∂²_θ log pJoint(0)] = 1` and both literal and intended
`fisherconditions`, yet `√n • (μ_ce^{(n)} - 0)` converges in probability to `0`
(`isLittleOP_sqrt_μ_ce`) and therefore does not converge in distribution to
`N(0, I(0)⁻¹) = N(0, 1)`. -/
theorem erratum_varlaptheorem_part2_counterexample :
    ((∀ θ, IsProbabilityMeasure (ceModel θ)) ∧ ceModel 0 = P0_single ∧
    (∀ θ : ℝ, θ ≠ 0 → ceModel θ ≠ P0_single) ∧
    (∀ yz : ℝ × ℝ, ContDiff ℝ 3 (fun θ ↦ pJoint θ yz)) ∧ ContDiff ℝ ⊤ ceLogPrior ∧
    (∀ n, AEMeasurable (μ_ce n) P0_inf) ∧
    (∀ n ω, μ_ce n ω ∈ interior (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) ∧
    (∀ n ω (j : Fin 1), IsLocalMax (vlFixedPointEnergy ceBlock ceLogPrior (ceBlockHess n ω)
      (fun θ ↦ ∑ i ∈ Finset.range n, Real.log (pJoint (θ 0) (ω i))) (μ_ce n ω) j) (μ_ce n ω)) ∧
    IsLittleOP P0_inf (fun n ω ↦ vlRemainder ceBlock ceLogPrior (ceBlockHess n ω) n (μ_ce n ω)) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P0_inf.real {ω : ℕ → ℝ × ℝ | ∃ θ ∈ (Set.univ :
        Set (EuclideanSpace ℝ (Fin 1))), δ ≤ ‖(n : ℝ)⁻¹ •
        gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          ∑ i ∈ Finset.range n, Real.log (pJoint (θ' 0) (ω i))) θ +
        gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ‖}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))), ε ≤ ‖θ - 0‖ →
        δ ≤ ‖-gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ‖) ∧
    (∀ θ : EuclideanSpace ℝ (Fin 1),
      -gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          (klDiv (ceModel 0) (ceModel (θ' 0))).toReal) θ =
        ∫ yz : ℝ × ℝ, gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
          Real.log (pJoint (θ' 0) yz)) θ ∂P0_single) ∧
    IsLittleOP P0_inf (fun n ω ↦ μ_ce n ω - 0) ∧
    IsLittleOP P0_inf (fun (n : ℕ) ω ↦
      √(n : ℝ) • vlRemainder ceBlock ceLogPrior (ceBlockHess n ω) n (μ_ce n ω)) ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = ∫ yz : ℝ × ℝ, (ceScore 0 yz) ^ 2 ∂P0_single ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
      -∫ yz : ℝ × ℝ, deriv (fun t ↦ ceScore t yz) 0 ∂P0_single ∧
    (∀ θ : ℝ, HasDerivAt (fun θ' ↦ ∫ yz : ℝ × ℝ, pJoint θ' yz)
      (∫ yz : ℝ × ℝ, deriv (fun t ↦ pJoint t yz) θ) θ) ∧
    (∀ θ : ℝ, HasDerivAt (fun t ↦ ∫ yz : ℝ × ℝ, deriv (fun s ↦ pJoint s yz) t)
        (∫ yz : ℝ × ℝ, deriv (fun t ↦ deriv (fun s ↦ pJoint s yz) t) θ) θ ∧
      deriv (fun t ↦ deriv (fun s ↦ ∫ yz : ℝ × ℝ, pJoint s yz) t) θ =
        ∫ yz : ℝ × ℝ, deriv (fun t ↦ deriv (fun s ↦ pJoint s yz) t) θ ∧
      deriv (fun t ↦ deriv (fun s ↦ ∫ yz : ℝ × ℝ, pJoint s yz) t) θ =
        deriv (fun t ↦ ∫ yz : ℝ × ℝ, deriv (fun s ↦ pJoint s yz) t) θ)) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {G : Ω' → EuclideanSpace ℝ (Fin 1)},
      HasLaw G (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹) P' →
        ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (μ_ce n ω - 0)) atTop G
          (fun _ ↦ P0_inf) P') := by
  refine ⟨varlaptheorem_ce_standing_witness, fun hG hG_tend ↦ ?_⟩
  have h0_base : TendstoInDistribution
      (fun (_ : ℕ) (_ : ℕ → ℝ × ℝ) ↦ (0 : EuclideanSpace ℝ (Fin 1))) atTop
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (fun _ ↦ P0_inf) (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) := by
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
    refine tendsto_const_nhds.congr fun n ↦ Subtype.ext ?_
    simp only [Measure.map_id, Measure.map_const, measure_univ, one_smul]
  have h0_tend : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (μ_ce n ω - 0)) atTop
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ P0_inf)
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) :=
    tendstoInDistribution_of_tendsto_measure_dist_ge h0_base
      (fun n ↦ ((measurable_μ_ce n).sub measurable_const).const_smul (√(n : ℝ)) |>.aemeasurable)
      fun ε hε ↦ (isLittleOP_sqrt_μ_ce ε hε).congr fun n ↦ by
        congr 1; ext ω; simp [dist_zero_right]
  have hmeas_eq : Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) =
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ := by
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id, hG.map_eq] using congrArg
      ProbabilityMeasure.toMeasure (tendsto_nhds_unique h0_tend.tendsto hG_tend.tendsto)
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have heq_gauss := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦
    ν.map (fun z : EuclideanSpace ℝ (Fin 1) ↦ ⟪z, u⟫)) hmeas_eq
  rw [Measure.map_dirac, inner_zero_left, inv_one,
    map_inner_right_multivariateGaussian 0 u Matrix.PosDef.one.posSemidef] at heq_gauss
  have hgauss_eq : Measure.dirac (0 : ℝ) = gaussianReal 0 1 := by
    refine heq_gauss.trans ?_
    congr 1
    · simp
    · apply Subtype.ext; simp [u, dotProduct, Matrix.mulVec]
  have hpt0 := congrArg (fun ν : Measure ℝ ↦ ν {(0 : ℝ)}) hgauss_eq
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0),
    Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, measure_singleton] at hpt0
  exact one_ne_zero hpt0

end Papers.arxiv_2507_17697
