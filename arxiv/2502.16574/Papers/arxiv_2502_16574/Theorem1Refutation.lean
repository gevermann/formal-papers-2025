module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Ndoye, Aba Diop, "Regularized
   zero-inflated Bernoulli regression model", arXiv:2502.16574 (v1),
   https://arxiv.org/abs/2502.16574v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16574.FisherAsymptotics

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.InfinitePi

/-!
# Refutations of Theorem 1

Proves two definitive counterexamples refuting Theorem 1 (`\label{th1}`,
`main.tex:290-292`) of Mouhamed Ndoye and Aba Diop, *"Regularized zero-inflated Bernoulli
regression model"* (`arXiv:2502.16574v1`), under **all** standing and local hypotheses of the
paper (including $p, q \ge 2$, intercept coordinates $X_{i1} = Z_{i1} = 1$, $\theta_0 \neq 0$,
`ConditionC1`, `ConditionC2`, `AsymptoticConditionC3` for both the expected Fisher matrix and the
empirical negative Hessian, and `VanishingNormalizedPenalty` with $\lambda_n \to \infty$ and
$\lambda_n / n \to 0$), under standard Lean axioms:

1. `Papers.arxiv_2502_16574.not_theorem1_verbatim_objective`: Under the verbatim additive
   $n$-scaled objective (`main.tex:130`, `main.tex:141-142`,
   $l_n + n P_{\mathrm{LASSO}}$) plus **C1**, **C2**, asymptotic **C3**, **C5**, and strict KL
   identifiability (`IsKLIdentifiableOn`), every compact-box maximizer sequence lies outside
   $B(\theta_0, 1)$ for all $n \ge 1$ and all $\omega$, contradicting consistency.
2. `Papers.arxiv_2502_16574.not_theorem1_if_direction_under_c1_c2_c5_asymptoticC3`: Even after
   repairing the penalty sign (`-`), normalizing the penalty (**C5**, $\lambda_n / n \to 0$ with
   $\lambda_n \to \infty$), and replacing the unconditionally false finite-sample **C3** with
   `AsymptoticConditionC3`, the `"if \lambda_n \to \infty"` direction of Theorem 1 remains false
   for LASSO, Ridge, and block-separable Elastic-Net: with shared covariates $X = Z$, all of
   **C1**, **C2**, asymptotic **C3**, and **C5** hold jointly, yet both compact-box and global
   penalized MLEs stay bounded away from $\theta_0$ by at least $1/5$ for all $n$ and all $\omega$.

See `Papers/arxiv_2502_16574/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2502_16574

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

private lemma one_add_exp_pos_ref (u : ℝ) : 0 < 1 + Real.exp u := by linarith [Real.exp_pos u]
private lemma one_add_exp_ne_zero_ref (u : ℝ) : 1 + Real.exp u ≠ 0 :=
  (one_add_exp_pos_ref u).ne'
private lemma lassoCoordPenalty_eq (lam u : ℝ) : lassoCoordPenalty lam u = lam * |u| := rfl

private lemma integral_ziberFiniteJointPMF_fst_ref {Cov : Type*} [Fintype Cov]
    [MeasurableSpace Cov] [DiscreteMeasurableSpace Cov] [Nonempty Cov] {p q : ℕ}
    (θ₀ : ParamSpace p q) (xMap : Cov → Fin p → ℝ) (zMap : Cov → Fin q → ℝ)
    (g : Cov → ℝ) :
    ∫ u : Cov × Bool, g u.1 ∂(ziberFiniteJointPMF θ₀ xMap zMap).toMeasure =
      ∑ c : Cov, ((Fintype.card Cov : ℝ))⁻¹ * g c := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    ziberFiniteJointPMF_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    smul_eq_mul, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ENNReal.toReal_ofReal (ziberEventProb_pos θ₀ _ _).le,
    ENNReal.toReal_ofReal (sub_pos.mpr (ziberEventProb_lt_one θ₀ _ _)).le]
  ring

private lemma sqrt_div_natCast_tendsto_zero :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (1 / ε ^ 2) + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdiv : Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
    calc Real.sqrt (n : ℝ) / (n : ℝ)
        = Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = 1 / Real.sqrt (n : ℝ) := by field_simp [hsqrt_pos.ne']
      _ = (Real.sqrt (n : ℝ))⁻¹ := one_div _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsqrt_pos.le hn_pos.le), hdiv,
    inv_lt_comm₀ hsqrt_pos hε]
  have hceil : 1 / ε ^ 2 ≤ (Nat.ceil (1 / ε ^ 2) : ℝ) := Nat.le_ceil _
  have hcast : ((Nat.ceil (1 / ε ^ 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  push_cast at hcast
  have h1 : (ε⁻¹) ^ 2 < (n : ℝ) := by rw [← one_div, one_div_pow]; linarith
  rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) h1

private lemma sqrt_succ_div_natCast_tendsto_zero :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (2 / ε ^ 2) + 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_nn : 0 ≤ (n : ℝ) + 1 := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsqrt_nn hn_pos.le)]
  have hceil : 2 / ε ^ 2 ≤ (Nat.ceil (2 / ε ^ 2) : ℝ) := Nat.le_ceil _
  have hcast : ((Nat.ceil (2 / ε ^ 2) + 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  push_cast at hcast
  have hgt : 2 / ε ^ 2 < (n : ℝ) := by linarith
  have hsq_lt : ((Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)) ^ 2 < ε ^ 2 := by
    rw [div_pow, Real.sq_sqrt hn1_nn]
    have hnum : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hfrac1 : ((n : ℝ) + 1) / (n : ℝ) ^ 2 ≤ (2 * (n : ℝ)) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    have hfrac2 : (2 * (n : ℝ)) / (n : ℝ) ^ 2 = 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    have hfrac3 : 2 / (n : ℝ) < ε ^ 2 := by
      rw [div_lt_iff₀ hn_pos]
      have h := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hgt
      linarith
    linarith
  have hpow := sq_lt_sq.mp hsq_lt
  rw [abs_of_nonneg (div_nonneg hsqrt_nn hn_pos.le), abs_of_pos hε] at hpow
  exact hpow

/-! ## Refutation 1: Verbatim Additive n-Scaled Objective -/

private lemma obsLogLikelihood_lower_bound_of_nonneg {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) (hy : obs.y = 0 ∨ obs.y = 1) (hu0 : 0 ≤ β ⬝ᵥ obs.x)
    (hv0 : 0 ≤ γ ⬝ᵥ obs.z) (hv20 : γ ⬝ᵥ obs.z ≤ 20) :
    -22 ≤ obsLogLikelihood β γ obs := by
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])
  rcases hy with hy0 | hy1
  · rw [obsLogLikelihood_zero_response β γ obs hy0]
    set u := β ⬝ᵥ obs.x
    set v := γ ⬝ᵥ obs.z
    have hexpv : 1 ≤ Real.exp v := Real.one_le_exp hv0
    have h1u_pos : 0 < (1 + Real.exp u)⁻¹ := inv_pos.mpr (one_add_exp_pos_ref u)
    have h1 : v ≤ Real.log (Real.exp v + (1 + Real.exp u)⁻¹) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos v) (by linarith)
    have h2 : Real.log (1 + Real.exp v) ≤ Real.log 2 + v := by
      simpa [Real.log_mul two_ne_zero (Real.exp_pos v).ne', Real.log_exp] using
        Real.log_le_log (one_add_exp_pos_ref v) (by linarith : 1 + Real.exp v ≤ 2 * Real.exp v)
    linarith
  · rw [obsLogLikelihood_one_response β γ obs hy1]
    set u := β ⬝ᵥ obs.x
    set v := γ ⬝ᵥ obs.z
    have hexpu : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have hexpv20 : Real.exp v ≤ Real.exp 20 := Real.exp_le_exp.mpr hv20
    have h1 : Real.log (1 + Real.exp u) ≤ Real.log 2 + u := by
      simpa [Real.log_mul two_ne_zero (Real.exp_pos u).ne', Real.log_exp] using
        Real.log_le_log (one_add_exp_pos_ref u) (by linarith : 1 + Real.exp u ≤ 2 * Real.exp u)
    have h2 : Real.log (1 + Real.exp v) ≤ Real.log 2 + 20 := by
      have hexp20_ge : 1 ≤ Real.exp 20 := Real.one_le_exp (by norm_num)
      simpa [Real.log_mul two_ne_zero (Real.exp_pos 20).ne', Real.log_exp] using
        Real.log_le_log (one_add_exp_pos_ref v) (by linarith : 1 + Real.exp v ≤ 2 * Real.exp 20)
    linarith

/-- **Refutation of Theorem 1 under the Verbatim `+ n * P` Objective**:
even when **all** standing regularity conditions hold (`p = q = 2`, $\theta_0 \neq 0$, intercept
entries $X_{i1} = Z_{i1} = 1$, `ConditionC1`, `ConditionC2` on $[-10, 10]^4$,
`AsymptoticConditionC3` for both the expected Fisher matrix and negative Hessian, strict KL
identifiability `IsKLIdentifiableOn`, $\lambda_n = \sqrt{n} \to +\infty$, and
`VanishingNormalizedPenalty`), the verbatim additive $n$-scaled LASSO objective (`main.tex:130`,
`main.tex:141-142`, $l_n + n P_{\mathrm{LASSO}}$) admits compact-box
maximizers on $\mathrm{paramBox}\ B\ G$ for every $n, \omega$, yet **every** sequence of such
maximizers satisfies $1 < \mathrm{dist}(\hat{\theta}_n(\omega), \theta_0)$ for every $n \ge 1$
and every $\omega$, refuting almost-sure consistency. -/
theorem not_theorem1_verbatim_objective :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : ℕ → Ω → ObsTuple 2 2) (B : Set (Fin 2 → ℝ)) (G : Set (Fin 2 → ℝ))
      (θ₀ : ParamSpace 2 2) (lam : ℕ → ℝ),
      θ₀ ≠ 0 ∧
      (∀ ω, (W 0 ω).2.1 0 = 1 ∧ (W 0 ω).2.2 0 = 1) ∧
      (Pairwise fun i j ↦ IndepFun (W i) (W j) μ) ∧
      (∀ k, IdentDistrib (W k) (W 0) μ μ) ∧
      IsZIBerObservationLaw μ (W 0) θ₀ ∧
      ConditionC1 μ (W 0) ∧
      ConditionC2 B G θ₀ ∧
      AsymptoticConditionC3 μ W θ₀ ∧
      IsKLIdentifiableOn (paramBox B G) (fun θ ↦ ∫ ω, obsLogLikKernel (W 0 ω) θ ∂μ) θ₀ ∧
      (∀ n, 0 ≤ lam n) ∧
      Tendsto lam atTop atTop ∧
      VanishingNormalizedPenalty (paramBox B G) (fun n ↦ lassoPenalty (lam n) (lam n)) ∧
      (∀ n ω, ∃ θStar ∈ paramBox B G, IsEmpiricalMaximizerOn (paramBox B G)
        (fun θ ↦ verbatimPenalizedLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
          (penaltyTerm n lassoCoordPenalty (lam n) (lam n)) (paramBeta θ) (paramGamma θ))
        θStar) ∧
      (∀ (θHat : ℕ → Ω → ParamSpace 2 2),
        (∀ n ω, IsEmpiricalMaximizerOn (paramBox B G)
          (fun θ ↦ verbatimPenalizedLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
            (penaltyTerm n lassoCoordPenalty (lam n) (lam n)) (paramBeta θ) (paramGamma θ))
          (θHat n ω)) →
        (∀ n ≥ 1, ∀ ω, 1 < dist (θHat n ω) θ₀) ∧
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀))) := by
  let Cov := Fin 3 × Fin 2
  let xMap : Cov → Fin 2 → ℝ := fun c ↦ (![![1, -1], ![1, 0], ![1, 1]] : Fin 3 → Fin 2 → ℝ) c.1
  let zMap : Cov → Fin 2 → ℝ := fun c ↦ (![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → ℝ) c.2
  let θ₀ : ParamSpace 2 2 := mkParam ![0, 1] ![0, 0]
  let μ₀ : Measure (Cov × Bool) := (ziberFiniteJointPMF θ₀ xMap zMap).toMeasure
  let Ω := ℕ → Cov × Bool
  let μ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let obsOf : Cov × Bool → ObsTuple 2 2 := fun u ↦ (if u.2 then (1 : ℝ) else 0, xMap u.1, zMap u.1)
  let W : ℕ → Ω → ObsTuple 2 2 := fun k ω ↦ obsOf (ω k)
  let B : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-10 : ℝ) 10
  let G : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-10 : ℝ) 10
  let lam : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ)
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg paramBeta h) 1
    simp [θ₀] at this
  have hint1 : ∀ ω, (W 0 ω).2.1 0 = 1 ∧ (W 0 ω).2.2 0 = 1 := fun ω ↦ by
    dsimp only [W, obsOf, xMap, zMap]
    constructor
    · generalize (ω 0).1.1 = c1; fin_cases c1 <;> rfl
    · generalize (ω 0).1.2 = c2; fin_cases c2 <;> rfl
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hG_comp : IsCompact G := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hΘ_comp : IsCompact (paramBox B G) := isCompact_paramBox hB_comp hG_comp
  have hC2 : ConditionC2 B G θ₀ := by
    rw [conditionC2_iff]
    refine ⟨hB_comp, hG_comp, ?_, ?_⟩
    · rw [interior_pi_set Set.finite_univ]
      intro i _; rw [interior_Icc]; simp only [θ₀, paramBeta_mkParam, Set.mem_Ioo]
      fin_cases i <;> norm_num
    · rw [interior_pi_set Set.finite_univ]
      intro j _; rw [interior_Icc]; simp only [θ₀, paramGamma_mkParam, Set.mem_Ioo]
      fin_cases j <;> norm_num
  have hindep : Pairwise fun i j ↦ IndepFun (W i) (W j) μ := fun i j hij ↦
    (iIndepFun_infinitePi (X := fun (_ : ℕ) ↦ obsOf) (fun _ ↦ measurable_of_finite _)).indepFun hij
  have hident : ∀ k, IdentDistrib (W k) (W 0) μ μ := fun k ↦ by
    have hm : Measurable obsOf := measurable_of_finite _
    refine ⟨hm.comp (measurable_pi_apply k) |>.aemeasurable,
      hm.comp (measurable_pi_apply 0) |>.aemeasurable, ?_⟩
    change Measure.map (obsOf ∘ fun ω : Ω ↦ ω k) μ = Measure.map (obsOf ∘ fun ω : Ω ↦ ω 0) μ
    rw [← Measure.map_map hm (measurable_pi_apply k),
      ← Measure.map_map hm (measurable_pi_apply 0), Measure.infinitePi_map_eval,
      Measure.infinitePi_map_eval]
  have hW0 : IsZIBerObservationLaw μ (W 0) θ₀ := by
    have hlaw0 := ziberFiniteJointPMF_law θ₀ xMap zMap
    have hmap : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
    refine isZIBerObservationLaw_iff.mpr
      ⟨(measurable_of_finite obsOf).comp (measurable_pi_apply 0), fun f hf ↦ ?_⟩
    have h1 := lintegral_map (hf.comp (measurable_of_finite obsOf)) (measurable_pi_apply 0) (μ := μ)
    rw [hmap] at h1
    have h2 := lintegral_map (μ := μ) (f := fun u : Cov × Bool ↦
      ENNReal.ofReal (1 - ziberEventProb θ₀ (obsOf u).2.1 (obsOf u).2.2) *
        f (0, (obsOf u).2.1, (obsOf u).2.2) +
      ENNReal.ofReal (ziberEventProb θ₀ (obsOf u).2.1 (obsOf u).2.2) *
        f (1, (obsOf u).2.1, (obsOf u).2.2))
      (g := fun ω : Ω ↦ ω 0) (measurable_of_finite _) (measurable_pi_apply 0)
    rw [hmap] at h2
    simpa [W, obsOf, Function.comp_def] using
      h1.symm.trans (((isZIBerObservationLaw_iff.mp hlaw0).2 f hf).trans h2)
  have hW0_meas : Measurable (W 0) := (isZIBerObservationLaw_iff.mp hW0).1
  have hbdd : ∀ᵐ ω ∂μ, ((W 0 ω).1 = 0 ∨ (W 0 ω).1 = 1) ∧
      (∀ i, |(W 0 ω).2.1 i| ≤ 1) ∧ (∀ j, |(W 0 ω).2.2 j| ≤ 1) :=
    Filter.Eventually.of_forall fun ω ↦ by
      rcases h0 : ω 0 with ⟨⟨c1, c2⟩, b⟩
      refine ⟨by cases b <;> simp [W, obsOf, h0], fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases c1 <;> fin_cases i <;>
          simp [W, obsOf, xMap, h0, Matrix.cons_val_zero, Matrix.cons_val_one]
      · fin_cases c2 <;> fin_cases j <;>
          simp [W, obsOf, zMap, h0, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hint : ∀ θ : ParamSpace 2 2, Integrable (fun ω ↦ obsLogLikKernel (W 0 ω) θ) μ :=
    integrable_obsLogLikKernel_of_binary_ae_bound 1 hW0_meas hbdd
  have hKL : IsKLIdentifiableOn (paramBox B G)
      (fun θ ↦ ∫ ω, obsLogLikKernel (W 0 ω) θ ∂μ) θ₀ := by
    rw [isKLIdentifiableOn_populationLogLik_iff
      (interior_subset (mem_interior_paramBox_of_conditionC2 hC2)) hW0 (fun θ _ ↦ hint θ)]
    intro θ _ hne hae; apply hne
    refine ziberEventProb_eq_imp_eq_of_grid (by simp [θ₀]) fun x hx z hz ↦ ?_
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, xMap (i, 0) = x := by
      rcases hx with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2, zMap (0, j) = z := by
      rcases hz with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    by_contra hneq
    have hmap : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
    have hpos_atom : μ {ω : Ω | (W 0 ω).2 = (xMap (i, 0), zMap (0, j))} ≠ 0 := by
      have hmeas :
          MeasurableSet {u : Cov × Bool | (xMap u.1, zMap u.1) = (xMap (i, 0), zMap (0, j))} :=
        measurableSet_eq_fun (measurable_of_finite _) measurable_const
      have heq_m := Measure.map_apply (measurable_pi_apply 0) hmeas (μ := μ)
      rw [hmap] at heq_m
      have hsub : {u : Cov × Bool | (xMap u.1, zMap u.1) = (xMap (i, 0), zMap (0, j))} =
          {u : Cov × Bool | (xMap u.1, zMap u.1) = (xMap (i, j), zMap (i, j))} := by
        ext u; simp [xMap, zMap]
      rw [hsub] at heq_m
      convert ziberFiniteJointPMF_atom_pos θ₀ xMap zMap (i, j) using 1
      exact heq_m.symm
    exact hpos_atom <| measure_mono_null (fun ω hω ↦ by
      have ⟨hxw, hzw⟩ := Prod.ext_iff.mp hω
      change ziberEventProb θ (W 0 ω).2.1 (W 0 ω).2.2 ≠
        ziberEventProb θ₀ (W 0 ω).2.1 (W 0 ω).2.2
      rw [hxw, hzw]; exact hneq) (ae_iff.mp hae)
  have hint_μ₀ (g : Cov × Bool → ℝ) :
      ∫ u, g u ∂μ₀ = ∑ c : Cov, (6 : ℝ)⁻¹ *
        (ziberEventProb θ₀ (xMap c) (zMap c) * g (c, true) +
         (1 - ziberEventProb θ₀ (xMap c) (zMap c)) * g (c, false)) := by
    rw [integral_fintype Integrable.of_finite]
    simp only [μ₀, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      ziberFiniteJointPMF_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      smul_eq_mul, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_mul, ENNReal.toReal_inv]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcard : ((Fintype.card Cov : ℝ≥0∞).toReal)⁻¹ = (6 : ℝ)⁻¹ := by
      dsimp [Cov]; norm_num
    rw [hcard,
      ENNReal.toReal_ofReal (ziberEventProb_pos θ₀ _ _).le,
      ENNReal.toReal_ofReal (sub_pos.mpr (ziberEventProb_lt_one θ₀ _ _)).le]
    ring
  have hC1 : ConditionC1 μ (W 0) := by
    rw [conditionC1_iff]
    have hC1_bdd : ∃ (F : Set (Fin 2 → ℝ)) (Gcov : Set (Fin 2 → ℝ)),
        IsCompact F ∧ IsCompact Gcov ∧ ∀ᵐ ω ∂μ, (W 0 ω).2.1 ∈ F ∧ (W 0 ω).2.2 ∈ Gcov := by
      refine ⟨Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1, Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1,
        isCompact_univ_pi fun _ ↦ isCompact_Icc, isCompact_univ_pi fun _ ↦ isCompact_Icc, ?_⟩
      filter_upwards [hbdd] with ω ⟨_, hx, hz⟩
      exact ⟨fun i _ ↦ abs_le.mp (hx i), fun j _ ↦ abs_le.mp (hz j)⟩
    refine ⟨hC1_bdd,
      fun j hj ↦ by
        fin_cases j
        · simp at hj
        · have hmean : ∫ ω, (W 0 ω).2.1 1 ∂μ = 0 := by
            have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
              (measurable_pi_apply 0).aemeasurable
              (measurable_of_finite (fun u : Cov × Bool ↦ (obsOf u).2.1 1)).aestronglyMeasurable
            rw [Measure.infinitePi_map_eval] at hmap
            change ∫ ω, (obsOf (ω 0)).2.1 1 ∂μ = 0
            rw [← hmap, hint_μ₀]
            simp [obsOf, xMap, Cov, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
            ring
          have hvar : variance (fun ω ↦ (W 0 ω).2.1 1) μ = 2 / 3 := by
            have hm1 : AEMeasurable (fun ω : Ω ↦ (W 0 ω).2.1 1) μ :=
              ((measurable_of_finite (fun u : Cov × Bool ↦ (obsOf u).2.1 1)).comp
                (measurable_pi_apply 0)).aemeasurable
            rw [ProbabilityTheory.variance_eq_integral hm1, hmean]
            have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
              (measurable_pi_apply 0).aemeasurable
              (measurable_of_finite
                (fun u : Cov × Bool ↦ ((obsOf u).2.1 1 - 0) ^ 2)).aestronglyMeasurable
            rw [Measure.infinitePi_map_eval] at hmap
            change ∫ ω, ((obsOf (ω 0)).2.1 1 - 0) ^ 2 ∂μ = 2 / 3
            rw [← hmap, hint_μ₀]
            simp [obsOf, xMap, Cov, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
            ring
          change 0 < variance (fun ω ↦ (W 0 ω).2.1 1) μ; rw [hvar]; norm_num,
      fun k hk ↦ by
        fin_cases k
        · simp at hk
        · have hmean : ∫ ω, (W 0 ω).2.2 1 ∂μ = 1 / 2 := by
            have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
              (measurable_pi_apply 0).aemeasurable
              (measurable_of_finite (fun u : Cov × Bool ↦ (obsOf u).2.2 1)).aestronglyMeasurable
            rw [Measure.infinitePi_map_eval] at hmap
            change ∫ ω, (obsOf (ω 0)).2.2 1 ∂μ = 1 / 2
            rw [← hmap, hint_μ₀]
            simp [obsOf, zMap, Cov, Fintype.sum_prod_type, Fin.sum_univ_two]
            ring
          have hvar : variance (fun ω ↦ (W 0 ω).2.2 1) μ = 1 / 4 := by
            have hm2 : AEMeasurable (fun ω : Ω ↦ (W 0 ω).2.2 1) μ :=
              ((measurable_of_finite (fun u : Cov × Bool ↦ (obsOf u).2.2 1)).comp
                (measurable_pi_apply 0)).aemeasurable
            rw [ProbabilityTheory.variance_eq_integral hm2, hmean]
            have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
              (measurable_pi_apply 0).aemeasurable
              (measurable_of_finite
                (fun u : Cov × Bool ↦ ((obsOf u).2.2 1 - 1 / 2) ^ 2)).aestronglyMeasurable
            rw [Measure.infinitePi_map_eval] at hmap
            change ∫ ω, ((obsOf (ω 0)).2.2 1 - 1 / 2) ^ 2 ∂μ = 1 / 4
            rw [← hmap, hint_μ₀]
            simp [obsOf, zMap, Cov, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
            ring
          change 0 < variance (fun ω ↦ (W 0 ω).2.2 1) μ; rw [hvar]; norm_num,
      fun a ha ↦ by
        have hpos_atom : ∀ i : Fin 3, μ {ω : Ω | (W 0 ω).2.1 = xMap (i, 0)} ≠ 0 := by
          intro i
          have hmap : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
          have hmeas : MeasurableSet {u : Cov × Bool | xMap u.1 = xMap (i, 0)} :=
            measurableSet_eq_fun (measurable_of_finite _) measurable_const
          have heq_m := Measure.map_apply (measurable_pi_apply 0) hmeas (μ := μ)
          rw [hmap] at heq_m
          have hsub : {u : Cov × Bool | (xMap u.1, zMap u.1) = (xMap (i, 0), zMap (i, 0))} ⊆
              {u : Cov × Bool | xMap u.1 = xMap (i, 0)} := fun _ h ↦ (Prod.ext_iff.mp h).1
          intro h0
          change μ ((fun f : Ω ↦ f 0) ⁻¹' {u | xMap u.1 = xMap (i, 0)}) = 0 at h0
          rw [← heq_m] at h0
          exact ziberFiniteJointPMF_atom_pos θ₀ xMap zMap (i, 0) (measure_mono_null hsub h0)
        have ha0 : a ⬝ᵥ xMap (0, 0) = 0 := by
          by_contra hne
          exact hpos_atom 0 (measure_mono_null (fun ω hω ↦ by
            change a ⬝ᵥ (W 0 ω).2.1 ≠ 0; rw [hω]; exact hne) (ae_iff.mp ha))
        have ha1 : a ⬝ᵥ xMap (1, 0) = 0 := by
          by_contra hne
          exact hpos_atom 1 (measure_mono_null (fun ω hω ↦ by
            change a ⬝ᵥ (W 0 ω).2.1 ≠ 0; rw [hω]; exact hne) (ae_iff.mp ha))
        simp only [xMap, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at ha0 ha1
        ext i; fin_cases i <;> simp <;> linarith,
      fun b hb ↦ by
        have hpos_atom : ∀ j : Fin 2, μ {ω : Ω | (W 0 ω).2.2 = zMap (0, j)} ≠ 0 := by
          intro j
          have hmap : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
          have hmeas : MeasurableSet {u : Cov × Bool | zMap u.1 = zMap (0, j)} :=
            measurableSet_eq_fun (measurable_of_finite _) measurable_const
          have heq_m := Measure.map_apply (measurable_pi_apply 0) hmeas (μ := μ)
          rw [hmap] at heq_m
          have hsub : {u : Cov × Bool | (xMap u.1, zMap u.1) = (xMap (0, j), zMap (0, j))} ⊆
              {u : Cov × Bool | zMap u.1 = zMap (0, j)} := fun _ h ↦ (Prod.ext_iff.mp h).2
          intro h0
          change μ ((fun f : Ω ↦ f 0) ⁻¹' {u | zMap u.1 = zMap (0, j)}) = 0 at h0
          rw [← heq_m] at h0
          exact ziberFiniteJointPMF_atom_pos θ₀ xMap zMap (0, j) (measure_mono_null hsub h0)
        have hb0 : b ⬝ᵥ zMap (0, 0) = 0 := by
          by_contra hne
          exact hpos_atom 0 (measure_mono_null (fun ω hω ↦ by
            change b ⬝ᵥ (W 0 ω).2.2 ≠ 0; rw [hω]; exact hne) (ae_iff.mp hb))
        have hb1 : b ⬝ᵥ zMap (0, 1) = 0 := by
          by_contra hne
          exact hpos_atom 1 (measure_mono_null (fun ω hω ↦ by
            change b ⬝ᵥ (W 0 ω).2.2 ≠ 0; rw [hω]; exact hne) (ae_iff.mp hb))
        simp only [zMap, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hb0 hb1
        ext j; fin_cases j <;> simp <;> linarith⟩
  let popFisher : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun r s ↦
    ∫ ω, expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W 0 ω))
      (paramBeta θ₀) (paramGamma θ₀) r s ∂μ
  have hpop_herm : popFisher.IsHermitian := by
    ext r s
    dsimp only [popFisher]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsymm := congrFun (congrFun (expectedFisherMatrix_isHermitian
      (fun _ : Fin 1 ↦ tupleToObs (W 0 ω)) (paramBeta θ₀) (paramGamma θ₀)).eq r) s
    simpa [Matrix.conjTranspose_apply] using hsymm
  have hpop_quad_pos : ∀ v : Fin 2 ⊕ Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (popFisher *ᵥ v) := by
    intro v hv_ne
    let v1 : Fin 2 → ℝ := fun i ↦ v (Sum.inl i)
    let v2 : Fin 2 → ℝ := fun j ↦ v (Sum.inr j)
    have hv_elim : v = Sum.elim v1 v2 := by
      ext idx; rcases idx with i | j <;> rfl
    have hpop_μ₀ : ∀ r s, popFisher r s = ∫ u : Cov × Bool,
        expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (obsOf u))
          (paramBeta θ₀) (paramGamma θ₀) r s ∂μ₀ := fun r s ↦ by
      have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
        (measurable_pi_apply 0).aemeasurable
        (measurable_of_finite (fun u : Cov × Bool ↦
          expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (obsOf u))
            (paramBeta θ₀) (paramGamma θ₀) r s)).aestronglyMeasurable
      rw [Measure.infinitePi_map_eval] at hmap
      exact hmap.symm
    let qTerm : Cov → ℝ := fun c ↦
      (v1 ⬝ᵥ xMap c) * expectedFisherD1 (paramBeta θ₀ ⬝ᵥ xMap c)
          (paramGamma θ₀ ⬝ᵥ zMap c) * (v1 ⬝ᵥ xMap c) +
        2 * (v1 ⬝ᵥ xMap c) * expectedFisherD0 (paramBeta θ₀ ⬝ᵥ xMap c)
          (paramGamma θ₀ ⬝ᵥ zMap c) * (v2 ⬝ᵥ zMap c) +
        (v2 ⬝ᵥ zMap c) * expectedFisherD2 (paramBeta θ₀ ⬝ᵥ xMap c)
          (paramGamma θ₀ ⬝ᵥ zMap c) * (v2 ⬝ᵥ zMap c)
    have hquad_eq : v ⬝ᵥ (popFisher *ᵥ v) = ∑ c : Cov, (6 : ℝ)⁻¹ * qTerm c := by
      have hstep : v ⬝ᵥ (popFisher *ᵥ v) = ∫ u : Cov × Bool,
          v ⬝ᵥ (expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (obsOf u))
            (paramBeta θ₀) (paramGamma θ₀) *ᵥ v) ∂μ₀ := by
        rw [integral_fintype Integrable.of_finite]
        simp only [dotProduct, Matrix.mulVec, hpop_μ₀, integral_fintype Integrable.of_finite,
          smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun s _ ↦ by ring
      have hstep' : v ⬝ᵥ (popFisher *ᵥ v) = ∫ u : Cov × Bool, qTerm u.1 ∂μ₀ := by
        rw [hstep]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [hv_elim, dotProduct_expectedFisherMatrix_mulVec]
        simp [tupleToObs_def, obsOf, qTerm]
      rw [hstep', integral_ziberFiniteJointPMF_fst_ref]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hcard : ((Fintype.card Cov : ℝ))⁻¹ = (6 : ℝ)⁻¹ := by dsimp [Cov]; norm_num
      rw [hcard]
    have hq_nn : ∀ c : Cov, 0 ≤ (6 : ℝ)⁻¹ * qTerm c := fun c ↦
      mul_nonneg (by positivity) (expectedFisherQuad_nonneg _ _ _ _)
    rw [hquad_eq]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ hq_nn c) fun hzero ↦ hv_ne ?_
    have hall : ∀ c : Cov,
        (1 - Real.sigmoid (paramBeta θ₀ ⬝ᵥ xMap c)) * (v1 ⬝ᵥ xMap c) =
          Real.sigmoid (paramGamma θ₀ ⬝ᵥ zMap c) * (v2 ⬝ᵥ zMap c) := by
      intro c
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ ↦ hq_nn c')).mp hzero.symm
        c (Finset.mem_univ c)
      have hqc : qTerm c = 0 := (mul_eq_zero.mp hterm).resolve_left (by norm_num)
      exact (expectedFisherQuad_eq_zero_iff _ _ _ _).mp hqc
    have h10 := hall (1, 0)
    have h11 := hall (1, 1)
    have h00 := hall (0, 0)
    have h20 := hall (2, 0)
    simp only [θ₀, xMap, zMap, paramBeta_mkParam, paramGamma_mkParam, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, mul_zero, add_zero, zero_add, mul_neg] at h10 h11 h00 h20
    have hsig0 : Real.sigmoid 0 = 1 / 2 := by
      rw [sigmoid_eq_exp_div, Real.exp_zero]; norm_num
    have h1_sig1 : 1 - Real.sigmoid 1 = 1 / (1 + Real.exp 1) := by
      rw [sigmoid_eq_exp_div]; field_simp [one_add_exp_ne_zero_ref (1 : ℝ)]; ring
    have h1_sigm1 : 1 - Real.sigmoid (-1) = Real.exp 1 / (1 + Real.exp 1) := by
      rw [sigmoid_eq_exp_div, Real.exp_neg]
      have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      field_simp [he, one_add_exp_ne_zero_ref (1 : ℝ)]; ring
    rw [hsig0] at h10 h11 h00 h20
    rw [h1_sigm1] at h00
    rw [h1_sig1] at h20
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have h1pe_pos : 0 < 1 + Real.exp 1 := one_add_exp_pos_ref 1
    have hb0_eq : v2 0 = v1 0 := by linarith
    have hb1_eq : v2 1 = 0 := by linarith
    have heq0 : 2 * Real.exp 1 * (v1 0 + -(v1 1)) = (1 + Real.exp 1) * v1 0 := by
      rw [hb0_eq] at h00
      have hmul := congrArg (fun t ↦ 2 * (1 + Real.exp 1) * t) h00
      field_simp [h1pe_pos.ne'] at hmul
      linarith
    have heq2 : 2 * (v1 0 + v1 1) = (1 + Real.exp 1) * v1 0 := by
      rw [hb0_eq] at h20
      have hmul := congrArg (fun t ↦ 2 * (1 + Real.exp 1) * t) h20
      field_simp [h1pe_pos.ne'] at hmul
      linarith
    have ha1_eq : v1 1 = 0 := by nlinarith
    have ha0_eq : v1 0 = 0 := by nlinarith
    ext idx
    simp only [Pi.zero_apply]
    rcases idx with i | j
    · fin_cases i <;> [exact ha0_eq; exact ha1_eq]
    · fin_cases j <;> [exact hb0_eq.trans ha0_eq; exact hb1_eq]
  have hpop_pos : 0 < hpop_herm.minEigenvalue := by
    obtain ⟨idx, hidx⟩ := hpop_herm.isLeast_range_eigenvalues_minEigenvalue.1
    let v : Fin 2 ⊕ Fin 2 → ℝ := ⇑(hpop_herm.eigenvectorBasis idx)
    have hvv : v ⬝ᵥ v = 1 := by
      have hsq : ‖hpop_herm.eigenvectorBasis idx‖ ^ 2 = 1 := by
        rw [hpop_herm.eigenvectorBasis.orthonormal.1 idx, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [v, dotProduct, sq] using hsq
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hvv
    have hquad_eig : v ⬝ᵥ (popFisher *ᵥ v) = hpop_herm.minEigenvalue := by
      have hv_eig : popFisher *ᵥ v = hpop_herm.eigenvalues idx • v := by
        simpa [v] using hpop_herm.mulVec_eigenvectorBasis idx
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one, hidx]
    exact hquad_eig ▸ hpop_quad_pos v hv_ne
  have hC3 : AsymptoticConditionC3 μ W θ₀ :=
    asymptoticConditionC3_of_popFisher_posDef 1 θ₀ hindep hident hW0
      (by filter_upwards [hbdd] with ω ⟨_, hx, hz⟩; exact ⟨hx, hz⟩)
      popFisher hpop_herm (fun _ _ ↦ rfl) hpop_pos
  have hlam_nn : ∀ n, 0 ≤ lam n := fun n ↦ Real.sqrt_nonneg _
  have hlam_top : Tendsto lam atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hC5 : VanishingNormalizedPenalty (paramBox B G)
      (fun n ↦ lassoPenalty (lam n) (lam n)) :=
    vanishingNormalizedPenalty_lasso hΘ_comp hlam_nn hlam_nn
      sqrt_div_natCast_tendsto_zero sqrt_div_natCast_tendsto_zero
  have hex_max : ∀ n ω, ∃ θStar ∈ paramBox B G, IsEmpiricalMaximizerOn (paramBox B G)
      (fun θ ↦ verbatimPenalizedLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (penaltyTerm n lassoCoordPenalty (lam n) (lam n)) (paramBeta θ) (paramGamma θ))
      θStar := fun n ω ↦ by
    have hcont_pen : Continuous fun θ : ParamSpace 2 2 ↦
        penaltyTerm n lassoCoordPenalty (lam n) (lam n) (paramBeta θ) (paramGamma θ) := by
      have heq : (fun θ : ParamSpace 2 2 ↦
          penaltyTerm n lassoCoordPenalty (lam n) (lam n) (paramBeta θ) (paramGamma θ)) =
          fun θ ↦ lassoPenalty ((n : ℝ) * lam n) ((n : ℝ) * lam n)
            (paramBeta θ) (paramGamma θ) := by
        ext θ
        simp only [penaltyTerm_def, lassoPenalty_def, lassoCoordPenalty_eq, abs_abs,
          ← Finset.mul_sum]
        ring
      rw [heq]
      exact continuous_lassoPenalty_paramSpace _ _
    have hcont_obj : Continuous fun θ : ParamSpace 2 2 ↦
        verbatimPenalizedLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
          (penaltyTerm n lassoCoordPenalty (lam n) (lam n)) (paramBeta θ) (paramGamma θ) := by
      simp only [verbatimPenalizedLogLikelihood_def]
      exact (continuous_logLikelihood_paramSpace _).add hcont_pen
    obtain ⟨θStar, hmem, hmax⟩ := hΘ_comp.exists_isMaxOn
      ⟨θ₀, interior_subset (mem_interior_paramBox_of_conditionC2 hC2)⟩ hcont_obj.continuousOn
    exact ⟨θStar, hmem, hmem, fun θ hθ ↦ hmax hθ⟩
  refine ⟨Ω, inferInstance, μ, inferInstance, W, B, G, θ₀, lam, hθ₀_ne, hint1, hindep, hident,
    hW0, hC1, hC2, hC3, hKL, hlam_nn, hlam_top, hC5, hex_max, fun θHat hMLE ↦ ?_⟩
  have hdist : ∀ n ≥ 1, ∀ ω, 1 < dist (θHat n ω) θ₀ := by
    intro n hn ω
    by_contra hle
    push Not at hle
    let s : Fin n → Observation 2 2 := fun k ↦ tupleToObs (W k ω)
    let θStar : ParamSpace 2 2 := mkParam ![10, 10] ![10, 10]
    have hθStar_mem : θStar ∈ paramBox B G := by
      rw [mem_paramBox_iff]
      refine ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
      · fin_cases i <;> simp [θStar]
      · fin_cases j <;> simp [θStar]
    have hmax := (hMLE n ω).2 θStar hθStar_mem
    have hbin_s : ∀ k : Fin n, (s k).y = 0 ∨ (s k).y = 1 := fun k ↦ by
      rcases (ω k).2 with _ | _ <;> simp [s, tupleToObs_def, W, obsOf]
    have hll_le : logLikelihood s (paramBeta (θHat n ω)) (paramGamma (θHat n ω)) ≤ 0 :=
      logLikelihood_nonpos s _ _ hbin_s
    have hb0 : |paramBeta (θHat n ω) 0| ≤ 1 := by
      simpa [θ₀] using (abs_paramBeta_sub_le_dist (θHat n ω) θ₀ 0).trans hle
    have hb1 : |paramBeta (θHat n ω) 1| ≤ 2 := by
      have h := (abs_paramBeta_sub_le_dist (θHat n ω) θ₀ 1).trans hle
      simp only [θ₀, paramBeta_mkParam, Matrix.cons_val_one, Matrix.cons_val_zero] at h
      rw [abs_le] at h ⊢
      constructor <;> linarith
    have hg0 : |paramGamma (θHat n ω) 0| ≤ 1 := by
      simpa [θ₀] using (abs_paramGamma_sub_le_dist (θHat n ω) θ₀ 0).trans hle
    have hg1 : |paramGamma (θHat n ω) 1| ≤ 1 := by
      simpa [θ₀] using (abs_paramGamma_sub_le_dist (θHat n ω) θ₀ 1).trans hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam_ge : 1 ≤ lam n := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa [lam] using Real.sqrt_le_sqrt hn1
    have hpen_hat : penaltyTerm n lassoCoordPenalty (lam n) (lam n)
        (paramBeta (θHat n ω)) (paramGamma (θHat n ω)) ≤ 5 * ((n : ℝ) * lam n) := by
      rw [penaltyTerm_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [lassoCoordPenalty_eq, abs_abs]
      have hsum : |paramBeta (θHat n ω) 0| + |paramBeta (θHat n ω) 1| +
          (|paramGamma (θHat n ω) 0| + |paramGamma (θHat n ω) 1|) ≤ 5 := by linarith
      calc (n : ℝ) * (lam n * |paramBeta (θHat n ω) 0| + lam n * |paramBeta (θHat n ω) 1| +
              (lam n * |paramGamma (θHat n ω) 0| + lam n * |paramGamma (θHat n ω) 1|))
          = (n : ℝ) * lam n * (|paramBeta (θHat n ω) 0| + |paramBeta (θHat n ω) 1| +
              (|paramGamma (θHat n ω) 0| + |paramGamma (θHat n ω) 1|)) := by ring
        _ ≤ (n : ℝ) * lam n * 5 :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg hn_pos.le (hlam_nn n))
        _ = 5 * ((n : ℝ) * lam n) := by ring
    have hpen_star : penaltyTerm n lassoCoordPenalty (lam n) (lam n)
        (paramBeta θStar) (paramGamma θStar) = 40 * ((n : ℝ) * lam n) := by
      rw [penaltyTerm_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [θStar, paramBeta_mkParam, paramGamma_mkParam, lassoCoordPenalty_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num; ring
    have hll_star : -22 * (n : ℝ) ≤ logLikelihood s (paramBeta θStar) (paramGamma θStar) := by
      rw [logLikelihood_def]
      have hobs : ∀ k : Fin n, -22 ≤ obsLogLikelihood (paramBeta θStar) (paramGamma θStar) (s k) :=
        fun k ↦ by
          refine obsLogLikelihood_lower_bound_of_nonneg _ _ (s k) (hbin_s k) ?_ ?_ ?_
          · rcases hck : (ω k).1.1 with c1
            fin_cases c1 <;>
              simp [s, tupleToObs_def, W, obsOf, xMap, hck, θStar, dotProduct, Fin.sum_univ_two]
          · rcases hck : (ω k).1.2 with c2
            fin_cases c2 <;>
              simp [s, tupleToObs_def, W, obsOf, zMap, hck, θStar, dotProduct, Fin.sum_univ_two]
          · rcases hck : (ω k).1.2 with c2
            fin_cases c2 <;>
              simp [s, tupleToObs_def, W, obsOf, zMap, hck, θStar, dotProduct, Fin.sum_univ_two] <;>
              norm_num
      calc -22 * (n : ℝ) = ∑ _k : Fin n, (-22 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ k : Fin n, obsLogLikelihood (paramBeta θStar) (paramGamma θStar) (s k) :=
            Finset.sum_le_sum fun k _ ↦ hobs k
    simp only [verbatimPenalizedLogLikelihood_def] at hmax
    have hgap1 : 35 * ((n : ℝ) * lam n) = 40 * ((n : ℝ) * lam n) - 5 * ((n : ℝ) * lam n) := by ring
    have hgap2 : 35 * (n : ℝ) ≤ 35 * ((n : ℝ) * lam n) := by nlinarith
    linarith
  refine ⟨hdist, fun htend ↦ ?_⟩
  have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨ω, hω⟩ := htend.exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω 1 zero_lt_one
  exact (not_lt_of_ge (hN (max N 1) (le_max_left _ _)).le)
    (hdist (max N 1) (le_max_right _ _) ω)

/-! ## Refutation 2: Repaired-Sign/Rate `"if \lambda_n \to \infty"` Direction -/

private lemma obsLogLikelihood_neg_swap_of_eq {p : ℕ} (β γ x : Fin p → ℝ) {y : ℝ}
    (hy : y = 0 ∨ y = 1) :
    obsLogLikelihood (-γ) (-β) ⟨y, x, x⟩ = obsLogLikelihood β γ ⟨y, x, x⟩ := by
  set u := β ⬝ᵥ x
  set v := γ ⬝ᵥ x
  have hnu : (-β) ⬝ᵥ x = -u := by simp [u, dotProduct]
  have hnv : (-γ) ⬝ᵥ x = -v := by simp [v, dotProduct]
  rcases hy with rfl | rfl
  · rw [obsLogLikelihood_zero_response _ _ _ rfl, obsLogLikelihood_zero_response _ _ _ rfl]
    dsimp only
    rw [hnu, hnv]
    have heu : 0 < Real.exp u := Real.exp_pos u
    have hev : 0 < Real.exp v := Real.exp_pos v
    have h1u : 0 < 1 + Real.exp u := one_add_exp_pos_ref u
    have h1v : 0 < 1 + Real.exp v := one_add_exp_pos_ref v
    have h1nu : 0 < 1 + Real.exp (-u) := one_add_exp_pos_ref (-u)
    have h1nv : 0 < 1 + Real.exp (-v) := one_add_exp_pos_ref (-v)
    have hnum_pos : 0 < Real.exp v + (1 + Real.exp u)⁻¹ := by positivity
    have hnum_neg_pos : 0 < Real.exp (-u) + (1 + Real.exp (-v))⁻¹ := by positivity
    rw [← Real.log_div hnum_neg_pos.ne' h1nu.ne', ← Real.log_div hnum_pos.ne' h1v.ne']
    congr 1
    rw [Real.exp_neg u, Real.exp_neg v]
    field_simp [heu.ne', hev.ne', h1u.ne', h1v.ne']
    ring
  · rw [obsLogLikelihood_one_response _ _ _ rfl, obsLogLikelihood_one_response _ _ _ rfl]
    dsimp only
    rw [hnu, hnv]
    have hlu : Real.log (1 + Real.exp (-u)) = Real.log (1 + Real.exp u) - u := by
      have heq : 1 + Real.exp (-u) = (1 + Real.exp u) / Real.exp u := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos u).ne']; ring
      rw [heq, Real.log_div (one_add_exp_pos_ref u).ne' (Real.exp_pos u).ne', Real.log_exp]
    have hlv : Real.log (1 + Real.exp (-v)) = Real.log (1 + Real.exp v) - v := by
      have heq : 1 + Real.exp (-v) = (1 + Real.exp v) / Real.exp v := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos v).ne']; ring
      rw [heq, Real.log_div (one_add_exp_pos_ref v).ne' (Real.exp_pos v).ne', Real.log_exp]
    rw [hlu, hlv]; ring

private lemma logLikelihood_neg_swap_of_eq {p n : ℕ} (s : Fin n → Observation p p)
    (hbin : ∀ k : Fin n, (s k).y = 0 ∨ (s k).y = 1) (hxz : ∀ k : Fin n, (s k).x = (s k).z)
    (θ : ParamSpace p p) :
    logLikelihood s (-paramGamma θ) (-paramBeta θ) =
      logLikelihood s (paramBeta θ) (paramGamma θ) := by
  simp only [logLikelihood_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hobs : s k = ⟨(s k).y, (s k).x, (s k).x⟩ := by
    rcases sk : s k with ⟨y, x, z⟩
    have hxzeq : x = z := by simpa [sk] using hxz k
    subst hxzeq; rfl
  rw [hobs]
  exact obsLogLikelihood_neg_swap_of_eq (paramBeta θ) (paramGamma θ) (s k).x (hbin k)

private lemma lassoPenalty_swap_lt_of_ball {lamβ lamγ : ℝ} (hdiff : lamβ < lamγ)
    {θ : ParamSpace 2 2} (hball : dist θ (mkParam ![0, 1] ![0, 2]) < 1 / 5) :
    lassoPenalty lamβ lamγ (-paramGamma θ) (-paramBeta θ) <
      lassoPenalty lamβ lamγ (paramBeta θ) (paramGamma θ) := by
  have hb0 := (abs_paramBeta_sub_le_dist θ (mkParam ![0, 1] ![0, 2]) 0).trans_lt hball
  have hb1 := (abs_paramBeta_sub_le_dist θ (mkParam ![0, 1] ![0, 2]) 1).trans_lt hball
  have hg1 := (abs_paramGamma_sub_le_dist θ (mkParam ![0, 1] ![0, 2]) 1).trans_lt hball
  simp only [paramBeta_mkParam, paramGamma_mkParam, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero] at hb0 hb1 hg1
  have hb1_abs : |paramBeta θ 1| < 6 / 5 := by rw [abs_lt] at hb1 ⊢; constructor <;> linarith
  have hg1_abs : 9 / 5 < |paramGamma θ 1| := by
    rw [abs_lt] at hg1
    have hpos : 9 / 5 < paramGamma θ 1 := by linarith
    exact hpos.trans_le (le_abs_self _)
  have hsum_beta : ∑ i : Fin 2, |paramBeta θ i| < 7 / 5 := by
    rw [Fin.sum_univ_two]; linarith
  have hsum_gamma : 9 / 5 < ∑ j : Fin 2, |paramGamma θ j| := by
    rw [Fin.sum_univ_two]; linarith [abs_nonneg (paramGamma θ 0)]
  have h1 : (∑ j : Fin 2, |(-paramBeta θ) j|) = ∑ i : Fin 2, |paramBeta θ i| :=
    Finset.sum_congr rfl fun i _ ↦ abs_neg _
  have h2 : (∑ i : Fin 2, |(-paramGamma θ) i|) = ∑ j : Fin 2, |paramGamma θ j| :=
    Finset.sum_congr rfl fun j _ ↦ abs_neg _
  rw [lassoPenalty_def, lassoPenalty_def, h1, h2]
  nlinarith

private lemma ridgePenalty_swap_lt_of_ball {lamβ lamγ : ℝ} (hdiff : lamβ < lamγ)
    {θ : ParamSpace 2 2} (hball : dist θ (mkParam ![0, 1] ![0, 2]) < 1 / 5) :
    ridgePenalty lamβ lamγ (-paramGamma θ) (-paramBeta θ) <
      ridgePenalty lamβ lamγ (paramBeta θ) (paramGamma θ) := by
  have hb0 := (abs_paramBeta_sub_le_dist θ (mkParam ![0, 1] ![0, 2]) 0).trans_lt hball
  have hb1 := (abs_paramBeta_sub_le_dist θ (mkParam ![0, 1] ![0, 2]) 1).trans_lt hball
  have hg1 := (abs_paramGamma_sub_le_dist θ (mkParam ![0, 1] ![0, 2]) 1).trans_lt hball
  simp only [paramBeta_mkParam, paramGamma_mkParam, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero] at hb0 hb1 hg1
  have hb0_sq : (paramBeta θ 0) ^ 2 < 1 / 25 := by
    rw [abs_lt] at hb0; nlinarith
  have hb1_sq : (paramBeta θ 1) ^ 2 < 36 / 25 := by
    rw [abs_lt] at hb1; nlinarith
  have hg1_sq : 81 / 25 < (paramGamma θ 1) ^ 2 := by
    rw [abs_lt] at hg1; nlinarith
  have hsum_beta : ∑ i : Fin 2, (paramBeta θ i) ^ 2 < 37 / 25 := by
    rw [Fin.sum_univ_two]; linarith
  have hsum_gamma : 81 / 25 < ∑ j : Fin 2, (paramGamma θ j) ^ 2 := by
    rw [Fin.sum_univ_two]; linarith [sq_nonneg (paramGamma θ 0)]
  have h1 : (∑ j : Fin 2, ((-paramBeta θ) j) ^ 2) = ∑ i : Fin 2, (paramBeta θ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ neg_sq _
  have h2 : (∑ i : Fin 2, ((-paramGamma θ) i) ^ 2) = ∑ j : Fin 2, (paramGamma θ j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ neg_sq _
  rw [ridgePenalty_def, ridgePenalty_def, h1, h2]
  nlinarith

private lemma sepElasticNetPenalty_swap_lt_of_ball {α lamβ lamγ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hdiff : lamβ < lamγ) {θ : ParamSpace 2 2}
    (hball : dist θ (mkParam ![0, 1] ![0, 2]) < 1 / 5) :
    sepElasticNetPenalty α lamβ lamγ (-paramGamma θ) (-paramBeta θ) <
      sepElasticNetPenalty α lamβ lamγ (paramBeta θ) (paramGamma θ) := by
  have hdec : ∀ β γ : Fin 2 → ℝ, sepElasticNetPenalty α lamβ lamγ β γ =
      lassoPenalty (α * lamβ) (α * lamγ) β γ +
        ridgePenalty (((1 - α) / 2) * lamβ) (((1 - α) / 2) * lamγ) β γ := fun β γ ↦ by
    simp only [sepElasticNetPenalty_def, lassoPenalty_def, ridgePenalty_def,
      Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hdec, hdec]
  rcases eq_or_lt_of_le hα0 with rfl | hαp
  · have hL : lassoPenalty (0 * lamβ) (0 * lamγ) (-paramGamma θ) (-paramBeta θ) =
        lassoPenalty (0 * lamβ) (0 * lamγ) (paramBeta θ) (paramGamma θ) := by
      simp [lassoPenalty_def]
    have hR := ridgePenalty_swap_lt_of_ball (lamβ := ((1 - 0) / 2) * lamβ)
      (lamγ := ((1 - 0) / 2) * lamγ) (by linarith) hball
    linarith
  · have hL := lassoPenalty_swap_lt_of_ball (mul_lt_mul_of_pos_left hdiff hαp) hball
    rcases eq_or_lt_of_le hα1 with rfl | hαlt
    · have hR : ridgePenalty (((1 - 1) / 2) * lamβ) (((1 - 1) / 2) * lamγ)
          (-paramGamma θ) (-paramBeta θ) =
          ridgePenalty (((1 - 1) / 2) * lamβ) (((1 - 1) / 2) * lamγ)
            (paramBeta θ) (paramGamma θ) := by
        simp [ridgePenalty_def]
      linarith
    · have h1α : 0 < (1 - α) / 2 := by linarith
      have hR := ridgePenalty_swap_lt_of_ball (mul_lt_mul_of_pos_left hdiff h1α) hball
      linarith

private lemma neg_swap_mem_symmBox {B : Set (Fin 2 → ℝ)} (hB : B = Set.pi Set.univ fun _ ↦
    Set.Icc (-3 : ℝ) 3) {θ : ParamSpace 2 2} (hmem : θ ∈ paramBox B B) :
    mkParam (-paramGamma θ) (-paramBeta θ) ∈ paramBox B B := by
  rw [mem_paramBox_iff, paramBeta_mkParam, paramGamma_mkParam, hB]
  rw [mem_paramBox_iff, hB] at hmem
  refine ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
  · have := hmem.2 i trivial
    rw [Set.mem_Icc] at this ⊢
    simp only [Pi.neg_apply]; constructor <;> linarith
  · have := hmem.1 j trivial
    rw [Set.mem_Icc] at this ⊢
    simp only [Pi.neg_apply]; constructor <;> linarith

private lemma inconsistent_of_swap_strict_improvement {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ₀ : ParamSpace 2 2} {B : Set (Fin 2 → ℝ)}
    (hB : B = Set.pi Set.univ fun _ ↦ Set.Icc (-3 : ℝ) 3)
    {obj : ℕ → Ω → ParamSpace 2 2 → ℝ}
    (himp : ∀ n ω θ, dist θ θ₀ < 1 / 5 →
      obj n ω θ < obj n ω (mkParam (-paramGamma θ) (-paramBeta θ)))
    (θHat : ℕ → Ω → ParamSpace 2 2) :
    ((∀ n ω, IsEmpiricalMaximizerOn (paramBox B B) (obj n ω) (θHat n ω)) →
      (∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀) ∧
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀))) ∧
    ((∀ n ω θ, obj n ω θ ≤ obj n ω (θHat n ω)) →
      (∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀) ∧
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀))) := by
  have hfrom : (∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀) →
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀)) := by
    intro hdist htend
    have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨ω, hω⟩ := htend.exists
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω (1 / 5) (by norm_num)
    exact (not_lt_of_ge (hdist N ω)) (hN N le_rfl)
  refine ⟨fun hmax ↦ ?_, fun hmax ↦ ?_⟩
  · have hdist : ∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀ := fun n ω ↦ by
      by_contra hlt
      push Not at hlt
      have hswap_mem := neg_swap_mem_symmBox hB (hmax n ω).1
      have h1 := himp n ω (θHat n ω) hlt
      have h2 := (hmax n ω).2 (mkParam (-paramGamma (θHat n ω)) (-paramBeta (θHat n ω))) hswap_mem
      linarith
    exact ⟨hdist, hfrom hdist⟩
  · have hdist : ∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀ := fun n ω ↦ by
      by_contra hlt
      push Not at hlt
      have h1 := himp n ω (θHat n ω) hlt
      have h2 := hmax n ω (mkParam (-paramGamma (θHat n ω)) (-paramBeta (θHat n ω)))
      linarith
    exact ⟨hdist, hfrom hdist⟩

/-- **Refutation of Theorem 1 Even After Sign, Rate, and Asymptotic-C3
Repairs**: even after repairing the penalty sign (`-`), adding the vanishing normalized rate **C5**
(`VanishingNormalizedPenalty`, with $\lambda_{\beta,n} = \sqrt{n+1} \to +\infty$ and
$\lambda_{\gamma,n} = 2\sqrt{n+1} \to +\infty$), and replacing the unconditionally false
finite-sample **C3** with `AsymptoticConditionC3` for both the expected Fisher matrix and negative
Hessian, all standing hypotheses (`p = q = 2`, $\theta_0 = ((0, 1), (0, 2)) \neq 0$, intercept
entries $X_{i1} = Z_{i1} = 1$, `ConditionC1`, `ConditionC2` on $[-3, 3]^4$,
`AsymptoticConditionC3`, and `VanishingNormalizedPenalty`) hold jointly for LASSO, Ridge, and
block-separable Elastic-Net ($0 \le \alpha \le 1$), compact-box and global penalized MLEs exist for
all $n, \omega$, yet **every** compact-box or global maximizer sequence satisfies
$1/5 \le \mathrm{dist}(\hat{\theta}_n(\omega), \theta_0)$ for every $n$ and every $\omega$,
refuting almost-sure consistency. -/
theorem not_theorem1_if_direction_under_c1_c2_c5_asymptoticC3 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : ℕ → Ω → ObsTuple 2 2) (B : Set (Fin 2 → ℝ)) (G : Set (Fin 2 → ℝ))
      (θ₀ : ParamSpace 2 2) (lamβ lamγ : ℕ → ℝ),
      θ₀ ≠ 0 ∧
      (∀ ω, (W 0 ω).2.1 0 = 1 ∧ (W 0 ω).2.2 0 = 1) ∧
      (Pairwise fun i j ↦ IndepFun (W i) (W j) μ) ∧
      (∀ k, IdentDistrib (W k) (W 0) μ μ) ∧
      IsZIBerObservationLaw μ (W 0) θ₀ ∧
      ConditionC1 μ (W 0) ∧
      ConditionC2 B G θ₀ ∧
      AsymptoticConditionC3 μ W θ₀ ∧
      (∀ n, 0 < lamβ n ∧ lamβ n < lamγ n) ∧
      Tendsto lamβ atTop atTop ∧
      Tendsto lamγ atTop atTop ∧
      VanishingNormalizedPenalty (paramBox B G) (fun n ↦ lassoPenalty (lamβ n) (lamγ n)) ∧
      VanishingNormalizedPenalty (paramBox B G) (fun n ↦ ridgePenalty (lamβ n) (lamγ n)) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, VanishingNormalizedPenalty (paramBox B G)
        (fun n ↦ sepElasticNetPenalty α (lamβ n) (lamγ n))) ∧
      (∀ n ω, ∃ θStar ∈ paramBox B G, IsEmpiricalMaximizerOn (paramBox B G)
        (fun θ ↦ lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
          (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ)) θStar) ∧
      (∀ (θHat : ℕ → Ω → ParamSpace 2 2),
        (∀ n ω, IsEmpiricalMaximizerOn (paramBox B G)
          (fun θ ↦ lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
            (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ)) (θHat n ω)) →
        (∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀) ∧
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀))) ∧
      (∀ (θHat : ℕ → Ω → ParamSpace 2 2),
        (∀ n ω θ,
          lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
            (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ) ≤
          lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
            (lamβ n) (lamγ n) (paramBeta (θHat n ω)) (paramGamma (θHat n ω))) →
        (∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀) ∧
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀))) ∧
      (∀ n ω, ∃ θStar ∈ paramBox B G, IsEmpiricalMaximizerOn (paramBox B G)
        (fun θ ↦ ridgeLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
          (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ)) θStar) ∧
      (∀ (θHat : ℕ → Ω → ParamSpace 2 2),
        (∀ n ω, IsEmpiricalMaximizerOn (paramBox B G)
          (fun θ ↦ ridgeLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
            (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ)) (θHat n ω)) →
        (∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀) ∧
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀))) ∧
      (∀ (θHat : ℕ → Ω → ParamSpace 2 2),
        (∀ n ω θ,
          ridgeLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
            (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ) ≤
          ridgeLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
            (lamβ n) (lamγ n) (paramBeta (θHat n ω)) (paramGamma (θHat n ω))) →
        (∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀) ∧
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀))) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (θHat : ℕ → Ω → ParamSpace 2 2),
        (∀ n ω, IsEmpiricalMaximizerOn (paramBox B G)
          (fun θ ↦ sepElasticNetLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
            α (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ)) (θHat n ω)) →
        (∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀) ∧
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀))) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ (θHat : ℕ → Ω → ParamSpace 2 2),
        (∀ n ω θ,
          sepElasticNetLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
            α (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ) ≤
          sepElasticNetLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
            α (lamβ n) (lamγ n) (paramBeta (θHat n ω)) (paramGamma (θHat n ω))) →
        (∀ n ω, 1 / 5 ≤ dist (θHat n ω) θ₀) ∧
        ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀))) := by
  let Cov := Fin 4
  let xMap : Cov → Fin 2 → ℝ := ![![1, -2], ![1, -1], ![1, 0], ![1, 1]]
  let θ₀ : ParamSpace 2 2 := mkParam ![0, 1] ![0, 2]
  let μ₀ : Measure (Cov × Bool) := (ziberFiniteJointPMF θ₀ xMap xMap).toMeasure
  let Ω := ℕ → Cov × Bool
  let μ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let obsOf : Cov × Bool → ObsTuple 2 2 := fun u ↦ (if u.2 then (1 : ℝ) else 0, xMap u.1, xMap u.1)
  let W : ℕ → Ω → ObsTuple 2 2 := fun k ω ↦ obsOf (ω k)
  let B : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-3 : ℝ) 3
  let lamβ : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) + 1)
  let lamγ : ℕ → ℝ := fun n ↦ 2 * Real.sqrt ((n : ℝ) + 1)
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg paramBeta h) 1
    simp [θ₀] at this
  have hint1 : ∀ ω, (W 0 ω).2.1 0 = 1 ∧ (W 0 ω).2.2 0 = 1 := fun ω ↦ by
    dsimp only [W, obsOf, xMap]
    generalize (ω 0).1 = c
    fin_cases c <;> exact ⟨rfl, rfl⟩
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hΘ_comp : IsCompact (paramBox B B) := isCompact_paramBox hB_comp hB_comp
  have hC2 : ConditionC2 B B θ₀ := by
    rw [conditionC2_iff]
    refine ⟨hB_comp, hB_comp, ?_, ?_⟩
    · rw [interior_pi_set Set.finite_univ]
      intro i _; rw [interior_Icc]; simp only [θ₀, paramBeta_mkParam, Set.mem_Ioo]
      fin_cases i <;> norm_num
    · rw [interior_pi_set Set.finite_univ]
      intro j _; rw [interior_Icc]; simp only [θ₀, paramGamma_mkParam, Set.mem_Ioo]
      fin_cases j <;> norm_num
  have hindep : Pairwise fun i j ↦ IndepFun (W i) (W j) μ := fun i j hij ↦
    (iIndepFun_infinitePi (X := fun (_ : ℕ) ↦ obsOf) (fun _ ↦ measurable_of_finite _)).indepFun hij
  have hident : ∀ k, IdentDistrib (W k) (W 0) μ μ := fun k ↦ by
    have hm : Measurable obsOf := measurable_of_finite _
    refine ⟨hm.comp (measurable_pi_apply k) |>.aemeasurable,
      hm.comp (measurable_pi_apply 0) |>.aemeasurable, ?_⟩
    change Measure.map (obsOf ∘ fun ω : Ω ↦ ω k) μ = Measure.map (obsOf ∘ fun ω : Ω ↦ ω 0) μ
    rw [← Measure.map_map hm (measurable_pi_apply k),
      ← Measure.map_map hm (measurable_pi_apply 0), Measure.infinitePi_map_eval,
      Measure.infinitePi_map_eval]
  have hW0 : IsZIBerObservationLaw μ (W 0) θ₀ := by
    have hlaw0 := ziberFiniteJointPMF_law θ₀ xMap xMap
    have hmap : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
    refine isZIBerObservationLaw_iff.mpr
      ⟨(measurable_of_finite obsOf).comp (measurable_pi_apply 0), fun f hf ↦ ?_⟩
    have h1 := lintegral_map (hf.comp (measurable_of_finite obsOf)) (measurable_pi_apply 0) (μ := μ)
    rw [hmap] at h1
    have h2 := lintegral_map (μ := μ) (f := fun u : Cov × Bool ↦
      ENNReal.ofReal (1 - ziberEventProb θ₀ (obsOf u).2.1 (obsOf u).2.2) *
        f (0, (obsOf u).2.1, (obsOf u).2.2) +
      ENNReal.ofReal (ziberEventProb θ₀ (obsOf u).2.1 (obsOf u).2.2) *
        f (1, (obsOf u).2.1, (obsOf u).2.2))
      (g := fun ω : Ω ↦ ω 0) (measurable_of_finite _) (measurable_pi_apply 0)
    rw [hmap] at h2
    simpa [W, obsOf, Function.comp_def] using
      h1.symm.trans (((isZIBerObservationLaw_iff.mp hlaw0).2 f hf).trans h2)
  have hbdd : ∀ᵐ ω ∂μ, (∀ i, |(W 0 ω).2.1 i| ≤ 2) ∧ (∀ j, |(W 0 ω).2.2 j| ≤ 2) :=
    Filter.Eventually.of_forall fun ω ↦ by
      rcases h0 : ω 0 with ⟨c, _⟩
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases c <;> fin_cases i <;> norm_num [W, obsOf, xMap, h0]
      · fin_cases c <;> fin_cases j <;> norm_num [W, obsOf, xMap, h0]
  have hC1 : ConditionC1 μ (W 0) := by
    rw [conditionC1_iff]
    have hC1_bdd : ∃ (F : Set (Fin 2 → ℝ)) (Gcov : Set (Fin 2 → ℝ)),
        IsCompact F ∧ IsCompact Gcov ∧ ∀ᵐ ω ∂μ, (W 0 ω).2.1 ∈ F ∧ (W 0 ω).2.2 ∈ Gcov := by
      refine ⟨Set.pi Set.univ fun _ ↦ Set.Icc (-2) 2, Set.pi Set.univ fun _ ↦ Set.Icc (-2) 2,
        isCompact_univ_pi fun _ ↦ isCompact_Icc, isCompact_univ_pi fun _ ↦ isCompact_Icc, ?_⟩
      filter_upwards [hbdd] with ω ⟨hx, hz⟩
      exact ⟨fun i _ ↦ abs_le.mp (hx i), fun j _ ↦ abs_le.mp (hz j)⟩
    have hvar : 0 < variance (fun ω ↦ (W 0 ω).2.1 1) μ := by
      have hmap_eval : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
      have hmean : ∫ ω, (W 0 ω).2.1 1 ∂μ = -1 / 2 := by
        have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
          (measurable_pi_apply 0).aemeasurable
          (measurable_of_finite (fun u : Cov × Bool ↦ (obsOf u).2.1 1)).aestronglyMeasurable
        rw [hmap_eval] at hmap
        change ∫ ω, (obsOf (ω 0)).2.1 1 ∂μ = -1 / 2
        rw [← hmap]
        dsimp only [μ₀, obsOf]
        rw [integral_ziberFiniteJointPMF_fst_ref θ₀ xMap xMap (fun c ↦ xMap c 1)]
        simp [xMap, Cov, Fin.sum_univ_four]; norm_num
      have hm1 : AEMeasurable (fun ω : Ω ↦ (W 0 ω).2.1 1) μ :=
        ((measurable_of_finite (fun u : Cov × Bool ↦ (obsOf u).2.1 1)).comp
          (measurable_pi_apply 0)).aemeasurable
      rw [ProbabilityTheory.variance_eq_integral hm1, hmean]
      have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
        (measurable_pi_apply 0).aemeasurable
        (measurable_of_finite
          (fun u : Cov × Bool ↦ ((obsOf u).2.1 1 - (-1 / 2)) ^ 2)).aestronglyMeasurable
      rw [hmap_eval] at hmap
      change 0 < ∫ ω, ((obsOf (ω 0)).2.1 1 - (-1 / 2)) ^ 2 ∂μ
      rw [← hmap]
      dsimp only [μ₀, obsOf]
      rw [integral_ziberFiniteJointPMF_fst_ref θ₀ xMap xMap (fun c ↦ (xMap c 1 - (-1 / 2)) ^ 2)]
      simp [xMap, Cov, Fin.sum_univ_four]; norm_num
    have hfull : ∀ a : Fin 2 → ℝ, (∀ᵐ ω ∂μ, a ⬝ᵥ (W 0 ω).2.1 = 0) → a = 0 := by
      intro a ha
      have hpos_atom : ∀ c : Cov, μ {ω : Ω | (W 0 ω).2.1 = xMap c} ≠ 0 := by
        intro c
        have hmap : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
        have hmeas : MeasurableSet {u : Cov × Bool | xMap u.1 = xMap c} :=
          measurableSet_eq_fun (measurable_of_finite _) measurable_const
        have heq_m := Measure.map_apply (measurable_pi_apply 0) hmeas (μ := μ)
        rw [hmap] at heq_m
        have hsub : {u : Cov × Bool | (xMap u.1, xMap u.1) = (xMap c, xMap c)} ⊆
            {u : Cov × Bool | xMap u.1 = xMap c} := fun _ h ↦ (Prod.ext_iff.mp h).1
        intro h0
        change μ ((fun f : Ω ↦ f 0) ⁻¹' {u | xMap u.1 = xMap c}) = 0 at h0
        rw [← heq_m] at h0
        exact ziberFiniteJointPMF_atom_pos θ₀ xMap xMap c (measure_mono_null hsub h0)
      have ha2 : a ⬝ᵥ xMap 2 = 0 := by
        by_contra hne
        exact hpos_atom 2 (measure_mono_null (fun ω hω ↦ by
          change a ⬝ᵥ (W 0 ω).2.1 ≠ 0; rw [hω]; exact hne) (ae_iff.mp ha))
      have ha3 : a ⬝ᵥ xMap 3 = 0 := by
        by_contra hne
        exact hpos_atom 3 (measure_mono_null (fun ω hω ↦ by
          change a ⬝ᵥ (W 0 ω).2.1 ≠ 0; rw [hω]; exact hne) (ae_iff.mp ha))
      simp only [xMap, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at ha2 ha3
      ext i; fin_cases i <;> simp <;> linarith
    refine ⟨hC1_bdd,
      fun j hj ↦ by fin_cases j <;> [simp at hj; exact hvar],
      fun k hk ↦ by
        fin_cases k
        · simp at hk
        · simpa [W, obsOf] using hvar,
      hfull, fun b hb ↦ hfull b (by simpa [W, obsOf] using hb)⟩
  let popFisher : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun r s ↦
    ∫ ω, expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W 0 ω))
      (paramBeta θ₀) (paramGamma θ₀) r s ∂μ
  have hpop_herm : popFisher.IsHermitian := by
    ext r s
    dsimp only [popFisher]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsymm := congrFun (congrFun (expectedFisherMatrix_isHermitian
      (fun _ : Fin 1 ↦ tupleToObs (W 0 ω)) (paramBeta θ₀) (paramGamma θ₀)).eq r) s
    simpa [Matrix.conjTranspose_apply] using hsymm
  have hpop_quad_pos : ∀ v : Fin 2 ⊕ Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (popFisher *ᵥ v) := by
    intro v hv_ne
    let v1 : Fin 2 → ℝ := fun i ↦ v (Sum.inl i)
    let v2 : Fin 2 → ℝ := fun j ↦ v (Sum.inr j)
    have hv_elim : v = Sum.elim v1 v2 := by
      ext idx; rcases idx with i | j <;> rfl
    have hpop_μ₀ : ∀ r s, popFisher r s = ∫ u : Cov × Bool,
        expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (obsOf u))
          (paramBeta θ₀) (paramGamma θ₀) r s ∂μ₀ := fun r s ↦ by
      have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
        (measurable_pi_apply 0).aemeasurable
        (measurable_of_finite (fun u : Cov × Bool ↦
          expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (obsOf u))
            (paramBeta θ₀) (paramGamma θ₀) r s)).aestronglyMeasurable
      rw [Measure.infinitePi_map_eval] at hmap
      exact hmap.symm
    let qTerm : Cov → ℝ := fun c ↦
      (v1 ⬝ᵥ xMap c) * expectedFisherD1 (paramBeta θ₀ ⬝ᵥ xMap c)
          (paramGamma θ₀ ⬝ᵥ xMap c) * (v1 ⬝ᵥ xMap c) +
        2 * (v1 ⬝ᵥ xMap c) * expectedFisherD0 (paramBeta θ₀ ⬝ᵥ xMap c)
          (paramGamma θ₀ ⬝ᵥ xMap c) * (v2 ⬝ᵥ xMap c) +
        (v2 ⬝ᵥ xMap c) * expectedFisherD2 (paramBeta θ₀ ⬝ᵥ xMap c)
          (paramGamma θ₀ ⬝ᵥ xMap c) * (v2 ⬝ᵥ xMap c)
    have hquad_eq : v ⬝ᵥ (popFisher *ᵥ v) = ∑ c : Cov, (4 : ℝ)⁻¹ * qTerm c := by
      have hstep : v ⬝ᵥ (popFisher *ᵥ v) = ∫ u : Cov × Bool,
          v ⬝ᵥ (expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (obsOf u))
            (paramBeta θ₀) (paramGamma θ₀) *ᵥ v) ∂μ₀ := by
        rw [integral_fintype Integrable.of_finite]
        simp only [dotProduct, Matrix.mulVec, hpop_μ₀, integral_fintype Integrable.of_finite,
          smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun s _ ↦ by ring
      have hstep' : v ⬝ᵥ (popFisher *ᵥ v) = ∫ u : Cov × Bool, qTerm u.1 ∂μ₀ := by
        rw [hstep]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [hv_elim, dotProduct_expectedFisherMatrix_mulVec]
        simp [tupleToObs_def, obsOf, qTerm]
      rw [hstep', integral_ziberFiniteJointPMF_fst_ref]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hcard : ((Fintype.card Cov : ℝ))⁻¹ = (4 : ℝ)⁻¹ := by dsimp [Cov]; norm_num
      rw [hcard]
    have hq_nn : ∀ c : Cov, 0 ≤ (4 : ℝ)⁻¹ * qTerm c := fun c ↦
      mul_nonneg (by positivity) (expectedFisherQuad_nonneg _ _ _ _)
    rw [hquad_eq]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ hq_nn c) fun hzero ↦ hv_ne ?_
    have hall : ∀ c : Cov,
        (1 - Real.sigmoid (paramBeta θ₀ ⬝ᵥ xMap c)) * (v1 ⬝ᵥ xMap c) =
          Real.sigmoid (paramGamma θ₀ ⬝ᵥ xMap c) * (v2 ⬝ᵥ xMap c) := by
      intro c
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ ↦ hq_nn c')).mp hzero.symm
        c (Finset.mem_univ c)
      have hqc : qTerm c = 0 := (mul_eq_zero.mp hterm).resolve_left (by norm_num)
      exact (expectedFisherQuad_eq_zero_iff _ _ _ _).mp hqc
    have hc0 := hall 0
    have hc1 := hall 1
    have hc2 := hall 2
    have hc3 := hall 3
    simp only [θ₀, xMap, paramBeta_mkParam, paramGamma_mkParam, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero, zero_add,
      one_mul] at hc0 hc1 hc2 hc3
    set e : ℝ := Real.exp 1
    have he_gt2 : 2 < e := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have he_pos : 0 < e := Real.exp_pos 1
    have he2 : Real.exp (2 : ℝ) = e ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
    have he4 : Real.exp (4 : ℝ) = e ^ 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add, he2]; ring
    have hem1 : Real.exp (-1 : ℝ) = e⁻¹ := Real.exp_neg 1
    have hem2 : Real.exp (-2 : ℝ) = (e ^ 2)⁻¹ := by
      rw [Real.exp_neg, he2]
    have hem4 : Real.exp (-4 : ℝ) = (e ^ 4)⁻¹ := by
      rw [Real.exp_neg, he4]
    have h1pe : 0 < 1 + e := by linarith
    have h1pe2 : 0 < 1 + e ^ 2 := by positivity
    have h1pe4 : 0 < 1 + e ^ 4 := by positivity
    have hsig0 : Real.sigmoid 0 = 1 / 2 := by
      rw [sigmoid_eq_exp_div, Real.exp_zero]; norm_num
    have h1_sig1 : 1 - Real.sigmoid 1 = (1 + e)⁻¹ := by
      rw [sigmoid_eq_exp_div]; field_simp [h1pe.ne']; ring
    have h1_sigm1 : 1 - Real.sigmoid (-1) = e / (1 + e) := by
      rw [sigmoid_eq_exp_div, hem1]; field_simp [he_pos.ne', h1pe.ne']; ring
    have h1_sigm2 : 1 - Real.sigmoid (-2) = e ^ 2 / (1 + e ^ 2) := by
      rw [sigmoid_eq_exp_div, hem2]; field_simp [he_pos.ne', h1pe2.ne']; ring
    have hsig2 : Real.sigmoid 2 = e ^ 2 / (1 + e ^ 2) := by
      rw [sigmoid_eq_exp_div, he2, add_comm]
    have hsigm2 : Real.sigmoid (-2) = (1 + e ^ 2)⁻¹ := by
      rw [sigmoid_eq_exp_div, hem2]; field_simp [he_pos.ne', h1pe2.ne']; ring
    have hsigm4 : Real.sigmoid (-4) = (1 + e ^ 4)⁻¹ := by
      rw [sigmoid_eq_exp_div, hem4]; field_simp [he_pos.ne', h1pe4.ne']; ring
    rw [show (2 : ℝ) * (-2) = -4 by norm_num, h1_sigm2, hsigm4] at hc0
    rw [show (2 : ℝ) * (-1) = -2 by norm_num, h1_sigm1, hsigm2] at hc1
    rw [hsig0] at hc2
    rw [h1_sig1, hsig2] at hc3
    have hb0 : v2 0 = v1 0 := by linarith
    have heq_p1 : (1 + e ^ 2) * (v1 0 + v1 1) = (1 + e) * e ^ 2 * (v1 0 + v2 1) := by
      rw [hb0] at hc3
      have hm := congrArg (fun t ↦ (1 + e) * (1 + e ^ 2) * t) hc3
      field_simp [h1pe.ne', h1pe2.ne'] at hm
      linarith
    have heq_m1 : e * (1 + e ^ 2) * (v1 0 - v1 1) = (1 + e) * (v1 0 - v2 1) := by
      rw [hb0] at hc1
      have hm := congrArg (fun t ↦ (1 + e) * (1 + e ^ 2) * t) hc1
      field_simp [h1pe.ne', h1pe2.ne'] at hm
      linarith
    have heq_m2 : e ^ 2 * (1 + e ^ 4) * (v1 0 + v1 1 * (-2)) =
        (1 + e ^ 2) * (v1 0 + v2 1 * (-2)) := by
      rw [hb0] at hc0
      have hm := congrArg (fun t ↦ (1 + e ^ 2) * (1 + e ^ 4) * t) hc0
      field_simp [h1pe2.ne', h1pe4.ne'] at hm
      linarith
    have hrel_a1 : (1 + e ^ 2) * (1 - e ^ 3) * v1 1 = (e ^ 2 - 1) * (1 - e ^ 3) * v1 0 := by
      linear_combination heq_p1 + e ^ 2 * heq_m1
    have h1me3_ne : 1 - e ^ 3 ≠ 0 := by
      have : (8 : ℝ) < e ^ 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ < e ^ 3 := pow_lt_pow_left₀ he_gt2 (by norm_num) (by norm_num)
      linarith only [this]
    have ha1_rel : (1 + e ^ 2) * v1 1 = (e ^ 2 - 1) * v1 0 :=
      mul_right_cancel₀ h1me3_ne (by linarith)
    have hrel_b1 : (1 + e) * e ^ 2 * (1 + e ^ 2) * v2 1 =
        (1 - e) * e ^ 2 * (1 + e ^ 2) * v1 0 := by
      linear_combination (1 + e ^ 2) * (-heq_p1) + (1 + e ^ 2) * ha1_rel
    have hb1_rel : (1 + e) * v2 1 = (1 - e) * v1 0 :=
      mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 he_pos.ne') h1pe2.ne') (by linarith)
    have ha0_eq_eq :
        ((1 + e ^ 2) ^ 2 * (3 * e - 1) - e ^ 2 * (1 + e ^ 4) * (1 + e) * (3 - e ^ 2)) * v1 0 =
          0 := by
      linear_combination -(1 + e ^ 2) * (1 + e) * heq_m2 -
        2 * e ^ 2 * (1 + e ^ 4) * (1 + e) * ha1_rel + 2 * (1 + e ^ 2) ^ 2 * hb1_rel
    have hcoeff_pos : 0 <
        (1 + e ^ 2) ^ 2 * (3 * e - 1) - e ^ 2 * (1 + e ^ 4) * (1 + e) * (3 - e ^ 2) := by
      have he2_gt4 : (4 : ℝ) < e ^ 2 := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ < e ^ 2 := pow_lt_pow_left₀ he_gt2 (by norm_num) (by norm_num)
      have h3e : 0 < 3 * e - 1 := by linarith only [he_gt2]
      have h3e2 : 0 < e ^ 2 - 3 := by linarith only [he2_gt4]
      have hp1 : 0 < (1 + e ^ 2) ^ 2 * (3 * e - 1) := by positivity
      have hp2 : 0 < e ^ 2 * (1 + e ^ 4) * (1 + e) * (e ^ 2 - 3) := by positivity
      linarith only [hp1, hp2]
    have ha0_zero : v1 0 = 0 := (mul_eq_zero.mp ha0_eq_eq).resolve_left hcoeff_pos.ne'
    have ha1_zero : v1 1 = 0 := by
      rw [ha0_zero, mul_zero] at ha1_rel
      exact (mul_eq_zero.mp ha1_rel).resolve_left h1pe2.ne'
    have hb1_zero : v2 1 = 0 := by
      rw [ha0_zero, mul_zero] at hb1_rel
      exact (mul_eq_zero.mp hb1_rel).resolve_left h1pe.ne'
    ext idx
    simp only [Pi.zero_apply]
    rcases idx with i | j
    · fin_cases i <;> [exact ha0_zero; exact ha1_zero]
    · fin_cases j <;> [exact hb0.trans ha0_zero; exact hb1_zero]
  have hpop_pos : 0 < hpop_herm.minEigenvalue := by
    obtain ⟨idx, hidx⟩ := hpop_herm.isLeast_range_eigenvalues_minEigenvalue.1
    let v : Fin 2 ⊕ Fin 2 → ℝ := ⇑(hpop_herm.eigenvectorBasis idx)
    have hvv : v ⬝ᵥ v = 1 := by
      have hsq : ‖hpop_herm.eigenvectorBasis idx‖ ^ 2 = 1 := by
        rw [hpop_herm.eigenvectorBasis.orthonormal.1 idx, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [v, dotProduct, sq] using hsq
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hvv
    have hquad_eig : v ⬝ᵥ (popFisher *ᵥ v) = hpop_herm.minEigenvalue := by
      have hv_eig : popFisher *ᵥ v = hpop_herm.eigenvalues idx • v := by
        simpa [v] using hpop_herm.mulVec_eigenvectorBasis idx
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one, hidx]
    exact hquad_eig ▸ hpop_quad_pos v hv_ne
  have hC3 : AsymptoticConditionC3 μ W θ₀ :=
    asymptoticConditionC3_of_popFisher_posDef 2 θ₀ hindep hident hW0 hbdd
      popFisher hpop_herm (fun _ _ ↦ rfl) hpop_pos
  have hlam_ord : ∀ n, 0 < lamβ n ∧ lamβ n < lamγ n := fun n ↦ by
    have hpos : 0 < lamβ n := Real.sqrt_pos.mpr (by positivity)
    exact ⟨hpos, by dsimp [lamγ]; linarith⟩
  have hlamβ_top : Tendsto lamβ atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlamγ_top : Tendsto lamγ atTop atTop :=
    hlamβ_top.const_mul_atTop (by norm_num)
  have hdivβ : Tendsto (fun n : ℕ ↦ lamβ n / (n : ℝ)) atTop (𝓝 0) :=
    sqrt_succ_div_natCast_tendsto_zero
  have hdivγ : Tendsto (fun n : ℕ ↦ lamγ n / (n : ℝ)) atTop (𝓝 0) := by
    simpa [lamγ, mul_div_assoc] using hdivβ.const_mul 2
  have hC5_lasso : VanishingNormalizedPenalty (paramBox B B)
      (fun n ↦ lassoPenalty (lamβ n) (lamγ n)) :=
    vanishingNormalizedPenalty_lasso hΘ_comp (fun n ↦ (hlam_ord n).1.le)
      (fun n ↦ (hlam_ord n).1.le.trans (hlam_ord n).2.le) hdivβ hdivγ
  have hC5_ridge : VanishingNormalizedPenalty (paramBox B B)
      (fun n ↦ ridgePenalty (lamβ n) (lamγ n)) :=
    vanishingNormalizedPenalty_ridge hΘ_comp (fun n ↦ (hlam_ord n).1.le)
      (fun n ↦ (hlam_ord n).1.le.trans (hlam_ord n).2.le) hdivβ hdivγ
  have hC5_sep : ∀ α ∈ Set.Icc (0 : ℝ) 1, VanishingNormalizedPenalty (paramBox B B)
      (fun n ↦ sepElasticNetPenalty α (lamβ n) (lamγ n)) := fun α hα ↦
    vanishingNormalizedPenalty_sepElasticNet hΘ_comp hα.1 hα.2
      (fun n ↦ (hlam_ord n).1.le) (fun n ↦ (hlam_ord n).1.le.trans (hlam_ord n).2.le) hdivβ hdivγ
  have hbin_sample : ∀ n ω (k : Fin n),
      (tupleToObs (W k ω)).y = 0 ∨ (tupleToObs (W k ω)).y = 1 := fun n ω k ↦ by
    rcases (ω k).2 with _ | _ <;> simp [tupleToObs_def, W, obsOf]
  have hxz_sample : ∀ n ω (k : Fin n), (tupleToObs (W k ω)).x = (tupleToObs (W k ω)).z :=
    fun _ _ _ ↦ by simp [tupleToObs_def, W, obsOf]
  have hex_lasso : ∀ n ω, ∃ θStar ∈ paramBox B B, IsEmpiricalMaximizerOn (paramBox B B)
      (fun θ ↦ lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ)) θStar := fun n ω ↦ by
    obtain ⟨θStar, hmem, hmax⟩ := exists_lassoMLE_on_compact
      (fun k : Fin n ↦ tupleToObs (W k ω)) (lamβ n) (lamγ n)
      hΘ_comp ⟨θ₀, interior_subset (mem_interior_paramBox_of_conditionC2 hC2)⟩
    exact ⟨θStar, hmem, hmem, fun θ hθ ↦ hmax hθ⟩
  have hex_ridge : ∀ n ω, ∃ θStar ∈ paramBox B B, IsEmpiricalMaximizerOn (paramBox B B)
      (fun θ ↦ ridgeLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ)) θStar := fun n ω ↦ by
    obtain ⟨θStar, hmem, hmax⟩ := exists_ridgeMLE_on_compact
      (fun k : Fin n ↦ tupleToObs (W k ω)) (lamβ n) (lamγ n)
      hΘ_comp ⟨θ₀, interior_subset (mem_interior_paramBox_of_conditionC2 hC2)⟩
    exact ⟨θStar, hmem, hmem, fun θ hθ ↦ hmax hθ⟩
  have himp_lasso : ∀ n ω θ, dist θ θ₀ < 1 / 5 →
      lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ) <
      lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (lamβ n) (lamγ n) (paramBeta (mkParam (-paramGamma θ) (-paramBeta θ)))
        (paramGamma (mkParam (-paramGamma θ) (-paramBeta θ))) := fun n ω θ hball ↦ by
    simp only [penalizedLogLikelihood_def, paramBeta_mkParam, paramGamma_mkParam]
    rw [logLikelihood_neg_swap_of_eq _ (hbin_sample n ω) (hxz_sample n ω)]
    linarith [lassoPenalty_swap_lt_of_ball (hlam_ord n).2 hball]
  have himp_ridge : ∀ n ω θ, dist θ θ₀ < 1 / 5 →
      ridgeLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ) <
      ridgeLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (lamβ n) (lamγ n) (paramBeta (mkParam (-paramGamma θ) (-paramBeta θ)))
        (paramGamma (mkParam (-paramGamma θ) (-paramBeta θ))) := fun n ω θ hball ↦ by
    simp only [penalizedLogLikelihood_def, paramBeta_mkParam, paramGamma_mkParam]
    rw [logLikelihood_neg_swap_of_eq _ (hbin_sample n ω) (hxz_sample n ω)]
    linarith [ridgePenalty_swap_lt_of_ball (hlam_ord n).2 hball]
  have himp_sep : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ n ω θ, dist θ θ₀ < 1 / 5 →
      sepElasticNetLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        α (lamβ n) (lamγ n) (paramBeta θ) (paramGamma θ) <
      sepElasticNetLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        α (lamβ n) (lamγ n) (paramBeta (mkParam (-paramGamma θ) (-paramBeta θ)))
        (paramGamma (mkParam (-paramGamma θ) (-paramBeta θ))) := fun α hα n ω θ hball ↦ by
    simp only [penalizedLogLikelihood_def, paramBeta_mkParam, paramGamma_mkParam]
    rw [logLikelihood_neg_swap_of_eq _ (hbin_sample n ω) (hxz_sample n ω)]
    linarith [sepElasticNetPenalty_swap_lt_of_ball hα.1 hα.2 (hlam_ord n).2 hball]
  refine ⟨Ω, inferInstance, μ, inferInstance, W, B, B, θ₀, lamβ, lamγ,
    hθ₀_ne, hint1, hindep, hident, hW0, hC1, hC2, hC3, hlam_ord, hlamβ_top, hlamγ_top,
    hC5_lasso, hC5_ridge, hC5_sep, hex_lasso,
    fun θHat ↦ (inconsistent_of_swap_strict_improvement rfl himp_lasso θHat).1,
    fun θHat ↦ (inconsistent_of_swap_strict_improvement rfl himp_lasso θHat).2,
    hex_ridge,
    fun θHat ↦ (inconsistent_of_swap_strict_improvement rfl himp_ridge θHat).1,
    fun θHat ↦ (inconsistent_of_swap_strict_improvement rfl himp_ridge θHat).2,
    fun α hα θHat ↦ (inconsistent_of_swap_strict_improvement rfl (himp_sep α hα) θHat).1,
    fun α hα θHat ↦ (inconsistent_of_swap_strict_improvement rfl (himp_sep α hα) θHat).2⟩

end Papers.arxiv_2502_16574
