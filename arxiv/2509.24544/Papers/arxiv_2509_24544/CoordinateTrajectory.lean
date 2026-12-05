module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24544.Concentration
public import Papers.arxiv_2509_24544.GradientFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Static Network Estimates and Coordinate Perturbation Inequalities

Deterministic coordinatewise trajectory estimates and polynomial-in-time linearization bounds for
nonlinear and linearized shallow-network gradient flows in `arXiv:2509.24544v1`, proved under
standard Lean axioms without spectral-gap or initialization-event restrictions:

1. **Test-to-dataset distance, broadcast residual vector, and static network/Jacobian bounds**:
   `datasetMaxDist`, `testTrainDiffVec`, outer-weight-only output and residual bounds, input-space
   Lipschitz estimates for `shallowNet` and `shallowNetGrad`, dataset Jacobian Frobenius bounds,
   and empirical NTK perturbation via `anchoredDatasetJacLip`.
2. **Coordinatewise and norm trajectory perturbations (`paramFlow` and `linParamFlow`)**:
   exact antiderivative `integral_scalarIt_mul_exp_neg`, positivity and linear-in-time bounds on
   `scalarIt`, exponential residual decay under uniform spectral lower bounds along `[0, t]`, and
   two-sided/one-sided coordinatewise and Euclidean/Frobenius norm bounds for both flows.
3. **Polynomial-in-time bounds and outer-weight-only bad-event estimates**:
   polynomial-in-time bounds on test-vs-train discrepancies and nonlinear-vs-linearized training
   trajectories (`poly_norm_testTrainDiff_paramFlow_sq_le`,
   `poly_norm_testTrainDiff_linParamFlow_sq_le`,
   `poly_norm_paramFlow_sub_linParamFlow_vec_sq_le`, `polynomial_time_bounds`), together with
   `innerWeights θ₀`-independent pointwise bad-event bounds
   (`badEvent_abs_shallowNet_sub_linearizedNet_sq_le`,
   `badEvent_abs_shallowNet_sub_linearizedNet_sq_le_one_add_pow_eight`).

## Source correspondence & errata

- `versione_finale.tex` (`arXiv:2509.24544v1`):
  - Notation `‖x - 𝒳‖` (line 2325): `datasetMaxDist`, `testTrainDiffVec`.
  - Lemma B.12 (`\label{lem:gronwallbeta}`, lines 1588–1601, proof lines 2334–2369) & Remark B.13:
    `integral_scalarIt_mul_exp_neg`, `norm_shallowNetVec_paramFlow_sub_le_exp_mul`,
    `abs_outerWeights_paramFlow_sub_le`, `outerWeights_paramFlow_apply_le`,
    `abs_innerWeights_paramFlow_sub_le`, `innerWeights_paramFlow_apply_le`,
    `abs_outerWeights_linParamFlow_sub_le`, `outerWeights_linParamFlow_apply_le`,
    `abs_innerWeights_linParamFlow_sub_le_linear`, `abs_innerWeights_linParamFlow_sub_le`,
    `innerWeights_linParamFlow_apply_le`.
  - Theorem B.10 (`\label{thm:stime_polinomiali}`, lines 1552–1575, Appendix E lines 2616–2779) &
    Proposition 3.6 bad-event series input (`\label{quasi_main}`, lines 1814–1940):
    `poly_norm_testTrainDiff_paramFlow_sq_le`, `poly_norm_testTrainDiff_linParamFlow_sq_le`,
    `poly_norm_paramFlow_sub_linParamFlow_vec_sq_le`, `polynomial_time_bounds`,
    `badEvent_abs_shallowNet_sub_linearizedNet_sq_le`.
- Errata: (1) Lemma B.12 gains `\sqrt{n}` from Cauchy–Schwarz across `n` samples in outer-weight
  derivatives, carries `|(\theta_v^{(1)})_0|` for signed coordinates, and uses a uniform lower bound
  `\mu \le \lambda_{\min}(k_s)` on `[0, t]` (`\mu = 0` unconditionally). (2) Theorem B.10 uses
  `\|innerWeights θ₀\|^2 * \|outerWeights θ₀\|^2` for nonlinear input Lipschitz differences (plus
  `outerWeights θ₀`-only bounds used on `S^c`), removes the extra `1 / n_1^2` prefactor before
  `L(\mathcal{X})^2` when summing `n_1` outer coordinates, and retains `\mathfrak{s}(\theta_0)` and
  `t^2` factors in the trajectory-difference bound.
-/

public section

open Filter MeasureTheory Matrix Set Topology WithLp
open scoped Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_24544

/-! ### 1. Test-to-Dataset Distance, Broadcast Residual Vector, and Static Estimates -/

section StaticEstimates

variable {n₀ n₁ n : ℕ}

/-- Maximum Euclidean distance `max_{i} ‖x - 𝒳 i‖` from a test input `x` to the training inputs
`𝒳` (equal to `0` when `n = 0`). -/
noncomputable def datasetMaxDist (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) : ℝ :=
  sSup ({0} ∪ Set.range fun i : Fin n ↦ ‖x - 𝒳 i‖)

/-- Vector `(y_val - v₁, …, y_val - v_n) ∈ ℝ^n` comparing a scalar test prediction `y_val` against
a vector `v` of `n` training predictions. -/
def testTrainDiffVec (y_val : ℝ) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ y_val - v.ofLp i

theorem datasetMaxDist_def (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    datasetMaxDist x 𝒳 = sSup ({0} ∪ Set.range fun i : Fin n ↦ ‖x - 𝒳 i‖) := by rfl

theorem testTrainDiffVec_def (y_val : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    testTrainDiffVec y_val v = WithLp.toLp 2 fun i ↦ y_val - v.ofLp i := by rfl

@[simp] theorem testTrainDiffVec_ofLp_apply (y_val : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (testTrainDiffVec y_val v).ofLp i = y_val - v.ofLp i := by rfl

private lemma bddAbove_datasetMaxDist_set (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) :
    BddAbove ({0} ∪ Set.range fun i : Fin n ↦ ‖x - 𝒳 i‖) :=
  (Set.finite_singleton 0 |>.union (Set.finite_range _)).bddAbove

/-- When the training dataset is empty (`n = 0`), `datasetMaxDist x 𝒳 = 0`. -/
@[simp] theorem datasetMaxDist_zero (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin 0 → EuclideanSpace ℝ (Fin n₀)) : datasetMaxDist x 𝒳 = 0 := by
  simp [datasetMaxDist_def]

/-- Nonnegativity of `datasetMaxDist x 𝒳`. -/
theorem datasetMaxDist_nonneg (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) : 0 ≤ datasetMaxDist x 𝒳 :=
  le_csSup (bddAbove_datasetMaxDist_set x 𝒳) (Set.mem_union_left _ (Set.mem_singleton 0))

/-- Every training point `𝒳 i` lies within distance `datasetMaxDist x 𝒳` of `x`. -/
theorem norm_sub_le_datasetMaxDist (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (i : Fin n) :
    ‖x - 𝒳 i‖ ≤ datasetMaxDist x 𝒳 :=
  le_csSup (bddAbove_datasetMaxDist_set x 𝒳) (Set.mem_union_right _ ⟨i, rfl⟩)

/-- Characterization of upper bounds on `datasetMaxDist x 𝒳` for nonnegative `B`. -/
theorem datasetMaxDist_le_iff {x : EuclideanSpace ℝ (Fin n₀)}
    {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)} {B : ℝ} (hB : 0 ≤ B) :
    datasetMaxDist x 𝒳 ≤ B ↔ ∀ i : Fin n, ‖x - 𝒳 i‖ ≤ B := by
  refine ⟨fun h i ↦ (norm_sub_le_datasetMaxDist x 𝒳 i).trans h, fun h ↦ ?_⟩
  rw [datasetMaxDist_def]
  refine csSup_le ⟨0, Set.mem_union_left _ (Set.mem_singleton 0)⟩ ?_
  rintro _ (rfl | ⟨i, rfl⟩); exacts [hB, h i]

/-- Squared Euclidean norm of `testTrainDiffVec y_val v`. -/
theorem norm_testTrainDiffVec_sq (y_val : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖testTrainDiffVec y_val v‖ ^ 2 = ∑ i : Fin n, (y_val - v.ofLp i) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

/-- Pointwise squared difference bounded by `‖testTrainDiffVec y_val v‖ ^ 2`. -/
theorem sq_sub_le_norm_testTrainDiffVec_sq (y_val : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (y_val - v.ofLp i) ^ 2 ≤ ‖testTrainDiffVec y_val v‖ ^ 2 := by
  rw [norm_testTrainDiffVec_sq]
  exact Finset.single_le_sum (f := fun j : Fin n ↦ (y_val - v.ofLp j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

private lemma abs_sq_le_of_abs_le {x b : ℝ} (_hb : 0 ≤ b) (h : |x| ≤ b) : x ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma sq_add_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sum_mul_sq_le_sq_mul_sum {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ i : ι, a i * b i) ^ 2 ≤ (∑ i : ι, a i ^ 2) * ∑ i : ι, b i ^ 2 := by
  rw [← sq_abs]
  have habs : |∑ i : ι, a i * b i| ≤ ∑ i : ι, |a i| * |b i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : ι ↦ |a i|) (fun i : ι ↦ |b i|)
  refine (pow_le_pow_left₀ (abs_nonneg _) (habs.trans hcs) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp_rw [sq_abs]

private lemma sum_mul_sum_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) :
    ∑ i : ι, ∑ j : κ, a i * b j = (∑ i : ι, a i) * (∑ j : κ, b j) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma frobenius_sq_eq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, (M i j) ^ 2 := by
  have hnn : ‖M‖₊ ^ 2 = ∑ i : α, ∑ j : β, ‖M i j‖₊ ^ 2 := by
    rw [Matrix.frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.sq_sqrt]
    simp_rw [NNReal.rpow_two]
  simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_sum, Real.norm_eq_abs, sq_abs] using
    congrArg ((↑) : ℝ≥0 → ℝ) hnn

private lemma frobenius_norm_transpose {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ‖Mᵀ‖ = ‖M‖ :=
  le_antisymm
    (le_of_sq_le_sq (norm_nonneg _)
      (by rw [frobenius_sq_eq, frobenius_sq_eq, Finset.sum_comm]; rfl))
    (le_of_sq_le_sq (norm_nonneg _)
      (by rw [frobenius_sq_eq, frobenius_sq_eq, Finset.sum_comm]; rfl))

private lemma frobenius_norm_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix α β ℝ) (N : Matrix β γ ℝ) : ‖M * N‖ ≤ ‖M‖ * ‖N‖ := by
  refine le_of_sq_le_sq (by positivity) ?_
  rw [frobenius_sq_eq, mul_pow, frobenius_sq_eq, frobenius_sq_eq,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k j ↦ (N k j) ^ 2),
    ← sum_mul_sum_eq (fun i : α ↦ ∑ k : β, (M i k) ^ 2) (fun j : γ ↦ ∑ k : β, (N k j) ^ 2)]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.mul_apply]
  exact sum_mul_sq_le_sq_mul_sum (fun k ↦ M i k) (fun k ↦ N k j)

/-- Cauchy–Schwarz bound `‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖` in Frobenius norm. -/
theorem norm_toEuclideanLin_mulVec_le {k m : ℕ} (M : Matrix (Fin k) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
  refine le_of_sq_le_sq (by positivity) ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, frobenius_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact (sum_mul_sq_le_sq_mul_sum _ _).trans_eq (by rw [← EuclideanSpace.real_norm_sq_eq])

private lemma sum_coordVec_mul_outer_sq (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (w : EuclideanSpace ℝ (Fin n₁)) (c : ℝ) :
    ∑ u : Fin n₀, ∑ v : Fin n₁, c * ‖datasetCoordVec 𝒳 u‖ ^ 2 * (w.ofLp v) ^ 2 =
      c * ‖datasetMatrix 𝒳‖ ^ 2 * ‖w‖ ^ 2 := by
  have h1 := sum_mul_sum_eq (fun u : Fin n₀ ↦ ‖datasetCoordVec 𝒳 u‖ ^ 2)
    (fun v : Fin n₁ ↦ c * (w.ofLp v) ^ 2)
  simp_rw [show ∀ u v, c * ‖datasetCoordVec 𝒳 u‖ ^ 2 * (w.ofLp v) ^ 2 =
      ‖datasetCoordVec 𝒳 u‖ ^ 2 * (c * (w.ofLp v) ^ 2) by intros; ring,
    h1, ← norm_datasetMatrix_sq_eq_sum_coordVec, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]; ring

private lemma norm_outerWeights_shallowNetGrad_le_sup {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    ‖outerWeights (shallowNetGrad Φ Φ' x θ)‖ ≤ funcSupNorm Φ := by
  refine le_of_sq_le_sq hΦ.funcSupNorm_nonneg ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · simp [sq_nonneg]
  · calc ∑ v : Fin n₁, ((outerWeights (shallowNetGrad Φ Φ' x θ)).ofLp v) ^ 2
        ≤ ∑ _v : Fin n₁, ((Real.sqrt (n₁ : ℝ))⁻¹) ^ 2 * (funcSupNorm Φ) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ by
            rw [outerWeights_shallowNetGrad_apply, mul_pow]
            exact mul_le_mul_of_nonneg_left
              (abs_sq_le_of_abs_le hΦ.funcSupNorm_nonneg (hΦ.abs_le_funcSupNorm _)) (sq_nonneg _)
      _ = (funcSupNorm Φ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_pow, Real.sq_sqrt (Nat.cast_nonneg n₁)]
          have hn1_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
          field_simp [hn1_ne]

/-- Outer-weight-only bound `|shallowNet Φ x θ| ≤ funcSupNorm Φ * ‖outerWeights θ‖`. -/
theorem abs_shallowNet_le_funcSupNorm_mul_outerWeights {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    |shallowNet Φ x θ| ≤ funcSupNorm Φ * ‖outerWeights θ‖ := by
  have heq : shallowNet Φ x θ = ⟪outerWeights (shallowNetGrad Φ Φ' x θ), outerWeights θ⟫ := by
    rw [shallowNet_def, Finset.mul_sum]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      outerWeights_shallowNetGrad_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [heq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_outerWeights_shallowNetGrad_le_sup hΦ x θ) (norm_nonneg _))

/-- Outer-weight-only bound on the training residual norm `‖shallowNetVec Φ 𝒳 θ - y‖`. -/
theorem norm_shallowNetVec_sub_le_outerWeights {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ : ParamSpace n₀ n₁) :
    ‖shallowNetVec Φ 𝒳 θ - y‖ ≤
      Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖outerWeights θ‖ + ‖y‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  refine le_of_sq_le_sq (by have := hΦ.funcSupNorm_nonneg; positivity) ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin n, ((shallowNetVec Φ 𝒳 θ).ofLp i) ^ 2
      ≤ ∑ _i : Fin n, (funcSupNorm Φ * ‖outerWeights θ‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [shallowNetVec_ofLp_apply]
          exact abs_sq_le_of_abs_le (by have := hΦ.funcSupNorm_nonneg; positivity)
            (abs_shallowNet_le_funcSupNorm_mul_outerWeights hΦ (𝒳 i) θ)
    _ = (Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖outerWeights θ‖) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]; ring

private lemma sum_preactivation_sub_input_sq_le (x x' : EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) :
    ∑ v : Fin n₁, (preactivation x θ v - preactivation x' θ v) ^ 2 ≤
      (‖x - x'‖ ^ 2 / (n₀ : ℝ)) * ‖innerWeights θ‖ ^ 2 := by
  calc ∑ v : Fin n₁, (preactivation x θ v - preactivation x' θ v) ^ 2
      ≤ ∑ v : Fin n₁, ((Real.sqrt (n₀ : ℝ))⁻¹) ^ 2 * ‖x - x'‖ ^ 2 *
          ∑ u : Fin n₀, (innerWeights θ u v) ^ 2 := Finset.sum_le_sum fun v _ ↦ by
        have hdiff : preactivation x θ v - preactivation x' θ v =
            (Real.sqrt (n₀ : ℝ))⁻¹ * ∑ u : Fin n₀, (x - x').ofLp u * innerWeights θ u v := by
          rw [preactivation_def, preactivation_def, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun u _ ↦ by simp [sub_mul]
        rw [hdiff, mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((sum_mul_sq_le_sq_mul_sum _ _).trans_eq (by rw [← EuclideanSpace.real_norm_sq_eq]))
          (sq_nonneg _)
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm, ← frobenius_sq_eq, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg n₀), div_eq_mul_inv]; ring

/-- Input-space Lipschitz bound on `|shallowNet Φ x θ - shallowNet Φ x' θ|`. -/
theorem abs_shallowNet_sub_shallowNet_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x x' : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    |shallowNet Φ x θ - shallowNet Φ x' θ| ≤
      (funcLipConst Φ * ‖x - x'‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) *
        ‖innerWeights θ‖ * ‖outerWeights θ‖ := by
  refine le_of_sq_le_sq (by have := hΦ.funcLipConst_nonneg; positivity) ?_
  rw [sq_abs]
  have hdiff : shallowNet Φ x θ - shallowNet Φ x' θ = (Real.sqrt (n₁ : ℝ))⁻¹ *
      ∑ v : Fin n₁, (Φ (preactivation x θ v) - Φ (preactivation x' θ v)) *
        (outerWeights θ).ofLp v := by
    rw [shallowNet_def, shallowNet_def, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hdiff, mul_pow]
  have hlip_sum : ∑ v : Fin n₁, (Φ (preactivation x θ v) - Φ (preactivation x' θ v)) ^ 2 ≤
      (funcLipConst Φ) ^ 2 * ((‖x - x'‖ ^ 2 / (n₀ : ℝ)) * ‖innerWeights θ‖ ^ 2) := by
    calc ∑ v : Fin n₁, (Φ (preactivation x θ v) - Φ (preactivation x' θ v)) ^ 2
        ≤ ∑ v : Fin n₁, (funcLipConst Φ) ^ 2 *
            (preactivation x θ v - preactivation x' θ v) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦
            (abs_sq_le_of_abs_le (mul_nonneg hΦ.funcLipConst_nonneg (abs_nonneg _))
              (hΦ.abs_sub_le_funcLipConst _ _)).trans_eq (by rw [mul_pow, sq_abs])
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_preactivation_sub_input_sq_le x x' θ) (sq_nonneg _)
  have hcs := (sum_mul_sq_le_sq_mul_sum
    (fun v : Fin n₁ ↦ Φ (preactivation x θ v) - Φ (preactivation x' θ v))
    (fun v : Fin n₁ ↦ (outerWeights θ).ofLp v)).trans_eq (by rw [← EuclideanSpace.real_norm_sq_eq])
  refine (mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_right hlip_sum (sq_nonneg _))) (sq_nonneg _)).trans_eq ?_
  simp only [div_eq_mul_inv, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n₁),
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₀)), mul_inv]; ring

/-- Static input-Lipschitz bound on `‖testTrainDiffVec (shallowNet Φ x θ) (shallowNetVec Φ 𝒳 θ)‖^2`.
-/
theorem norm_testTrainDiffVec_shallowNet_sq_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    ‖testTrainDiffVec (shallowNet Φ x θ) (shallowNetVec Φ 𝒳 θ)‖ ^ 2 ≤
      ((n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
        ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ‖ ^ 2 * ‖outerWeights θ‖ ^ 2 := by
  rw [norm_testTrainDiffVec_sq]
  calc ∑ i : Fin n, (shallowNet Φ x θ - (shallowNetVec Φ 𝒳 θ).ofLp i) ^ 2
      ≤ ∑ _i : Fin n, ((funcLipConst Φ * datasetMaxDist x 𝒳 /
          Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ‖ * ‖outerWeights θ‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [shallowNetVec_ofLp_apply]
          have := hΦ.funcLipConst_nonneg; have := datasetMaxDist_nonneg x 𝒳
          have := norm_sub_le_datasetMaxDist x 𝒳 i
          exact abs_sq_le_of_abs_le (by positivity)
            ((abs_shallowNet_sub_shallowNet_le hΦ x (𝒳 i) θ).trans (by gcongr))
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          div_eq_mul_inv, mul_pow, inv_pow,
          Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₀)), mul_inv]; ring

/-- Input-difference bound on `‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x' θ‖ ^ 2`. -/
theorem norm_shallowNetGrad_sub_input_sq_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x x' : EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    ‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x' θ‖ ^ 2 ≤
      (2 * (funcLipConst Φ') ^ 2 * ‖x'‖ ^ 2 * ‖x - x'‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ) ^ 2)) *
          ‖innerWeights θ‖ ^ 2 * ‖outerWeights θ‖ ^ 2 +
        (2 * (funcSupNorm Φ') ^ 2 * ‖x - x'‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖outerWeights θ‖ ^ 2 +
        ((funcLipConst Φ) ^ 2 * ‖x - x'‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖innerWeights θ‖ ^ 2 := by
  rw [norm_paramSpace_sq]
  let L₀ := funcLipConst Φ; let L₁ := funcLipConst Φ'; let M₁ := funcSupNorm Φ'
  have hout : ‖outerWeights (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x' θ)‖ ^ 2 ≤
      (L₀ ^ 2 * ‖x - x'‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ v : Fin n₁,
          ((outerWeights (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x' θ)).ofLp v) ^ 2
        ≤ ∑ v : Fin n₁, ((Real.sqrt (n₁ : ℝ))⁻¹) ^ 2 * L₀ ^ 2 *
            (preactivation x θ v - preactivation x' θ v) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ by
            rw [outerWeights_sub, PiLp.sub_apply, outerWeights_shallowNetGrad_apply,
              outerWeights_shallowNetGrad_apply, ← mul_sub, mul_pow, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact (abs_sq_le_of_abs_le (mul_nonneg hΦ.funcLipConst_nonneg (abs_nonneg _))
              (hΦ.abs_sub_le_funcLipConst _ _)).trans_eq (by rw [mul_pow, sq_abs])
      _ ≤ ((Real.sqrt (n₁ : ℝ))⁻¹) ^ 2 * L₀ ^ 2 *
            ((‖x - x'‖ ^ 2 / (n₀ : ℝ)) * ‖innerWeights θ‖ ^ 2) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_preactivation_sub_input_sq_le x x' θ) (by positivity)
      _ = _ := by
          rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n₁), div_eq_mul_inv, div_eq_mul_inv, mul_inv]
          ring
  have hin : ‖innerWeights (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x' θ)‖ ^ 2 ≤
      (2 * L₁ ^ 2 * ‖x'‖ ^ 2 * ‖x - x'‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ) ^ 2)) *
          ‖innerWeights θ‖ ^ 2 * ‖outerWeights θ‖ ^ 2 +
        (2 * M₁ ^ 2 * ‖x - x'‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ‖ ^ 2 := by
    rw [frobenius_sq_eq]
    set c := ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2
    have hc : c = ((n₁ : ℝ) * (n₀ : ℝ))⁻¹ := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₀))]
    have hentry : ∀ u : Fin n₀, ∀ v : Fin n₁,
        (innerWeights (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x' θ) u v) ^ 2 ≤
          (x'.ofLp u) ^ 2 * (2 * c * L₁ ^ 2 *
              (preactivation x θ v - preactivation x' θ v) ^ 2 * ‖outerWeights θ‖ ^ 2) +
            ((x - x').ofLp u) ^ 2 * (2 * c * M₁ ^ 2 * ((outerWeights θ).ofLp v) ^ 2) := fun u v ↦ by
      rw [innerWeights_sub, Matrix.sub_apply, innerWeights_shallowNetGrad_apply,
        innerWeights_shallowNetGrad_apply]
      set a := x'.ofLp u * (Φ' (preactivation x θ v) - Φ' (preactivation x' θ v)) *
        (outerWeights θ).ofLp v
      set b := (x - x').ofLp u * Φ' (preactivation x θ v) * (outerWeights θ).ofLp v
      rw [show ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * x.ofLp u *
            Φ' (preactivation x θ v) * (outerWeights θ).ofLp v -
          (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * x'.ofLp u *
            Φ' (preactivation x' θ v) * (outerWeights θ).ofLp v) ^ 2 = c * (a + b) ^ 2 by
        dsimp only [c, a, b]; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring]
      have ha1 : (Φ' (preactivation x θ v) - Φ' (preactivation x' θ v)) ^ 2 ≤
          L₁ ^ 2 * (preactivation x θ v - preactivation x' θ v) ^ 2 :=
        (abs_sq_le_of_abs_le (mul_nonneg hΦ.funcLipConst_deriv_nonneg (abs_nonneg _))
          (hΦ.abs_deriv_sub_le_funcLipConst _ _)).trans_eq (by rw [mul_pow, sq_abs])
      have ha2 : ((outerWeights θ).ofLp v) ^ 2 ≤ ‖outerWeights θ‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (f := fun w : Fin n₁ ↦ ((outerWeights θ).ofLp w) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v)
      have hb1 : (Φ' (preactivation x θ v)) ^ 2 ≤ M₁ ^ 2 :=
        abs_sq_le_of_abs_le hΦ.funcSupNorm_deriv_nonneg (hΦ.abs_deriv_le_funcSupNorm _)
      have ha_sq : a ^ 2 ≤ (x'.ofLp u) ^ 2 * (L₁ ^ 2 *
          (preactivation x θ v - preactivation x' θ v) ^ 2 * ‖outerWeights θ‖ ^ 2) := by
        dsimp only [a]; rw [mul_pow, mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul ha1 ha2 (sq_nonneg _) (by positivity)) (sq_nonneg _)
      have hb_sq : b ^ 2 ≤ ((x - x').ofLp u) ^ 2 * (M₁ ^ 2 * ((outerWeights θ).ofLp v) ^ 2) := by
        dsimp only [b]; rw [mul_pow, mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb1 (sq_nonneg _))
          (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left ((sq_add_le_two_mul_sq a b).trans (add_le_add
        (mul_le_mul_of_nonneg_left ha_sq zero_le_two)
        (mul_le_mul_of_nonneg_left hb_sq zero_le_two))) (sq_nonneg _)).trans_eq (by ring)
    calc ∑ u : Fin n₀, ∑ v : Fin n₁,
          (innerWeights (shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' x' θ) u v) ^ 2
        ≤ ∑ u : Fin n₀, ∑ v : Fin n₁,
            ((x'.ofLp u) ^ 2 * (2 * c * L₁ ^ 2 *
                (preactivation x θ v - preactivation x' θ v) ^ 2 * ‖outerWeights θ‖ ^ 2) +
              ((x - x').ofLp u) ^ 2 * (2 * c * M₁ ^ 2 * ((outerWeights θ).ofLp v) ^ 2)) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hentry u v
      _ = ‖x'‖ ^ 2 * (2 * c * L₁ ^ 2 * ‖outerWeights θ‖ ^ 2 *
            ∑ v : Fin n₁, (preactivation x θ v - preactivation x' θ v) ^ 2) +
          ‖x - x'‖ ^ 2 * (2 * c * M₁ ^ 2 * ‖outerWeights θ‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
          rw [sum_mul_sum_eq, sum_mul_sum_eq, ← EuclideanSpace.real_norm_sq_eq,
            ← EuclideanSpace.real_norm_sq_eq]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]; ring
      _ ≤ ‖x'‖ ^ 2 * (2 * c * L₁ ^ 2 * ‖outerWeights θ‖ ^ 2 *
            ((‖x - x'‖ ^ 2 / (n₀ : ℝ)) * ‖innerWeights θ‖ ^ 2)) +
          ‖x - x'‖ ^ 2 * (2 * c * M₁ ^ 2 * ‖outerWeights θ‖ ^ 2) := by
          gcongr; exact sum_preactivation_sub_input_sq_le x x' θ
      _ = _ := by
          rw [hc, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sq (n₀ : ℝ), mul_inv, mul_inv]
          ring
  linarith

/-- Dataset-summed input-difference bound on `shallowNetGrad` across `𝒳`. -/
theorem sum_norm_shallowNetGrad_sub_input_sq_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (x : EuclideanSpace ℝ (Fin n₀))
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    ∑ i : Fin n, ‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' (𝒳 i) θ‖ ^ 2 ≤
      (2 * (funcLipConst Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
          ((n₁ : ℝ) * (n₀ : ℝ) ^ 2)) * ‖innerWeights θ‖ ^ 2 * ‖outerWeights θ‖ ^ 2 +
        (2 * (n : ℝ) * (funcSupNorm Φ') ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
          ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ‖ ^ 2 +
        ((n : ℝ) * (funcLipConst Φ) ^ 2 * (datasetMaxDist x 𝒳) ^ 2 /
          ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ‖ ^ 2 := by
  let L₀ := funcLipConst Φ; let L₁ := funcLipConst Φ'; let M₁ := funcSupNorm Φ'
  let d_x := datasetMaxDist x 𝒳
  calc ∑ i : Fin n, ‖shallowNetGrad Φ Φ' x θ - shallowNetGrad Φ Φ' (𝒳 i) θ‖ ^ 2
      ≤ ∑ i : Fin n,
          (‖𝒳 i‖ ^ 2 * (2 * L₁ ^ 2 * d_x ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ) ^ 2) *
              ‖innerWeights θ‖ ^ 2 * ‖outerWeights θ‖ ^ 2) +
            ((2 * M₁ ^ 2 * d_x ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ‖ ^ 2 +
            (L₀ ^ 2 * d_x ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ (norm_shallowNetGrad_sub_input_sq_le hΦ x (𝒳 i) θ).trans <| by
          have := norm_sub_le_datasetMaxDist x 𝒳 i
          calc _ ≤ (2 * L₁ ^ 2 * ‖𝒳 i‖ ^ 2 * d_x ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ) ^ 2)) *
                  ‖innerWeights θ‖ ^ 2 * ‖outerWeights θ‖ ^ 2 +
                (2 * M₁ ^ 2 * d_x ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ‖ ^ 2 +
                (L₀ ^ 2 * d_x ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖innerWeights θ‖ ^ 2 := by gcongr
            _ = _ := by ring
    _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← norm_datasetMatrix_sq,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
        ring

/-- Squared Frobenius norm of `datasetJacobianMatrix Φ Φ' 𝒳 θ` as the sum of squared sample
gradient norms. -/
theorem norm_datasetJacobianMatrix_sq (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ : ParamSpace n₀ n₁) :
    ‖datasetJacobianMatrix Φ Φ' 𝒳 θ‖ ^ 2 = ∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ‖ ^ 2 := by
  rw [frobenius_sq_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [EuclideanSpace.real_norm_sq_eq, datasetJacobianMatrix_apply]

/-- Sharp deterministic upper bound on `‖datasetJacobianMatrix Φ Φ' 𝒳 θ‖ ^ 2`. -/
theorem norm_datasetJacobianMatrix_sq_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    ‖datasetJacobianMatrix Φ Φ' 𝒳 θ‖ ^ 2 ≤
      (‖datasetMatrix 𝒳‖ ^ 2 * (funcSupNorm Φ') ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖outerWeights θ‖ ^ 2 +
        (n : ℝ) * (funcSupNorm Φ) ^ 2 := by
  rw [norm_datasetJacobianMatrix_sq]
  let M₀ := funcSupNorm Φ; let M₁ := funcSupNorm Φ'
  have hsample : ∀ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ‖ ^ 2 ≤
      (‖𝒳 i‖ ^ 2 * M₁ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ‖ ^ 2 + M₀ ^ 2 := fun i ↦ by
    rw [norm_paramSpace_sq]
    have hout := pow_le_pow_left₀ (norm_nonneg _)
      (norm_outerWeights_shallowNetGrad_le_sup hΦ (𝒳 i) θ) 2
    have hin : ‖innerWeights (shallowNetGrad Φ Φ' (𝒳 i) θ)‖ ^ 2 ≤
        (‖𝒳 i‖ ^ 2 * M₁ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ‖ ^ 2 := by
      rw [frobenius_sq_eq]
      calc ∑ u : Fin n₀, ∑ v : Fin n₁, (innerWeights (shallowNetGrad Φ Φ' (𝒳 i) θ) u v) ^ 2
          ≤ ∑ u : Fin n₀, ∑ v : Fin n₁, ((𝒳 i).ofLp u) ^ 2 *
              (((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * M₁ ^ 2 *
                ((outerWeights θ).ofLp v) ^ 2) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
              rw [innerWeights_shallowNetGrad_apply, mul_pow, mul_pow, mul_pow]
              have hd := abs_sq_le_of_abs_le hΦ.funcSupNorm_deriv_nonneg
                (hΦ.abs_deriv_le_funcSupNorm (preactivation (𝒳 i) θ v))
              calc (((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * ((𝒳 i).ofLp u) ^ 2 *
                    (Φ' (preactivation (𝒳 i) θ v)) ^ 2) * ((outerWeights θ).ofLp v) ^ 2
                  ≤ (((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹) ^ 2 * ((𝒳 i).ofLp u) ^ 2 *
                      M₁ ^ 2) * ((outerWeights θ).ofLp v) ^ 2 := by gcongr
                _ = _ := by ring
        _ = (‖𝒳 i‖ ^ 2 * M₁ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ‖ ^ 2 := by
            rw [sum_mul_sum_eq, ← EuclideanSpace.real_norm_sq_eq, ← Finset.mul_sum,
              ← EuclideanSpace.real_norm_sq_eq, inv_pow,
              Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₀)), div_eq_mul_inv]
            ring
    linarith
  calc ∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ‖ ^ 2
      ≤ ∑ i : Fin n, ((‖𝒳 i‖ ^ 2 * M₁ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖outerWeights θ‖ ^ 2 + M₀ ^ 2) := Finset.sum_le_sum fun i _ ↦ hsample i
    _ = _ := by
        dsimp only [M₀, M₁]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; congr 1
        simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.sum_mul, ← norm_datasetMatrix_sq]

/-- Deterministic Frobenius-norm bound on `datasetJacobianMatrix Φ Φ' 𝒳 θ`. -/
theorem norm_datasetJacobianMatrix_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) :
    ‖datasetJacobianMatrix Φ Φ' 𝒳 θ‖ ≤
      ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * ‖outerWeights θ‖ /
          Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)) +
        Real.sqrt (n : ℝ) * funcSupNorm Φ := by
  set A := ‖datasetMatrix 𝒳‖ * funcSupNorm Φ' * ‖outerWeights θ‖ /
    Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))
  set B := Real.sqrt (n : ℝ) * funcSupNorm Φ
  have hA : 0 ≤ A := by have := hΦ.funcSupNorm_deriv_nonneg; positivity
  have hB : 0 ≤ B := by have := hΦ.funcSupNorm_nonneg; positivity
  refine le_of_sq_le_sq (by positivity) ?_
  have h1 := norm_datasetJacobianMatrix_sq_le hΦ 𝒳 θ
  have hA2 : A ^ 2 = (‖datasetMatrix 𝒳‖ ^ 2 * (funcSupNorm Φ') ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
      ‖outerWeights θ‖ ^ 2 := by
    dsimp only [A]; rw [div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₀)), div_eq_mul_inv]; ring
  have hB2 : B ^ 2 = (n : ℝ) * (funcSupNorm Φ) ^ 2 := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  nlinarith [mul_nonneg hA hB]

/-- Frobenius perturbation bound on `empiricalNTKMatrix` via Gram factorization and
`anchoredDatasetJacLip`. -/
theorem norm_empiricalNTKMatrix_sub_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ θ₀ : ParamSpace n₀ n₁) :
    ‖empiricalNTKMatrix Φ Φ' 𝒳 θ - empiricalNTKMatrix Φ Φ' 𝒳 θ₀‖ ≤
      (‖datasetJacobianMatrix Φ Φ' 𝒳 θ‖ + ‖datasetJacobianMatrix Φ Φ' 𝒳 θ₀‖) *
        anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖θ - θ₀‖ := by
  set J := datasetJacobianMatrix Φ Φ' 𝒳 θ
  set J₀ := datasetJacobianMatrix Φ Φ' 𝒳 θ₀
  have hJdiff : ‖J - J₀‖ ≤ anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖θ - θ₀‖ := by
    have heq : ‖J - J₀‖ =
        Real.sqrt
          (∑ i : Fin n, ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), frobenius_sq_eq, Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun idx _ ↦ by simp [J, J₀, Matrix.sub_apply]
    rw [heq]; exact sqrt_sum_norm_shallowNetGrad_sub_sq_le_anchoredDatasetJacLip hΦ 𝒳 θ θ₀
  have hgram : empiricalNTKMatrix Φ Φ' 𝒳 θ - empiricalNTKMatrix Φ Φ' 𝒳 θ₀ =
      Jᵀ * (J - J₀) + (J - J₀)ᵀ * J₀ := by
    rw [← datasetJacobianMatrix_transpose_mul_self Φ Φ' 𝒳 θ,
      ← datasetJacobianMatrix_transpose_mul_self Φ Φ' 𝒳 θ₀, Matrix.mul_sub, Matrix.transpose_sub,
      Matrix.sub_mul]; abel
  rw [hgram]
  calc ‖Jᵀ * (J - J₀) + (J - J₀)ᵀ * J₀‖
      ≤ ‖Jᵀ‖ * ‖J - J₀‖ + ‖(J - J₀)ᵀ‖ * ‖J₀‖ :=
        (norm_add_le _ _).trans (add_le_add (frobenius_norm_mul_le _ _) (frobenius_norm_mul_le _ _))
    _ = (‖J‖ + ‖J₀‖) * ‖J - J₀‖ := by
        rw [frobenius_norm_transpose, frobenius_norm_transpose]; ring
    _ ≤ (‖J‖ + ‖J₀‖) * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖θ - θ₀‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hJdiff (by positivity)

end StaticEstimates

/-! ### 2. Scalar Operator Identities and Coordinate Trajectory Perturbations -/

section GronwallCoordinateBounds

variable {n₀ n₁ n : ℕ}

/-- Exact antiderivative identity `∫_0^t scalarIt s μ * exp(-μ s) ds = (1/2) (scalarIt t μ)^2`. -/
theorem integral_scalarIt_mul_exp_neg (t μ : ℝ) :
    (∫ s in (0 : ℝ)..t, scalarIt s μ * Real.exp (-μ * s)) =
      (1 / 2 : ℝ) * (scalarIt t μ) ^ 2 := by
  rw [integral_scalarIt_mul_exp]; ring

/-- Strict positivity `0 < scalarIt t a` for `0 < t` and all `a ∈ ℝ`. -/
theorem scalarIt_pos_of_pos {t : ℝ} (ht : 0 < t) (a : ℝ) : 0 < scalarIt t a := by
  by_cases ha : a = 0
  · subst ha; simpa using ht
  · rw [scalarIt_of_ne_zero t ha]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · exact div_pos_of_neg_of_neg
        (by linarith [Real.one_lt_exp_iff.mpr (by nlinarith : 0 < -a * t)]) hlt
    · exact absurd rfl ha
    · exact div_pos (by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -a * t < 0)]) hgt

/-- Quadratic time bound `(scalarIt t a)^2 ≤ t^2` for `0 ≤ t` and `0 ≤ a`. -/
theorem scalarIt_sq_le_time_sq {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    (scalarIt t a) ^ 2 ≤ t ^ 2 :=
  pow_le_pow_left₀ (scalarIt_nonneg ht a) (scalarIt_le_time ht ha) 2

/-- Linear-in-time bound on `scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ))` for `0 ≤ t`. -/
theorem scalarIt_symmLamMin_empiricalNTKMatrix_le_time (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ)) ≤ t :=
  scalarIt_le_time ht (posSemidef_imp_symmLamMin_nonneg (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ))

/-- Quadratic-in-time bound on `(scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ)))^2`. -/
theorem scalarIt_symmLamMin_empiricalNTKMatrix_sq_le_time_sq (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    (scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ))) ^ 2 ≤ t ^ 2 :=
  scalarIt_sq_le_time_sq ht
    (posSemidef_imp_symmLamMin_nonneg (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ))

/-- Derivative of the squared Euclidean norm `τ ↦ ‖f τ‖ ^ 2` within a set `S`. -/
theorem hasDerivWithinAt_euclid_norm_sq {k : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin k)}
    {f' : EuclideanSpace ℝ (Fin k)} {S : Set ℝ} {s : ℝ} (hf : HasDerivWithinAt f f' S s) :
    HasDerivWithinAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * ⟪f s, f'⟫) S s := by
  have heq : (fun τ ↦ ‖f τ‖ ^ 2) = fun τ ↦ ∑ i : Fin k, ((f τ).ofLp i) ^ 2 := by
    funext τ; exact EuclideanSpace.real_norm_sq_eq (f τ)
  rw [heq]
  have hcoord : ∀ i : Fin k,
      HasDerivWithinAt (fun τ ↦ ((f τ).ofLp i) ^ 2) (2 * (f s).ofLp i * f'.ofLp i) S s :=
    fun i ↦ by
      let proj_i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i ∘L
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).toContinuousLinearMap
      exact ((proj_i.hasFDerivAt.comp_hasDerivWithinAt s hf).pow 2).congr_deriv
        (by simp [proj_i])
  refine (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i).congr_deriv ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exponential decay of the nonlinear training residual `‖shallowNetVec Φ 𝒳 (paramFlow ... t) - y‖`
under any uniform lower bound `μ` on `symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow ... s))`
along `[0, t]`. -/
theorem norm_shallowNetVec_paramFlow_sub_le_exp_mul {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) {t μ : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ s ∈ Icc 0 t,
      μ ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s))) :
    ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) - y‖ ≤
      Real.exp (-μ * t) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ := by
  let r : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s) - y
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * s) * ‖r s‖ ^ 2
  have hr_cont : ContinuousOn r (Icc 0 t) :=
    ((continuous_shallowNetVec hΦ.continuous 𝒳).comp_continuousOn
      ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self)).sub continuousOn_const
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul (hr_cont.norm.pow 2)
  have hg_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt g
      (Real.exp (2 * μ * s) * (2 * μ * ‖r s‖ ^ 2 -
        2 * ⟪r s, Matrix.toEuclideanLin
          (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)) (r s)⟫)) (Ici s) s := by
    intro s hs
    have hr_d : HasDerivWithinAt r
        (-Matrix.toEuclideanLin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)) (r s))
        (Ici s) s :=
      ((hasDerivWithinAt_shallowNetVec_paramFlow hΦ 𝒳 y θ₀ hs.1).sub_const y).mono
        (Ici_subset_Ici.mpr hs.1)
    have hexp_d : HasDerivWithinAt (fun τ ↦ Real.exp (2 * μ * τ))
        (2 * μ * Real.exp (2 * μ * s)) (Ici s) s :=
      (((hasDerivAt_id' s).const_mul (2 * μ)).exp.congr_deriv (by ring)).hasDerivWithinAt
    refine (hexp_d.mul (hasDerivWithinAt_euclid_norm_sq hr_d)).congr_deriv ?_
    rw [inner_neg_right]; ring
  have hg_le := image_le_of_deriv_right_le_deriv_boundary hg_cont hg_deriv
    (B := fun _ ↦ g 0) (B' := fun _ ↦ 0) le_rfl continuousOn_const
    (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (g 0))
    (fun s hs ↦ by
      have hray := symmLamMin_mul_norm_sq_le_inner
        (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)) (r s)
      have hμs := mul_le_mul_of_nonneg_right (hμ s (Ico_subset_Icc_self hs)) (sq_nonneg ‖r s‖)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
  have hgt : Real.exp (2 * μ * t) * ‖r t‖ ^ 2 ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 := by
    simpa [g, r] using hg_le ⟨ht, le_rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (-2 * μ * t)).le
  rw [show Real.exp (-2 * μ * t) * (Real.exp (2 * μ * t) * ‖r t‖ ^ 2) = ‖r t‖ ^ 2 by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp,
      show Real.exp (-2 * μ * t) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 =
        (Real.exp (-μ * t) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖) ^ 2 by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring] at hmul
  exact le_of_sq_le_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hmul

private lemma abs_sum_grad_inr_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (r : EuclideanSpace ℝ (Fin n))
    (θ : ParamSpace n₀ n₁) (v : Fin n₁) :
    |(∑ i : Fin n, r.ofLp i • shallowNetGrad Φ Φ' (𝒳 i) θ).ofLp (Sum.inr v)| ≤
      (Real.sqrt (n : ℝ) * funcSupNorm Φ / Real.sqrt (n₁ : ℝ)) * ‖r‖ := by
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    shallowNetGrad_ofLp_inr]
  rw [show (∑ i : Fin n, r.ofLp i * ((Real.sqrt (n₁ : ℝ))⁻¹ * Φ (preactivation (𝒳 i) θ v))) =
      (Real.sqrt (n₁ : ℝ))⁻¹ * ∑ i : Fin n, r.ofLp i * Φ (preactivation (𝒳 i) θ v) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hsq : |∑ i : Fin n, r.ofLp i * Φ (preactivation (𝒳 i) θ v)| ^ 2 ≤
      (‖r‖ * (Real.sqrt (n : ℝ) * funcSupNorm Φ)) ^ 2 := by
    rw [sq_abs]
    refine (sum_mul_sq_le_sq_mul_sum _ _).trans ?_
    rw [← EuclideanSpace.real_norm_sq_eq, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc ∑ i : Fin n, Φ (preactivation (𝒳 i) θ v) ^ 2
        ≤ ∑ _i : Fin n, (funcSupNorm Φ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            abs_sq_le_of_abs_le hΦ.funcSupNorm_nonneg (hΦ.abs_le_funcSupNorm _)
      _ = (Real.sqrt (n : ℝ) * funcSupNorm Φ) ^ 2 := by
          simp [Finset.sum_const, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hprod := le_of_sq_le_sq (by have := hΦ.funcSupNorm_nonneg; positivity) hsq
  calc (Real.sqrt (n₁ : ℝ))⁻¹ * |∑ i : Fin n, r.ofLp i * Φ (preactivation (𝒳 i) θ v)|
      ≤ (Real.sqrt (n₁ : ℝ))⁻¹ * (‖r‖ * (Real.sqrt (n : ℝ) * funcSupNorm Φ)) :=
        mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = _ := by rw [div_eq_mul_inv]; ring

private lemma abs_sum_grad_inl_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (r : EuclideanSpace ℝ (Fin n))
    (θ : ParamSpace n₀ n₁) (u : Fin n₀) (v : Fin n₁) :
    |(∑ i : Fin n, r.ofLp i • shallowNetGrad Φ Φ' (𝒳 i) θ).ofLp (Sum.inl (u, v))| ≤
      (funcSupNorm Φ' * ‖datasetCoordVec 𝒳 u‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) *
        |(outerWeights θ).ofLp v| * ‖r‖ := by
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    shallowNetGrad_ofLp_inl]
  rw [show (∑ i : Fin n, r.ofLp i * ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * (𝒳 i).ofLp u *
        Φ' (preactivation (𝒳 i) θ v) * (outerWeights θ).ofLp v)) =
      ((Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * (outerWeights θ).ofLp v) *
        ∑ i : Fin n, r.ofLp i * ((𝒳 i).ofLp u * Φ' (preactivation (𝒳 i) θ v)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hsum : |∑ i : Fin n, r.ofLp i * ((𝒳 i).ofLp u * Φ' (preactivation (𝒳 i) θ v))| ≤
      funcSupNorm Φ' * (‖r‖ * ‖datasetCoordVec 𝒳 u‖) := by
    calc |∑ i : Fin n, r.ofLp i * ((𝒳 i).ofLp u * Φ' (preactivation (𝒳 i) θ v))|
        ≤ ∑ i : Fin n, funcSupNorm Φ' * (|r.ofLp i| * |(datasetCoordVec 𝒳 u).ofLp i|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_mul, datasetCoordVec_ofLp_apply]
            have hd := hΦ.abs_deriv_le_funcSupNorm (preactivation (𝒳 i) θ v)
            have hfac : 0 ≤ |r.ofLp i| * |(𝒳 i).ofLp u| := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hd hfac])
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hΦ.funcSupNorm_deriv_nonneg
          refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans_eq ?_
          simp_rw [sq_abs, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  calc (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * |(outerWeights θ).ofLp v| *
        |∑ i : Fin n, r.ofLp i * ((𝒳 i).ofLp u * Φ' (preactivation (𝒳 i) θ v))|
      ≤ (Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ)))⁻¹ * |(outerWeights θ).ofLp v| *
          (funcSupNorm Φ' * (‖r‖ * ‖datasetCoordVec 𝒳 u‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

private lemma abs_coord_flow_sub_le {θ₀ : ParamSpace n₀ n₁}
    {γ γ' : ℝ → ParamSpace n₀ n₁} {Ψ Ψ' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h0 : γ 0 = θ₀) (hΨ0 : Ψ 0 = 0)
    (hcont : ContinuousOn γ (Icc 0 t)) (hΨ_cont : ContinuousOn Ψ (Icc 0 t))
    (hderiv : ∀ s ∈ Ico 0 t, HasDerivWithinAt γ (γ' s) (Ici s) s)
    (hΨ_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Ψ (Ψ' s) (Ici s) s)
    (idx : ParamIdx n₀ n₁) (hbound : ∀ s ∈ Ico 0 t, |(γ' s).ofLp idx| ≤ Ψ' s) :
    |(γ t - θ₀).ofLp idx| ≤ Ψ t := by
  let proj : ParamSpace n₀ n₁ →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ParamIdx n₀ n₁ ↦ ℝ) idx ∘L
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ParamIdx n₀ n₁ ↦ ℝ)).toContinuousLinearMap
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (proj.continuous.comp_continuousOn (hcont.sub continuousOn_const))
    (fun s hs ↦ proj.hasFDerivAt.comp_hasDerivWithinAt s ((hderiv s hs).sub_const θ₀))
    (by simp [proj, h0, hΨ0]) hΨ_cont hΨ_deriv (fun s hs ↦ by simpa [proj] using hbound s hs)
    ⟨ht, le_rfl⟩
  simpa [proj] using hle

private lemma abs_outerWeights_flow_sub_le {Φ : ℝ → ℝ}
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {γ γ' : ℝ → ParamSpace n₀ n₁} {t μ : ℝ} (ht : 0 ≤ t)
    (h0 : γ 0 = θ₀) (hcont : ContinuousOn γ (Icc 0 t))
    (hderiv : ∀ s ∈ Ico 0 t, HasDerivWithinAt γ (γ' s) (Ici s) s)
    (v : Fin n₁) (hbound : ∀ s ∈ Ico 0 t,
      |(γ' s).ofLp (Sum.inr v)| ≤
        (Real.sqrt (n : ℝ) * funcSupNorm Φ / Real.sqrt (n₁ : ℝ)) *
          (Real.exp (-μ * s) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖)) :
    |(outerWeights (γ t) - outerWeights θ₀).ofLp v| ≤
      (Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ / Real.sqrt (n₁ : ℝ)) *
        scalarIt t μ := by
  rw [← outerWeights_sub, outerWeights_ofLp_apply]
  let B₁ : ℝ := Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ /
    Real.sqrt (n₁ : ℝ)
  refine abs_coord_flow_sub_le ht h0 (by simp) hcont
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_scalarIt μ s).continuousAt) |>.continuousOn)
    hderiv (fun s _ ↦ ((hasDerivAt_scalarIt μ s).const_mul B₁).hasDerivWithinAt)
    (Sum.inr v) fun s hs ↦ (hbound s hs).trans_eq
      (by dsimp only [B₁]; simp only [div_eq_mul_inv]; ring)

/-- Two-sided coordinate perturbation bound on `outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t)` under a
uniform lower bound `μ` on `symmLamMin k_s` along `[0, t]`. -/
theorem abs_outerWeights_paramFlow_sub_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t μ : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ s ∈ Icc 0 t,
      μ ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)))
    (v : Fin n₁) :
    |(outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t) - outerWeights θ₀).ofLp v| ≤
      (Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ / Real.sqrt (n₁ : ℝ)) *
        scalarIt t μ :=
  abs_outerWeights_flow_sub_le 𝒳 y θ₀ ht (paramFlow_zero Φ Φ' 𝒳 y θ₀)
    ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ hs.1).mono (Ici_subset_Ici.mpr hs.1))
    v fun s hs ↦ by
      rw [WithLp.ofLp_neg, Pi.neg_apply, abs_neg, empiricalRiskGrad_eq_toEuclideanLin,
        toEuclideanLin_datasetJacobianMatrix]
      have hcoeff : 0 ≤ Real.sqrt (n : ℝ) * funcSupNorm Φ / Real.sqrt (n₁ : ℝ) := by
        have := hΦ.funcSupNorm_nonneg; positivity
      exact (abs_sum_grad_inr_le hΦ 𝒳 _ _ v).trans (mul_le_mul_of_nonneg_left
        (norm_shallowNetVec_paramFlow_sub_le_exp_mul hΦ 𝒳 y θ₀ hs.1
          (fun τ hτ ↦ hμ τ ⟨hτ.1, hτ.2.trans hs.2.le⟩)) hcoeff)

/-- One-sided coordinate upper bound on `(outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t)).ofLp v`. -/
theorem outerWeights_paramFlow_apply_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t μ : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ s ∈ Icc 0 t,
      μ ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)))
    (v : Fin n₁) :
    (outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t)).ofLp v ≤
      (outerWeights θ₀).ofLp v +
        (Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ / Real.sqrt (n₁ : ℝ)) *
          scalarIt t μ := by
  have h := (abs_le.mp (abs_outerWeights_paramFlow_sub_le hΦ 𝒳 y θ₀ ht hμ v)).2
  simp only [WithLp.ofLp_sub, Pi.sub_apply] at h; linarith

/-- Two-sided coordinate perturbation bound on `innerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀) u v`
under a uniform lower bound `μ` on `symmLamMin k_s` along `[0, t]`. -/
theorem abs_innerWeights_paramFlow_sub_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t μ : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ s ∈ Icc 0 t,
      μ ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)))
    (u : Fin n₀) (v : Fin n₁) :
    |innerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀) u v| ≤
      (Real.sqrt (n : ℝ) * funcSupNorm Φ * funcSupNorm Φ' *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * ‖datasetCoordVec 𝒳 u‖ /
          (2 * (n₁ : ℝ) * Real.sqrt (n₀ : ℝ))) * (scalarIt t μ) ^ 2 +
        (funcSupNorm Φ' * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * ‖datasetCoordVec 𝒳 u‖ /
          Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v| * scalarIt t μ := by
  rw [innerWeights_apply]
  set s₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  let C_quad : ℝ := Real.sqrt (n : ℝ) * funcSupNorm Φ * funcSupNorm Φ' * s₀ ^ 2 *
    ‖datasetCoordVec 𝒳 u‖ / (2 * (n₁ : ℝ) * Real.sqrt (n₀ : ℝ))
  let C_lin : ℝ := (funcSupNorm Φ' * s₀ * ‖datasetCoordVec 𝒳 u‖ /
    Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v|
  have hc : Continuous (fun s ↦ scalarIt s μ) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_scalarIt μ s).continuousAt
  refine abs_coord_flow_sub_le
    (Ψ' := fun s ↦ C_quad * (scalarIt s μ * Real.exp (-μ * s) * 2) + C_lin * Real.exp (-μ * s))
    ht (paramFlow_zero Φ Φ' 𝒳 y θ₀) (by simp)
    ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self)
    ((continuous_const.mul (hc.pow 2)).add (continuous_const.mul hc)).continuousOn
    (fun s hs ↦ (hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s _ ↦ (((hasDerivAt_scalarIt μ s).pow 2).const_mul C_quad |>.add
      ((hasDerivAt_scalarIt μ s).const_mul C_lin)).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, neg_mul]; ring) |>.hasDerivWithinAt)
    (Sum.inl (u, v)) fun s hs ↦ ?_
  set θs := paramFlow Φ Φ' 𝒳 y θ₀ s
  have h1 : |(-empiricalRiskGrad Φ Φ' 𝒳 y θs).ofLp (Sum.inl (u, v))| ≤
      (funcSupNorm Φ' * ‖datasetCoordVec 𝒳 u‖ / Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) *
        |(outerWeights θs).ofLp v| * ‖shallowNetVec Φ 𝒳 θs - y‖ := by
    rw [WithLp.ofLp_neg, Pi.neg_apply, abs_neg, empiricalRiskGrad_eq_toEuclideanLin,
      toEuclideanLin_datasetJacobianMatrix]
    exact abs_sum_grad_inl_le hΦ 𝒳 _ θs u v
  have hμ_sub : ∀ τ ∈ Icc 0 s,
      μ ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ τ)) :=
    fun τ hτ ↦ hμ τ ⟨hτ.1, hτ.2.trans hs.2.le⟩
  have hout_abs : |(outerWeights θs).ofLp v| ≤
      |(outerWeights θ₀).ofLp v| +
        (Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ / Real.sqrt (n₁ : ℝ)) * scalarIt s μ := by
    have htri : |(outerWeights θs).ofLp v| ≤
        |(outerWeights θ₀).ofLp v| + |(outerWeights θs - outerWeights θ₀).ofLp v| := by
      simpa [WithLp.ofLp_sub] using
        abs_add_le ((outerWeights θ₀).ofLp v) ((outerWeights θs).ofLp v - (outerWeights θ₀).ofLp v)
    exact htri.trans (add_le_add le_rfl (abs_outerWeights_paramFlow_sub_le hΦ 𝒳 y θ₀ hs.1 hμ_sub v))
  have := scalarIt_nonneg hs.1 μ; have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg
  refine h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hout_abs (by positivity))
    (norm_shallowNetVec_paramFlow_sub_le_exp_mul hΦ 𝒳 y θ₀ hs.1 hμ_sub)
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  have hsq : (n₁ : ℝ)⁻¹ = ((Real.sqrt (n₁ : ℝ))⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n₁)]
  dsimp only [C_quad, C_lin, s₀]
  rw [Real.sqrt_mul (Nat.cast_nonneg n₁)]
  simp only [div_eq_mul_inv, mul_inv, hsq]
  ring

/-- One-sided coordinate upper bound on `innerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t) u v`. -/
theorem innerWeights_paramFlow_apply_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t μ : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ s ∈ Icc 0 t,
      μ ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s)))
    (u : Fin n₀) (v : Fin n₁) :
    innerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t) u v ≤
      innerWeights θ₀ u v +
        (Real.sqrt (n : ℝ) * funcSupNorm Φ * funcSupNorm Φ' *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * ‖datasetCoordVec 𝒳 u‖ /
            (2 * (n₁ : ℝ) * Real.sqrt (n₀ : ℝ))) * (scalarIt t μ) ^ 2 +
        (funcSupNorm Φ' * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * ‖datasetCoordVec 𝒳 u‖ /
          Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v| * scalarIt t μ := by
  have h := (abs_le.mp (abs_innerWeights_paramFlow_sub_le hΦ 𝒳 y θ₀ ht hμ u v)).2
  simp only [innerWeights_sub, Matrix.sub_apply] at h; linarith

/-- Two-sided coordinate perturbation bound on `outerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t)`. -/
theorem abs_outerWeights_linParamFlow_sub_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) (v : Fin n₁) :
    |(outerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t) - outerWeights θ₀).ofLp v| ≤
      (Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ / Real.sqrt (n₁ : ℝ)) *
        scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) :=
  abs_outerWeights_flow_sub_le 𝒳 y θ₀ ht (linParamFlow_zero Φ Φ' 𝒳 y θ₀)
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).continuousAt).continuousOn
    (fun s _ ↦ (hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).hasDerivWithinAt)
    v fun s hs ↦ by
      rw [WithLp.ofLp_neg, Pi.neg_apply, abs_neg, toEuclideanLin_datasetJacobianMatrix]
      have hcoeff : 0 ≤ Real.sqrt (n : ℝ) * funcSupNorm Φ / Real.sqrt (n₁ : ℝ) := by
        have := hΦ.funcSupNorm_nonneg; positivity
      exact (abs_sum_grad_inr_le hΦ 𝒳 _ θ₀ v).trans
        (mul_le_mul_of_nonneg_left (norm_linearizedNetVec_linParamFlow_sub_le Φ Φ' 𝒳 y θ₀ hs.1)
          hcoeff)

/-- One-sided coordinate upper bound on `(outerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t)).ofLp v`. -/
theorem outerWeights_linParamFlow_apply_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) (v : Fin n₁) :
    (outerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t)).ofLp v ≤
      (outerWeights θ₀).ofLp v +
        (Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ / Real.sqrt (n₁ : ℝ)) *
          scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) := by
  have h := (abs_le.mp (abs_outerWeights_linParamFlow_sub_le hΦ 𝒳 y θ₀ ht v)).2
  simp only [WithLp.ofLp_sub, Pi.sub_apply] at h; linarith

/-- Sharp linear-in-`scalarIt` two-sided coordinate bound on
`innerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀) u v` (without a quadratic `scalarIt` term). -/
theorem abs_innerWeights_linParamFlow_sub_le_linear {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t)
    (u : Fin n₀) (v : Fin n₁) :
    |innerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀) u v| ≤
      (funcSupNorm Φ' * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * ‖datasetCoordVec 𝒳 u‖ /
        Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v| *
        scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) := by
  rw [innerWeights_apply]
  set μ₀ := symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
  let C_lin : ℝ := (funcSupNorm Φ' * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * ‖datasetCoordVec 𝒳 u‖ /
    Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v|
  refine abs_coord_flow_sub_le ht (linParamFlow_zero Φ Φ' 𝒳 y θ₀) (by simp)
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).continuousAt).continuousOn
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_scalarIt μ₀ s).continuousAt) |>.continuousOn)
    (fun s _ ↦ (hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).hasDerivWithinAt)
    (fun s _ ↦ ((hasDerivAt_scalarIt μ₀ s).const_mul C_lin).hasDerivWithinAt)
    (Sum.inl (u, v)) fun s hs ↦ ?_
  rw [WithLp.ofLp_neg, Pi.neg_apply, abs_neg, toEuclideanLin_datasetJacobianMatrix]
  have hcoeff : 0 ≤ (funcSupNorm Φ' * ‖datasetCoordVec 𝒳 u‖ /
      Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v| := by
    have := hΦ.funcSupNorm_deriv_nonneg; positivity
  exact (abs_sum_grad_inl_le hΦ 𝒳 _ θ₀ u v).trans ((mul_le_mul_of_nonneg_left
    (norm_linearizedNetVec_linParamFlow_sub_le Φ Φ' 𝒳 y θ₀ hs.1) hcoeff).trans_eq
    (by dsimp only [C_lin, μ₀]; simp only [div_eq_mul_inv]; ring))

/-- Two-term coordinate perturbation bound on `innerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀) u v`
matching the shape of `abs_innerWeights_paramFlow_sub_le`. -/
theorem abs_innerWeights_linParamFlow_sub_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) (u : Fin n₀) (v : Fin n₁) :
    |innerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀) u v| ≤
      (Real.sqrt (n : ℝ) * funcSupNorm Φ * funcSupNorm Φ' *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * ‖datasetCoordVec 𝒳 u‖ /
          (2 * (n₁ : ℝ) * Real.sqrt (n₀ : ℝ))) *
          (scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 2 +
        (funcSupNorm Φ' * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * ‖datasetCoordVec 𝒳 u‖ /
          Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v| *
          scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) := by
  have hlin := abs_innerWeights_linParamFlow_sub_le_linear hΦ 𝒳 y θ₀ ht u v
  have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg
  have hq : 0 ≤ (Real.sqrt (n : ℝ) * funcSupNorm Φ * funcSupNorm Φ' *
      ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * ‖datasetCoordVec 𝒳 u‖ /
      (2 * (n₁ : ℝ) * Real.sqrt (n₀ : ℝ))) *
      (scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 2 := by positivity
  linarith

/-- One-sided coordinate upper bound on `innerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t) u v`. -/
theorem innerWeights_linParamFlow_apply_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) (u : Fin n₀) (v : Fin n₁) :
    innerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t) u v ≤
      innerWeights θ₀ u v +
        (Real.sqrt (n : ℝ) * funcSupNorm Φ * funcSupNorm Φ' *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * ‖datasetCoordVec 𝒳 u‖ /
            (2 * (n₁ : ℝ) * Real.sqrt (n₀ : ℝ))) *
            (scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 2 +
        (funcSupNorm Φ' * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * ‖datasetCoordVec 𝒳 u‖ /
          Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v| *
          scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) := by
  have h := (abs_le.mp (abs_innerWeights_linParamFlow_sub_le hΦ 𝒳 y θ₀ ht u v)).2
  simp only [innerWeights_sub, Matrix.sub_apply] at h; linarith

/-! ### Euclidean and Frobenius Norm Perturbation Corollaries -/

private lemma norm_outerWeights_sub_of_coord_le {w : EuclideanSpace ℝ (Fin n₁)} {R : ℝ}
    (hR : 0 ≤ R) (hw : ∀ v : Fin n₁, |w.ofLp v| ≤ R / Real.sqrt (n₁ : ℝ)) : ‖w‖ ≤ R := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rw [Subsingleton.elim w 0, norm_zero]; exact hR
  · refine le_of_sq_le_sq hR ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ v : Fin n₁, (w.ofLp v) ^ 2
        ≤ ∑ _v : Fin n₁, (R / Real.sqrt (n₁ : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ abs_sq_le_of_abs_le (by positivity) (hw v)
      _ = R ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            Real.sq_sqrt (Nat.cast_nonneg n₁)]
          have hn1_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
          field_simp [hn1_ne]

/-- Euclidean perturbation bound on `outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t) - outerWeights θ₀`. -/
theorem norm_outerWeights_paramFlow_sub_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t μ : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ s ∈ Icc 0 t,
      μ ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s))) :
    ‖outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t) - outerWeights θ₀‖ ≤
      Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * scalarIt t μ :=
  norm_outerWeights_sub_of_coord_le
    (by have := hΦ.funcSupNorm_nonneg; have := scalarIt_nonneg ht μ; positivity)
    fun v ↦ (abs_outerWeights_paramFlow_sub_le hΦ 𝒳 y θ₀ ht hμ v).trans_eq (by ring)

/-- Unconditional linear-in-time bound on `‖outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t)‖`. -/
theorem norm_outerWeights_paramFlow_le_time {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t)‖ ≤
      ‖outerWeights θ₀‖ + Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * t := by
  have hsub : ‖outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t) - outerWeights θ₀‖ ≤
      Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * t := by
    simpa only [scalarIt_zero_right] using norm_outerWeights_paramFlow_sub_le hΦ 𝒳 y θ₀ ht
      (fun s _ ↦ posSemidef_imp_symmLamMin_nonneg (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 _))
  linarith [norm_le_norm_sub_add (outerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t)) (outerWeights θ₀)]

/-- Squared Frobenius perturbation bound on `innerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀)`. -/
theorem norm_innerWeights_paramFlow_sub_sq_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t μ : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ s ∈ Icc 0 t,
      μ ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s))) :
    ‖innerWeights (paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀)‖ ^ 2 ≤
      ((n : ℝ) * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 /
          (2 * (n₁ : ℝ) * (n₀ : ℝ))) *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * (scalarIt t μ) ^ 4 +
        (2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * (scalarIt t μ) ^ 2 := by
  set s₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  rw [frobenius_sq_eq]
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · simp
  · have hsum_eq : ∑ u : Fin n₀, ∑ v : Fin n₁,
          (2 * ((Real.sqrt (n : ℝ) * funcSupNorm Φ * funcSupNorm Φ' * s₀ ^ 2 *
              ‖datasetCoordVec 𝒳 u‖ / (2 * (n₁ : ℝ) * Real.sqrt (n₀ : ℝ))) *
              (scalarIt t μ) ^ 2) ^ 2 +
            2 * ((funcSupNorm Φ' * s₀ * ‖datasetCoordVec 𝒳 u‖ /
              Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v| *
              scalarIt t μ) ^ 2) =
        ((n : ℝ) * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 /
            (2 * (n₁ : ℝ) * (n₀ : ℝ))) * s₀ ^ 4 * (scalarIt t μ) ^ 4 +
          (2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
            ‖outerWeights θ₀‖ ^ 2 * s₀ ^ 2 * (scalarIt t μ) ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · by_cases hn0 : n₀ = 0
        · subst hn0; simp
        · have hn1_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
          have hn0_ne : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
          have hc1 : ∀ u : Fin n₀,
              2 * ((Real.sqrt (n : ℝ) * funcSupNorm Φ * funcSupNorm Φ' * s₀ ^ 2 *
                ‖datasetCoordVec 𝒳 u‖ / (2 * (n₁ : ℝ) * Real.sqrt (n₀ : ℝ))) *
                (scalarIt t μ) ^ 2) ^ 2 =
              ((n : ℝ) * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 * s₀ ^ 4 *
                (scalarIt t μ) ^ 4 / (2 * (n₁ : ℝ) ^ 2 * (n₀ : ℝ))) *
                ‖datasetCoordVec 𝒳 u‖ ^ 2 := by
            intro u; simp only [div_eq_mul_inv, mul_pow, inv_pow,
              Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg n₀), mul_inv]
            field_simp [hn1_ne, hn0_ne]
          simp_rw [hc1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, ← norm_datasetMatrix_sq_eq_sum_coordVec]
          field_simp [hn1_ne, hn0_ne]
      · have hc2 : ∀ (u : Fin n₀) (v : Fin n₁),
            2 * ((funcSupNorm Φ' * s₀ * ‖datasetCoordVec 𝒳 u‖ /
              Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v| *
              scalarIt t μ) ^ 2 =
            (2 * (funcSupNorm Φ') ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ)) * s₀ ^ 2 * (scalarIt t μ) ^ 2) *
              ‖datasetCoordVec 𝒳 u‖ ^ 2 * ((outerWeights θ₀).ofLp v) ^ 2 := by
          intro u v; simp only [div_eq_mul_inv, mul_pow, inv_pow,
            Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₀)), sq_abs]; ring
        simp_rw [hc2]
        exact (sum_coordVec_mul_outer_sq 𝒳 (outerWeights θ₀)
          (2 * (funcSupNorm Φ') ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ)) * s₀ ^ 2 *
            (scalarIt t μ) ^ 2)).trans (by ring)
    refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_).trans_eq hsum_eq
    have huv := abs_innerWeights_paramFlow_sub_le hΦ 𝒳 y θ₀ ht hμ u v
    have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg; have := scalarIt_nonneg ht μ
    exact (abs_sq_le_of_abs_le (by positivity) huv).trans (sq_add_le_two_mul_sq _ _)

/-- Squared Euclidean perturbation bound on `paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀`. -/
theorem norm_paramFlow_sub_sq_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t μ : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ s ∈ Icc 0 t,
      μ ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s))) :
    ‖paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀‖ ^ 2 ≤
      ((n : ℝ) * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 /
          (2 * (n₁ : ℝ) * (n₀ : ℝ))) *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 4 * (scalarIt t μ) ^ 4 +
        (2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * (scalarIt t μ) ^ 2 +
        (n : ℝ) * (funcSupNorm Φ) ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * (scalarIt t μ) ^ 2 := by
  rw [norm_paramSpace_sq, outerWeights_sub]
  have hin := norm_innerWeights_paramFlow_sub_sq_le hΦ 𝒳 y θ₀ ht hμ
  have hout := pow_le_pow_left₀ (norm_nonneg _)
    (norm_outerWeights_paramFlow_sub_le hΦ 𝒳 y θ₀ ht hμ) 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hout
  linarith

/-- Euclidean perturbation bound on `paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀`. -/
theorem norm_paramFlow_sub_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t μ : ℝ} (ht : 0 ≤ t)
    (hμ : ∀ s ∈ Icc 0 t,
      μ ≤ symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ s))) :
    ‖paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀‖ ≤
      (Real.sqrt (n : ℝ) * funcSupNorm Φ * funcSupNorm Φ' * ‖datasetMatrix 𝒳‖ /
          Real.sqrt (2 * (n₁ : ℝ) * (n₀ : ℝ))) *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * (scalarIt t μ) ^ 2 +
        (Real.sqrt 2 * funcSupNorm Φ' * ‖datasetMatrix 𝒳‖ /
          Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖outerWeights θ₀‖ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * scalarIt t μ +
        Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ * scalarIt t μ := by
  set s₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  set I := scalarIt t μ
  have hI : 0 ≤ I := scalarIt_nonneg ht μ
  set T₁ := (Real.sqrt (n : ℝ) * funcSupNorm Φ * funcSupNorm Φ' * ‖datasetMatrix 𝒳‖ /
    Real.sqrt (2 * (n₁ : ℝ) * (n₀ : ℝ))) * s₀ ^ 2 * I ^ 2
  set T₂ := (Real.sqrt 2 * funcSupNorm Φ' * ‖datasetMatrix 𝒳‖ /
    Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ₀‖ * s₀ * I
  set T₃ := Real.sqrt (n : ℝ) * funcSupNorm Φ * s₀ * I
  have := hΦ.funcSupNorm_nonneg; have := hΦ.funcSupNorm_deriv_nonneg
  have hT₁ : 0 ≤ T₁ := by dsimp only [T₁]; positivity
  have hT₂ : 0 ≤ T₂ := by dsimp only [T₂]; positivity
  have hT₃ : 0 ≤ T₃ := by dsimp only [T₃]; positivity
  refine le_of_sq_le_sq (by positivity) ?_
  have hT₁_sq : T₁ ^ 2 = ((n : ℝ) * (funcSupNorm Φ) ^ 2 * (funcSupNorm Φ') ^ 2 *
      ‖datasetMatrix 𝒳‖ ^ 2 / (2 * (n₁ : ℝ) * (n₀ : ℝ))) * s₀ ^ 4 * I ^ 4 := by
    dsimp only [T₁]; rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity)]; ring
  have hT₂_sq : T₂ ^ 2 = (2 * (funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 /
      ((n₁ : ℝ) * (n₀ : ℝ))) * ‖outerWeights θ₀‖ ^ 2 * s₀ ^ 2 * I ^ 2 := by
    dsimp only [T₂]; rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt zero_le_two, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₀))]
  have hT₃_sq : T₃ ^ 2 = (n : ℝ) * (funcSupNorm Φ) ^ 2 * s₀ ^ 2 * I ^ 2 := by
    dsimp only [T₃]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hp := norm_paramFlow_sub_sq_le hΦ 𝒳 y θ₀ ht hμ
  nlinarith [mul_nonneg hT₁ hT₂, mul_nonneg hT₁ hT₃, mul_nonneg hT₂ hT₃]

/-- Euclidean perturbation bound on `outerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t) - outerWeights θ₀`.
-/
theorem norm_outerWeights_linParamFlow_sub_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖outerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t) - outerWeights θ₀‖ ≤
      Real.sqrt (n : ℝ) * funcSupNorm Φ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ *
        scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) :=
  norm_outerWeights_sub_of_coord_le
    (by have := hΦ.funcSupNorm_nonneg; have := scalarIt_nonneg ht
          (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)); positivity)
    fun v ↦ (abs_outerWeights_linParamFlow_sub_le hΦ 𝒳 y θ₀ ht v).trans_eq (by ring)

/-- Sharp squared Frobenius perturbation bound on `innerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀)`.
-/
theorem norm_innerWeights_linParamFlow_sub_sq_le_linear {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖innerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀)‖ ^ 2 ≤
      ((funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
        ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 *
        (scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 2 := by
  set μ₀ := symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
  set s₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  rw [frobenius_sq_eq]
  have hc : ∀ (u : Fin n₀) (v : Fin n₁),
      ((funcSupNorm Φ' * s₀ * ‖datasetCoordVec 𝒳 u‖ /
        Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v| * scalarIt t μ₀) ^ 2 =
      ((funcSupNorm Φ') ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ)) * s₀ ^ 2 * (scalarIt t μ₀) ^ 2) *
        ‖datasetCoordVec 𝒳 u‖ ^ 2 * ((outerWeights θ₀).ofLp v) ^ 2 := by
    intro u v; simp only [div_eq_mul_inv, mul_pow, inv_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₀)), sq_abs]; ring
  calc ∑ u : Fin n₀, ∑ v : Fin n₁,
        (innerWeights (linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀) u v) ^ 2
      ≤ ∑ u : Fin n₀, ∑ v : Fin n₁, ((funcSupNorm Φ' * s₀ * ‖datasetCoordVec 𝒳 u‖ /
          Real.sqrt ((n₁ : ℝ) * (n₀ : ℝ))) * |(outerWeights θ₀).ofLp v| * scalarIt t μ₀) ^ 2 :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
          have := hΦ.funcSupNorm_deriv_nonneg; have := scalarIt_nonneg ht μ₀
          exact abs_sq_le_of_abs_le (by positivity)
            (abs_innerWeights_linParamFlow_sub_le_linear hΦ 𝒳 y θ₀ ht u v)
    _ = _ := by
        simp_rw [hc]
        exact (sum_coordVec_mul_outer_sq 𝒳 (outerWeights θ₀)
          ((funcSupNorm Φ') ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ)) * s₀ ^ 2 *
            (scalarIt t μ₀) ^ 2)).trans (by ring)

/-- Sharp squared Euclidean perturbation bound on `linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀`. -/
theorem norm_linParamFlow_sub_sq_le_linear {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀‖ ^ 2 ≤
      ((funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 *
          (scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 2 +
        (n : ℝ) * (funcSupNorm Φ) ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 *
          (scalarIt t (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 2 := by
  rw [norm_paramSpace_sq, outerWeights_sub]
  have hin := norm_innerWeights_linParamFlow_sub_sq_le_linear hΦ 𝒳 y θ₀ ht
  have hout := pow_le_pow_left₀ (norm_nonneg _)
    (norm_outerWeights_linParamFlow_sub_le hΦ 𝒳 y θ₀ ht) 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hout
  linarith

/-- Quadratic-in-time bound on `‖linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀‖ ^ 2`. -/
theorem norm_linParamFlow_sub_sq_le_time {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {t : ℝ} (ht : 0 ≤ t) :
    ‖linParamFlow Φ Φ' 𝒳 y θ₀ t - θ₀‖ ^ 2 ≤
      ((funcSupNorm Φ') ^ 2 * ‖datasetMatrix 𝒳‖ ^ 2 / ((n₁ : ℝ) * (n₀ : ℝ))) *
          ‖outerWeights θ₀‖ ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 +
        (n : ℝ) * (funcSupNorm Φ) ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * t ^ 2 := by
  refine (norm_linParamFlow_sub_sq_le_linear hΦ 𝒳 y θ₀ ht).trans ?_
  have hsq := scalarIt_symmLamMin_empiricalNTKMatrix_sq_le_time_sq Φ Φ' 𝒳 θ₀ ht
  gcongr

end GronwallCoordinateBounds


end Papers.arxiv_2509_24544
