module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05819.GaussianProp31
public import Papers.arxiv_2504_05819.L2GaussianDesign
public import Papers.arxiv_2504_05819.PolynomialRates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Section 4 Gaussian Specialization, Joint $L^2([0, 1])$ Witness, and Erratum 3 Counterexample

This module completes the formalization of Section 4 (`main.tex`, lines 280–324) by:

* Defining the infinitely Fréchet-differentiable regression function `witnessG` on `L2UnitInterval`
  ($g(u) = \sin \langle \varphi_0, u \rangle$) and verifying uniform derivative bounds
  $\|g^{(k)}(y; \cdot)\| \le 1$ (`contDiff_witnessG`, `norm_iteratedFDeriv_witnessG_le`).
* Specializing Section 4 polynomial convergence rates to Karhunen–Loève Gaussian functional
  covariates (`polynomial_convergence_rate_of_gaussian`) via Propositions 3.1 and 3.2.
* Constructing a joint non-degenerate $L^2([0, 1])$ Gaussian witness satisfying all hypotheses of
  Theorem 3.1 and Section 4 simultaneously (`exists_joint_l2Gaussian_section4_witness`).
* Exhibiting a full $L^2([0, 1])$ counterexample (`erratum3_l2_estimator_counterexample_kappa_gt`)
  showing that `localPolyEstimator` fails $|\hat{g}(x) - g(x)|^2 = \mathcal{O}_P(n^{-\kappa})$
  when the paper's inverted inequality $\kappa > 1 - (8 c_1 + 3) D_0 D_1$ holds at $\kappa = 3$.

## Main declarations

* `Papers.arxiv_2504_05819.witnessG`: smooth regression witness on `L2UnitInterval`.
* `Papers.arxiv_2504_05819.contDiff_witnessG`: $C^\infty$ Fréchet differentiability of
  `witnessG`.
* `Papers.arxiv_2504_05819.norm_iteratedFDeriv_witnessG_le`: uniform derivative bound
  $\|g^{(k)}(y; \cdot)\| \le 1$.
* `Papers.arxiv_2504_05819.polynomial_convergence_rate_of_gaussian`: Section 4 rate theorem
  specialized to Gaussian functional covariates via Propositions 3.1 and 3.2.
* `Papers.arxiv_2504_05819.exists_joint_l2Gaussian_section4_witness`: joint intended-domain
  witness on `L2UnitInterval` for Theorem 3.1 and Section 4.
* `Papers.arxiv_2504_05819.erratum3_l2_estimator_counterexample_kappa_gt`: Erratum 3
  counterexample on `L2UnitInterval` for `localPolyEstimator` at $\kappa = 3$.

## Source correspondence

* Section 4 (`main.tex`, lines 280–324): `polynomial_convergence_rate_of_gaussian`,
  `exists_joint_l2Gaussian_section4_witness`, `erratum3_l2_estimator_counterexample_kappa_gt`.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset ENNReal NNReal
  Matrix

namespace Papers.arxiv_2504_05819

section RegressionWitness

/-- Smooth regression function $g(u) = \sin \langle \varphi_0, u \rangle$ on $L^2([0, 1])$. -/
def witnessG (u : L2UnitInterval) : ℝ :=
  Real.sin ⟪l2UnitIntervalBasis 0, u⟫_ℝ

/-- Definitional unfolding of `witnessG`. -/
theorem witnessG_def (u : L2UnitInterval) :
    witnessG u = Real.sin ⟪l2UnitIntervalBasis 0, u⟫_ℝ := by
  rfl

/-- `witnessG` is infinitely Fréchet-differentiable on `L2UnitInterval`. -/
theorem contDiff_witnessG : ContDiff ℝ ⊤ witnessG := by
  have heq : witnessG = Real.sin ∘ (innerSL ℝ (l2UnitIntervalBasis 0)) := by
    funext u
    rfl
  rw [heq]
  exact Real.contDiff_sin.comp (innerSL ℝ (l2UnitIntervalBasis 0)).contDiff

/-- Uniform bound $\|g^{(k)}(y; \cdot)\| \le 1$ for all orders `k` and points
`y : L2UnitInterval`. -/
theorem norm_iteratedFDeriv_witnessG_le (k : ℕ) (y : L2UnitInterval) :
    ‖iteratedFDeriv ℝ k witnessG y‖ ≤ 1 := by
  let L : L2UnitInterval →L[ℝ] ℝ := innerSL ℝ (l2UnitIntervalBasis 0)
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun u ↦ ?_
    calc
      ‖L u‖ = |⟪l2UnitIntervalBasis 0, u⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖l2UnitIntervalBasis 0‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ = 1 * ‖u‖ := by rw [l2UnitIntervalBasis.orthonormal.1 0]
  have heq : witnessG = Real.sin ∘ L := by
    funext u
    rfl
  rw [heq]
  have hcomp := L.norm_iteratedFDeriv_comp_right_le Real.contDiff_sin y
    (le_top : (k : WithTop ℕ∞) ≤ ⊤)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hcomp
  have hsin := Real.abs_iteratedDeriv_sin_le_one k (L y)
  have hpow : ‖L‖ ^ k ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg L) hL_norm k
  calc
    ‖iteratedFDeriv ℝ k (Real.sin ∘ L) y‖
      ≤ |iteratedDeriv k Real.sin (L y)| * ‖L‖ ^ k := hcomp
    _ ≤ 1 * 1 ^ k := mul_le_mul hsin hpow (by positivity) zero_le_one
    _ = 1 := by simp

end RegressionWitness

section GaussianRateSpecialization

private lemma measurable_gaussianWeightedNorm {J : ℕ} (lam : ℕ → ℝ) :
    Measurable (gaussianWeightedNorm (J := J) lam) := by
  have heq : gaussianWeightedNorm (J := J) lam = fun v : EuclideanSpace ℝ (Fin J) ↦
      Real.sqrt (∑ l : Fin J, ((Real.sqrt (lam l.val))⁻¹ * (WithLp.ofLp v) l) ^ 2) := by
    funext v
    rw [gaussianWeightedNorm_apply, weightedCoordNorm_def]
  rw [heq]
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun l _ ↦
    (measurable_const.mul
      ((continuous_apply l).comp (PiLp.continuous_ofLp 2 (fun _ : Fin J ↦ ℝ))).measurable).pow_const
      2)

private lemma gaussianWeightedNorm_eq_zero {J : ℕ} {lam : ℕ → ℝ} (hlam : ∀ j, 0 < lam j)
    (v : EuclideanSpace ℝ (Fin J)) (hv : gaussianWeightedNorm (J := J) lam v = 0) :
    v = 0 := by
  rw [gaussianWeightedNorm_apply, weightedCoordNorm_def] at hv
  have hsum_nonneg : 0 ≤ ∑ l : Fin J, ((Real.sqrt (lam l.val))⁻¹ * v l) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_zero : ∑ l : Fin J, ((Real.sqrt (lam l.val))⁻¹ * v l) ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ∑ l : Fin J, ((Real.sqrt (lam l.val))⁻¹ * v l) ^ 2 :=
      lt_of_le_of_ne hsum_nonneg (Ne.symm hne)
    exact (Real.sqrt_pos.mpr hpos).ne' hv
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin J)),
      ((Real.sqrt (lam l.val))⁻¹ * v l) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero
  ext l
  have hl : (Real.sqrt (lam l.val))⁻¹ * v l = 0 :=
    sq_eq_zero_iff.mp (hterm l (Finset.mem_univ l))
  have hinv_ne : (Real.sqrt (lam l.val))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (hlam l.val)).ne'
  exact (mul_eq_zero.mp hl).resolve_left hinv_ne

/-- Section 4 polynomial convergence rate specialized to Karhunen–Loève Gaussian functional
covariates (`main.tex`, lines 291–323) via Proposition 3.1
(`gaussianCovariate_hasCondRadialDensityBound`) and Proposition 3.2
(`gaussian_hasExpTailCovariance`). -/
theorem polynomial_convergence_rate_of_gaussian {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (x : H) (φ : HilbertBasis ℕ ℝ H)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c₂Star p_ball σ C_Fre C_Γ1 C_Γ2Star C_Γ2 γ D₀ D₁ κ : ℝ}
    (hc₂Star : 0 < c₂Star) (hp_ball : 0 < p_ball) (hC_Fre : 0 ≤ C_Fre)
    (hΓ1 : 0 < C_Γ1) (hγ : 0 < γ) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hconst_tail : (1 + c₂Star * δ ^ 2) * C_Γ2Star ≤ C_Γ2)
    (hcond44 : 1 < γ * D₀)
    (hcond45 : 1 < 2 * D₁ * (1 - (4 * (1 + 2 * c₂Star) + 1) * D₀))
    (hκ : κ < 1 - (8 * (1 + 2 * c₂Star) + 3) * D₀ * D₁)
    (J : ℕ → ℕ) (hJ_asymp : IsAsympLogPow J D₀)
    {ε₀ η : ℝ} (hε₀ : 0 < ε₀) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 ≤ canonicalK D₁ n ∧ 2 ≤ J n ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (G : GaussianCovariateData P φ)
        (X : Fin n → Ω → H) (Y ε : Fin n → Ω → ℝ),
        (∀ j : Fin n, Measurable (X j)) →
        (∀ j : Fin n, IdentDistrib (X j) G.X₁ P P) →
        (Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P) →
        (∀ j : ℕ, ⟪G.y - x, φ j⟫_ℝ ^ 2 / G.lam j ≤ c₂Star * δ ^ 2) →
        (Summable fun j : ℕ ↦ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * G.lam j) →
        (∑' j : ℕ, Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * G.lam j ≤ C_Γ2Star) →
        (popDesignMatrix P x φ (J n) (canonicalK D₁ n) δ G.X₁).PosDef →
        p_ball ≤ P.real (G.X₁ ⁻¹' localBall x δ) →
        (∀ j j' : Fin n, Integrable (fun ω ↦ ε j ω * ε j' ω) P) →
        (∀ j j' : Fin n, j ≠ j' →
          P[fun ω ↦ ε j ω * ε j' ω |
            ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] =ᵐ[P] 0) →
        (∀ j : Fin n,
          P[fun ω ↦ (ε j ω) ^ 2 |
            ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] ≤ᵐ[P] fun _ ↦ σ ^ 2) →
        ∀ (g : H → ℝ),
        (∀ j : Fin n, ∀ ω, Y j ω = g (X j ω) + ε j ω) →
        (∀ (k : ℕ) (z : H), z ∈ localBall x δ → ContDiffAt ℝ k g z) →
        (∀ (k : ℕ) (y : H), y ∈ localBall x δ → ‖iteratedFDeriv ℝ k g y‖ ≤ C_Fre) →
        ∀ (hK : 1 ≤ canonicalK D₁ n),
        P.real {ω | η * (n : ℝ) ^ (-κ) <
          (localPolyEstimator x φ (J n) (canonicalK D₁ n) hK δ
            (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} < ε₀ := by
  have hc₁ : 0 < 1 + 2 * c₂Star := by positivity
  obtain ⟨N₀, hN₀⟩ := polynomial_convergence_rate x φ hδ0 hδ1 hc₁ one_pos hp_ball hC_Fre
    hΓ1 hγ hD₀ hD₁ hcond44 hcond45 hκ J hJ_asymp hε₀ hη
  refine ⟨N₀, fun n hnN ↦ ?_⟩
  obtain ⟨hK1, hJ2, hmain⟩ := hN₀ n hnN
  refine ⟨hK1, hJ2, fun {Ω} _ P _ G X Y ε hX hident hindep hz hsumm_lam htail_lam hM_pd hball_ge
      hε_int hε_uncorr hε_var g hmodel hg_cd hg_bound hK ↦ ?_⟩
  have hball_pos : 0 < P.real (G.X₁ ⁻¹' localBall x δ) := lt_of_lt_of_le hp_ball hball_ge
  have hcond := gaussianCovariate_hasCondRadialDensityBound G x (by omega : 1 ≤ J n) hδ0 hδ1.le
    hc₂Star hz
  have hcov_tail := gaussian_hasExpTailCovariance G x δ hball_pos hc₂Star.le hz hsumm_lam
    htail_lam hconst_tail
  have hsumm_cov : Summable fun j : ℕ ↦
      Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ := by
    have hnonneg : ∀ j : ℕ, 0 ≤ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) *
        ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ := fun j ↦ by
      refine mul_nonneg (Real.exp_pos _).le ?_
      rw [inner_condCovOp_basis P x δ G.measurable_X₁ φ j]
      exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (setIntegral_nonneg (G.measurable_X₁ (measurableSet_localBall x δ)) fun _ _ ↦ sq_nonneg _)
    have hle : ∀ j : ℕ,
        Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ ≤
          (1 + c₂Star * δ ^ 2) * (Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * G.lam j) := by
      intro j
      have h1 := inner_condCovOp_basis_le_of_gaussian G x δ hball_pos j
      have h2 : ⟪G.y - x, φ j⟫_ℝ ^ 2 ≤ c₂Star * δ ^ 2 * G.lam j :=
        (div_le_iff₀ (G.lam_pos j)).mp (hz j)
      have hexp_nn : 0 ≤ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) := (Real.exp_pos _).le
      calc
        Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ
          ≤ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * (⟪G.y - x, φ j⟫_ℝ ^ 2 + G.lam j) :=
              mul_le_mul_of_nonneg_left h1 hexp_nn
        _ ≤ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * (c₂Star * δ ^ 2 * G.lam j + G.lam j) := by
              gcongr
        _ = (1 + c₂Star * δ ^ 2) * (Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * G.lam j) := by ring
    exact Summable.of_nonneg_of_le hnonneg hle (hsumm_lam.mul_left _)
  exact hmain P (gaussianWeightedNorm (J := J n) G.lam)
    (measurable_gaussianWeightedNorm G.lam) (gaussianWeightedNorm_eq_zero G.lam_pos)
    X G.X₁ Y ε hX G.measurable_X₁ hident hindep hcond hM_pd hball_ge
    hsumm_cov hcov_tail hε_int hε_uncorr hε_var g hmodel hg_cd hg_bound hK

end GaussianRateSpecialization

section JointWitnessAndErratum3

private lemma witness_section4_design_core :
    ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (0 : ℝ) < 1 + 2 * (1 / 2 : ℝ) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 / 4 ∧
      (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 20 ∧ (0 : ℝ) < 1 / 19 ∧ (0 : ℝ) < 39 / 40 ∧
      (1 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) * (1 / 32 : ℝ) ≤ 1 / 16 ∧
      (1 : ℝ) < 20 * (1 / 19) ∧
      (1 : ℝ) < 2 * (39 / 40) * (1 - (4 * (1 + 2 * (1 / 2)) + 1) * (1 / 19)) ∧
      (8 * (1 + 2 * (1 / 2 : ℝ)) + 3) * (1 / 19) * (39 / 40) < 1 ∧
      IsAsympLogPow (canonicalJ (1 / 19)) (1 / 19) ∧
      (3 / 4 : ℝ) ≤ witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2)) ∧
      (∀ j : ℕ, ⟪witnessCovariate.y - 0, l2UnitIntervalBasis j⟫_ℝ ^ 2 /
        witnessCovariate.lam j ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) ∧
      (Summable fun j : ℕ ↦
        Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) * witnessCovariate.lam j) ∧
      (∑' j : ℕ,
        Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) * witnessCovariate.lam j ≤
        1 / 32) ∧
      (Summable fun j : ℕ ↦ Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) *
        ⟪l2UnitIntervalBasis j,
          condCovOp witnessMeasure 0 (1 / 2) witnessCovariate.X₁ (l2UnitIntervalBasis j)⟫_ℝ) ∧
      (∑' j : ℕ, Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) *
        ⟪l2UnitIntervalBasis j,
          condCovOp witnessMeasure 0 (1 / 2) witnessCovariate.X₁ (l2UnitIntervalBasis j)⟫_ℝ ≤
        1 / 16)) ∧
    (∀ {n : ℕ}, 1 ≤ canonicalJ (1 / 19) n → 1 ≤ canonicalK (39 / 40) n →
      HasCondRadialDensityBound witnessMeasure
        (gaussianWeightedNorm (J := canonicalJ (1 / 19) n) witnessCovariate.lam)
        0 l2UnitIntervalBasis (1 / 2) witnessCovariate.X₁ (1 + 2 * (1 / 2)) 1 ∧
      (popDesignMatrix witnessMeasure 0 l2UnitIntervalBasis (canonicalJ (1 / 19) n)
        (canonicalK (39 / 40) n) (1 / 2) witnessCovariate.X₁).PosDef) := by
  have hsmall : (3 / 4 : ℝ) ≤ witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2)) :=
    witness_smallBall_prob_ge
  have hball_pos : 0 < witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2)) :=
    lt_of_lt_of_le (by norm_num) hsmall
  have hz : ∀ j : ℕ, ⟪witnessCovariate.y - 0, l2UnitIntervalBasis j⟫_ℝ ^ 2 /
      witnessCovariate.lam j ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 := by
    intro j
    rw [witnessCovariate_y, sub_zero, inner_zero_left]
    norm_num
  have hsumm_lam : Summable fun j : ℕ ↦
      Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) * witnessCovariate.lam j := by
    simpa only [witnessCovariate_lam] using witnessLam_exp_tail_summable
  have htail_lam : ∑' j : ℕ,
      Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) * witnessCovariate.lam j ≤ 1 / 32 := by
    simpa only [witnessCovariate_lam] using tsum_witnessLam_exp_tail_le
  have hcov_tail := gaussian_hasExpTailCovariance witnessCovariate 0 (1 / 2) hball_pos
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hz hsumm_lam htail_lam
    (by norm_num : (1 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) * (1 / 32 : ℝ) ≤ 1 / 16)
  have hsumm_cov : Summable fun j : ℕ ↦
      Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) *
        ⟪l2UnitIntervalBasis j, condCovOp witnessMeasure 0 (1 / 2)
          witnessCovariate.X₁ (l2UnitIntervalBasis j)⟫_ℝ := by
    have hnonneg : ∀ j : ℕ, 0 ≤ Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) *
        ⟪l2UnitIntervalBasis j, condCovOp witnessMeasure 0 (1 / 2)
          witnessCovariate.X₁ (l2UnitIntervalBasis j)⟫_ℝ := fun j ↦ by
      refine mul_nonneg (Real.exp_pos _).le ?_
      rw [inner_condCovOp_basis witnessMeasure 0 (1 / 2) witnessCovariate.measurable_X₁
        l2UnitIntervalBasis j]
      exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (setIntegral_nonneg (witnessCovariate.measurable_X₁ (measurableSet_localBall 0 (1 / 2)))
          fun _ _ ↦ sq_nonneg _)
    have hle : ∀ j : ℕ,
        Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) *
            ⟪l2UnitIntervalBasis j, condCovOp witnessMeasure 0 (1 / 2)
              witnessCovariate.X₁ (l2UnitIntervalBasis j)⟫_ℝ ≤
          (1 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) *
            (Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) * witnessCovariate.lam j) := by
      intro j
      have h1 := inner_condCovOp_basis_le_of_gaussian witnessCovariate 0 (1 / 2) hball_pos j
      have h2 : ⟪witnessCovariate.y - 0, l2UnitIntervalBasis j⟫_ℝ ^ 2 ≤
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * witnessCovariate.lam j :=
        (div_le_iff₀ (witnessCovariate.lam_pos j)).mp (hz j)
      have hexp_nn : 0 ≤ Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) := (Real.exp_pos _).le
      calc
        Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) *
            ⟪l2UnitIntervalBasis j, condCovOp witnessMeasure 0 (1 / 2)
              witnessCovariate.X₁ (l2UnitIntervalBasis j)⟫_ℝ
          ≤ Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) *
              (⟪witnessCovariate.y - 0, l2UnitIntervalBasis j⟫_ℝ ^ 2 + witnessCovariate.lam j) :=
              mul_le_mul_of_nonneg_left h1 hexp_nn
        _ ≤ Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) *
              ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * witnessCovariate.lam j +
                witnessCovariate.lam j) := by
              gcongr
        _ = (1 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) *
              (Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) * witnessCovariate.lam j) := by
              ring
    exact Summable.of_nonneg_of_le hnonneg hle (hsumm_lam.mul_left _)
  refine ⟨?_, ?_⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, canonicalJ_isAsympLogPow (by norm_num), hsmall, hz, hsumm_lam,
      htail_lam, hsumm_cov, hcov_tail⟩
  · intro n hJn _
    refine ⟨gaussianCovariate_hasCondRadialDensityBound witnessCovariate 0 hJn (by norm_num)
        (by norm_num) (by norm_num) hz,
      witness_popDesignMatrix_posDef (canonicalK (39 / 40) n) hJn⟩

/-- Joint intended-domain non-vacuity witness on `L2UnitInterval` ($L^2([0, 1])$) satisfying all
hypotheses of Theorem 3.1 (`localPolyEstimator_sq_error_isBigOP_sSup`) and Section 4
(`polynomial_convergence_rate` / `polynomial_convergence_rate_of_gaussian`) simultaneously. -/
theorem exists_joint_l2Gaussian_section4_witness :
    let x : L2UnitInterval := 0
    let φ := l2UnitIntervalBasis
    let δ : ℝ := 1 / 2
    let c₂Star : ℝ := 1 / 2
    let c₁ : ℝ := 1 + 2 * c₂Star
    let c₂ : ℝ := 1
    let c₃ : ℝ := Real.exp (1 / 2)
    let p_ball : ℝ := 3 / 4
    let σ : ℝ := 1
    let C_Fre : ℝ := 1
    let C_Γ1 : ℝ := 1 / 2
    let C_Γ2Star : ℝ := 1 / 32
    let C_Γ2 : ℝ := 1 / 16
    let γ : ℝ := 20
    let D₀ : ℝ := 1 / 19
    let D₁ : ℝ := 39 / 40
    let κ : ℝ := 1 / 80
    let J := canonicalJ D₀
    let K := canonicalK D₁
    let g := witnessG
    (0 < δ ∧ δ < 1 ∧ 0 < c₂Star ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ c₃ ∧ 0 < p_ball ∧ 0 ≤ C_Fre ∧
      0 < C_Γ1 ∧ 0 < γ ∧ 0 < D₀ ∧ 0 < D₁ ∧ 0 < κ ∧
      (1 + c₂Star * δ ^ 2) * C_Γ2Star ≤ C_Γ2 ∧ 1 < γ * D₀ ∧
      1 < 2 * D₁ * (1 - (4 * c₁ + 1) * D₀) ∧ (8 * c₁ + 3) * D₀ * D₁ < 1 ∧
      κ < 1 - (8 * c₁ + 3) * D₀ * D₁ ∧ IsAsympLogPow J D₀ ∧
      p_ball ≤ witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall x δ) ∧
      (∀ j : ℕ, ⟪witnessCovariate.y - x, φ j⟫_ℝ ^ 2 / witnessCovariate.lam j ≤ c₂Star * δ ^ 2) ∧
      (Summable fun j : ℕ ↦ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * witnessCovariate.lam j) ∧
      (∑' j : ℕ, Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * witnessCovariate.lam j ≤ C_Γ2Star) ∧
      (Summable fun j : ℕ ↦ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) *
        ⟪φ j, condCovOp witnessMeasure x δ witnessCovariate.X₁ (φ j)⟫_ℝ) ∧
      (∑' j : ℕ, Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) *
        ⟪φ j, condCovOp witnessMeasure x δ witnessCovariate.X₁ (φ j)⟫_ℝ ≤ C_Γ2) ∧
      (∀ (k : ℕ) (z : L2UnitInterval), z ∈ localBall x δ → ContDiffAt ℝ k g z) ∧
      (∀ (k : ℕ) (y : L2UnitInterval), y ∈ localBall x δ → ‖iteratedFDeriv ℝ k g y‖ ≤ C_Fre) ∧
      (∀ m : ℕ, ∑ k ∈ Finset.Ico 1 m,
        δ ^ (k - 1) / ((k - 1).factorial : ℝ) * ‖iteratedFDeriv ℝ k g x‖ ≤ c₃)) ∧
    (∀ {ε₀ η : ℝ}, 0 < ε₀ → 0 < η → ∃ η_T31 > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 ≤ K n ∧ 2 ≤ J n ∧
      (∀ j : Fin n, Measurable (witnessX n j)) ∧
      (∀ j : Fin n, IdentDistrib (witnessX n j) witnessCovariate.X₁ witnessMeasure witnessMeasure) ∧
      (Pairwise fun j j' : Fin n ↦ IndepFun (witnessX n j) (witnessX n j') witnessMeasure) ∧
      HasCondRadialDensityBound witnessMeasure
        (gaussianWeightedNorm (J := J n) witnessCovariate.lam)
        x φ δ witnessCovariate.X₁ c₁ c₂ ∧
      (popDesignMatrix witnessMeasure x φ (J n) (K n) δ witnessCovariate.X₁).PosDef ∧
      (∀ j j' : Fin n, Integrable (fun ω ↦ witnessEps n j ω * witnessEps n j' ω) witnessMeasure) ∧
      (∀ j j' : Fin n, j ≠ j' →
        witnessMeasure[fun ω ↦ witnessEps n j ω * witnessEps n j' ω |
          ⨆ i : Fin n, MeasurableSpace.comap (witnessX n i)
            (inferInstance : MeasurableSpace L2UnitInterval)] =ᵐ[witnessMeasure] 0) ∧
      (∀ j : Fin n,
        witnessMeasure[fun ω ↦ (witnessEps n j ω) ^ 2 |
          ⨆ i : Fin n, MeasurableSpace.comap (witnessX n i)
            (inferInstance : MeasurableSpace L2UnitInterval)] ≤ᵐ[witnessMeasure]
          fun _ ↦ σ ^ 2) ∧
      BddAbove ((fun z ↦ ‖iteratedFDeriv ℝ (K n) g z‖) '' localBall x δ) ∧
      (∀ (hK : 1 ≤ K n),
        witnessMeasure.real {ω | η_T31 * upperBoundRate witnessMeasure g x φ (J n) (K n) (K n) n
            δ c₁ σ (sSup ((fun z ↦ ‖iteratedFDeriv ℝ (K n) g z‖) '' localBall x δ))
            witnessCovariate.X₁ <
          (localPolyEstimator x φ (J n) (K n) hK δ (fun j ↦ witnessX n j ω)
            (fun j ↦ g (witnessX n j ω) + witnessEps n j ω) - g x) ^ 2} < ε₀ ∧
        witnessMeasure.real {ω | η * (n : ℝ) ^ (-κ) <
          (localPolyEstimator x φ (J n) (K n) hK δ (fun j ↦ witnessX n j ω)
            (fun j ↦ g (witnessX n j ω) + witnessEps n j ω) - g x) ^ 2} < ε₀)) := by
  obtain ⟨⟨hδ0, hδ1, hc2s, hc1, hc2, hpb, hG1, hγ, hD0, hD1, hct, h44, h45, h46, hJasymp,
      hsmall, hz, hsumm_lam, htail_lam, hsumm_cov, hcov_tail⟩, hdesign_n⟩ :=
    witness_section4_design_core
  have hg_cd : ∀ (k : ℕ) (z : L2UnitInterval), ContDiffAt ℝ k witnessG z := fun k z ↦
    (contDiff_witnessG.of_le le_top).contDiffAt
  have hg_bound : ∀ (k : ℕ) (y : L2UnitInterval), ‖iteratedFDeriv ℝ k witnessG y‖ ≤ 1 :=
    norm_iteratedFDeriv_witnessG_le
  have hb2 : ∀ m : ℕ, ∑ k ∈ Finset.Ico 1 m,
      (1 / 2 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ) *
        ‖iteratedFDeriv ℝ k witnessG 0‖ ≤ Real.exp (1 / 2) := by
    intro m
    simpa using b2cond_of_sup_norm_iteratedFDeriv_le witnessG 0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      zero_le_one m (fun k _ ↦ hg_bound k 0)
  refine ⟨⟨hδ0, hδ1, hc2s, hc1, hc2, (Real.exp_pos _).le, hpb, zero_le_one, hG1, hγ, hD0, hD1,
      by norm_num, hct, h44, h45, h46, by norm_num, hJasymp, hsmall, hz, hsumm_lam,
      htail_lam, hsumm_cov, hcov_tail, fun k z _ ↦ hg_cd k z, fun k y _ ↦ hg_bound k y, hb2⟩,
    ?_⟩
  intro ε₀ η hε₀ hη
  have hball_pos : 0 < witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2)) :=
    lt_of_lt_of_le (by norm_num) hsmall
  have hT31_all := localPolyEstimator_sq_error_isBigOP_sSup witnessMeasure 0 l2UnitIntervalBasis
    hδ0 hδ1 hc1 hc2 (Real.exp_pos (1 / 2)).le (σ := 1) witnessCovariate.X₁
    witnessCovariate.measurable_X₁ hball_pos hε₀
  obtain ⟨η_T31, hη_T31_pos, hT31⟩ := hT31_all
  obtain ⟨N₀, hN₀⟩ := polynomial_convergence_rate_of_gaussian (H := L2UnitInterval) 0
    l2UnitIntervalBasis hδ0 hδ1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3 / 4)
    zero_le_one hG1 hγ hD0 hD1 hct (by norm_num) (by norm_num) (σ := 1) (κ := 1 / 80)
    (by norm_num) (canonicalJ (1 / 19)) hJasymp hε₀ hη
  refine ⟨η_T31, hη_T31_pos, max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
  have hnN : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
  obtain ⟨hK1, hJ2, hsec4_n⟩ := hN₀ n hnN
  obtain ⟨hcond_n, hpd_n⟩ := hdesign_n (by omega : 1 ≤ canonicalJ (1 / 19) n) hK1
  have hbdd : BddAbove ((fun z ↦ ‖iteratedFDeriv ℝ (canonicalK (39 / 40) n) witnessG z‖) ''
      localBall 0 (1 / 2)) :=
    ⟨1, by rintro _ ⟨y, _, rfl⟩; exact hg_bound _ y⟩
  refine ⟨hK1, hJ2, measurable_witnessX n, identDistrib_witnessX n, pairwise_indepFun_witnessX n,
    hcond_n, hpd_n, integrable_witnessEps_mul n,
    fun j j' hne ↦ condExp_witnessEps_mul_eq_zero n hne,
    condExp_witnessEps_sq_le_one n, hbdd, fun hK ↦ ⟨?_, ?_⟩⟩
  · have hT := hT31 (J := canonicalJ (1 / 19) n) (K := canonicalK (39 / 40) n)
      (β := canonicalK (39 / 40) n) (n := n) hJ2 hK hK le_rfl hn1
      (gaussianWeightedNorm (J := canonicalJ (1 / 19) n) witnessCovariate.lam)
      (measurable_gaussianWeightedNorm witnessCovariate.lam)
      (gaussianWeightedNorm_eq_zero witnessCovariate.lam_pos)
      (witnessX n) (fun j ω ↦ witnessG (witnessX n j ω) + witnessEps n j ω) (witnessEps n)
      (measurable_witnessX n) (identDistrib_witnessX n) (pairwise_indepFun_witnessX n)
      hcond_n hpd_n
      (integrable_witnessEps_mul n) (fun j j' hne ↦ condExp_witnessEps_mul_eq_zero n hne)
      (condExp_witnessEps_sq_le_one n) witnessG (fun _ _ ↦ rfl)
      (fun z _ ↦ hg_cd _ z) hbdd (hb2 (canonicalK (39 / 40) n))
    exact hT
  · exact hsec4_n witnessMeasure witnessCovariate (witnessX n)
      (fun j ω ↦ witnessG (witnessX n j ω) + witnessEps n j ω) (witnessEps n)
      (measurable_witnessX n) (identDistrib_witnessX n) (pairwise_indepFun_witnessX n)
      hz hsumm_lam htail_lam hpd_n hsmall
      (integrable_witnessEps_mul n) (fun j j' hne ↦ condExp_witnessEps_mul_eq_zero n hne)
      (condExp_witnessEps_sq_le_one n) witnessG (fun _ _ ↦ rfl) (fun k z _ ↦ hg_cd k z)
      (fun k y _ ↦ hg_bound k y) hK

private lemma smoothRemainder_const_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    smoothRemainder (fun _ : H ↦ (1 : ℝ)) 1 x y = 0 := by
  simp [smoothRemainder_def]

private lemma dimApproxRemainder_const_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (x y : H) :
    dimApproxRemainder (fun _ : H ↦ (1 : ℝ)) φ J 1 x y = 0 := by
  rw [dimApproxRemainder_def, localPolyApprox_eq_sum_iteratedFDeriv_basisProj φ y contDiffAt_const]
  simp

private lemma truncTaylorCoeffVec_const_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) (φ : HilbertBasis ℕ ℝ H) {J K : ℕ} (hK : 1 ≤ K) :
    truncTaylorCoeffVec (fun _ : H ↦ (1 : ℝ)) x φ J K 1 = zeroIndexVec J K hK := by
  ext k
  by_cases hk : k = ⟨0, zero_mem_multiIndexSet hK⟩
  · subst hk
    rw [truncTaylorCoeffVec_zero _ x φ hK le_rfl, zeroIndexVec_zero]
  · have hk_ne0 : k.1 ≠ 0 := fun h0 ↦ hk (Subtype.ext h0)
    have hdeg_pos : 0 < multiIndexDeg k.1 := by
      by_contra h0
      have hdeg0 : multiIndexDeg k.1 = 0 := by omega
      rw [multiIndexDeg_def] at hdeg0
      have hall := (Finset.sum_eq_zero_iff).mp hdeg0
      exact hk_ne0 (funext fun l ↦ hall l (Finset.mem_univ l))
    have hnot : ¬ multiIndexDeg k.1 < 1 := by omega
    rw [truncTaylorCoeffVec_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      zeroIndexVec_apply_of_ne J K hK hk]

private lemma tikhonovMatrix_zero_zero (J K : ℕ) (hK : 1 ≤ K) :
    tikhonovMatrix J K ⟨0, zero_mem_multiIndexSet hK⟩ ⟨0, zero_mem_multiIndexSet hK⟩ = 1 := by
  rw [tikhonovMatrix_apply_same]
  have hspec := Nat.multinomial_spec Finset.univ (0 : Fin J → ℕ)
  simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.factorial_zero, Finset.prod_const_one,
    one_mul] at hspec
  rw [hspec]
  norm_num

private lemma tikhonovMatrix_mulVec_zeroIndexVec (J K : ℕ) (hK : 1 ≤ K) :
    tikhonovMatrix J K *ᵥ zeroIndexVec J K hK = zeroIndexVec J K hK := by
  ext k
  rw [Matrix.mulVec, dotProduct, zeroIndexVec_def,
    Finset.sum_eq_single ⟨0, zero_mem_multiIndexSet hK⟩]
  · simp only [Pi.single_eq_same, mul_one]
    by_cases hk : k = ⟨0, zero_mem_multiIndexSet hK⟩
    · subst hk
      rw [tikhonovMatrix_zero_zero J K hK, Pi.single_eq_same]
    · rw [tikhonovMatrix_apply_of_ne hk, Pi.single_eq_of_ne hk]
  · intro b _ hb
    simp [hb]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma localPolyEstimator_const_one_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) (φ : HilbertBasis ℕ ℝ H) {J K n : ℕ} (hK : 1 ≤ K)
    (δ : ℝ) (X : Fin n → H) (ε : Fin n → ℝ) :
    localPolyEstimator x φ J K hK δ X (fun j ↦ 1 + ε j) - 1 =
      -dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) +
        varianceTerm x φ J K hK δ X ε := by
  have hdecomp := localPolyEstimator_sub_eq_decomp (fun _ : H ↦ (1 : ℝ)) x φ J K hK le_rfl hK δ
    X (fun j ↦ 1 + ε j) ε (fun _ ↦ rfl)
  have hB1 : biasRegTerm (fun _ : H ↦ (1 : ℝ)) x φ J K hK δ X 1 =
      -dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) := by
    rw [biasRegTerm_def, truncTaylorCoeffVec_const_one x φ hK, tikhonovMatrix_mulVec_zeroIndexVec]
  have hB2 : biasDimTerm (fun _ : H ↦ (1 : ℝ)) x φ J K hK δ X 1 = 0 := by
    rw [biasDimTerm_def]
    have hzero : (fun k : multiIndexSet J K ↦ ∑ j : Fin n, (localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (X j) k.1 *
          dimApproxRemainder (fun _ : H ↦ (1 : ℝ)) φ J 1 x (X j)) (X j)) = 0 := by
      ext k
      simp [dimApproxRemainder_const_one]
    rw [hzero, Matrix.mulVec_zero, dotProduct_zero]
  have hB3 : biasSmoothTerm (fun _ : H ↦ (1 : ℝ)) x φ J K hK δ X 1 = 0 := by
    rw [biasSmoothTerm_def]
    have hzero : (fun k : multiIndexSet J K ↦ ∑ j : Fin n, (localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (X j) k.1 *
          smoothRemainder (fun _ : H ↦ (1 : ℝ)) 1 x (X j)) (X j)) = 0 := by
      ext k
      simp [smoothRemainder_const_one]
    rw [hzero, Matrix.mulVec_zero, dotProduct_zero]
  rw [hdecomp, hB1, hB2, hB3]
  ring

private lemma inv_quad_zeroIndexVec_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) (φ : HilbertBasis ℕ ℝ H) {J K n : ℕ} (hK : 1 ≤ K)
    (δ : ℝ) (X : Fin n → H) :
    1 / ((n : ℝ) + 1) ≤
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) := by
  set B : Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ :=
    designMatrix x φ J K δ X + tikhonovMatrix J K
  set e₀ : multiIndexSet J K → ℝ := zeroIndexVec J K hK
  set u : multiIndexSet J K → ℝ := B⁻¹ *ᵥ e₀
  set c : ℝ := dotProduct e₀ (B *ᵥ e₀)
  set q₀ : ℝ := dotProduct e₀ u
  have hB_pd : B.PosDef := designMatrix_add_tikhonovMatrix_posDef x φ J K δ X
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 ⟨0, zero_mem_multiIndexSet hK⟩
    simp [e₀] at h1
  have hc_pos : 0 < c := by
    have h := hB_pd.dotProduct_mulVec_pos he₀_ne
    simpa [c] using h
  have hBu : B *ᵥ u = e₀ := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB_pd.isUnit),
      Matrix.one_mulVec]
  have hsymm : B.IsSymm := hB_pd.isHermitian.isSymm
  have he₀_sq : dotProduct e₀ e₀ = 1 := by
    dsimp only [e₀]
    rw [dotProduct, zeroIndexVec_def, Finset.sum_eq_single ⟨0, zero_mem_multiIndexSet hK⟩]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have huBe₀ : dotProduct u (B *ᵥ e₀) = 1 := by
    calc
      dotProduct u (B *ᵥ e₀) = dotProduct (Bᵀ *ᵥ u) e₀ := by
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ = dotProduct (B *ᵥ u) e₀ := by rw [hsymm.eq]
      _ = dotProduct e₀ e₀ := by rw [hBu]
      _ = 1 := he₀_sq
  have hue₀ : dotProduct u e₀ = q₀ := dotProduct_comm u e₀
  have hquad_nonneg : 0 ≤ dotProduct (c • u - e₀) (B *ᵥ (c • u - e₀)) := by
    simpa using hB_pd.posSemidef.dotProduct_mulVec_nonneg (c • u - e₀)
  have hquad_eq : dotProduct (c • u - e₀) (B *ᵥ (c • u - e₀)) = c * (c * q₀ - 1) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hBu, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hue₀, he₀_sq, huBe₀]
    ring
  rw [hquad_eq] at hquad_nonneg
  have hcq : 1 ≤ c * q₀ := by
    have : 0 ≤ c * q₀ - 1 := nonneg_of_mul_nonneg_right hquad_nonneg hc_pos
    linarith
  have hc_le : c ≤ (n : ℝ) + 1 := by
    have hc_entry : c = B ⟨0, zero_mem_multiIndexSet hK⟩ ⟨0, zero_mem_multiIndexSet hK⟩ := by
      dsimp [c, e₀]
      rw [dotProduct, zeroIndexVec_def, Finset.sum_eq_single ⟨0, zero_mem_multiIndexSet hK⟩]
      · rw [Pi.single_eq_same, one_mul, Matrix.mulVec, dotProduct,
          Finset.sum_eq_single ⟨0, zero_mem_multiIndexSet hK⟩]
        · simp
        · intro b _ hb; simp [hb]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hM00 : designMatrix x φ J K δ X ⟨0, zero_mem_multiIndexSet hK⟩
        ⟨0, zero_mem_multiIndexSet hK⟩ ≤ (n : ℝ) := by
      rw [designMatrix_def]
      calc
        ∑ j : Fin n, (localBall x δ).indicator
            (fun _ ↦ monomialVal x φ J (X j) 0 * monomialVal x φ J (X j) 0) (X j)
          ≤ ∑ _j : Fin n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hm0 : monomialVal x φ J (X j) 0 = 1 := by
                rw [monomialVal_def]
                simp
              by_cases hj : X j ∈ localBall x δ <;> simp [hj, hm0]
        _ = (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hS00 : tikhonovMatrix J K ⟨0, zero_mem_multiIndexSet hK⟩
        ⟨0, zero_mem_multiIndexSet hK⟩ = 1 := tikhonovMatrix_zero_zero J K hK
    rw [hc_entry]
    change designMatrix x φ J K δ X ⟨0, zero_mem_multiIndexSet hK⟩
        ⟨0, zero_mem_multiIndexSet hK⟩ +
      tikhonovMatrix J K ⟨0, zero_mem_multiIndexSet hK⟩ ⟨0, zero_mem_multiIndexSet hK⟩ ≤
      (n : ℝ) + 1
    linarith
  have h1_le : 1 ≤ ((n : ℝ) + 1) * q₀ := by
    have hq₀_nonneg : 0 ≤ q₀ := by
      have h := hB_pd.inv.posSemidef.dotProduct_mulVec_nonneg e₀
      simpa [q₀, u] using h
    exact hcq.trans (mul_le_mul_of_nonneg_right hc_le hq₀_nonneg)
  exact (div_le_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr h1_le

private lemma measurable_matrix_inv_entry {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (A : Ω → Matrix ι ι ℝ) (hA : ∀ i j, Measurable fun ω ↦ A ω i j)
    (i j : ι) :
    Measurable fun ω ↦ (A ω)⁻¹ i j := by
  have hdet : ∀ (B : Ω → Matrix ι ι ℝ), (∀ a b, Measurable fun ω ↦ B ω a b) →
      Measurable fun ω ↦ (B ω).det := fun B hB ↦ by
    have heq : (fun ω ↦ (B ω).det) =
        fun ω ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ a : ι, B ω (σ a) a := by
      funext ω
      exact Matrix.det_apply' (B ω)
    rw [heq]
    exact Finset.measurable_sum _ fun σ _ ↦
      measurable_const.mul (Finset.measurable_prod _ fun a _ ↦ hB (σ a) a)
  have hadj : Measurable fun ω ↦ (A ω).adjugate i j := by
    have heq : (fun ω ↦ (A ω).adjugate i j) =
        fun ω ↦ ((A ω).updateRow j (Pi.single i 1)).det := by
      funext ω
      exact Matrix.adjugate_apply (A ω) i j
    rw [heq]
    refine hdet _ fun a b ↦ ?_
    by_cases haj : a = j
    · subst haj
      simp [Matrix.updateRow_self, measurable_const]
    · simp only [Matrix.updateRow_ne haj]
      exact hA a b
  have hinv : (fun ω ↦ (A ω)⁻¹ i j) = fun ω ↦ ((A ω).det)⁻¹ * (A ω).adjugate i j := by
    funext ω
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hinv]
  exact (hdet A hA).inv.mul hadj

private lemma measurable_varianceTerm_witness (J K n : ℕ) (hK : 1 ≤ K) (δ : ℝ) :
    Measurable fun ω : WitnessSpace ↦
      varianceTerm 0 l2UnitIntervalBasis J K hK δ
        (fun j ↦ witnessX n j ω) (fun j ↦ witnessEps n j ω) := by
  have hmon : ∀ (j : Fin n) (k : Fin J → ℕ),
      Measurable fun ω : WitnessSpace ↦
        monomialVal (0 : L2UnitInterval) l2UnitIntervalBasis J (witnessX n j ω) k := by
    intro j k
    simp_rw [monomialVal_def]
    refine Finset.measurable_prod _ fun l _ ↦ ?_
    have hcont : Continuous (fun y : L2UnitInterval ↦
        ⟪y - 0, l2UnitIntervalBasis l.val⟫_ℝ ^ k l) :=
      ((continuous_id.sub continuous_const).inner continuous_const).pow (k l)
    exact (hcont.measurable.comp (measurable_witnessX n j))
  have hB : ∀ k k' : multiIndexSet J K,
      Measurable fun ω : WitnessSpace ↦
        (designMatrix (0 : L2UnitInterval) l2UnitIntervalBasis J K δ
            (fun j ↦ witnessX n j ω) + tikhonovMatrix J K) k k' := by
    intro k k'
    change Measurable fun ω : WitnessSpace ↦
      designMatrix (0 : L2UnitInterval) l2UnitIntervalBasis J K δ
        (fun j ↦ witnessX n j ω) k k' + tikhonovMatrix J K k k'
    simp only [designMatrix_def]
    refine Measurable.add (Finset.measurable_sum _ fun j _ ↦ ?_) measurable_const
    have hind : (fun ω : WitnessSpace ↦ (localBall (0 : L2UnitInterval) δ).indicator
        (fun _ ↦ monomialVal 0 l2UnitIntervalBasis J (witnessX n j ω) k.1 *
          monomialVal 0 l2UnitIntervalBasis J (witnessX n j ω) k'.1)
        (witnessX n j ω)) =
        (fun ω : WitnessSpace ↦ (witnessX n j ⁻¹' localBall 0 δ).indicator
          (fun ω' ↦ monomialVal 0 l2UnitIntervalBasis J (witnessX n j ω') k.1 *
            monomialVal 0 l2UnitIntervalBasis J (witnessX n j ω') k'.1) ω) := by
      funext ω
      by_cases hω : witnessX n j ω ∈ localBall (0 : L2UnitInterval) δ <;> simp [hω]
    rw [hind]
    exact ((hmon j k.1).mul (hmon j k'.1)).indicator
      ((measurable_witnessX n j) (measurableSet_localBall 0 δ))
  have hinv := measurable_matrix_inv_entry
    (fun ω ↦ designMatrix (0 : L2UnitInterval) l2UnitIntervalBasis J K δ
        (fun j ↦ witnessX n j ω) + tikhonovMatrix J K)
    hB
  have hrε : ∀ k' : multiIndexSet J K,
      Measurable fun ω : WitnessSpace ↦
        ∑ j : Fin n, (localBall (0 : L2UnitInterval) δ).indicator
          (fun _ ↦ monomialVal 0 l2UnitIntervalBasis J (witnessX n j ω) k'.1 *
            witnessEps n j ω) (witnessX n j ω) := by
    intro k'
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hind : (fun ω : WitnessSpace ↦ (localBall (0 : L2UnitInterval) δ).indicator
        (fun _ ↦ monomialVal 0 l2UnitIntervalBasis J (witnessX n j ω) k'.1 *
          witnessEps n j ω) (witnessX n j ω)) =
        (fun ω : WitnessSpace ↦ (witnessX n j ⁻¹' localBall 0 δ).indicator
          (fun ω' ↦ monomialVal 0 l2UnitIntervalBasis J (witnessX n j ω') k'.1 *
            witnessEps n j ω') ω) := by
      funext ω
      by_cases hω : witnessX n j ω ∈ localBall (0 : L2UnitInterval) δ <;> simp [hω]
    rw [hind]
    exact ((hmon j k'.1).mul (measurable_witnessEps n j)).indicator
      ((measurable_witnessX n j) (measurableSet_localBall 0 δ))
  simp_rw [varianceTerm_def, dotProduct, Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_
  exact Finset.measurable_sum _ fun k' _ ↦ (hinv k k').mul (hrε k')

private lemma measureReal_varianceTerm_nonpos_ge_half (J K n : ℕ) (hK : 1 ≤ K) (δ : ℝ) :
    (1 / 2 : ℝ) ≤ witnessMeasure.real {ω : WitnessSpace |
      varianceTerm 0 l2UnitIntervalBasis J K hK δ
        (fun j ↦ witnessX n j ω) (fun j ↦ witnessEps n j ω) ≤ 0} := by
  let V : WitnessSpace → ℝ := fun ω ↦
    varianceTerm 0 l2UnitIntervalBasis J K hK δ
      (fun j ↦ witnessX n j ω) (fun j ↦ witnessEps n j ω)
  let T : WitnessSpace → WitnessSpace := fun ω ↦ (ω.1, fun i ↦ -ω.2 i)
  have hV_flip : ∀ ω : WitnessSpace, V (T ω) = -V ω := by
    intro ω
    have hX_eq : (fun j ↦ witnessX n j (T ω)) = fun j ↦ witnessX n j ω := by
      funext j
      exact witnessX_pair_fst n j ω.1 (fun i ↦ -ω.2 i) ω.2
    have hE_eq : (fun j ↦ witnessEps n j (T ω)) = fun j ↦ -witnessEps n j ω := by
      funext j
      change witnessEps n j (ω.1, fun i ↦ -ω.2 i) = -witnessEps n j (ω.1, ω.2)
      simp only [witnessEps_pair_snd]
    change varianceTerm 0 l2UnitIntervalBasis J K hK δ
        (fun j ↦ witnessX n j (T ω)) (fun j ↦ witnessEps n j (T ω)) = -V ω
    dsimp only [V]
    rw [hX_eq, hE_eq, varianceTerm_def, varianceTerm_def]
    have hrε_neg : (fun k : multiIndexSet J K ↦
        ∑ j : Fin n, (localBall (0 : L2UnitInterval) δ).indicator
          (fun _ ↦ monomialVal 0 l2UnitIntervalBasis J (witnessX n j ω) k.1 *
            -witnessEps n j ω) (witnessX n j ω)) =
        -(fun k : multiIndexSet J K ↦
          ∑ j : Fin n, (localBall (0 : L2UnitInterval) δ).indicator
            (fun _ ↦ monomialVal 0 l2UnitIntervalBasis J (witnessX n j ω) k.1 *
              witnessEps n j ω) (witnessX n j ω)) := by
      ext k
      rw [Pi.neg_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hω : witnessX n j ω ∈ localBall (0 : L2UnitInterval) δ <;> simp [hω]
    rw [hrε_neg, Matrix.mulVec_neg, dotProduct_neg]
  have hpre : T ⁻¹' {ω : WitnessSpace | V ω ≤ 0} = {ω : WitnessSpace | 0 ≤ V ω} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, hV_flip ω, neg_nonpos]
  have hmeas_V : Measurable V := measurable_varianceTerm_witness J K n hK δ
  have hS_meas : MeasurableSet {ω : WitnessSpace | V ω ≤ 0} :=
    measurableSet_le hmeas_V measurable_const
  have hmeas_eq : witnessMeasure.real {ω : WitnessSpace | 0 ≤ V ω} =
      witnessMeasure.real {ω : WitnessSpace | V ω ≤ 0} := by
    rw [← hpre, Measure.real, Measure.real,
      measurePreserving_flip_witnessMeasure.measure_preimage hS_meas.nullMeasurableSet]
  have huniv_sub : (univ : Set WitnessSpace) ⊆
      {ω : WitnessSpace | V ω ≤ 0} ∪ {ω : WitnessSpace | 0 ≤ V ω} := by
    intro ω _
    rcases le_total (V ω) 0 with hle | hge
    · exact Or.inl hle
    · exact Or.inr hge
  have huniv_le : (1 : ℝ) ≤ witnessMeasure.real {ω : WitnessSpace | V ω ≤ 0} +
      witnessMeasure.real {ω : WitnessSpace | 0 ≤ V ω} := by
    calc
      (1 : ℝ) = witnessMeasure.real (univ : Set WitnessSpace) := probReal_univ.symm
      _ ≤ witnessMeasure.real ({ω : WitnessSpace | V ω ≤ 0} ∪ {ω : WitnessSpace | 0 ≤ V ω}) :=
          measureReal_mono huniv_sub
      _ ≤ witnessMeasure.real {ω : WitnessSpace | V ω ≤ 0} +
            witnessMeasure.real {ω : WitnessSpace | 0 ≤ V ω} :=
          measureReal_union_le _ _
  linarith

/-- Erratum 3 full `L2UnitInterval` estimator counterexample (`main.tex`, lines 317, 322):
under all standing hypotheses of Section 4 on `L2UnitInterval` (with `g ≡ 1`, `δ = 1/2`, `c₁ = 2`,
`c₂ = 1`, `γ = 20`, `D₀ = 1/19`, `D₁ = 39/40`, `p_ball = 3/4`, `σ = 1`, `C_Fre = 1`), the
paper's inverted exponent inequality $\kappa > 1 - (8 c_1 + 3) D_0 D_1$ holds at $\kappa = 3$,
yet `localPolyEstimator` fails $|\hat{g}(0) - g(0)|^2 = \mathcal{O}_P(n^{-3})$: for every
$\eta > 0$ and all sufficiently large $n$, the tail probability of exceeding $\eta n^{-3}$ is at
least $1 / 2$. -/
theorem erratum3_l2_estimator_counterexample_kappa_gt :
    let δ : ℝ := 1 / 2
    let c₂Star : ℝ := 1 / 2
    let c₁ : ℝ := 1 + 2 * c₂Star
    let c₂ : ℝ := 1
    let p_ball : ℝ := 3 / 4
    let σ : ℝ := 1
    let C_Fre : ℝ := 1
    let C_Γ1 : ℝ := 1 / 2
    let C_Γ2Star : ℝ := 1 / 32
    let C_Γ2 : ℝ := 1 / 16
    let γ : ℝ := 20
    let D₀ : ℝ := 1 / 19
    let D₁ : ℝ := 39 / 40
    let κ : ℝ := 3
    let g : L2UnitInterval → ℝ := fun _ ↦ 1
    (1 - (8 * c₁ + 3) * D₀ * D₁ < κ) ∧
    (0 < δ ∧ δ < 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < p_ball ∧ 0 ≤ C_Fre ∧ 0 < C_Γ1 ∧ 0 < γ ∧
      0 < D₀ ∧ 0 < D₁ ∧ (1 + c₂Star * δ ^ 2) * C_Γ2Star ≤ C_Γ2 ∧ 1 < γ * D₀ ∧
      1 < 2 * D₁ * (1 - (4 * c₁ + 1) * D₀) ∧ (8 * c₁ + 3) * D₀ * D₁ < 1 ∧
      IsAsympLogPow (canonicalJ D₀) D₀ ∧
      p_ball ≤ witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall 0 δ) ∧
      (Summable fun j : ℕ ↦ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) *
        ⟪l2UnitIntervalBasis j,
          condCovOp witnessMeasure 0 δ witnessCovariate.X₁ (l2UnitIntervalBasis j)⟫_ℝ) ∧
      (∑' j : ℕ, Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) *
        ⟪l2UnitIntervalBasis j,
          condCovOp witnessMeasure 0 δ witnessCovariate.X₁ (l2UnitIntervalBasis j)⟫_ℝ ≤ C_Γ2) ∧
      (∀ (k : ℕ) (z : L2UnitInterval), z ∈ localBall 0 δ → ContDiffAt ℝ k g z) ∧
      (∀ (k : ℕ) (y : L2UnitInterval), y ∈ localBall 0 δ → ‖iteratedFDeriv ℝ k g y‖ ≤ C_Fre)) ∧
    (∀ {η : ℝ}, 0 < η → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 ≤ canonicalK D₁ n ∧ 2 ≤ canonicalJ D₀ n ∧
      (∀ j : Fin n, Measurable (witnessX n j)) ∧
      (∀ j : Fin n, IdentDistrib (witnessX n j) witnessCovariate.X₁ witnessMeasure witnessMeasure) ∧
      (Pairwise fun j j' : Fin n ↦ IndepFun (witnessX n j) (witnessX n j') witnessMeasure) ∧
      HasCondRadialDensityBound witnessMeasure
        (gaussianWeightedNorm (J := canonicalJ D₀ n) witnessCovariate.lam)
        0 l2UnitIntervalBasis δ witnessCovariate.X₁ c₁ c₂ ∧
      (popDesignMatrix witnessMeasure 0 l2UnitIntervalBasis (canonicalJ D₀ n)
        (canonicalK D₁ n) δ witnessCovariate.X₁).PosDef ∧
      (∀ j j' : Fin n, Integrable (fun ω ↦ witnessEps n j ω * witnessEps n j' ω) witnessMeasure) ∧
      (∀ j j' : Fin n, j ≠ j' →
        witnessMeasure[fun ω ↦ witnessEps n j ω * witnessEps n j' ω |
          ⨆ i : Fin n, MeasurableSpace.comap (witnessX n i)
            (inferInstance : MeasurableSpace L2UnitInterval)] =ᵐ[witnessMeasure] 0) ∧
      (∀ j : Fin n,
        witnessMeasure[fun ω ↦ (witnessEps n j ω) ^ 2 |
          ⨆ i : Fin n, MeasurableSpace.comap (witnessX n i)
            (inferInstance : MeasurableSpace L2UnitInterval)] ≤ᵐ[witnessMeasure]
          fun _ ↦ σ ^ 2) ∧
      ∀ (hK : 1 ≤ canonicalK D₁ n),
        (1 / 2 : ℝ) ≤ witnessMeasure.real {ω | η * (n : ℝ) ^ (-κ) <
          (localPolyEstimator 0 l2UnitIntervalBasis (canonicalJ D₀ n) (canonicalK D₁ n) hK δ
            (fun j ↦ witnessX n j ω) (fun j ↦ g (witnessX n j ω) + witnessEps n j ω) -
            g 0) ^ 2}) := by
  obtain ⟨⟨hδ0, hδ1, _, hc1, hc2, hpb, hG1, hγ, hD0, hD1, hct, h44, h45, h46, hJasymp,
      hsmall, _, _, _, hsumm_cov, hcov_tail⟩, hdesign_n⟩ :=
    witness_section4_design_core
  have hg_cd : ∀ (k : ℕ) (z : L2UnitInterval),
      ContDiffAt ℝ k (fun _ : L2UnitInterval ↦ (1 : ℝ)) z :=
    fun _ _ ↦ contDiffAt_const
  have hg_bound : ∀ (k : ℕ) (y : L2UnitInterval),
      ‖iteratedFDeriv ℝ k (fun _ : L2UnitInterval ↦ (1 : ℝ)) y‖ ≤ 1 := by
    intro k y
    rcases k with _ | k'
    · refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m ↦ ?_
      simp
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]
      simp
  refine ⟨by norm_num, ⟨hδ0, hδ1, hc1, hc2, hpb, zero_le_one, hG1, hγ, hD0, hD1, hct, h44, h45,
      h46, hJasymp, hsmall, hsumm_cov, hcov_tail, fun k z _ ↦ hg_cd k z,
      fun k y _ ↦ hg_bound k y⟩, ?_⟩
  intro η hη
  have hK_ev := eventually_one_le_canonicalK (by norm_num : (0 : ℝ) < 39 / 40)
  have hJ_ev := eventually_two_le_of_isAsympLogPow (by norm_num : (0 : ℝ) < 1 / 19) hJasymp
  have hcomb_ev := (eventually_ge_atTop (max 1 (Nat.ceil (4 * η) + 1))).and (hK_ev.and hJ_ev)
  rw [eventually_atTop] at hcomb_ev
  obtain ⟨N₀, hN₀⟩ := hcomb_ev
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn_ge, hK1, hJ2⟩ := hN₀ n hn
  obtain ⟨hcond_n, hpd_n⟩ := hdesign_n (by omega : 1 ≤ canonicalJ (1 / 19) n) hK1
  refine ⟨hK1, hJ2, measurable_witnessX n, identDistrib_witnessX n, pairwise_indepFun_witnessX n,
    hcond_n, hpd_n, integrable_witnessEps_mul n,
    fun j j' hne ↦ condExp_witnessEps_mul_eq_zero n hne,
    condExp_witnessEps_sq_le_one n, ?_⟩
  intro hK
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_gt_4η : 4 * η < (n : ℝ) := by
    have hceil : Nat.ceil (4 * η) + 1 ≤ n := le_trans (le_max_right _ _) hn_ge
    have h1 : (4 * η) ≤ (Nat.ceil (4 * η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * η) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
    linarith
  have hrate_lt : η * (n : ℝ) ^ (-3 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    have hnp1_sq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    have hnum_lt : η * ((n : ℝ) + 1) ^ 2 < (n : ℝ) ^ 3 := by
      calc
        η * ((n : ℝ) + 1) ^ 2 ≤ η * (4 * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hnp1_sq hη.le
        _ = (4 * η) * (n : ℝ) ^ 2 := by ring
        _ < (n : ℝ) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hn_gt_4η (sq_pos_of_pos hn_pos)
        _ = (n : ℝ) ^ 3 := by ring
    rw [← div_eq_mul_inv, div_lt_div_iff₀ (pow_pos hn_pos 3) (by positivity), one_mul]
    exact hnum_lt
  have hsub : {ω : WitnessSpace |
      varianceTerm 0 l2UnitIntervalBasis (canonicalJ (1 / 19) n) (canonicalK (39 / 40) n) hK
        (1 / 2) (fun j ↦ witnessX n j ω) (fun j ↦ witnessEps n j ω) ≤ 0} ⊆
      {ω : WitnessSpace | η * (n : ℝ) ^ (-3 : ℝ) <
        (localPolyEstimator 0 l2UnitIntervalBasis (canonicalJ (1 / 19) n)
          (canonicalK (39 / 40) n) hK (1 / 2) (fun j ↦ witnessX n j ω)
          (fun j ↦ (1 : ℝ) + witnessEps n j ω) - 1) ^ 2} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [localPolyEstimator_const_one_sub]
    set q₀ := dotProduct (zeroIndexVec (canonicalJ (1 / 19) n) (canonicalK (39 / 40) n) hK)
      ((designMatrix (0 : L2UnitInterval) l2UnitIntervalBasis (canonicalJ (1 / 19) n)
        (canonicalK (39 / 40) n) (1 / 2) (fun j ↦ witnessX n j ω) +
        tikhonovMatrix (canonicalJ (1 / 19) n) (canonicalK (39 / 40) n))⁻¹ *ᵥ
        zeroIndexVec (canonicalJ (1 / 19) n) (canonicalK (39 / 40) n) hK)
    set V := varianceTerm 0 l2UnitIntervalBasis (canonicalJ (1 / 19) n)
      (canonicalK (39 / 40) n) hK (1 / 2) (fun j ↦ witnessX n j ω) (fun j ↦ witnessEps n j ω)
    have hq₀ : 1 / ((n : ℝ) + 1) ≤ q₀ :=
      inv_quad_zeroIndexVec_ge (0 : L2UnitInterval) l2UnitIntervalBasis hK (1 / 2)
        (fun j ↦ witnessX n j ω)
    have hle_neg : -q₀ + V ≤ -(1 / ((n : ℝ) + 1)) := by linarith
    have hsq_ge : 1 / ((n : ℝ) + 1) ^ 2 ≤ (-q₀ + V) ^ 2 := by
      have hnonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      calc
        1 / ((n : ℝ) + 1) ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := by rw [one_div, one_div, inv_pow]
        _ ≤ (-q₀ + V) ^ 2 := by nlinarith
    exact lt_of_lt_of_le hrate_lt hsq_ge
  exact (measureReal_varianceTerm_nonpos_ge_half (canonicalJ (1 / 19) n)
    (canonicalK (39 / 40) n) n hK (1 / 2)).trans (measureReal_mono hsub)

end JointWitnessAndErratum3

end Papers.arxiv_2504_05819
