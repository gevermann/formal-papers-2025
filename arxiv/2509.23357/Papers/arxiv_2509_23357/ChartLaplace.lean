module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.LaplaceSecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Probability.Density

/-!
# Chart Laplace Infrastructure and Second-Order Trace Cancellation

Chart-level analytic, measure-theoretic, and Taylor-remainder primitives supporting Appendix E.2
Theorem 17 of `arXiv:2509.23357v2` inside `namespace Papers.«arxiv-2509.23357»` under standard Lean
axioms.

## Main declarations

- `centeredMoment`, `localPullbackDensity`, `localTangentApproxProj`, `localUpsilon`, `barF2`:
  centered moments $\|\mu\|_m = \mathbb{E}_{y\sim\mu}\|y - x\|^m$, chart pullback density
  $\lambda(z) = \|\det\mathrm{D}\psi(z)\|\rho(\psi(z))$, local tangent projector
  $P_0 = \psi'(0)\Sigma^{-1}\psi'(0)^\top$, tail factor $\Upsilon(\sigma; \Sigma, \delta)$, and
  product integrand $\bar{f}_2^{jl}$.
- `opNorm_le_mul_of_basis_entry_le`, `localUpsilon_tendsto_zero`: matrix-entry operator norm bound
  and polynomial tail decay of $\Upsilon(\sigma; \Sigma, \delta)$ as $\sigma \to 0^+$.
- `measurableSet_image_of_isOpen`, `integrableOn_and_integral_chart`, `contDiffOn_normDet_fderiv`:
  open-chart Borel measurability, area-formula change of variables, and $C^2$ smoothness of the
  surface distortion factor.
- `hessianMatrix_half_norm_sub_comp_zero`, `abs_firstTaylorRemainder_le`,
  `abs_laplaceSecondRemainder_mul_le`, `laplaceSecondOrderCoeff_barF2_eq`: chart exponent Hessian
  formula (`eq:Sigma`), quadratic/cubic Taylor remainder bounds, and trace cancellation identity
  $A_2(\bar{f}_2^{jl}, h) = \lambda(0)^2 \langle e_j, P_0 e_l\rangle$.

## Source correspondence

- Appendix E.2 (`thm:projectionScoreJacobian`, eqs. `eq:Sigma`, `eq:laplaceIntegrand01`,
  `eq:laplaceIntegrand2`, lines 1663–1866 of `iclr2026_conference_camera.tex` in
  `arXiv:2509.23357v2`).
-/

public section

namespace Papers.arxiv_2509_23357

open Asymptotics Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace Topology

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E2 (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Definitions, Tail Decay, and Matrix-Entry Operator Norm Bound -/

/-- Centered $m$-th moment $\|\mu\|_m = \int \|y - x\|^m\,\mathrm{d}\mu(y)$. -/
@[expose] def centeredMoment {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) : ℝ :=
  ∫ y, ‖y - x‖ ^ m ∂μ

/-- Definitional unfolding of `centeredMoment`. -/
theorem centeredMoment_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    centeredMoment μ x m = ∫ y, ‖y - x‖ ^ m ∂μ := rfl

/-- Nonnegativity of `centeredMoment`. -/
theorem centeredMoment_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) : 0 ≤ centeredMoment μ x m :=
  integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) m

/-- Integrability of $\|y - x\|$ from finite second moment on a probability measure. -/
theorem integrable_norm_sub_of_sq {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {x : EuclideanSpace ℝ (Fin d)}
    (hsq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ) :
    Integrable (fun y ↦ ‖y - x‖) μ := by
  refine ((integrable_const (1 : ℝ)).add hsq).mono'
    (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [sq_nonneg (‖y - x‖ - 1)]

/-- Chart pullback density $\lambda(z) = \|\det \mathrm{D}\psi(z)\| \cdot \rho(\psi(z))$. -/
@[expose] def localPullbackDensity {d k : ℕ}
    (ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (fderiv ℝ ψ z).normDet * ρ (ψ z)

/-- Definitional unfolding of `localPullbackDensity`. -/
theorem localPullbackDensity_def {d k : ℕ}
    (ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    localPullbackDensity ψ ρ z = (fderiv ℝ ψ z).normDet * ρ (ψ z) := rfl

/-- Local tangent projector $P_0 = \psi'(0)\Sigma^{-1}\psi'(0)^\top$ associated with chart $\psi$
and Hessian $\Sigma = \nabla^2(\frac{1}{2}\|x - \psi(\cdot)\|^2)(0)$. -/
@[expose] def localTangentApproxProj {d k : ℕ}
    (ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let SigmaM := hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0
  (fderiv ℝ ψ 0).comp ((Matrix.toEuclideanCLM (𝕜 := ℝ) SigmaM⁻¹).comp (fderiv ℝ ψ 0).adjoint)

/-- Definitional unfolding of `localTangentApproxProj`. -/
theorem localTangentApproxProj_def {d k : ℕ}
    (ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    localTangentApproxProj ψ x =
      (fderiv ℝ ψ 0).comp ((Matrix.toEuclideanCLM (𝕜 := ℝ)
        (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0)⁻¹).comp
          (fderiv ℝ ψ 0).adjoint) := rfl

/-- Outer-region exponential tail factor
$\Upsilon(\sigma; \Sigma, \delta) = \frac{\sqrt{\det\Sigma}}{Z_\sigma^{(k)}}
e^{-\delta/(2\sigma^2)}$. -/
@[expose] def localUpsilon {k : ℕ} (σ : ℝ) (SigmaM : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ) : ℝ :=
  (Real.sqrt SigmaM.det / gaussianNormConst k σ) * Real.exp (-δ / (2 * σ ^ 2))

/-- Definitional unfolding of `localUpsilon`. -/
theorem localUpsilon_def {k : ℕ} (σ : ℝ) (SigmaM : Matrix (Fin k) (Fin k) ℝ) (δ : ℝ) :
    localUpsilon σ SigmaM δ =
      (Real.sqrt SigmaM.det / gaussianNormConst k σ) * Real.exp (-δ / (2 * σ ^ 2)) := rfl

/-- Component $(j, l)$ of the product Laplace integrand $\bar{f}_2$ in
`eq:laplaceIntegrand2`. -/
@[expose] def barF2 {d k : ℕ} (ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin k) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j l : Fin d)
    (z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  lam z.1 * lam z.2 * ((ψ z.1 j - x j) * (ψ z.1 l - x l) - (ψ z.1 j - x j) * (ψ z.2 l - x l))

/-- Definitional unfolding of `barF2`. -/
theorem barF2_def {d k : ℕ} (ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin k) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j l : Fin d)
    (z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
    barF2 ψ lam x j l z =
      lam z.1 * lam z.2 *
        ((ψ z.1 j - x j) * (ψ z.1 l - x l) - (ψ z.1 j - x j) * (ψ z.2 l - x l)) := rfl

/-- Operator norm bound $\|T\|_{\mathrm{op}} \le d M$ from uniform matrix-entry bounds
$|\langle e_j, T e_l\rangle| \le M$. -/
theorem opNorm_le_mul_of_basis_entry_le {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j l : Fin d,
      |⟪EuclideanSpace.single j (1 : ℝ), T (EuclideanSpace.single l 1)⟫| ≤ M) :
    ‖T‖ ≤ (d : ℝ) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : v = ∑ l : Fin d, v l • EuclideanSpace.single l (1 : ℝ) := by
    ext l; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  have hcoord : ∀ j : Fin d, |(T v) j| ≤ M * ∑ l : Fin d, |v l| := fun j ↦ by
    have hev : (T v) j = ∑ l : Fin d, v l * ⟪EuclideanSpace.single j (1 : ℝ),
        T (EuclideanSpace.single l 1)⟫ := by
      conv_lhs => rw [hv, map_sum]; simp only [map_smul]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
    rw [hev]
    calc |∑ l : Fin d, v l * ⟪EuclideanSpace.single j (1 : ℝ), T (EuclideanSpace.single l 1)⟫|
        ≤ ∑ l : Fin d, |v l * ⟪EuclideanSpace.single j (1 : ℝ), T (EuclideanSpace.single l 1)⟫| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin d, |v l| * M := Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j l) (abs_nonneg _)
      _ = M * ∑ l : Fin d, |v l| := by rw [← Finset.sum_mul, mul_comm]
  have hsum_v : ∑ l : Fin d, |v l| ≤ Real.sqrt d * ‖v‖ := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun l ↦ |v l|)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, one_mul, sq_abs] at hcs
    have hnorm : Real.sqrt (∑ i : Fin d, v i ^ 2) = ‖v‖ := by
      rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs]
    rwa [hnorm] at hcs
  have hsum_sq : ‖T v‖ ^ 2 ≤ ((d : ℝ) * M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin d, (T v).ofLp j ^ 2
        = ∑ j : Fin d, |(T v) j| ^ 2 := by simp [sq_abs]
      _ ≤ ∑ _j : Fin d, (M * (Real.sqrt d * ‖v‖)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have h1 := (hcoord j).trans (mul_le_mul_of_nonneg_left hsum_v hM)
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (d : ℝ) * (M * (Real.sqrt d * ‖v‖)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((d : ℝ) * M * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  exact le_of_sq_le_sq hsum_sq (by positivity)

/-- Polynomial-in-$\sigma$ upper bound and zero limit for `localUpsilon σ SigmaM δ` when
`δ > 0`. -/
theorem localUpsilon_tendsto_zero {k : ℕ} (SigmaM : Matrix (Fin k) (Fin k) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun σ : ℝ ↦ localUpsilon σ SigmaM δ) (𝓝[>] 0) (𝓝 0) := by
  let C : ℝ := Real.sqrt SigmaM.det * ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ *
    ((Nat.factorial (k + 1) : ℝ) * (2 / δ) ^ (k + 1))
  have hle : ∀ σ ∈ Ioo (0 : ℝ) 1, |localUpsilon σ SigmaM δ| ≤ C * σ ^ (k + 2) := fun σ hσ ↦ by
    have hσ0 := hσ.1
    set u : ℝ := δ / (2 * σ ^ 2)
    have hu_pos : 0 < u := div_pos hδ (by positivity)
    have hexp_u := Real.pow_div_factorial_le_exp u hu_pos.le (k + 1)
    have hexp_neg : Real.exp (-u) ≤
        ((Nat.factorial (k + 1) : ℝ) * (2 / δ) ^ (k + 1)) * (σ ^ 2) ^ (k + 1) := by
      rw [Real.exp_neg]
      have hfac : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      refine (inv_anti₀ (div_pos (pow_pos hu_pos _) hfac) hexp_u).trans_eq ?_
      dsimp [u]; rw [inv_div, div_pow, div_pow, mul_pow]; field_simp [hδ.ne', hσ0.ne', hfac.ne']
    rw [localUpsilon_def, abs_of_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (gaussianNormConst_pos k hσ0.ne').le) (Real.exp_pos _).le),
      gaussianNormConst_eq_pow_mul k hσ0]
    have hpow_eq : (σ ^ k)⁻¹ * (σ ^ 2) ^ (k + 1) = σ ^ (k + 2) := by
      rw [← pow_mul, show 2 * (k + 1) = k + (k + 2) by omega, pow_add]; field_simp [hσ0.ne']
    calc (Real.sqrt SigmaM.det / (σ ^ k * (2 * Real.pi) ^ ((k : ℝ) / 2))) *
          Real.exp (-δ / (2 * σ ^ 2))
        = Real.sqrt SigmaM.det * ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ *
            ((σ ^ k)⁻¹ * Real.exp (-u)) := by
          dsimp [u]; rw [← neg_div]; ring
      _ ≤ Real.sqrt SigmaM.det * ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ *
            ((σ ^ k)⁻¹ * (((Nat.factorial (k + 1) : ℝ) * (2 / δ) ^ (k + 1)) *
              (σ ^ 2) ^ (k + 1))) := by
          gcongr
      _ = C * σ ^ (k + 2) := by
          dsimp [C]; rw [mul_left_comm (σ ^ k)⁻¹, hpow_eq]; ring
  have hlim : Tendsto (fun σ : ℝ ↦ C * σ ^ (k + 2)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun σ : ℝ ↦ C * σ ^ (k + 2)) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ (k + 2))) :=
      (continuous_const.mul (continuous_pow (k + 2))).continuousAt
    rw [zero_pow (by omega), mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun σ ↦ norm_nonneg _)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
          simpa [Real.norm_eq_abs] using hle σ hσ))

/-! ### 2. Open-Chart Measurability, Change of Variables, and Smoothness of Pullback Density -/

/-- The image of an open subset of $\mathbb{R}^k$ under a continuous map into $\mathbb{R}^d$ is
Borel measurable. -/
theorem measurableSet_image_of_isOpen {d k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    (hV : IsOpen V) {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    (hψ : ContinuousOn ψ V) :
    MeasurableSet (ψ '' V) := by
  by_cases hVc : Vᶜ.Nonempty
  · let K : ℕ → Set (E k) := fun n ↦
      Metric.closedBall 0 (n : ℝ) ∩ {z | ((n + 1 : ℝ)⁻¹ ≤ Metric.infDist z Vᶜ)}
    have hK_comp : ∀ n : ℕ, IsCompact (K n) := fun n ↦
      (isCompact_closedBall (0 : E k) n).inter_right
        (isClosed_le continuous_const (Metric.continuous_infDist_pt Vᶜ))
    have hK_sub : ∀ n : ℕ, K n ⊆ V := fun n z hz ↦ by
      by_contra hzV
      have h0 : Metric.infDist z Vᶜ = 0 := Metric.infDist_zero_of_mem hzV
      have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      have hle : (n + 1 : ℝ)⁻¹ ≤ Metric.infDist z Vᶜ := hz.2
      linarith
    have hV_eq : V = ⋃ n : ℕ, K n := by
      refine Subset.antisymm (fun z hz ↦ ?_) (iUnion_subset hK_sub)
      have hdist_pos : 0 < Metric.infDist z Vᶜ := by
        rw [← hV.isClosed_compl.notMem_iff_infDist_pos hVc]; exact notMem_compl_iff.mpr hz
      obtain ⟨n₁, hn₁⟩ := exists_nat_ge ‖z‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (Metric.infDist z Vᶜ)⁻¹
      set n := max n₁ n₂
      refine mem_iUnion.mpr ⟨n, mem_closedBall_zero_iff.mpr (hn₁.trans (Nat.cast_le.mpr
        (le_max_left _ _))), ?_⟩
      have h1 : (Metric.infDist z Vᶜ)⁻¹ < (n : ℝ) + 1 :=
        hn₂.trans_le ((Nat.cast_le.mpr (le_max_right n₁ n₂)).trans (by linarith))
      exact (inv_le_comm₀ hdist_pos (by positivity)).mp h1.le
    rw [hV_eq, image_iUnion]
    exact MeasurableSet.iUnion fun n ↦
      ((hK_comp n).image_of_continuousOn (hψ.mono (hK_sub n))).isClosed.measurableSet
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hVc
    subst hVc
    have hV_eq : (Set.univ : Set (E k)) = ⋃ n : ℕ, Metric.closedBall 0 (n : ℝ) := by
      ext z; simp only [mem_univ, mem_iUnion, mem_closedBall_zero_iff, true_iff]
      exact exists_nat_ge ‖z‖
    rw [hV_eq, image_iUnion]
    exact MeasurableSet.iUnion fun n ↦
      ((isCompact_closedBall (0 : E k) n).image_of_continuousOn
        (hψ.mono (subset_univ _))).isClosed.measurableSet

/-- Local chart change-of-variables bridge on $\mathcal{U} = \psi(\mathcal{V})$. -/
theorem integrableOn_and_integral_chart {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV_open : IsOpen V)
    {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    (hψ_diff : ∀ z ∈ V, DifferentiableAt ℝ ψ z) (hψ_inj : InjOn ψ V)
    (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z)) (hU_eq : U = ψ '' V)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ_U : μ.restrict U = (manifoldVolume k U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)))
    (hρ_nn : ∀ y ∈ U, 0 ≤ ρ y) (hρ_cont : ContinuousOn ρ U)
    (g : EuclideanSpace ℝ (Fin d) → F) :
    (IntegrableOn g U μ ↔
      IntegrableOn (fun z ↦ localPullbackDensity ψ ρ z • g (ψ z)) V volume) ∧
      ∫ y in U, g y ∂μ = ∫ z in V, localPullbackDensity ψ ρ z • g (ψ z) ∂volume := by
  have hψ_cont : ContinuousOn ψ V := fun z hz ↦ (hψ_diff z hz).continuousAt.continuousWithinAt
  have hU_meas : MeasurableSet U := hU_eq ▸ measurableSet_image_of_isOpen hV_open hψ_cont
  have hρ_aem_r : AEMeasurable ρ (manifoldVolume k U) := by
    rw [manifoldVolume_def]; exact hρ_cont.aemeasurable hU_meas
  have hρ_aem : AEMeasurable (fun y ↦ ENNReal.ofReal (ρ y)) (manifoldVolume k U) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hρ_aem_r
  have hρ_ae : 0 ≤ᵐ[manifoldVolume k U] ρ := by
    rw [manifoldVolume_def]; exact ae_restrict_of_forall_mem hU_meas hρ_nn
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hμH : (μHE[k] : Measure (E d)) =
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin k))] : Measure (E d)) := by rw [hdim]
  have hint_iff : IntegrableOn g U μ ↔
      IntegrableOn (fun z ↦ localPullbackDensity ψ ρ z • g (ψ z)) V volume := by
    change Integrable g (μ.restrict U) ↔ _
    rw [hμ_U, TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_aem_r hρ_ae]
    change IntegrableOn (fun y ↦ ρ y • g y) U (μHE[k]) ↔ _
    rw [hU_eq]
    conv_lhs => rw [hμH]
    rw [TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul hV_open.measurableSet
      hψ_diff hψ_imm hψ_inj]
    refine integrableOn_congr_fun (fun z _ ↦ ?_) hV_open.measurableSet
    rw [localPullbackDensity_def, smul_smul]
  have hint_eq : ∫ y in U, g y ∂μ =
      ∫ z in V, localPullbackDensity ψ ρ z • g (ψ z) ∂volume := by
    rw [hμ_U, ← setIntegral_univ (μ := (manifoldVolume k U).withDensity _),
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρ_aem.restrict
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g MeasurableSet.univ,
      setIntegral_univ, manifoldVolume_def, ← Measure.restrict_univ (μ := (μHE[k]).restrict U),
      Measure.restrict_restrict MeasurableSet.univ, univ_inter, hU_eq]
    conv_lhs => rw [hμH]
    rw [TauCeti.integral_image_eq_integral_normDet_fderiv_smul hV_open.measurableSet
      hψ_diff hψ_imm hψ_inj]
    refine setIntegral_congr_fun hV_open.measurableSet fun z hz ↦ ?_
    have hyU : ψ z ∈ U := hU_eq ▸ ⟨z, hz, rfl⟩
    rw [ENNReal.toReal_ofReal (hρ_nn _ hyU), smul_smul, ← localPullbackDensity_def]
  exact ⟨hint_iff, hint_eq⟩

/-- For any open $\mathcal{V} \subseteq \mathbb{R}^k$ and $C^3$ immersion
$\psi : \mathcal{V} \to \mathbb{R}^d$, the surface area distortion factor
$z \mapsto \|\det \mathrm{D}\psi(z)\|$ is $C^2(\mathcal{V})$ and strictly positive. -/
theorem contDiffOn_normDet_fderiv {d k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    (hV_open : IsOpen V) {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    (hψ_cd : ContDiffOn ℝ 3 ψ V) (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z)) :
    ContDiffOn ℝ 2 (fun z ↦ (fderiv ℝ ψ z).normDet) V ∧
      ∀ z ∈ V, 0 < (fderiv ℝ ψ z).normDet := by
  have hpos : ∀ z ∈ V, 0 < (fderiv ℝ ψ z).normDet := fun z hz ↦ by
    have hne : (fderiv ℝ ψ z).toLinearMap.normDet ≠ 0 := by
      rw [ne_eq, LinearMap.normDet_eq_zero_iff_ker_ne_bot, not_not]
      exact LinearMap.ker_eq_bot.mpr (hψ_imm z hz)
    exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm hne)
  refine ⟨?_, hpos⟩
  have hdψ_cd : ContDiffOn ℝ 2 (fderiv ℝ ψ) V :=
    (hψ_cd.fderivWithin hV_open.uniqueDiffOn (m := (2 : ℕ)) (by norm_num)).congr
      fun z hz ↦ (fderivWithin_of_isOpen hV_open hz).symm
  let adjMap : (E k →L[ℝ] E d) →L[ℝ] (E d →L[ℝ] E k) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E k) (F := E d)).toContinuousLinearMap
  have hgram_cd : ContDiffOn ℝ 2 (fun z : E k ↦ (fderiv ℝ ψ z).adjoint.comp (fderiv ℝ ψ z)) V :=
    (ContinuousLinearMap.compL ℝ (E k) (E d) (E k)).isBoundedBilinearMap.contDiff.comp₂_contDiffOn
      (adjMap.contDiff.comp_contDiffOn hdψ_cd) hdψ_cd
  have hdet_cd : ContDiffOn ℝ 2 (fun z : E k ↦
      ((fderiv ℝ ψ z).adjoint.comp (fderiv ℝ ψ z)).det) V :=
    ContinuousLinearMap.contDiff_det.comp_contDiffOn hgram_cd
  have heq : (fun z ↦ (fderiv ℝ ψ z).normDet) = fun z ↦
      Real.sqrt (((fderiv ℝ ψ z).adjoint.comp (fderiv ℝ ψ z)).det) := funext fun z ↦ by
    rw [← ContinuousLinearMap.normDet_sq (fderiv ℝ ψ z)]
    exact (Real.sqrt_sq (LinearMap.normDet_nonneg _)).symm
  rw [heq]
  intro z hz
  have hdet_pos : 0 < ((fderiv ℝ ψ z).adjoint.comp (fderiv ℝ ψ z)).det := by
    rw [← ContinuousLinearMap.normDet_sq (fderiv ℝ ψ z)]
    exact sq_pos_of_pos (hpos z hz)
  exact ((contDiffAt_sqrt hdet_pos.ne').of_le le_top).comp_contDiffWithinAt z (hdet_cd z hz)

/-! ### 3. Chart Exponent Derivatives, Product Remainders, and Trace Cancellation -/

/-- Exact gradient vanishing and Hessian formula (`eq:Sigma`) for
$h(z) = \frac{1}{2}\|x - \psi(z)\|^2$ at a minimizer $p = \psi(0)$. -/
theorem hessianMatrix_half_norm_sub_comp_zero {d k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    (hV_open : IsOpen V) (h0V : (0 : EuclideanSpace ℝ (Fin k)) ∈ V)
    {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hψ_cd : ContDiffOn ℝ 2 ψ V)
    {x : EuclideanSpace ℝ (Fin d)} (hmin : ∀ z ∈ V, ‖x - ψ 0‖ ≤ ‖x - ψ z‖) :
    let h : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    ∇ h 0 = 0 ∧
      hessianMatrix h 0 = Matrix.of fun i j : Fin k ↦
        ⟪fderiv ℝ ψ 0 (EuclideanSpace.single i 1), fderiv ℝ ψ 0 (EuclideanSpace.single j 1)⟫ +
          ⟪ψ 0 - x, fderiv ℝ (fderiv ℝ ψ) 0 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)⟫ := by
  intro h
  have hψ_at : ContDiffAt ℝ 2 ψ 0 := hψ_cd.contDiffAt (hV_open.mem_nhds h0V)
  have hlocal : IsLocalMin h 0 := by
    refine Eventually.mono (hV_open.mem_nhds h0V) fun z hz ↦ ?_
    dsimp only [h]; gcongr; exact hmin z hz
  have hf0 : fderiv ℝ h 0 = 0 := hlocal.fderiv_eq_zero
  have hgrad0 : ∇ h 0 = 0 := by rw [gradient, hf0, map_zero]
  have hfderiv_h : ∀ᶠ z in 𝓝 (0 : E k),
      fderiv ℝ h z = (innerSL ℝ (ψ z - x)).comp (fderiv ℝ ψ z) := by
    filter_upwards [hV_open.mem_nhds h0V] with z hz
    have hψz : DifferentiableAt ℝ ψ z := (hψ_cd.contDiffAt (hV_open.mem_nhds hz)).differentiableAt
      (by norm_num)
    have h_sub : HasFDerivAt (fun y : E k ↦ ψ y - x) (fderiv ℝ ψ z) z :=
      hψz.hasFDerivAt.sub_const x
    have hnsq := h_sub.norm_sq.const_mul (1 / 2 : ℝ)
    have hnsq' : HasFDerivAt h
        ((1 / 2 : ℝ) • (2 • (innerSL ℝ (ψ z - x)).comp (fderiv ℝ ψ z))) z := by
      refine hnsq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      dsimp only [h]; rw [norm_sub_rev]
    rw [hnsq'.fderiv]
    ext v; simp
  let toD : E d →L[ℝ] (E d →L[ℝ] ℝ) :=
    { toLinearMap :=
        { toFun := fun y ↦ innerSL ℝ y
          map_add' := fun x y ↦ map_add (innerSL ℝ) x y
          map_smul' := fun c y ↦ by ext v; simp }
      cont := (innerSL ℝ).continuous }
  have htoD_eq : ∀ y : E d, toD y = innerSL ℝ y := fun _ ↦ rfl
  let g₁ : E k → (E d →L[ℝ] ℝ) := fun z ↦ toD (ψ z - x)
  let g₂ : E k → (E k →L[ℝ] E d) := fun z ↦ fderiv ℝ ψ z
  have hg₁ : HasFDerivAt g₁ (toD.comp (fderiv ℝ ψ 0)) 0 :=
    toD.hasFDerivAt.comp 0 ((hψ_at.differentiableAt (by norm_num)).hasFDerivAt.sub_const x)
  have hg₂ : HasFDerivAt g₂ (fderiv ℝ (fderiv ℝ ψ) 0) 0 := hψ_at.hasFDerivAt_fderiv le_rfl
  have hd_f := hg₁.clm_comp hg₂
  have hfderiv_h' : ∀ᶠ z in 𝓝 (0 : E k),
      fderiv ℝ h z = (g₁ z).comp (g₂ z) :=
    hfderiv_h.mono fun z hz ↦ by dsimp [g₁, g₂]; rwa [htoD_eq]
  have hhess : fderiv ℝ (fderiv ℝ h) 0 = _ := (hd_f.congr_of_eventuallyEq hfderiv_h').fderiv
  refine ⟨hgrad0, ?_⟩
  ext i j
  rw [hessianMatrix_def, Matrix.of_apply, Matrix.of_apply, hhess]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, g₁, g₂, htoD_eq, innerSL_apply_apply]
  rw [add_comm]

/-- Lagrange first-order Taylor remainder bound
$|g(z) - g(0) - \mathrm{d}g(0)(z)| \le \frac{M_2}{2}\|z\|^2$ on an open ball $B_\eta(0)$ when
$g \in C^2(B_\eta(0))$ satisfies $\|\mathrm{d}^2 g(x)\|_{\mathrm{op}} \le M_2$. -/
theorem abs_firstTaylorRemainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {η M₂ : ℝ} (hg : ContDiffOn ℝ 2 g (Metric.ball 0 η))
    (hbound : ∀ x ∈ Metric.ball (0 : E) η, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M₂)
    {z : E} (hz : z ∈ Metric.ball (0 : E) η) :
    |g z - g 0 - fderiv ℝ g 0 z| ≤ (M₂ / 2) * ‖z‖ ^ 2 := by
  have hz_lt : ‖z‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have htz_mem : ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ Metric.ball (0 : E) η := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz_lt
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) (Metric.ball 0 η) :=
    hg.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hd0 : ∀ y ∈ Metric.ball (0 : E) η, DifferentiableAt ℝ g y := fun y hy ↦
    ((hg.differentiableOn (by norm_num)) y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  have hd1 : ∀ y ∈ Metric.ball (0 : E) η, DifferentiableAt ℝ (fderiv ℝ g) y := fun y hy ↦
    ((hg1.differentiableOn (by norm_num)) y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  let eval₁ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
  let γ₀ : ℝ → ℝ := fun t ↦ g (t • z)
  let γ₁ : ℝ → ℝ := fun t ↦ fderiv ℝ g (t • z) z
  let γ₂ : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ g) (t • z) z z
  have hsmul : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • z) z t := fun t ↦ by
    simpa using (hasDerivAt_id' t).smul_const z
  have hγ₀_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ₀ (γ₁ t) t := fun t ht ↦
    (hd0 _ (htz_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hsmul t)
  have hγ₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ₁ (γ₂ t) t := fun t ht ↦
    eval₁.hasFDerivAt.comp_hasDerivAt t
      ((hd1 _ (htz_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hsmul t))
  let φ : ℝ → ℝ := fun t ↦ γ₀ t - γ₀ 0 - t * γ₁ 0
  let φ₁ : ℝ → ℝ := fun t ↦ γ₁ t - γ₁ 0
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ₁ t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ γ₀ s - γ₀ 0) (γ₁ t) t := (hγ₀_deriv t ht).sub_const _
    have h2 : HasDerivAt (fun s ↦ s * γ₁ 0) (1 * γ₁ 0) t := (hasDerivAt_id' t).mul_const _
    exact (h1.sub h2).congr_deriv (by simp [φ₁])
  have hφ₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ₁ (γ₂ t) t := fun t ht ↦
    (hγ₁_deriv t ht).sub_const _
  let g₀ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2
  have hg₀_deriv : ∀ t : ℝ, HasDerivAt g₀ t t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
  obtain ⟨t₁, ht₁, heq₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ₁ zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le⟩)
    g₀ id (by fun_prop) (fun t _ ↦ hg₀_deriv t)
  obtain ⟨t₂, ht₂, heq₂⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ₁ γ₂ ht₁.1
    (fun t ht ↦ (hφ₁_deriv t ⟨ht.1, ht.2.trans ht₁.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ₁_deriv t ⟨ht.1.le, (ht.2.trans ht₁.2).le⟩)
    id (fun _ ↦ 1) (by fun_prop) (fun t _ ↦ hasDerivAt_id t)
  have hφ₀ : φ 0 = 0 := by simp [φ]
  have hφ₁₀ : φ₁ 0 = 0 := by simp [φ₁]
  have hg₀₀ : g₀ 0 = 0 := by simp [g₀]
  have hg₀₁ : g₀ 1 = 1 / 2 := by simp [g₀]
  simp only [hφ₀, hφ₁₀, hg₀₀, hg₀₁, sub_zero, id_eq, mul_one] at heq₁ heq₂
  have ht₁_pos : 0 < t₁ := ht₁.1
  have hφ_eq : φ 1 = (1 / 2 : ℝ) * γ₂ t₂ := by nlinarith [heq₁, heq₂]
  have ht₂_mem : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1.le, (ht₂.2.trans ht₁.2).le⟩
  have hγ₂_le : |γ₂ t₂| ≤ M₂ * ‖z‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ g) (t₂ • z) z z‖
        ≤ ‖fderiv ℝ (fderiv ℝ g) (t₂ • z) z‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
      _ ≤ (‖fderiv ℝ (fderiv ℝ g) (t₂ • z)‖ * ‖z‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ z) (norm_nonneg z)
      _ ≤ (M₂ * ‖z‖) * ‖z‖ := by gcongr; exact hbound _ (htz_mem t₂ ht₂_mem)
      _ = M₂ * ‖z‖ ^ 2 := by ring
  have hrem_eq : g z - g 0 - fderiv ℝ g 0 z = φ 1 := by simp [φ, γ₀, γ₁]
  rw [hrem_eq, hφ_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- Product-rule cubic remainder bound: if $a \in C^2(B_\eta(0))$ and $b \in C^3(B_\eta(0))$ with
$b(0) = 0$, then on $B_\eta(0)$,
$|\chi_{a \cdot b}(z)| \le \bigl(\frac{|a(0)| M_{b3}}{6} + \frac{\|\mathrm{D}a(0)\| M_{b2}}{2} +
M_{a2} M_{b1}\bigr)\|z\|^3$. -/
theorem abs_laplaceSecondRemainder_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {η Ma2 Mb1 Mb2 Mb3 : ℝ}
    (ha : ContDiffOn ℝ 2 a (Metric.ball 0 η)) (hb : ContDiffOn ℝ 3 b (Metric.ball 0 η))
    (hb0 : b 0 = 0)
    (ha2 : ∀ x ∈ Metric.ball (0 : E) η, ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ Ma2)
    (hb1 : ∀ x ∈ Metric.ball (0 : E) η, ‖fderiv ℝ b x‖ ≤ Mb1)
    (hb2 : ∀ x ∈ Metric.ball (0 : E) η, ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ Mb2)
    (hb3 : ∀ x ∈ Metric.ball (0 : E) η, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ b)) x‖ ≤ Mb3)
    {z : E} (hz : z ∈ Metric.ball (0 : E) η) :
    |laplaceSecondRemainder (a * b) z| ≤
      (|a 0| * Mb3 / 6 + ‖fderiv ℝ a 0‖ * Mb2 / 2 + Ma2 * Mb1) * ‖z‖ ^ 3 := by
  have hη : 0 < η := (norm_nonneg z).trans_lt (mem_ball_zero_iff.mp hz)
  have h0_mem : (0 : E) ∈ Metric.ball 0 η := Metric.mem_ball_self hη
  have ha0 : ContDiffAt ℝ 2 a 0 := ha.contDiffAt (Metric.isOpen_ball.mem_nhds h0_mem)
  have hb0_cd : ContDiffAt ℝ 3 b 0 := hb.contDiffAt (Metric.isOpen_ball.mem_nhds h0_mem)
  have hb0_cd2 : ContDiffAt ℝ 2 b 0 := hb0_cd.of_le (by norm_num)
  have hfd_mul : fderiv ℝ (a * b) 0 = a 0 • fderiv ℝ b 0 := by
    have hm := (ha0.differentiableAt (by norm_num)).hasFDerivAt.mul
      (hb0_cd2.differentiableAt (by norm_num)).hasFDerivAt
    rw [hb0, zero_smul, add_zero] at hm; exact hm.fderiv
  have hfd2_mul : ∀ v : E, fderiv ℝ (fderiv ℝ (a * b)) 0 v v =
      a 0 * fderiv ℝ (fderiv ℝ b) 0 v v + 2 * fderiv ℝ a 0 v * fderiv ℝ b 0 v := fun v ↦ by
    rw [TauCeti.fderiv_fderiv_mul_apply ha0 hb0_cd2 v v, hb0, zero_mul, add_zero]; ring
  have hrem_id : laplaceSecondRemainder (a * b) z =
      a 0 * laplaceSecondRemainder b z +
      fderiv ℝ a 0 z * (b z - fderiv ℝ b 0 z) +
      (a z - a 0 - fderiv ℝ a 0 z) * b z := by
    simp only [laplaceSecondRemainder_def, Pi.mul_apply, hb0, mul_zero, sub_zero]
    rw [hfd_mul, hfd2_mul z]; simp only [smul_apply, smul_eq_mul]; ring
  have hrem_b3 : |laplaceSecondRemainder b z| ≤ (Mb3 / 6) * ‖z‖ ^ 3 :=
    abs_laplaceSecondRemainder_le hb hb3 hz
  have hrem_b2 : |b z - fderiv ℝ b 0 z| ≤ (Mb2 / 2) * ‖z‖ ^ 2 := by
    simpa [hb0] using abs_firstTaylorRemainder_le (hb.of_le (by norm_num)) hb2 hz
  have hrem_a1 : |a z - a 0 - fderiv ℝ a 0 z| ≤ Ma2 * ‖z‖ ^ 2 :=
    (abs_firstTaylorRemainder_le ha ha2 hz).trans (by
      have hMa2_nn : 0 ≤ Ma2 := (norm_nonneg _).trans (ha2 0 h0_mem)
      nlinarith [sq_nonneg ‖z‖])
  have hbz : |b z| ≤ Mb1 * ‖z‖ := by
    have h1 := abs_laplaceFirstRemainder_le (hb.differentiableOn (by norm_num)) hb1 hz
    simpa [laplaceFirstRemainder_def, hb0] using h1
  have hMa2_nn : 0 ≤ Ma2 := (norm_nonneg _).trans (ha2 0 h0_mem)
  have hMb2_nn : 0 ≤ Mb2 := (norm_nonneg _).trans (hb2 0 h0_mem)
  have hMb1_nn : 0 ≤ Mb1 := (norm_nonneg _).trans (hb1 0 h0_mem)
  have ht1 : |a 0 * laplaceSecondRemainder b z| ≤ (|a 0| * Mb3 / 6) * ‖z‖ ^ 3 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hrem_b3 (abs_nonneg _)).trans_eq (by ring)
  have ht2 : |fderiv ℝ a 0 z * (b z - fderiv ℝ b 0 z)| ≤
      (‖fderiv ℝ a 0‖ * Mb2 / 2) * ‖z‖ ^ 3 := by
    rw [abs_mul]
    have hda : |fderiv ℝ a 0 z| ≤ ‖fderiv ℝ a 0‖ * ‖z‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ z
    exact (mul_le_mul hda hrem_b2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht3 : |(a z - a 0 - fderiv ℝ a 0 z) * b z| ≤ (Ma2 * Mb1) * ‖z‖ ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hrem_a1 hbz (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [hrem_id]
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)).trans_eq (by ring)

/-- Linear and second-order trace identities for $\bar{f}_2^{jl}$ at $(0, 0)$:
1. $\mathrm{d}\bar{f}_2^{jl}(0, 0)(w_1, w_2) =
   \langle q_{jl}, w_1\rangle - \langle q_{jl}, w_2\rangle$;
2. $A_2(\bar{f}_2^{jl}, h) = \lambda(0)^2 \langle e_j, P_0 e_l\rangle$. -/
theorem laplaceSecondOrderCoeff_barF2_eq {d k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    (hV_open : IsOpen V) (h0V : (0 : EuclideanSpace ℝ (Fin k)) ∈ V)
    {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)} (hψ_cd : ContDiffOn ℝ 2 ψ V)
    {lam : EuclideanSpace ℝ (Fin k) → ℝ} (hlam_cd : ContDiffOn ℝ 2 lam V)
    {x : EuclideanSpace ℝ (Fin d)} (j l : Fin d)
    (hS : (hessianMatrix (fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2) 0).IsSymm) :
    let h : EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
    let f := barF2 ψ lam x j l
    let q : EuclideanSpace ℝ (Fin k) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm
        ((lam 0 * lam 0 * (ψ 0 j - x j)) • ((EuclideanSpace.proj l).comp (fderiv ℝ ψ 0)))
    (f (0, 0) = 0 ∧
      (∀ w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        fderiv ℝ f (0, 0) w = ⟪q, w.1⟫ - ⟪q, w.2⟫) ∧
      laplaceSecondOrderCoeff f h =
        lam 0 ^ 2 * ⟪EuclideanSpace.single j (1 : ℝ),
          localTangentApproxProj ψ x (EuclideanSpace.single l 1)⟫) := by
  intro h f q
  have hf0 : f (0, 0) = 0 := by simp [f, barF2_def]
  let a : E2 k → ℝ := fun z ↦ lam z.1 * lam z.2 * (ψ z.1 j - x j)
  let b : E2 k → ℝ := fun z ↦ ψ z.1 l - ψ z.2 l
  have hf_eq : f = a * b := by
    ext z; simp only [f, barF2_def, Pi.mul_apply, a, b]; ring
  have hb0 : b (0, 0) = 0 := by simp [b]
  have hψ_at : ContDiffAt ℝ 2 ψ 0 := hψ_cd.contDiffAt (hV_open.mem_nhds h0V)
  have hlam_at : ContDiffAt ℝ 2 lam 0 := hlam_cd.contDiffAt (hV_open.mem_nhds h0V)
  let proj_l : E d →L[ℝ] ℝ := EuclideanSpace.proj l
  let proj_j : E d →L[ℝ] ℝ := EuclideanSpace.proj j
  have hψj_at : ContDiffAt ℝ 2 (fun z ↦ ψ z j - x j) 0 :=
    ((proj_j.contDiff.contDiffAt.comp 0 hψ_at).sub contDiffAt_const)
  have hψl_at : ContDiffAt ℝ 2 (fun z ↦ ψ z l) 0 :=
    (proj_l.contDiff.contDiffAt.comp 0 hψ_at)
  have ha_at : ContDiffAt ℝ 2 a (0, 0) :=
    ((hlam_at.comp (0, 0) contDiffAt_fst).mul (hlam_at.comp (0, 0) contDiffAt_snd)).mul
      (hψj_at.comp (0, 0) contDiffAt_fst)
  have hb_at : ContDiffAt ℝ 2 b (0, 0) :=
    (hψl_at.comp (0, 0) contDiffAt_fst).sub (hψl_at.comp (0, 0) contDiffAt_snd)
  have hψ_d : DifferentiableAt ℝ ψ 0 := hψ_at.differentiableAt (by norm_num)
  have hlam_d : DifferentiableAt ℝ lam 0 := hlam_at.differentiableAt (by norm_num)
  have hb_fd : fderiv ℝ b (0, 0) =
      (proj_l.comp (fderiv ℝ ψ 0)).comp (ContinuousLinearMap.fst ℝ (E k) (E k)) -
        (proj_l.comp (fderiv ℝ ψ 0)).comp (ContinuousLinearMap.snd ℝ (E k) (E k)) := by
    have h1 := (proj_l.hasFDerivAt.comp 0 hψ_d.hasFDerivAt).comp (0, 0)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E k) (F := E k) (p := (0, 0)))
    have h2 := (proj_l.hasFDerivAt.comp 0 hψ_d.hasFDerivAt).comp (0, 0)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := E k) (F := E k) (p := (0, 0)))
    exact (h1.sub h2).fderiv
  have hgrad_f : ∀ w : E2 k, fderiv ℝ f (0, 0) w = ⟪q, w.1⟫ - ⟪q, w.2⟫ := fun w ↦ by
    have ha_d := (ha_at.differentiableAt (by norm_num)).hasFDerivAt
    have hb_d := (hb_at.differentiableAt (by norm_num)).hasFDerivAt
    rw [hf_eq, (ha_d.mul hb_d).fderiv, hb0, zero_smul, add_zero]
    simp only [smul_apply, smul_eq_mul, hb_fd, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', a, mul_sub]
    simp only [q, InnerProductSpace.toDual_symm_apply, smul_apply, ContinuousLinearMap.comp_apply,
      proj_l, mul_sub]; rfl
  have ha_fd : fderiv ℝ a (0, 0) =
      ((lam 0 * (ψ 0 j - x j)) • fderiv ℝ lam 0 +
          (lam 0 * lam 0) • (proj_j.comp (fderiv ℝ ψ 0))).comp
          (ContinuousLinearMap.fst ℝ (E k) (E k)) +
        ((lam 0 * (ψ 0 j - x j)) • fderiv ℝ lam 0).comp
          (ContinuousLinearMap.snd ℝ (E k) (E k)) := by
    have h1 := hlam_d.hasFDerivAt.comp (0, 0)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E k) (F := E k) (p := (0, 0)))
    have h2 := hlam_d.hasFDerivAt.comp (0, 0)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := E k) (F := E k) (p := (0, 0)))
    have h3 := ((proj_j.hasFDerivAt.comp 0 hψ_d.hasFDerivAt).sub_const (x j)).comp (0, 0)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E k) (F := E k) (p := (0, 0)))
    have hprod := (h1.mul h2).mul h3
    change fderiv ℝ ((lam ∘ Prod.fst * lam ∘ Prod.snd) *
        ((fun x_1 ↦ (proj_j ∘ ψ) x_1 - x j) ∘ Prod.fst)) (0, 0) = _
    rw [hprod.fderiv]
    have hproj_j : ∀ v : E d, (EuclideanSpace.proj j : E d → ℝ) v = v j := fun _ ↦ rfl
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
      Pi.mul_apply, smul_eq_mul, proj_j, hproj_j]
    ring
  have hb_d2_inl : ∀ u v : E k, fderiv ℝ (fderiv ℝ b) (0, 0) (u, 0) (v, 0) =
      fderiv ℝ (fderiv ℝ (fun z ↦ ψ z l)) 0 u v := fun u v ↦ by
    have hc_inl : ContDiffAt ℝ 2 (fun z : E k ↦ (z, (0 : E k))) 0 :=
      (contDiffAt_id (x := (0 : E k))).prodMk contDiffAt_const
    have h1 := TauCeti.fderiv_fderiv_comp_apply (φ := fun z : E k ↦ (z, (0 : E k))) hb_at hc_inl u v
    have hcomp : b ∘ (fun z : E k ↦ (z, (0 : E k))) = fun z ↦ ψ z l - ψ 0 l := rfl
    have hc0 : fderiv ℝ (fun z : E k ↦ (z, (0 : E k))) 0 =
        ContinuousLinearMap.inl ℝ (E k) (E k) :=
      ((hasFDerivAt_id 0).prodMk (hasFDerivAt_const (0 : E k) 0)).fderiv
    have h2_inl : fderiv ℝ (fderiv ℝ (fun z : E k ↦ (z, (0 : E k)))) 0 = 0 := by
      have hev : fderiv ℝ (fun z : E k ↦ (z, (0 : E k))) =
          fun _ ↦ ContinuousLinearMap.inl ℝ (E k) (E k) := funext fun z ↦
        ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : E k) z)).fderiv
      rw [hev]; simp
    rw [hcomp, hc0, h2_inl] at h1
    simp only [ContinuousLinearMap.inl_apply, zero_apply, map_zero, add_zero] at h1
    have hsub : fderiv ℝ (fderiv ℝ fun z : E k ↦ ψ z l - ψ 0 l) 0 u v =
        fderiv ℝ (fderiv ℝ fun z : E k ↦ ψ z l) 0 u v := by
      have hev : fderiv ℝ (fun z : E k ↦ ψ z l - ψ 0 l) = fderiv ℝ (fun z ↦ ψ z l) :=
        funext fun z ↦ fderiv_sub_const _
      rw [hev]
    rw [← hsub, h1]
  have hb_d2_inr : ∀ u v : E k, fderiv ℝ (fderiv ℝ b) (0, 0) (0, u) (0, v) =
      -fderiv ℝ (fderiv ℝ (fun z ↦ ψ z l)) 0 u v := fun u v ↦ by
    rw [← TauCeti.fderiv_fderiv_slice_right_apply hb_at u v]
    have hev : (fun y : E k ↦ b (0, y)) = fun y ↦ ψ 0 l - ψ y l := rfl
    have hev2 : fderiv ℝ (fun y : E k ↦ ψ 0 l - ψ y l) = fun y ↦ -fderiv ℝ (fun z ↦ ψ z l) y :=
      funext fun y ↦ fderiv_const_sub _
    have hfn : fderiv ℝ (fun y : E k ↦ -fderiv ℝ (fun z ↦ ψ z l) y) 0 =
        -fderiv ℝ (fderiv ℝ (fun z ↦ ψ z l)) 0 :=
      ((hψl_at.hasFDerivAt_fderiv le_rfl).neg).fderiv
    rw [hev, hev2, hfn]; rfl
  have hsum_hess : ∀ u v : E k,
      fderiv ℝ (fderiv ℝ f) (0, 0) (u, 0) (v, 0) +
        fderiv ℝ (fderiv ℝ f) (0, 0) (0, u) (0, v) =
      lam 0 ^ 2 * (fderiv ℝ ψ 0 u j * fderiv ℝ ψ 0 v l + fderiv ℝ ψ 0 v j * fderiv ℝ ψ 0 u l) := by
    intro u v
    have hproj_eq : ∀ (m : Fin d) (w : E d), (EuclideanSpace.proj m : E d → ℝ) w = w m :=
      fun _ _ ↦ rfl
    rw [hf_eq, TauCeti.fderiv_fderiv_mul_apply ha_at hb_at (u, 0) (v, 0),
      TauCeti.fderiv_fderiv_mul_apply ha_at hb_at (0, u) (0, v), hb0, zero_mul, add_zero,
      hb_d2_inl, hb_d2_inr, ha_fd, hb_fd]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      a, proj_j, proj_l, hproj_eq, sub_zero, zero_sub, map_zero, zero_add, add_zero]
    ring
  have hcoeff_eq : laplaceSecondOrderCoeff f h =
      lam 0 ^ 2 * ⟪EuclideanSpace.single j (1 : ℝ),
        localTangentApproxProj ψ x (EuclideanSpace.single l 1)⟫ := by
    rw [laplaceSecondOrderCoeff_eq_add_trace f h]
    set Sinv := (hessianMatrix h 0)⁻¹
    set Hf := prodHessianMatrix f (0, 0)
    have hSinv_symm : Sinv.IsSymm := hS.inv
    have htr : (Sinv * Hf.toBlocks₁₁).trace + (Sinv * Hf.toBlocks₂₂).trace =
        ∑ m : Fin k, ∑ i : Fin k, Sinv m i * (Hf.toBlocks₁₁ i m + Hf.toBlocks₂₂ i m) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hblock : ∀ i m : Fin k, Hf.toBlocks₁₁ i m + Hf.toBlocks₂₂ i m =
        lam 0 ^ 2 * (fderiv ℝ ψ 0 (EuclideanSpace.single i 1) j *
            fderiv ℝ ψ 0 (EuclideanSpace.single m 1) l +
          fderiv ℝ ψ 0 (EuclideanSpace.single m 1) j *
            fderiv ℝ ψ 0 (EuclideanSpace.single i 1) l) := fun i m ↦ by
      simp only [Hf, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, prodHessianMatrix_def, Matrix.of_apply,
        prodBasisVec_def, Sum.elim_inl, Sum.elim_inr]
      exact hsum_hess (EuclideanSpace.single i 1) (EuclideanSpace.single m 1)
    have hswap : (∑ m : Fin k, ∑ i : Fin k, Sinv m i *
        (fderiv ℝ ψ 0 (EuclideanSpace.single m 1) j *
          fderiv ℝ ψ 0 (EuclideanSpace.single i 1) l)) =
        ∑ m : Fin k, ∑ i : Fin k, Sinv m i *
          (fderiv ℝ ψ 0 (EuclideanSpace.single i 1) j *
            fderiv ℝ ψ 0 (EuclideanSpace.single m 1) l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      have hs : Sinv i m = Sinv m i := congrFun (congrFun hSinv_symm.eq m) i
      rw [hs]
    have hp0_inner : ⟪EuclideanSpace.single j (1 : ℝ),
        localTangentApproxProj ψ x (EuclideanSpace.single l 1)⟫ =
        ∑ m : Fin k, ∑ i : Fin k, Sinv m i *
          (fderiv ℝ ψ 0 (EuclideanSpace.single m 1) j *
            fderiv ℝ ψ 0 (EuclideanSpace.single i 1) l) := by
      rw [localTangentApproxProj_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
      have hcoord_adj : ∀ z : E k, ∀ b : Fin d,
          ⟪(fderiv ℝ ψ 0).adjoint (EuclideanSpace.single b 1), z⟫ =
          ∑ r : Fin k, z r * fderiv ℝ ψ 0 (EuclideanSpace.single r 1) b := fun z b ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left]
        have hz : z = ∑ r : Fin k, z r • EuclideanSpace.single r (1 : ℝ) := by
          ext r; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hz, map_sum]; simp only [map_smul, inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [real_inner_comm, PiLp.inner_apply]; simp [EuclideanSpace.single]
      have hadj_coord : ∀ b : Fin d, ∀ m : Fin k,
          ((fderiv ℝ ψ 0).adjoint (EuclideanSpace.single b 1)) m =
          fderiv ℝ ψ 0 (EuclideanSpace.single m 1) b := fun b m ↦ by
        have h1 := hcoord_adj (EuclideanSpace.single m 1) b
        rw [PiLp.inner_apply] at h1
        have h1' : ((fderiv ℝ ψ 0).adjoint (EuclideanSpace.single b 1)).ofLp m =
            fderiv ℝ ψ 0 (EuclideanSpace.single m 1) b := by
          simpa [EuclideanSpace.single, Pi.single_apply] using h1
        exact h1'
      rw [PiLp.inner_apply]
      change ∑ m : Fin k, (Matrix.toEuclideanCLM (𝕜 := ℝ) Sinv
          ((fderiv ℝ ψ 0).adjoint (EuclideanSpace.single l 1))) m *
          ((fderiv ℝ ψ 0).adjoint (EuclideanSpace.single j 1)) m = _
      simp_rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        hadj_coord, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum_terms : (∑ m : Fin k, ∑ i : Fin k,
        Sinv m i * (Hf.toBlocks₁₁ i m + Hf.toBlocks₂₂ i m)) =
        2 * lam 0 ^ 2 * ∑ m : Fin k, ∑ i : Fin k, Sinv m i *
          (fderiv ℝ ψ 0 (EuclideanSpace.single m 1) j *
            fderiv ℝ ψ 0 (EuclideanSpace.single i 1) l) := by
      calc (∑ m : Fin k, ∑ i : Fin k, Sinv m i * (Hf.toBlocks₁₁ i m + Hf.toBlocks₂₂ i m))
          = (∑ m : Fin k, ∑ i : Fin k, Sinv m i * (lam 0 ^ 2 *
              (fderiv ℝ ψ 0 (EuclideanSpace.single i 1) j *
                fderiv ℝ ψ 0 (EuclideanSpace.single m 1) l))) +
            (∑ m : Fin k, ∑ i : Fin k, Sinv m i * (lam 0 ^ 2 *
              (fderiv ℝ ψ 0 (EuclideanSpace.single m 1) j *
                fderiv ℝ ψ 0 (EuclideanSpace.single i 1) l))) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hblock i m]; ring
        _ = lam 0 ^ 2 * (∑ m : Fin k, ∑ i : Fin k, Sinv m i *
              (fderiv ℝ ψ 0 (EuclideanSpace.single i 1) j *
                fderiv ℝ ψ 0 (EuclideanSpace.single m 1) l)) +
            lam 0 ^ 2 * (∑ m : Fin k, ∑ i : Fin k, Sinv m i *
              (fderiv ℝ ψ 0 (EuclideanSpace.single m 1) j *
                fderiv ℝ ψ 0 (EuclideanSpace.single i 1) l)) := by
            congr 1 <;> [rw [Finset.mul_sum]; rw [Finset.mul_sum]] <;>
              refine Finset.sum_congr rfl fun m _ ↦ by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 2 * lam 0 ^ 2 * ∑ m : Fin k, ∑ i : Fin k, Sinv m i *
              (fderiv ℝ ψ 0 (EuclideanSpace.single m 1) j *
                fderiv ℝ ψ 0 (EuclideanSpace.single i 1) l) := by
            rw [← hswap]; ring
    rw [htr, hsum_terms, hp0_inner]; ring
  exact ⟨hf0, hgrad_f, hcoeff_eq⟩

end

end Papers.arxiv_2509_23357
