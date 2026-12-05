module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental
   Limits", arXiv:2502.04662 (v1), https://arxiv.org/abs/2502.04662v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.MixingMcDiarmid
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2502_04662.SteadyState

/-!
# Almost-Sure Convergence of Linear Stochastic Approximation on Ergodic Markov Chains

Single-trajectory a.s. convergence of linear $\mathrm{TD}(0)$ on an ergodic finite-state Markov
chain with conditionally unbiased bounded rewards under Robbins–Monro step sizes, supporting
Maity & Mitra (`Main.tex`, `arXiv:2502.04662v1`).
## Main declarations
`exists_geometric_mixing_of_isErgodicMarkovChain`, `stateTDMatrix`, `stateTDDrift`,
`smoothedStep`, `poissonPotential`, `sum_smul_poissonPotential_succ`, `tdTrajectory`,
`ae_tendsto_tdTrajectory_tdFixedPoint`, `ae_tendsto_tdTrajectory_tdFixedPoint_of_robbinsMonro`.
## Source correspondence
- `\label{sec:vulnerability}`, `\label{thm:vulnerability}` (`Main.tex:254–266`)
  and `\label{app:proofThm1}`, `\label{eqn:perturbedLP}` (`Main.tex:544–552`).
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2502_04662
open scoped BigOperators Matrix InnerProductSpace Topology NNReal ENNReal
open Filter Finset MeasureTheory ProbabilityTheory
/-! ### 1. Geometric Mixing of Ergodic Finite-State Markov Chains -/
section GeometricMixing
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Every irreducible, aperiodic stochastic matrix `P` mixes geometrically to `π`. -/
theorem exists_geometric_mixing_of_isErgodicMarkovChain {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hMC : IsErgodicMarkovChain P) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π) : ∃ C_mix > 0, ∃ r : ℝ,
    0 < r ∧ r < 1 ∧ ∀ (m : ℕ) (s s' : S), |(P ^ m) s s' - π s'| ≤ C_mix * r ^ m := by
  obtain ⟨N, hN⟩ := ((isErgodicMarkovChain_iff_isPrimitive P).mp hMC
    ).exists_forall_tvDistVec_vecMul_pow_le hP hπ_stat hπ_prob (by norm_num : (0 : ℝ) < 1 / 4)
  let t₀ := max 1 N; have ht₀ : 0 < t₀ := by positivity
  have hpair_t₀ : pairwiseMixingDist P t₀ ≤ 1 / 2 := by
    have hm : mixingDist P π t₀ ≤ 1 / 4 := (mixingDist_le_iff (by norm_num)).mpr fun x ↦ by
      rw [show (fun y ↦ (P ^ t₀) x y) = Pi.single x (1 : ℝ) ᵥ* P ^ t₀ by
        ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]]
      exact (hP.tvDistVec_vecMul_pow_antitone hπ_stat (Pi.single x 1) (le_max_right 1 N)).trans
        (hN (Pi.single x 1) (isProbDist_pi_single x))
    linarith [pairwiseMixingDist_le_two_mul_mixingDist P π t₀]
  let r : ℝ := (1 / 2 : ℝ) ^ (1 / (t₀ : ℝ))
  refine ⟨4, by norm_num, r, Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one
    (by norm_num) (by norm_num) (one_div_pos.mpr (Nat.cast_pos.mpr ht₀)), fun m s s' ↦ ?_⟩
  have hpair_anti : Antitone (pairwiseMixingDist P) := fun a b hab ↦ by
    simpa [Nat.add_sub_of_le hab] using (pairwiseMixingDist_add_le hP.nonneg hP.row_sum a
      (b - a)).trans (mul_le_of_le_one_right (pairwiseMixingDist_nonneg P a)
      (pairwiseMixingDist_le_one hP.nonneg hP.row_sum (b - a)))
  have hpm := (hpair_anti (Nat.div_mul_le_self m t₀)).trans ((pairwiseMixingDist_mul_le_pow
    hP.nonneg hP.row_sum (m / t₀) t₀).trans (pow_le_pow_left₀ (pairwiseMixingDist_nonneg P t₀)
    hpair_t₀ (m / t₀)))
  have hpow_r : (1 / 2 : ℝ) ^ (m / t₀) ≤ 2 * r ^ m := by
    have hlt : (m : ℝ) / t₀ - 1 ≤ ((m / t₀ : ℕ) : ℝ) := by
      have h1 : (m : ℝ) < ((m / t₀ : ℕ) + 1) * t₀ := by
        exact_mod_cast (Nat.lt_div_mul_add (a := m) ht₀).trans_eq (add_one_mul (m / t₀) t₀).symm
      linarith [(div_lt_iff₀ (Nat.cast_pos.mpr ht₀)).mpr h1]
    rw [← Real.rpow_natCast (1 / 2) (m / t₀)]
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hlt).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), show (1 / 2 : ℝ) ^ ((m : ℝ) / t₀) = r ^ m by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_eq_div]]
    norm_num [mul_comm]
  have hentry : |(P ^ m) s s' - π s'| ≤ 2 * tvDistVec (fun z ↦ (P ^ m) s z) π := by
    rw [tvDistVec_apply]; linarith [single_le_sum (f := fun z ↦ |(P ^ m) s z - π z|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ s')]
  have hstat v : ∑ u, π u * P u v = π v := by
    simpa [Matrix.vecMul, dotProduct] using congrFun hπ_stat v
  linarith [(tvDistVec_pow_le_mixingDist P π m s).trans
    (mixingDist_le_pairwiseMixingDist hπ_prob.nonneg hπ_prob.sum_eq_one hstat m)]
end GeometricMixing
/-! ### 2. Single-State Conditional TD Drift -/
section StateTDDrift
variable {S : Type*} [Fintype S] {K : ℕ}
/-- Single-state conditional TD operator $\bar{A}_s = \sum_{s' \in S} P(s, s') A(s, s')$. -/
noncomputable def stateTDMatrix (P : Matrix S S ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ)
    (s : S) : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  ∑ s' : S, P s s' • tdMatrix ϕ γ s s'
lemma stateTDMatrix_def (P : Matrix S S ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s : S) :
    stateTDMatrix P ϕ γ s = ∑ s' : S, P s s' • tdMatrix ϕ γ s s' := by rfl
@[simp, grind =] lemma stateTDMatrix_apply (P : Matrix S S ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K))
    (γ : ℝ) (s : S) (θ : EuclideanSpace ℝ (Fin K)) :
    stateTDMatrix P ϕ γ s θ = ∑ s' : S, P s s' • tdMatrix ϕ γ s s' θ := by
  simp [stateTDMatrix_def]
/-- Operator norm bound $\|\bar{A}_s\|_2 \le 2$ for normalized features, $\gamma \in [0, 1]$. -/
theorem norm_stateTDMatrix_le_two {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {ϕ : S →
    EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (s : S) : ‖stateTDMatrix P ϕ γ s‖ ≤ 2 := by
  rw [stateTDMatrix_def]; refine (norm_sum_le _ _).trans ((sum_le_sum fun s' _ ↦ ?_).trans_eq
    (by rw [← sum_mul, hP.row_sum s, one_mul]))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP.nonneg s s')]
  exact mul_le_mul_of_nonneg_left (norm_tdMatrix_le_two hϕ hγ0 hγ1 s s') (hP.nonneg s s')
/-- Centered TD drift $(\bar{A}_s - \bar{A})\theta + R(s)\phi(s) - \bar{b}$. -/
noncomputable def stateTDDrift (P : Matrix S S ℝ) (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K))
    (R : S → ℝ) (γ : ℝ) (s : S) (θ : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  (stateTDMatrix P ϕ γ s - steadyTDMatrix P π ϕ γ) θ + (R s • ϕ s - steadyTDRewardVec π ϕ R)
@[simp, grind =] lemma stateTDDrift_apply (P : Matrix S S ℝ) (π : S → ℝ) (ϕ : S →
    EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (γ : ℝ) (s : S) (θ : EuclideanSpace ℝ (Fin K)) :
    stateTDDrift P π ϕ R γ s θ = (stateTDMatrix P ϕ γ s - steadyTDMatrix P π ϕ γ) θ +
      (R s • ϕ s - steadyTDRewardVec π ϕ R) := by rfl
/-- Stationary centering identity $\sum_{s \in S} \pi(s) \Delta(s, \theta) = 0$. -/
theorem sum_smul_stateTDDrift_eq_zero (P : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (γ : ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    ∑ s : S, π s • stateTDDrift P π ϕ R γ s θ = 0 := by
  have hA : ∑ s : S, π s • stateTDMatrix P ϕ γ s θ = steadyTDMatrix P π ϕ γ θ := by
    rw [show steadyTDMatrix P π ϕ γ = ∑ s : S, π s • stateTDMatrix P ϕ γ s by
      simp only [steadyTDMatrix_def, stateTDMatrix_def, smul_sum, smul_smul],
      FunLike.coe_sum, Finset.sum_apply]; rfl
  simp only [stateTDDrift_apply, FunLike.coe_sub, Pi.sub_apply, smul_add, smul_sub,
    sum_add_distrib, sum_sub_distrib, hA, show ∑ s : S, π s • (R s • ϕ s) =
    steadyTDRewardVec π ϕ R by simp [steadyTDRewardVec_def, smul_smul], ← sum_smul,
    hπ.sum_eq_one, one_smul, sub_self, add_zero]
/-- Algebraic identity $\bar{A}_s \theta + R(s)\phi(s) - \Delta(s, \theta) = \bar{g}(\theta)$. -/
theorem stateTDMatrix_add_sub_stateTDDrift (P : Matrix S S ℝ) (π : S → ℝ) (ϕ : S →
    EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (γ : ℝ) (s : S) (θ : EuclideanSpace ℝ (Fin K)) :
    stateTDMatrix P ϕ γ s θ + R s • ϕ s - stateTDDrift P π ϕ R γ s θ =
      steadyTDDirection P π ϕ R γ θ := by
  rw [stateTDDrift_apply, FunLike.coe_sub, Pi.sub_apply, steadyTDDirection_apply]; abel
/-- Lipschitz bound on `stateTDDrift` with constant `4`. -/
theorem norm_stateTDDrift_sub_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsProbDist π) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    (R : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (s : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin K)) :
    ‖stateTDDrift P π ϕ R γ s θ₁ - stateTDDrift P π ϕ R γ s θ₂‖ ≤ 4 * ‖θ₁ - θ₂‖ := by
  rw [show stateTDDrift P π ϕ R γ s θ₁ - stateTDDrift P π ϕ R γ s θ₂ =
      (stateTDMatrix P ϕ γ s - steadyTDMatrix P π ϕ γ) (θ₁ - θ₂) by
    rw [stateTDDrift_apply, stateTDDrift_apply, map_sub]; abel]
  exact ((stateTDMatrix P ϕ γ s - steadyTDMatrix P π ϕ γ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by
      linarith [norm_stateTDMatrix_le_two hP hϕ hγ0 hγ1 s,
        norm_steadyTDMatrix_le_two hP hπ hϕ hγ0 hγ1])) (norm_nonneg _))
/-- Linear growth bound on `stateTDDrift` relative to any reference point `θStar`. -/
theorem norm_stateTDDrift_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsProbDist π) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    {R : S → ℝ} {rBar : ℝ} (hR : ∀ s, |R s| ≤ rBar) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (θStar : EuclideanSpace ℝ (Fin K)) (s : S) (θ : EuclideanSpace ℝ (Fin K)) :
    ‖stateTDDrift P π ϕ R γ s θ‖ ≤ (4 + 4 * ‖θStar‖ + 2 * rBar) * (1 + ‖θ - θStar‖) := by
  have h0r : ‖R s • ϕ s‖ ≤ rBar := by
    rw [norm_smul, Real.norm_eq_abs]; nlinarith [hϕ.norm_le_one s, abs_nonneg (R s), hR s]
  have h0 : ‖stateTDDrift P π ϕ R γ s 0‖ ≤ 2 * rBar := by
    rw [stateTDDrift_apply, map_zero, zero_add]
    have := norm_steadyTDRewardVec_le hπ hϕ hR
    linarith [norm_sub_le (R s • ϕ s) (steadyTDRewardVec π ϕ R)]
  have h1 := norm_stateTDDrift_sub_le hP hπ hϕ R hγ0 hγ1 s θStar 0; rw [sub_zero] at h1
  nlinarith [norm_stateTDDrift_sub_le hP hπ hϕ R hγ0 hγ1 s θ θStar, (abs_nonneg (R s)).trans
    (hR s), norm_nonneg (θ - θStar), norm_nonneg θStar,
    norm_le_norm_sub_add (stateTDDrift P π ϕ R γ s θStar) (stateTDDrift P π ϕ R γ s 0),
    norm_le_norm_sub_add (stateTDDrift P π ϕ R γ s θ) (stateTDDrift P π ϕ R γ s θStar)]
end StateTDDrift
/-! ### 3. Geometrically Smoothed Step Sizes and Future-Weighted Poisson Potential -/
section PoissonPotential
/-- Geometrically smoothed step-size $\tilde{\alpha}_t = \sum_{m=0}^\infty \alpha_{t+m} r^m$. -/
noncomputable def smoothedStep (α : ℕ → ℝ) (r : ℝ) (t : ℕ) : ℝ := ∑' m : ℕ, α (t + m) * r ^ m
@[simp, grind =] lemma smoothedStep_apply (α : ℕ → ℝ) (r : ℝ) (t : ℕ) :
    smoothedStep α r t = ∑' m : ℕ, α (t + m) * r ^ m := by rfl
/-- Summability of `m ↦ α (t + m) * r ^ m` for `0 ≤ α`, `Summable (α · ^ 2)`, `r ∈ [0, 1)`. -/
theorem summable_smoothedStep_term {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t)
    (hα_sq : Summable (fun t ↦ (α t) ^ 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℕ) :
    Summable (fun m : ℕ ↦ α (t + m) * r ^ m) := by
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hα_nn _) (pow_nonneg hr0 m)) (fun m ↦ ?_)
    (((summable_nat_add_iff t).mpr hα_sq).add (summable_geometric_of_lt_one hr0 hr1))
  rw [Nat.add_comm t m]; rcases le_total (α (m + t)) 1 with h | h
  · exact (mul_le_of_le_one_left (pow_nonneg hr0 m) h).trans (le_add_of_nonneg_left (sq_nonneg _))
  · exact ((mul_le_of_le_one_right (hα_nn _) (pow_le_one₀ hr0 hr1.le)).trans
      (le_self_pow₀ h two_ne_zero)).trans (le_add_of_nonneg_right (pow_nonneg hr0 m))
/-- Nonnegativity of `smoothedStep α r t` for `0 ≤ α` and `0 ≤ r`. -/
theorem smoothedStep_nonneg {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t) {r : ℝ} (hr0 : 0 ≤ r) (t : ℕ) :
    0 ≤ smoothedStep α r t := tsum_nonneg fun m ↦ mul_nonneg (hα_nn _) (pow_nonneg hr0 m)
/-- Square-summability `Summable (fun t ↦ (smoothedStep α r t) ^ 2)`. -/
theorem summable_sq_smoothedStep {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t)
    (hα_sq : Summable (fun t ↦ (α t) ^ 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun t : ℕ ↦ (smoothedStep α r t) ^ 2) := by
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  have hterm_sq (t : ℕ) : Summable (fun m : ℕ ↦ α (t + m) ^ 2 * r ^ m) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      rw [Nat.add_comm t m]; exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0 hr1.le))
      ((summable_nat_add_iff (f := fun k ↦ α k ^ 2) t).mpr hα_sq)
  have hsum_tsum : Summable (fun t : ℕ ↦ ∑' m : ℕ, α (t + m) ^ 2 * r ^ m) :=
    summable_of_sum_range_le (c := (∑' k : ℕ, α k ^ 2) * (1 - r)⁻¹)
      (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun T ↦ by
      rw [← Summable.tsum_finsetSum fun t _ ↦ hterm_sq t]
      refine ((summable_sum fun t _ ↦ hterm_sq t).tsum_le_tsum (fun m ↦ ?_) (hgeom.mul_left
        (∑' k : ℕ, α k ^ 2))).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1])
      rw [← sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 m)
      linarith [((summable_nat_add_iff (f := fun k ↦ α k ^ 2) m).mpr hα_sq).sum_le_tsum
        (range T) fun _ _ ↦ sq_nonneg _, hα_sq.sum_add_tsum_nat_add m,
        sum_nonneg fun i (_ : i ∈ range m) ↦ sq_nonneg (α i)]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ le_of_tendsto
    (((summable_smoothedStep_term hα_nn hα_sq hr0 hr1 t).hasSum.tendsto_sum_nat).pow 2)
    (Eventually.of_forall fun M ↦ ?_)) (hsum_tsum.mul_left (1 - r)⁻¹)
  have h2 := sum_mul_sq_le_sq_mul_sq (range M) (fun m ↦ α (t + m) * √(r ^ m)) (fun m ↦ √(r ^ m))
  simp_rw [mul_assoc, Real.mul_self_sqrt (pow_nonneg hr0 _), mul_pow,
    Real.sq_sqrt (pow_nonneg hr0 _)] at h2; rw [mul_comm (1 - r)⁻¹]
  exact h2.trans (mul_le_mul ((hterm_sq t).sum_le_tsum _ fun _ _ ↦ by positivity)
    (tsum_geometric_of_lt_one hr0 hr1 ▸ hgeom.sum_le_tsum _ fun _ _ ↦ by positivity)
    (sum_nonneg fun _ _ ↦ by positivity) (tsum_nonneg fun _ ↦ by positivity))
/-- Decay `smoothedStep α r t → 0` as `t → ∞` when `0 ≤ α`, `Summable (α · ^ 2)`, `r ∈ [0, 1)`. -/
theorem tendsto_smoothedStep_zero {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t)
    (hα_sq : Summable (fun t ↦ (α t) ^ 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (smoothedStep α r) atTop (𝓝 0) := by
  simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp
    (summable_sq_smoothedStep hα_nn hα_sq hr0 hr1).tendsto_atTop_zero).congr
    fun t ↦ Real.sqrt_sq (smoothedStep_nonneg hα_nn hr0 t)
variable {S : Type*} [Fintype S] [DecidableEq S] {K : ℕ}
/-- Future-weighted Poisson potential $W_t(s, \theta) = \sum_{m=0}^\infty \alpha_{t+m}
\sum_{s'} (P^m(s, s') - \pi(s')) \Delta(s', \theta)$. -/
noncomputable def poissonPotential (P : Matrix S S ℝ) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (γ : ℝ) (α : ℕ → ℝ) (t : ℕ) (s : S)
    (θ : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  ∑' m : ℕ, α (t + m) • ∑ s' : S, ((P ^ m) s s' - π s') • stateTDDrift P π ϕ R γ s' θ
@[simp, grind =] lemma poissonPotential_apply (P : Matrix S S ℝ) (π : S → ℝ) (ϕ : S →
    EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (γ : ℝ) (α : ℕ → ℝ) (t : ℕ) (s : S)
    (θ : EuclideanSpace ℝ (Fin K)) : poissonPotential P π ϕ R γ α t s θ = ∑' m : ℕ, α (t + m) •
      ∑ s' : S, ((P ^ m) s s' - π s') • stateTDDrift P π ϕ R γ s' θ := by rfl
section PrivatePoisson
variable {P : Matrix S S ℝ} {π : S → ℝ} {C_mix r : ℝ} (hC : 0 ≤ C_mix) (hr0 : 0 ≤ r)
  (hmix : ∀ (m : ℕ) (s s' : S), |(P ^ m) s s' - π s'| ≤ C_mix * r ^ m)
include hmix hC hr0
private lemma poissonSeries_norm_le (α_m B : ℝ) (hα : 0 ≤ α_m) (v : S → EuclideanSpace ℝ (Fin K))
    (hv : ∀ s', ‖v s'‖ ≤ B) (m : ℕ) (s : S) : ‖α_m • ∑ s' : S, ((P ^ m) s s' - π s') • v s'‖ ≤
      ((Fintype.card S : ℝ) * C_mix * B) * (α_m * r ^ m) := by
  have hterm s' : ‖((P ^ m) s s' - π s') • v s'‖ ≤ C_mix * r ^ m * B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hmix m s s') (hv s') (norm_nonneg _) (mul_nonneg hC (pow_nonneg hr0 m))
  have hsum : ‖∑ s' : S, ((P ^ m) s s' - π s') • v s'‖ ≤
      (Fintype.card S : ℝ) * (C_mix * r ^ m * B) :=
    (norm_sum_le _ _).trans ((sum_le_sum fun s' _ ↦ hterm s').trans_eq
      (by rw [sum_const, card_univ, nsmul_eq_mul]))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
  exact (mul_le_mul_of_nonneg_left hsum hα).trans_eq (by ring)
private lemma summable_poissonSeries (hr1 : r < 1) {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t)
    (hα_sq : Summable (fun t ↦ (α t) ^ 2)) (v : S → EuclideanSpace ℝ (Fin K)) (t : ℕ) (s : S) :
    Summable (fun m : ℕ ↦ α (t + m) • ∑ s' : S, ((P ^ m) s s' - π s') • v s') :=
  Summable.of_norm_bounded ((summable_smoothedStep_term hα_nn hα_sq hr0 hr1 t).mul_left
    ((Fintype.card S : ℝ) * C_mix * ∑ u : S, ‖v u‖)) fun m ↦ poissonSeries_norm_le hC hr0 hmix
      (α (t + m)) _ (hα_nn _) v (fun s' ↦ single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ s'))
      m s
private lemma norm_tsum_poissonSeries_le (hr1 : r < 1) {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t)
    (hα_sq : Summable (fun t ↦ (α t) ^ 2)) (v : S → EuclideanSpace ℝ (Fin K)) {B : ℝ}
    (hv : ∀ s', ‖v s'‖ ≤ B) (t : ℕ) (s : S) :
    ‖∑' m : ℕ, α (t + m) • ∑ s' : S, ((P ^ m) s s' - π s') • v s'‖ ≤
      ((Fintype.card S : ℝ) * C_mix * B) * smoothedStep α r t :=
  (norm_tsum_le_tsum_norm (summable_poissonSeries hC hr0 hmix hr1 hα_nn hα_sq v t s).norm).trans
    (((summable_poissonSeries hC hr0 hmix hr1 hα_nn hα_sq v t s).norm.tsum_le_tsum (fun m ↦
      poissonSeries_norm_le hC hr0 hmix (α (t + m)) B (hα_nn _) v hv m s)
      ((summable_smoothedStep_term hα_nn hα_sq hr0 hr1 t).mul_left _)).trans_eq
      (by rw [tsum_mul_left, smoothedStep_apply]))
end PrivatePoisson
/-- Lipschitz bound on `poissonPotential` in `θ`. -/
theorem norm_poissonPotential_sub_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsProbDist π) {C_mix r : ℝ} (hmix : ∀ (m : ℕ) (s s' : S), |(P ^ m) s s' - π s'| ≤
      C_mix * r ^ m) (hC : 0 ≤ C_mix) (hr0 : 0 ≤ r) (hr1 : r < 1) {ϕ : S →
    EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ) (R : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t) (hα_sq : Summable (fun t ↦ (α t) ^ 2))
    (t : ℕ) (s : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin K)) :
    ‖poissonPotential P π ϕ R γ α t s θ₁ - poissonPotential P π ϕ R γ α t s θ₂‖ ≤
      (4 * (Fintype.card S : ℝ) * C_mix) * smoothedStep α r t * ‖θ₁ - θ₂‖ := by
  rw [poissonPotential_apply, poissonPotential_apply, ← (summable_poissonSeries hC hr0 hmix hr1
    hα_nn hα_sq _ t s).tsum_sub (summable_poissonSeries hC hr0 hmix hr1 hα_nn hα_sq _ t s),
    show (fun m : ℕ ↦ α (t + m) • ∑ s' : S, ((P ^ m) s s' - π s') • stateTDDrift P π ϕ R γ s' θ₁ -
        α (t + m) • ∑ s' : S, ((P ^ m) s s' - π s') • stateTDDrift P π ϕ R γ s' θ₂) =
      fun m : ℕ ↦ α (t + m) • ∑ s' : S, ((P ^ m) s s' - π s') •
        (stateTDDrift P π ϕ R γ s' θ₁ - stateTDDrift P π ϕ R γ s' θ₂) from
      funext fun m ↦ by simp only [← smul_sub, ← sum_sub_distrib]]
  exact (norm_tsum_poissonSeries_le hC hr0 hmix hr1 hα_nn hα_sq _
    (fun s' ↦ norm_stateTDDrift_sub_le hP hπ hϕ R hγ0 hγ1 s' θ₁ θ₂) t s).trans_eq (by ring)
/-- Linear growth bound on `poissonPotential` around any reference point `θStar`. -/
theorem norm_poissonPotential_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsProbDist π) {C_mix r : ℝ} (hmix : ∀ (m : ℕ) (s s' : S), |(P ^ m) s s' - π s'| ≤
      C_mix * r ^ m) (hC : 0 ≤ C_mix) (hr0 : 0 ≤ r) (hr1 : r < 1) {ϕ : S →
    EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ) {R : S → ℝ} {rBar : ℝ}
    (hR : ∀ s', |R s'| ≤ rBar) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {α : ℕ → ℝ}
    (hα_nn : ∀ t, 0 ≤ α t) (hα_sq : Summable (fun t ↦ (α t) ^ 2))
    (θStar : EuclideanSpace ℝ (Fin K)) (t : ℕ) (s : S) (θ : EuclideanSpace ℝ (Fin K)) :
    ‖poissonPotential P π ϕ R γ α t s θ‖ ≤ ((Fintype.card S : ℝ) * C_mix *
      (4 + 4 * ‖θStar‖ + 2 * rBar)) * smoothedStep α r t * (1 + ‖θ - θStar‖) :=
  (norm_tsum_poissonSeries_le hC hr0 hmix hr1 hα_nn hα_sq _
    (fun s' ↦ norm_stateTDDrift_le hP hπ hϕ hR hγ0 hγ1 θStar s' θ) t s).trans_eq (by ring)
/-- One-step Markov telescoping identity for `poissonPotential`. -/
theorem sum_smul_poissonPotential_succ {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsProbDist π) {C_mix r : ℝ} (hmix : ∀ (m : ℕ) (s s' : S), |(P ^ m) s s' - π s'| ≤
      C_mix * r ^ m) (hC : 0 ≤ C_mix) (hr0 : 0 ≤ r) (hr1 : r < 1) (ϕ : S →
    EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (γ : ℝ) {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t)
    (hα_sq : Summable (fun t ↦ (α t) ^ 2)) (t : ℕ) (s : S) (θ : EuclideanSpace ℝ (Fin K)) :
    (∑ u : S, P s u • poissonPotential P π ϕ R γ α (t + 1) u θ) =
      poissonPotential P π ϕ R γ α t s θ - α t • stateTDDrift P π ϕ R γ s θ := by
  let d : S → EuclideanSpace ℝ (Fin K) := fun s' ↦ stateTDDrift P π ϕ R γ s' θ
  have hsum_u u := summable_poissonSeries hC hr0 hmix hr1 hα_nn hα_sq d (t + 1) u
  have hpull u : P s u • poissonPotential P π ϕ R γ α (t + 1) u θ =
      ∑' m : ℕ, P s u • (α (t + 1 + m) • ∑ s' : S, ((P ^ m) u s' - π s') • d s') := by
    rw [poissonPotential_apply]; exact ((hsum_u u).tsum_const_smul (P s u)).symm
  simp_rw [hpull]; rw [← Summable.tsum_finsetSum fun u _ ↦ (hsum_u u).const_smul (P s u)]
  have hstep_m m : (∑ u : S, P s u • (α (t + 1 + m) • ∑ s' : S,
      ((P ^ m) u s' - π s') • d s')) =
      α (t + (m + 1)) • ∑ s' : S, ((P ^ (m + 1)) s s' - π s') • d s' := by
    rw [show t + 1 + m = t + (m + 1) by omega]; simp_rw [smul_comm (P s _) (α _), ← smul_sum]
    congr 1; simp_rw [smul_sum]; rw [sum_comm]; refine sum_congr rfl fun s' _ ↦ ?_
    simp_rw [smul_smul, ← sum_smul, mul_sub, sum_sub_distrib, ← sum_mul, ← Matrix.mul_apply,
      ← pow_succ', hP.row_sum s, one_mul]
  have hzero : α (t + 0) • (∑ s' : S, ((P ^ 0) s s' - π s') • d s') = α t • d s := by
    simp only [Nat.add_zero, sub_smul, sum_sub_distrib, pow_zero, Matrix.one_apply, ite_smul,
      one_smul, zero_smul, sum_ite_eq, mem_univ, ↓reduceIte]
    have hsum0 : ∑ s' : S, π s' • d s' = 0 := sum_smul_stateTDDrift_eq_zero P hπ ϕ R γ θ
    rw [hsum0, sub_zero]
  simp_rw [hstep_m]; rw [poissonPotential_apply,
    (summable_poissonSeries hC hr0 hmix hr1 hα_nn hα_sq d t s).tsum_eq_zero_add, hzero,
    add_sub_cancel_left]
end PoissonPotential
/-! ### 4. Almost-Sure Convergence of Trajectory TD(0) -/
section TrajectoryConvergence
variable {S : Type*} {K : ℕ}
/-- Single-trajectory $\mathrm{TD}(0)$ iterates along state path `s` and rewards `r`. -/
noncomputable def tdTrajectory (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s : ℕ → S)
    (r : ℕ → ℝ) (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) : ℕ → EuclideanSpace ℝ (Fin K) :=
  Nat.rec θ₀ fun t θ ↦ tdStep ϕ γ (s t) (s (t + 1)) (r t) (α t) θ
@[simp, grind =] lemma tdTrajectory_zero (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s : ℕ → S)
    (r : ℕ → ℝ) (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) :
    tdTrajectory ϕ γ s r α θ₀ 0 = θ₀ := by rfl
@[simp, grind =] lemma tdTrajectory_succ (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) (s : ℕ → S)
    (r : ℕ → ℝ) (α : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    tdTrajectory ϕ γ s r α θ₀ (t + 1) =
      tdStep ϕ γ (s t) (s (t + 1)) (r t) (α t) (tdTrajectory ϕ γ s r α θ₀ t) := by rfl
private lemma norm_tdDirection_le {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {M_r r : ℝ} (hr : |r| ≤ M_r)
    (θStar : EuclideanSpace ℝ (Fin K)) (s₁ s₂ : S) (θ : EuclideanSpace ℝ (Fin K)) :
    ‖tdDirection ϕ γ s₁ s₂ r θ‖ ≤ (2 + 2 * ‖θStar‖ + M_r) * (1 + ‖θ - θStar‖) := by
  rw [tdDirection_eq_tdMatrix_add_tdRewardVec, tdRewardVec_def]
  have hA := ((tdMatrix ϕ γ s₁ s₂).le_opNorm θ).trans ((mul_le_mul_of_nonneg_right
    (norm_tdMatrix_le_two hϕ hγ0 hγ1 s₁ s₂) (norm_nonneg θ)).trans
    (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add θ θStar) zero_le_two))
  have hb : ‖r • ϕ s₁‖ ≤ M_r := by
    rw [norm_smul, Real.norm_eq_abs]; nlinarith [hϕ.norm_le_one s₁, abs_nonneg r, hr]
  nlinarith [norm_add_le (tdMatrix ϕ γ s₁ s₂ θ) (r • ϕ s₁), (abs_nonneg r).trans hr,
    norm_nonneg θStar, norm_nonneg (θ - θStar)]
private lemma lyapunov_one_step_le {θ θStar W_t W_t1_old W_t1_new g gBar :
    EuclideanSpace ℝ (Fin K)} {α_t s_t s_t1 C_g C_W ω_eig γ : ℝ} (hα : 0 ≤ α_t) (hst : 0 ≤ s_t)
    (hst1 : 0 ≤ s_t1) (hCg : 0 ≤ C_g) (hCW : 0 ≤ C_W) (hWt_sm : C_W * s_t ≤ 1 / 2)
    (hg : ‖g‖ ≤ C_g * (1 + ‖θ - θStar‖)) (hWt : ‖W_t‖ ≤ C_W * s_t * (1 + ‖θ - θStar‖))
    (hδW : ‖W_t1_new - W_t1_old‖ ≤ C_W * s_t1 * ‖α_t • g‖) (hWt1_sm : C_W * s_t1 ≤ 1 / 2)
    (hWt1 : ‖W_t1_old‖ ≤ C_W * s_t1 * (1 + ‖θ - θStar‖))
    (hcoerc : ⟪θ - θStar, gBar⟫_ℝ ≤ -ω_eig * (1 - γ) * ‖θ - θStar‖ ^ 2)
    (hgBar : ‖gBar‖ ≤ 2 * ‖θ - θStar‖) :
    let z_t := (θ - θStar) + W_t; let z_t1 := ((θ + α_t • g) - θStar) + W_t1_new
    let Δmain := α_t • g + W_t1_old - W_t; let η_t := α_t ^ 2 + s_t ^ 2 + s_t1 ^ 2
    let K_rem := 2 * C_W * C_g + 3 * (2 * C_g + C_W) ^ 2; let K_err := K_rem + 2 * C_W
    ‖z_t1‖ ^ 2 ≤ ‖z_t‖ ^ 2 + 2 * ⟪z_t, Δmain⟫_ℝ + K_rem * η_t * (1 + ‖θ - θStar‖) ^ 2 ∧
      ‖z_t‖ ^ 2 + K_rem * η_t * (1 + ‖θ - θStar‖) ^ 2 + 2 * α_t * ⟪z_t, gBar⟫_ℝ ≤
        (1 + 8 * K_err * η_t) * ‖z_t‖ ^ 2 - 2 * ω_eig * (1 - γ) * α_t * ‖θ - θStar‖ ^ 2 +
          8 * K_err * η_t := by
  intro z_t z_t1 Δmain η_t K_rem K_err; let δW := W_t1_new - W_t1_old
  have he0 : 0 ≤ 1 + ‖θ - θStar‖ := by positivity
  have hη : 0 ≤ η_t := by dsimp [η_t]; positivity
  have ham1 : 2 * (α_t * s_t1) ≤ η_t := by dsimp [η_t]; nlinarith [sq_nonneg (α_t - s_t1)]
  have ham0 : 2 * (α_t * s_t) ≤ η_t := by dsimp [η_t]; nlinarith [sq_nonneg (α_t - s_t)]
  have hWt_half := hWt.trans (mul_le_mul_of_nonneg_right hWt_sm he0)
  have hzt_le : ‖z_t‖ ≤ 2 * (1 + ‖θ - θStar‖) := by
    linarith [norm_add_le (θ - θStar) W_t, norm_nonneg (θ - θStar)]
  have hαg : ‖α_t • g‖ ≤ C_g * α_t * (1 + ‖θ - θStar‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left hg hα).trans_eq (by ring)
  have hδW_le : ‖δW‖ ≤ C_W * C_g * (α_t * s_t1) * (1 + ‖θ - θStar‖) :=
    hδW.trans ((mul_le_mul_of_nonneg_left hαg (mul_nonneg hCW hst1)).trans_eq (by ring))
  have h2δW : 2 * ⟪z_t, δW⟫_ℝ ≤ 2 * C_W * C_g * η_t * (1 + ‖θ - θStar‖) ^ 2 :=
    (by linarith [(real_inner_le_norm z_t δW).trans (mul_le_mul hzt_le hδW_le (norm_nonneg _)
      (by positivity))] : 2 * ⟪z_t, δW⟫_ℝ ≤
      2 * C_W * C_g * (2 * (α_t * s_t1)) * (1 + ‖θ - θStar‖) ^ 2).trans (by gcongr)
  have htot_le : ‖Δmain + δW‖ ^ 2 ≤ 3 * (2 * C_g + C_W) ^ 2 * η_t * (1 + ‖θ - θStar‖) ^ 2 := by
    have hδW_α : ‖δW‖ ≤ C_g * α_t * (1 + ‖θ - θStar‖) := by
      nlinarith [mul_nonneg hCg (mul_nonneg hα he0)]
    have hsum_norm : ‖Δmain + δW‖ ≤ (2 * C_g + C_W) * (α_t + s_t + s_t1) * (1 + ‖θ - θStar‖) :=
      (by linarith [norm_add_le (α_t • g + W_t1_old - W_t) δW,
        norm_sub_le (α_t • g + W_t1_old) W_t, norm_add_le (α_t • g) W_t1_old] :
        ‖Δmain + δW‖ ≤ (2 * C_g * α_t + C_W * s_t1 + C_W * s_t) * (1 + ‖θ - θStar‖)).trans
        (mul_le_mul_of_nonneg_right
          (by nlinarith [mul_nonneg hCg (add_nonneg hst hst1), mul_nonneg hCW hα]) he0)
    have h3sq : (α_t + s_t + s_t1) ^ 2 ≤ 3 * η_t := by
      dsimp [η_t]
      nlinarith [sq_nonneg (α_t - s_t), sq_nonneg (α_t - s_t1), sq_nonneg (s_t - s_t1)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2).trans (((show ((2 * C_g + C_W) *
      (α_t + s_t + s_t1) * (1 + ‖θ - θStar‖)) ^ 2 = (2 * C_g + C_W) ^ 2 * (α_t + s_t + s_t1) ^ 2 *
      (1 + ‖θ - θStar‖) ^ 2 by ring).symm ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        h3sq (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring))
  have hsq : ‖z_t1‖ ^ 2 =
      ‖z_t‖ ^ 2 + 2 * ⟪z_t, Δmain⟫_ℝ + 2 * ⟪z_t, δW⟫_ℝ + ‖Δmain + δW‖ ^ 2 := by
    rw [show z_t1 = z_t + (Δmain + δW) by dsimp [z_t, z_t1, Δmain, δW]; abel,
      norm_add_sq_real, inner_add_right]; ring
  have hcross : 2 * α_t * ⟪W_t, gBar⟫_ℝ ≤ 2 * C_W * η_t * (1 + ‖θ - θStar‖) ^ 2 :=
    (by nlinarith [(real_inner_le_norm W_t gBar).trans (mul_le_mul hWt (hgBar.trans (by linarith :
      2 * ‖θ - θStar‖ ≤ 2 * (1 + ‖θ - θStar‖))) (norm_nonneg _) (by positivity))] :
      2 * α_t * ⟪W_t, gBar⟫_ℝ ≤ 2 * C_W * (2 * (α_t * s_t)) * (1 + ‖θ - θStar‖) ^ 2).trans
      (by gcongr)
  have he_le_z : (1 + ‖θ - θStar‖) ^ 2 ≤ 8 * ‖z_t‖ ^ 2 + 8 := by
    have h2 : ‖θ - θStar‖ ≤ ‖z_t‖ + ‖W_t‖ := by simpa [z_t] using norm_sub_le z_t W_t
    linarith [pow_le_pow_left₀ he0 (by linarith : 1 + ‖θ - θStar‖ ≤ 2 * ‖z_t‖ + 2) 2,
      sq_nonneg (2 * ‖z_t‖ - 2)]
  refine ⟨by rw [show K_rem * η_t * (1 + ‖θ - θStar‖) ^ 2 = 2 * C_W * C_g * η_t *
      (1 + ‖θ - θStar‖) ^ 2 + 3 * (2 * C_g + C_W) ^ 2 * η_t * (1 + ‖θ - θStar‖) ^ 2 by
      dsimp [K_rem]; ring]; linarith, ?_⟩
  have h2g : 2 * α_t * ⟪z_t, gBar⟫_ℝ ≤ -2 * ω_eig * (1 - γ) * α_t * ‖θ - θStar‖ ^ 2 +
      2 * C_W * η_t * (1 + ‖θ - θStar‖) ^ 2 := by
    rw [show ⟪z_t, gBar⟫_ℝ = ⟪θ - θStar, gBar⟫_ℝ + ⟪W_t, gBar⟫_ℝ from inner_add_left _ _ _]
    linarith [mul_le_mul_of_nonneg_left hcoerc (mul_nonneg zero_le_two hα)]
  have hK1 := mul_le_mul_of_nonneg_left he_le_z (mul_nonneg (show 0 ≤ K_err by positivity) hη)
  rw [show K_err * η_t * (1 + ‖θ - θStar‖) ^ 2 = K_rem * η_t * (1 + ‖θ - θStar‖) ^ 2 +
    2 * C_W * η_t * (1 + ‖θ - θStar‖) ^ 2 by dsimp [K_err]; ring] at hK1; linarith
section FilteredSpace
variable [Fintype S] [DecidableEq S] [MeasurableSpace S]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
omit [Fintype S] [DecidableEq S] in
private lemma stronglyMeasurable_state_comp [Finite S] [MeasurableSingletonClass S]
    {m : MeasurableSpace Ω} {X : Ω → S} (hX : Measurable[m] X) {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [NormedAddCommGroup E₂] {Y : Ω → E₁} (hY : StronglyMeasurable[m] Y)
    {F : S → E₁ → E₂} (hF : ∀ u : S, Continuous (F u)) :
    StronglyMeasurable[m] (fun ω ↦ F (X ω) (Y ω)) := by
  classical let _ : Fintype S := Fintype.ofFinite S
  rw [show (fun ω ↦ F (X ω) (Y ω)) = ∑ u : S, (X ⁻¹' {u}).indicator (fun ω ↦ F u (Y ω)) by
    ext ω; rw [Finset.sum_apply, sum_eq_single (X ω)] <;> simp +contextual [Ne.symm]]
  exact Finset.stronglyMeasurable_sum univ fun u _ ↦
    ((hF u).comp_stronglyMeasurable hY).indicator (hX (measurableSet_singleton u))
/-- Almost-sure convergence of Markovian linear $\mathrm{TD}(0)$ to `tdFixedPoint`. -/
theorem ae_tendsto_tdTrajectory_tdFixedPoint [MeasurableSingletonClass S] [IsProbabilityMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hMC :
    IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat :
    IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    (hRank : HasFullColumnRank ϕ) (R_eff : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {α : ℕ → ℝ}
    (hα_nn : ∀ t, 0 ≤ α t) (hα_ns : ¬ Summable α) (hα_sq : Summable (fun t ↦ (α t) ^ 2)) {s :
    ℕ → Ω → S} (hs_meas : ∀ t, Measurable[𝒢 t] (s t)) {rObs : ℕ → Ω → ℝ} (hr_meas : ∀ t,
    Measurable[𝒢 (t + 1)] (rObs t)) {M_r : ℝ} (hMr : 0 ≤ M_r) (hr_bdd : ∀ t ω, |rObs t ω| ≤ M_r)
    (h_markov : ∀ (t : ℕ) (u : S), μ[fun ω ↦ if s (t + 1) ω = u then (1 : ℝ) else 0 | 𝒢 t] =ᵐ[μ]
      fun ω ↦ P (s t ω) u) (h_reward : ∀ t : ℕ, μ[rObs t | 𝒢 t] =ᵐ[μ] fun ω ↦ R_eff (s t ω))
    (θ₀ : EuclideanSpace ℝ (Fin K)) :
    ∀ᵐ ω ∂μ, Tendsto (tdTrajectory ϕ γ (fun k ↦ s k ω) (fun k ↦ rObs k ω) α θ₀)
      atTop (𝓝 (tdFixedPoint P π ϕ R_eff γ)) := by
  have : Nonempty S := hπ_prob.nonempty
  obtain ⟨ω_eig, hω_pos, hω_bound⟩ :=
    exists_pos_isMinEigenvalueBound_of_isErgodicMarkovChain hMC hπ_prob hπ_stat hRank
  obtain ⟨C_mix, hC_pos, r, hr_pos, hr_lt, hmix⟩ :=
    exists_geometric_mixing_of_isErgodicMarkovChain hP hMC hπ_prob hπ_stat
  let θStar := tdFixedPoint P π ϕ R_eff γ; let rBar := univ.sup' univ_nonempty (fun x ↦ |R_eff x|)
  have hR_bdd x : |R_eff x| ≤ rBar := le_sup' (fun y ↦ |R_eff y|) (mem_univ x)
  have hrBar0 : 0 ≤ rBar := (abs_nonneg _).trans (hR_bdd (Classical.arbitrary S))
  let C_g := 2 + 2 * ‖θStar‖ + M_r; let sTilde := smoothedStep α r
  let C_W := (Fintype.card S : ℝ) * C_mix * (4 + 4 * ‖θStar‖ + 2 * rBar) + 1
  have hCW_pos : 0 < C_W := by dsimp [C_W]; positivity
  have hsTilde_nn := smoothedStep_nonneg hα_nn hr_pos.le
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_smoothedStep_zero hα_nn hα_sq hr_pos.le hr_lt) (1 / (2 * C_W)) (by positivity)
  have hsTilde_small t (ht : N₀ ≤ t) : C_W * sTilde t ≤ 1 / 2 := by
    have hlt := hN₀ t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsTilde_nn t)] at hlt
    exact (mul_le_mul_of_nonneg_left hlt.le hCW_pos.le).trans_eq (by field_simp [hCW_pos.ne'])
  let θ t ω := tdTrajectory ϕ γ (fun k ↦ s k ω) (fun k ↦ rObs k ω) α θ₀ t
  let W := poissonPotential P π ϕ R_eff γ α; let z t ω := (θ t ω - θStar) + W t (s t ω) (θ t ω)
  have hW_lip t u θ₁ θ₂ : ‖W t u θ₁ - W t u θ₂‖ ≤ C_W * sTilde t * ‖θ₁ - θ₂‖ :=
    (norm_poissonPotential_sub_le hP hπ_prob hmix hC_pos.le hr_pos.le hr_lt hϕ R_eff hγ0 hγ1.le
      hα_nn hα_sq t u θ₁ θ₂).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
        have := Nat.cast_nonneg (α := ℝ) (Fintype.card S); dsimp [C_W]
        nlinarith [norm_nonneg θStar, hC_pos.le, hrBar0]) (hsTilde_nn t)) (norm_nonneg _))
  have hW_le t u θ₁ : ‖W t u θ₁‖ ≤ C_W * sTilde t * (1 + ‖θ₁ - θStar‖) :=
    (norm_poissonPotential_le hP hπ_prob hmix hC_pos.le hr_pos.le hr_lt hϕ hR_bdd hγ0 hγ1.le
      hα_nn hα_sq θStar t u θ₁).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [C_W]; linarith) (hsTilde_nn t)) (by positivity))
  have hW_cont t u : Continuous (W t u) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (C_W * sTilde t)) fun θ₁ θ₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hCW_pos.le (hsTilde_nn t))]
      exact hW_lip t u θ₁ θ₂).continuous
  have hgBar_norm θ₁ : ‖steadyTDDirection P π ϕ R_eff γ θ₁‖ ≤ 2 * ‖θ₁ - θStar‖ := by
    rw [show steadyTDDirection P π ϕ R_eff γ θ₁ = steadyTDMatrix P π ϕ γ (θ₁ - θStar) by
      rw [steadyTDDirection_apply, map_sub,
        steadyTDMatrix_tdFixedPoint hP hπ_prob hπ_stat R_eff hγ0 hγ1 hω_pos hω_bound,
        sub_neg_eq_add]]
    exact ((steadyTDMatrix P π ϕ γ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (norm_steadyTDMatrix_le_two hP hπ_prob hϕ hγ0 hγ1.le) (norm_nonneg _))
  have hθ_meas t : StronglyMeasurable[𝒢 t] (θ t) := by
    induction t with
    | zero => exact stronglyMeasurable_const
    | succ t ih =>
      have hs_t := (hs_meas t).mono (𝒢.mono t.le_succ) le_rfl
      have hθ_t := ih.mono (𝒢.mono t.le_succ)
      have hmat : StronglyMeasurable[𝒢 (t + 1)]
          (fun ω ↦ tdMatrix ϕ γ (s t ω) (s (t + 1) ω) (θ t ω)) := by
        rw [show (fun ω ↦ tdMatrix ϕ γ (s t ω) (s (t + 1) ω) (θ t ω)) =
            ∑ u : S, (s (t + 1) ⁻¹' {u}).indicator fun ω ↦ tdMatrix ϕ γ (s t ω) u (θ t ω) by
          ext ω; rw [Finset.sum_apply, sum_eq_single (s (t + 1) ω)]
          <;> simp +contextual [Ne.symm]]
        exact Finset.stronglyMeasurable_sum univ fun u _ ↦
          (stronglyMeasurable_state_comp hs_t hθ_t fun v ↦ (tdMatrix ϕ γ v u).continuous
            ).indicator (hs_meas (t + 1) (measurableSet_singleton u))
      rw [show θ (t + 1) = fun ω ↦ θ t ω + α t • (tdMatrix ϕ γ (s t ω) (s (t + 1) ω) (θ t ω) +
          rObs t ω • ϕ (s t ω)) by funext ω; dsimp [θ]; rw [tdTrajectory_succ, tdStep_def,
        tdDirection_eq_tdMatrix_add_tdRewardVec, tdRewardVec_def]]
      exact hθ_t.add ((hmat.add ((hr_meas t).stronglyMeasurable.smul
        (stronglyMeasurable_state_comp hs_t (stronglyMeasurable_const (b := ()))
          fun _ ↦ continuous_const))).const_smul (α t))
  have hθ_bdd t : ∃ B, 0 ≤ B ∧ ∀ ω, ‖θ t ω‖ ≤ B := by
    induction t with
    | zero => exact ⟨‖θ₀‖, norm_nonneg _, fun _ ↦ le_rfl⟩
    | succ t ih =>
      obtain ⟨B, hB0, hB⟩ := ih; have hαt := hα_nn t
      refine ⟨B + α t * ((2 + M_r) * (1 + B)), by positivity, fun ω ↦ ?_⟩
      have hg := norm_tdDirection_le hϕ hγ0 hγ1.le (hr_bdd t ω) 0 (s t ω) (s (t + 1) ω) (θ t ω)
      simp only [norm_zero, mul_zero, add_zero, sub_zero] at hg
      dsimp [θ]; rw [tdTrajectory_succ, tdStep_def]
      refine (norm_add_le _ _).trans (add_le_add (hB ω) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαt]
      exact mul_le_mul_of_nonneg_left
        (hg.trans (mul_le_mul_of_nonneg_left (by linarith [hB ω]) (by positivity))) hαt
  have hz_meas t : StronglyMeasurable[𝒢 t] (z t) := ((hθ_meas t).sub stronglyMeasurable_const).add
    (stronglyMeasurable_state_comp (hs_meas t) (hθ_meas t) (hW_cont t))
  have hz_bdd t : ∃ Bz, 0 ≤ Bz ∧ ∀ ω, ‖z t ω‖ ≤ Bz := by
    obtain ⟨B, _, hB⟩ := hθ_bdd t
    refine ⟨(B + ‖θStar‖) + C_W * sTilde t * (1 + B + ‖θStar‖),
      by have := hsTilde_nn t; positivity, fun ω ↦ (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (by linarith [hB ω])) ((hW_le t (s t ω) (θ t ω)).trans
          (mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (θ t ω) θStar, hB ω])
            (mul_nonneg hCW_pos.le (hsTilde_nn t)))))⟩
  let η t := (α t) ^ 2 + (sTilde t) ^ 2 + (sTilde (t + 1)) ^ 2
  let K_rem := 2 * C_W * C_g + 3 * (2 * C_g + C_W) ^ 2; let K_err := K_rem + 2 * C_W
  let 𝒢' : Filtration ℕ mΩ :=
    ⟨fun n ↦ 𝒢 (N₀ + n), fun _ _ h ↦ 𝒢.mono (Nat.add_le_add_left h N₀), fun n ↦ 𝒢.le (N₀ + n)⟩
  let V n ω := ‖z (N₀ + n) ω‖ ^ 2; let β (n : ℕ) (_ : Ω) := 8 * K_err * η (N₀ + n)
  let D n ω := 2 * ω_eig * (1 - γ) * α (N₀ + n) * ‖θ (N₀ + n) ω - θStar‖ ^ 2
  have hV_int n : Integrable (V n) μ := by
    obtain ⟨Bz, _, hBz⟩ := hz_bdd (N₀ + n)
    exact Integrable.of_bound ((((hz_meas (N₀ + n)).norm).pow 2).mono (𝒢'.le n)
      ).aestronglyMeasurable (Bz ^ 2) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _)
        (hBz ω) 2)
  have hASM : IsAlmostSupermartingale V β D β 𝒢' μ := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨fun n ↦ ((hz_meas (N₀ + n)).norm).pow 2, fun _ ↦ stronglyMeasurable_const,
      fun n ↦ stronglyMeasurable_const.mul
        ((((hθ_meas (N₀ + n)).sub stronglyMeasurable_const).norm).pow 2),
      fun _ ↦ stronglyMeasurable_const, hV_int, fun _ ↦ Eventually.of_forall fun _ ↦ sq_nonneg _,
      fun _ ↦ Eventually.of_forall fun _ ↦ by dsimp [β, η, K_err, K_rem]; positivity,
      fun _ ↦ Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        zero_le_two hω_pos.le) (sub_nonneg.mpr hγ1.le)) (hα_nn _)) (sq_nonneg _),
      fun _ ↦ Eventually.of_forall fun _ ↦ by dsimp [β, η, K_err, K_rem]; positivity, fun n ↦ ?_⟩
    let t := N₀ + n; have ht : N₀ ≤ t := Nat.le_add_right N₀ n; have hαt := hα_nn t
    obtain ⟨Bθ, _, hBθ⟩ := hθ_bdd t; obtain ⟨Bz, hBz0, hBz⟩ := hz_bdd t
    have hWb k u ω : ‖W k u (θ t ω)‖ ≤ C_W * sTilde k * (1 + Bθ + ‖θStar‖) :=
      (hW_le k u (θ t ω)).trans (mul_le_mul_of_nonneg_left
        (by linarith [norm_sub_le (θ t ω) θStar, hBθ ω]) (mul_nonneg hCW_pos.le (hsTilde_nn k)))
    let Δmain ω := α t • tdDirection ϕ γ (s t ω) (s (t + 1) ω) (rObs t ω) (θ t ω) +
      W (t + 1) (s (t + 1) ω) (θ t ω) - W t (s t ω) (θ t ω)
    let G_u u ω := ⟪z t ω, α t • tdMatrix ϕ γ (s t ω) u (θ t ω) + W (t + 1) u (θ t ω)⟫_ℝ
    let H_r ω := α t * ⟪z t ω, ϕ (s t ω)⟫_ℝ; let H_W ω := ⟪z t ω, W t (s t ω) (θ t ω)⟫_ℝ
    let I_u u ω := if s (t + 1) ω = u then (1 : ℝ) else 0
    have hGu_m u : StronglyMeasurable[𝒢 t] (G_u u) := (hz_meas t).inner
      (((stronglyMeasurable_state_comp (hs_meas t) (hθ_meas t) fun v ↦
        (tdMatrix ϕ γ v u).continuous).const_smul (α t)).add
        ((hW_cont (t + 1) u).comp_stronglyMeasurable (hθ_meas t)))
    have hHr_m : StronglyMeasurable[𝒢 t] H_r := stronglyMeasurable_const.mul ((hz_meas t).inner
      (stronglyMeasurable_state_comp (hs_meas t) (stronglyMeasurable_const (b := ()))
        fun _ ↦ continuous_const))
    have hHW_m : StronglyMeasurable[𝒢 t] H_W :=
      (hz_meas t).inner (stronglyMeasurable_state_comp (hs_meas t) (hθ_meas t) (hW_cont t))
    have hHW_i : Integrable H_W μ :=
      Integrable.of_bound (hHW_m.mono (𝒢.le t)).aestronglyMeasurable
        (Bz * (C_W * sTilde t * (1 + Bθ + ‖θStar‖))) (Eventually.of_forall fun ω ↦
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hBz ω) (hWb t _ ω) (norm_nonneg _) hBz0))
    have hIu_i u : Integrable (I_u u) μ := Integrable.of_bound ((Measurable.ite (hs_meas (t + 1)
      (measurableSet_singleton u)) measurable_const measurable_const).stronglyMeasurable.mono
      (𝒢.le (t + 1))).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        dsimp [I_u]; split_ifs <;> norm_num)
    have hIG_i u : Integrable (fun ω ↦ I_u u ω * G_u u ω) μ :=
      (hIu_i u).mul_bdd ((hGu_m u).mono (𝒢.le t)).aestronglyMeasurable (Eventually.of_forall
        fun ω ↦ (abs_real_inner_le_norm _ _).trans (mul_le_mul (hBz ω) ((norm_add_le _ _).trans
          (add_le_add (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαt]
            have h2 := norm_tdMatrix_le_two hϕ hγ0 hγ1.le (s t ω) u
            exact mul_le_mul_of_nonneg_left (((tdMatrix ϕ γ (s t ω) u).le_opNorm _).trans
              ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_left (hBθ ω) zero_le_two))) hαt)
            (hWb (t + 1) u ω))) (norm_nonneg _) hBz0))
    have hr_i : Integrable (rObs t) μ := Integrable.of_bound (((hr_meas t).stronglyMeasurable.mono
      (𝒢.le (t + 1))).aestronglyMeasurable) M_r (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hr_bdd t ω)
    have hrH_i : Integrable (fun ω ↦ rObs t ω * H_r ω) μ := hr_i.mul_bdd (c := α t * Bz)
      (hHr_m.mono (𝒢.le t)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp [H_r]; rw [abs_mul, abs_of_nonneg hαt]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ((mul_le_mul (hBz ω)
          (hϕ.norm_le_one (s t ω)) (norm_nonneg _) hBz0).trans (by linarith))) hαt)
    have hdec : (fun ω ↦ ⟪z t ω, Δmain ω⟫_ℝ) =
        fun ω ↦ (∑ u : S, I_u u ω * G_u u ω) + rObs t ω * H_r ω - H_W ω := by
      ext ω; rw [← show G_u (s (t + 1) ω) ω = ∑ u : S, I_u u ω * G_u u ω by simp [I_u]]
      dsimp [Δmain, G_u, H_r, H_W]; rw [tdDirection_eq_tdMatrix_add_tdRewardVec, tdRewardVec_def,
        smul_add]; simp only [inner_sub_right, inner_add_right, inner_smul_right]; ring
    have hsum_i := integrable_finsetSum univ fun u _ ↦ hIG_i u
    have hΔ_int : Integrable (fun ω ↦ ⟪z t ω, Δmain ω⟫_ℝ) μ := by
      rw [hdec]; exact (hsum_i.add hrH_i).sub hHW_i
    have hcond_Δ : μ[fun ω ↦ ⟪z t ω, Δmain ω⟫_ℝ | 𝒢 t] =ᵐ[μ]
        fun ω ↦ α t * ⟪z t ω, steadyTDDirection P π ϕ R_eff γ (θ t ω)⟫_ℝ := by
      rw [hdec]; filter_upwards [condExp_sub (hsum_i.add hrH_i) hHW_i (𝒢 t),
        condExp_add hsum_i hrH_i (𝒢 t),
        show μ[fun ω' ↦ ∑ u : S, I_u u ω' * G_u u ω' | 𝒢 t] =ᵐ[μ]
          fun ω' ↦ ∑ u : S, μ[fun ω'' ↦ I_u u ω'' * G_u u ω'' | 𝒢 t] ω' by
            simpa only [Finset.sum_fn] using condExp_finsetSum (s := univ)
              (f := fun u ω ↦ I_u u ω * G_u u ω) (fun u _ ↦ hIG_i u) (𝒢 t),
        ae_all_iff.mpr fun u ↦ (condExp_mul_of_stronglyMeasurable_right (hGu_m u) (hIG_i u)
          (hIu_i u)).mp ((h_markov t u).mono fun ω hm hp ↦ hp.trans (congrArg (· * G_u u ω) hm)),
        (condExp_mul_of_stronglyMeasurable_right hHr_m hrH_i hr_i).mp ((h_reward t).mono fun ω hrw
          hp ↦ hp.trans (congrArg (· * H_r ω) hrw))] with ω hsub hadd hsum hGu_ae hr_ae
      change μ[(fun ω' ↦ ∑ u : S, I_u u ω' * G_u u ω') +
        (fun ω' ↦ rObs t ω' * H_r ω') - H_W | 𝒢 t] ω = _; rw [hsub, Pi.sub_apply]
      change μ[(fun ω' ↦ ∑ u : S, I_u u ω' * G_u u ω') +
        (fun ω' ↦ rObs t ω' * H_r ω') | 𝒢 t] ω - μ[H_W | 𝒢 t] ω = _
      rw [hadd, Pi.add_apply, hsum, condExp_of_stronglyMeasurable (𝒢.le t) hHW_m hHW_i,
        show μ[fun ω' ↦ rObs t ω' * H_r ω' | 𝒢 t] ω = R_eff (s t ω) * H_r ω from hr_ae,
        show (∑ u : S, μ[fun ω'' ↦ I_u u ω'' * G_u u ω'' | 𝒢 t] ω) =
          ∑ u : S, P (s t ω) u * G_u u ω from sum_congr rfl fun u _ ↦ hGu_ae u,
        show (∑ u : S, P (s t ω) u * G_u u ω) =
          ⟪z t ω, α t • stateTDMatrix P ϕ γ (s t ω) (θ t ω) +
            ∑ u : S, P (s t ω) u • W (t + 1) u (θ t ω)⟫_ℝ by
          rw [inner_add_right, stateTDMatrix_apply, smul_sum, inner_sum, inner_sum,
            ← sum_add_distrib]
          exact sum_congr rfl fun u _ ↦ by
            dsimp [G_u]; simp only [inner_add_right, inner_smul_right]; ring,
        sum_smul_poissonPotential_succ hP hπ_prob hmix hC_pos.le hr_pos.le hr_lt ϕ R_eff γ hα_nn
          hα_sq t (s t ω) (θ t ω),
        ← stateTDMatrix_add_sub_stateTDDrift P π ϕ R_eff γ (s t ω) (θ t ω)]
      dsimp [H_r, H_W]; simp only [inner_add_right, inner_sub_right, inner_smul_right]; ring
    let R_rem ω := V n ω + K_rem * η t * (1 + ‖θ t ω - θStar‖) ^ 2
    have hKrem_m : StronglyMeasurable[𝒢 t] (fun ω ↦ K_rem * η t * (1 + ‖θ t ω - θStar‖) ^ 2) :=
      stronglyMeasurable_const.mul ((stronglyMeasurable_const.add
        (((hθ_meas t).sub stronglyMeasurable_const).norm)).pow 2)
    have hRrem_m : StronglyMeasurable[𝒢 t] R_rem := (((hz_meas t).norm).pow 2).add hKrem_m
    have hRrem_i : Integrable R_rem μ := (hV_int n).add (Integrable.of_bound
      (hKrem_m.mono (𝒢.le t)).aestronglyMeasurable (K_rem * η t * (1 + Bθ + ‖θStar‖) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [η, K_rem]; positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith [norm_sub_le (θ t ω) θStar, hBθ ω]) 2) (by dsimp [η, K_rem]; positivity)))
    have hstep_all ω : V (n + 1) ω ≤ R_rem ω + 2 * ⟪z t ω, Δmain ω⟫_ℝ ∧
        R_rem ω + 2 * α t * ⟪z t ω, steadyTDDirection P π ϕ R_eff γ (θ t ω)⟫_ℝ ≤
          (1 + 8 * K_err * η t) * V n ω - D n ω + β n ω := by
      have hdiff : θ (t + 1) ω =
          θ t ω + α t • tdDirection ϕ γ (s t ω) (s (t + 1) ω) (rObs t ω) (θ t ω) := by
        simp [θ, tdStep_def]
      have hlyap := lyapunov_one_step_le (hα_nn t) (hsTilde_nn t) (hsTilde_nn (t + 1))
        (by positivity : 0 ≤ C_g) hCW_pos.le (hsTilde_small t ht)
        (norm_tdDirection_le hϕ hγ0 hγ1.le (hr_bdd t ω) θStar (s t ω) (s (t + 1) ω) (θ t ω))
        (hW_le t (s t ω) (θ t ω)) (by
          have h1 := hW_lip (t + 1) (s (t + 1) ω) (θ (t + 1) ω) (θ t ω)
          rwa [show θ (t + 1) ω - θ t ω =
            α t • tdDirection ϕ γ (s t ω) (s (t + 1) ω) (rObs t ω) (θ t ω) by
            rw [hdiff, add_sub_cancel_left]] at h1)
        (hsTilde_small (t + 1) (ht.trans t.le_succ)) (hW_le (t + 1) (s (t + 1) ω) (θ t ω))
        (inner_steadyTDDirection_le_neg hP hπ_prob hπ_stat hγ0 hγ1.le hω_bound
          (steadyTDDirection_tdFixedPoint hP hπ_prob hπ_stat R_eff hγ0 hγ1 hω_pos hω_bound)
          (θ t ω)) (hgBar_norm (θ t ω))
      have hlyap1 := hlyap.1; have hlyap2 := hlyap.2; rw [← hdiff] at hlyap1
      change ‖z (t + 1) ω‖ ^ 2 ≤ ‖z t ω‖ ^ 2 + 2 * ⟪z t ω, Δmain ω⟫_ℝ +
        K_rem * η t * (1 + ‖θ t ω - θStar‖) ^ 2 at hlyap1
      change ‖z t ω‖ ^ 2 + K_rem * η t * (1 + ‖θ t ω - θStar‖) ^ 2 +
        2 * α t * ⟪z t ω, steadyTDDirection P π ϕ R_eff γ (θ t ω)⟫_ℝ ≤
        (1 + 8 * K_err * η t) * ‖z t ω‖ ^ 2 -
          2 * ω_eig * (1 - γ) * α t * ‖θ t ω - θStar‖ ^ 2 + 8 * K_err * η t at hlyap2
      dsimp [R_rem, V, β, D]; rw [show N₀ + (n + 1) = t + 1 by omega, show N₀ + n = t by rfl]
      exact ⟨by linarith, by linarith⟩
    have hmono := @condExp_mono Ω ℝ (𝒢' n) mΩ μ (V (n + 1))
      (fun ω ↦ R_rem ω + 2 * ⟪z t ω, Δmain ω⟫_ℝ) _ _ _ _ _ _ _ (hV_int (n + 1))
      (hRrem_i.add (hΔ_int.const_mul 2)) (Eventually.of_forall fun ω ↦ (hstep_all ω).1)
    filter_upwards [hmono, condExp_add hRrem_i (hΔ_int.const_mul 2) (𝒢' n),
      condExp_smul (2 : ℝ) (fun ω ↦ ⟪z t ω, Δmain ω⟫_ℝ) (𝒢' n), hcond_Δ] with ω hle hadd hsm hd
    refine hle.trans ((le_of_eq ?_).trans (hstep_all ω).2)
    change μ[R_rem + (fun ω' ↦ 2 * ⟪z t ω', Δmain ω'⟫_ℝ) | 𝒢' n] ω = _; rw [hadd, Pi.add_apply]
    change μ[R_rem | 𝒢' n] ω + μ[(2 : ℝ) • fun ω' ↦ ⟪z t ω', Δmain ω'⟫_ℝ | 𝒢' n] ω = _
    rw [hsm, Pi.smul_apply, smul_eq_mul, condExp_of_stronglyMeasurable (𝒢.le t) hRrem_m hRrem_i,
      show μ[fun ω' ↦ ⟪z t ω', Δmain ω'⟫_ℝ | 𝒢' n] ω = _ from hd]; ring
  have hsTilde_sq := summable_sq_smoothedStep hα_nn hα_sq hr_pos.le hr_lt
  have hβ_sum : ∀ᵐ ω ∂μ, Summable (fun n ↦ β n ω) := Eventually.of_forall fun _ ↦
    (((summable_nat_add_iff N₀).mpr ((hα_sq.add hsTilde_sq).add
      ((summable_nat_add_iff 1).mpr hsTilde_sq))).congr fun n ↦ by rw [Nat.add_comm]).mul_left _
  obtain ⟨hD_sum_ae, hV_conv_ae⟩ := hASM.ae_summable_and_exists_tendsto hβ_sum hβ_sum
  filter_upwards [hD_sum_ae, hV_conv_ae] with ω hD_sum ⟨v, hv0, hV_lim⟩
  have hz_norm_lim : Tendsto (fun n ↦ ‖z (N₀ + n) ω‖) atTop (𝓝 √v) :=
    ((Real.continuous_sqrt.tendsto v).comp hV_lim).congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨Mz, hMz⟩ := hz_norm_lim.bddAbove_range
  have hsub_le n :
      ‖θ (N₀ + n) ω - θStar‖ ≤ ‖z (N₀ + n) ω‖ + ‖W (N₀ + n) (s (N₀ + n) ω) (θ (N₀ + n) ω)‖ := by
    have h := norm_sub_le (z (N₀ + n) ω) (W (N₀ + n) (s (N₀ + n) ω) (θ (N₀ + n) ω))
    rwa [show z (N₀ + n) ω - W (N₀ + n) (s (N₀ + n) ω) (θ (N₀ + n) ω) =
      θ (N₀ + n) ω - θStar from add_sub_cancel_right _ _] at h
  have hW_zero : Tendsto (fun n ↦ ‖W (N₀ + n) (s (N₀ + n) ω) (θ (N₀ + n) ω)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hW_le _ _ _).trans (mul_le_mul_of_nonneg_left
      (by have := (hMz (Set.mem_range_self n)).trans (le_max_left Mz 0)
          have := (hW_le (N₀ + n) (s (N₀ + n) ω) (θ (N₀ + n) ω)).trans (mul_le_mul_of_nonneg_right
            (hsTilde_small (N₀ + n) (Nat.le_add_right N₀ n)) (by positivity))
          linarith [hsub_le n] : 1 + ‖θ (N₀ + n) ω - θStar‖ ≤ 2 * max Mz 0 + 2)
      (mul_nonneg hCW_pos.le (hsTilde_nn _))))
      (by simpa only [mul_zero, zero_mul] using ((((tendsto_add_atTop_iff_nat N₀).mpr
        (tendsto_smoothedStep_zero hα_nn hα_sq hr_pos.le hr_lt)).congr
        (fun n ↦ by rw [Nat.add_comm])).const_mul C_W).mul_const (2 * max Mz 0 + 2))
  have he_lim : Tendsto (fun n ↦ ‖θ (N₀ + n) ω - θStar‖) atTop (𝓝 √v) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa [sub_zero] using hz_norm_lim.sub hW_zero)
      (by simpa [add_zero] using hz_norm_lim.add hW_zero) (fun n ↦ by
        linarith [norm_add_le (θ (N₀ + n) ω - θStar) (W (N₀ + n) (s (N₀ + n) ω) (θ (N₀ + n) ω))])
      hsub_le
  have hv_zero : v = 0 := by
    by_contra hv_ne; have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_ne)
    obtain ⟨N_v, hNv⟩ := Metric.tendsto_atTop.mp (show Tendsto
        (fun n ↦ ‖θ (N₀ + n) ω - θStar‖ ^ 2) atTop (𝓝 v) by
      simpa only [Real.sq_sqrt hv0] using he_lim.pow 2) (v / 2) (half_pos hv_pos)
    have hpc : 0 < (2 * ω_eig * (1 - γ)) * (v / 2) :=
      mul_pos (mul_pos (mul_pos zero_lt_two hω_pos) (sub_pos.mpr hγ1)) (half_pos hv_pos)
    refine hα_ns ((summable_nat_add_iff (N₀ + N_v)).mp ((summable_mul_left_iff hpc.ne').mp
      (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hpc.le (hα_nn _)) (fun k ↦ by
        have hd := hNv (k + N_v) (Nat.le_add_left N_v k); rw [Real.dist_eq, abs_lt] at hd
        rw [show k + (N₀ + N_v) = N₀ + (k + N_v) by omega]; dsimp [D]
        have hc : 0 ≤ 2 * ω_eig * (1 - γ) := by linarith [mul_pos hω_pos (sub_pos.mpr hγ1)]
        nlinarith [mul_nonneg hc (hα_nn (N₀ + (k + N_v)))])
        ((summable_nat_add_iff N_v).mpr hD_sum))))
  subst hv_zero; rw [Real.sqrt_zero] at he_lim
  exact (tendsto_add_atTop_iff_nat N₀).mp
    ((tendsto_iff_norm_sub_tendsto_zero.mpr he_lim).congr fun n ↦ by rw [Nat.add_comm])
/-- Specialization of `ae_tendsto_tdTrajectory_tdFixedPoint` for `IsRobbinsMonroStepSize α`. -/
theorem ae_tendsto_tdTrajectory_tdFixedPoint_of_robbinsMonro [MeasurableSingletonClass S]
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat :
    IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    (hRank : HasFullColumnRank ϕ) (R_eff : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {α : ℕ → ℝ}
    (hα : IsRobbinsMonroStepSize α) {s : ℕ → Ω → S} (hs_meas : ∀ t, Measurable[𝒢 t] (s t))
    {rObs : ℕ → Ω → ℝ} (hr_meas : ∀ t, Measurable[𝒢 (t + 1)] (rObs t)) {M_r : ℝ} (hMr : 0 ≤ M_r)
    (hr_bdd : ∀ t ω, |rObs t ω| ≤ M_r) (h_markov : ∀ (t : ℕ) (u : S),
      μ[fun ω ↦ if s (t + 1) ω = u then (1 : ℝ) else 0 | 𝒢 t] =ᵐ[μ] fun ω ↦ P (s t ω) u)
    (h_reward : ∀ t : ℕ, μ[rObs t | 𝒢 t] =ᵐ[μ] fun ω ↦ R_eff (s t ω))
    (θ₀ : EuclideanSpace ℝ (Fin K)) :
    ∀ᵐ ω ∂μ, Tendsto (tdTrajectory ϕ γ (fun k ↦ s k ω) (fun k ↦ rObs k ω) α θ₀)
      atTop (𝓝 (tdFixedPoint P π ϕ R_eff γ)) :=
  ae_tendsto_tdTrajectory_tdFixedPoint hP hMC hπ_prob hπ_stat hϕ hRank R_eff hγ0 hγ1
    hα.nonneg hα.not_summable hα.summable_sq hs_meas hr_meas hMr hr_bdd h_markov h_reward θ₀
end FilteredSpace
end TrajectoryConvergence
end Papers.arxiv_2502_04662
