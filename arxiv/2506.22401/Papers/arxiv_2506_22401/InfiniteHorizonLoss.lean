module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yang, Bo Dai, Lin Xiao, Yuejie Chi,
   "Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for
   Sample-Efficient Online RL", arXiv:2506.22401 (v1), https://arxiv.org/abs/2506.22401.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22401.InfiniteHorizonLinear

/-!
# Infinite-Horizon Empirical Loss-Difference Concentration Bounds

This module proves the finite-net Freedman concentration engine
`discounted_finite_net_loss_diff_uniform` and `discounted_finite_net_loss_diff_bound` for
infinite-horizon discounted MDPs, together with its linear-MDP specializations
`discounted_linear_loss_diff_bound_covering`, `discounted_linear_loss_diff_bound`, and
`discounted_linear_loss_diff_bound_of_one_le` (`lm:loss_diff_infinite` in Appendix D of
`arXiv:2506.22401v1`), under standard Lean axioms.

## Source correspondence

- `appendix_proof_RL_infinite.tex` (`lm:loss_diff_infinite`, `eq:loss_diff_infinite`,
  `eq:l_f_Pf`–`eq:L_f_star`, lines 55–64 and 208–527): sample TD-residual difference engine,
  uniform finite-net Freedman bound, Euclidean covering specialization, repaired shifted-logarithm
  loss-difference bound, and verbatim unshifted-logarithm corollary.
-/

public section

namespace Papers.arxiv_2506_22401

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

private theorem integrable_of_meas_abs_le_inf {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C
  (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private theorem abs_integral_le_of_bdd_inf {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C := by
  have hi := integrable_of_meas_abs_le_inf (μ := μ) hg hC
  exact abs_le.mpr
    ⟨by simpa using integral_mono (integrable_const (-C)) hi fun x ↦ (abs_le.mp (hC x)).1,
      (integral_mono hi (integrable_const C) fun x ↦ (abs_le.mp (hC x)).2).trans_eq (by simp)⟩

/-! ### 1. Sample TD-Residual Difference Helpers and Freedman Engine -/

section FiniteNetLossDiff
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]

section Helpers
variable {M : DiscountedMDP S A}

private noncomputable def discTdSqDiffSample (M : DiscountedMDP S A)
    (f_next f_curr : S × A → ℝ) (π : S → A → ℝ) (ξ : (S × A) × S) : ℝ :=
  ∑ a' : A, π ξ.2 a' * (discountedTDResidual M f_next f_curr ξ a' ^ 2 -
    discountedTDResidual M f_next (discountedBellmanOp M π f_next) ξ a' ^ 2)

private theorem discTdSqDiffSample_eq_sub_expectedSqTD (M : DiscountedMDP S A)
    (f_next f_curr : S × A → ℝ) (π : S → A → ℝ) (ξ : (S × A) × S) :
    discTdSqDiffSample M f_next f_curr π ξ =
      discountedExpectedSqTD M f_next f_curr π ξ -
        discountedExpectedSqTD M f_next (discountedBellmanOp M π f_next) π ξ := by
  rw [discTdSqDiffSample, discountedExpectedSqTD_apply, discountedExpectedSqTD_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem discTdSqDiffSample_eq_mul (M : DiscountedMDP S A) (f_next f_curr : S × A → ℝ)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (sa : S × A) (s' : S) :
    discTdSqDiffSample M f_next f_curr π (sa, s') =
      (discountedBellmanOp M π f_next sa - f_curr sa) *
        ((discountedBellmanOp M π f_next sa - f_curr sa) + 2 * M.γ *
          (discountedProxyV f_next π s' - ∫ s'', discountedProxyV f_next π s'' ∂(M.P sa))) := by
  let Δ := discountedBellmanOp M π f_next sa - f_curr sa
  let μ_v := ∫ s'', discountedProxyV f_next π s'' ∂(M.P sa)
  have h_term : ∀ a' : A, discountedTDResidual M f_next f_curr (sa, s') a' ^ 2 -
      discountedTDResidual M f_next (discountedBellmanOp M π f_next) (sa, s') a' ^ 2 =
      Δ ^ 2 + 2 * Δ * (M.γ * (f_next (s', a') - μ_v)) := fun a' ↦ by
    rw [eq_add_of_sub_eq (discountedTDResidual_sub_bellmanOp M π f_next f_curr (sa, s') a'),
      discountedTDResidual_bellmanOp]; ring
  dsimp only [discTdSqDiffSample]; simp_rw [h_term]
  rw [show (∑ a' : A, π s' a' * (Δ ^ 2 + 2 * Δ * (M.γ * (f_next (s', a') - μ_v)))) =
      (∑ a' : A, π s' a' * (Δ ^ 2 - 2 * Δ * M.γ * μ_v)) +
        2 * Δ * M.γ * ∑ a' : A, π s' a' * f_next (s', a') by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Finset.sum_mul, hπ.sum_eq_one s', one_mul, ← discountedProxyV_apply]
  ring

private theorem abs_integral_discountedProxyV_le {f : S × A → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ sa, |f sa| ≤ 1 / (1 - M.γ)) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (sa : S × A) :
    |∫ s'', discountedProxyV f π s'' ∂(M.P sa)| ≤ 1 / (1 - M.γ) :=
  abs_integral_le_of_bdd_inf (measurable_discountedProxyV hf_meas hπ.measurable)
    fun s'' ↦ abs_discountedProxyV_le hπ fun a' ↦ hf_bdd (s'', a')

private theorem abs_discountedBellmanOp_le {f : S × A → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ sa, |f sa| ≤ 1 / (1 - M.γ)) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (sa : S × A) : |discountedBellmanOp M π f sa| ≤ 1 / (1 - M.γ) := by
  have hμ := abs_integral_discountedProxyV_le (M := M) hf_meas hf_bdd hπ sa
  rw [discountedBellmanOp_apply]
  calc |M.r sa + M.γ * ∫ s'', discountedProxyV f π s'' ∂(M.P sa)|
      ≤ |M.r sa| + M.γ * |∫ s'', discountedProxyV f π s'' ∂(M.P sa)| := by
        refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg M.γ_nonneg]
    _ ≤ 1 + M.γ * (1 / (1 - M.γ)) :=
        add_le_add (M.abs_r_le_one sa) (mul_le_mul_of_nonneg_left hμ M.γ_nonneg)
    _ = 1 / (1 - M.γ) := by have := M.one_sub_γ_ne_zero; field_simp; ring

private theorem abs_discBellman_diff_le {f_next f_curr : S × A → ℝ}
    (hf_next_meas : Measurable f_next) (hf_next_bdd : ∀ sa, |f_next sa| ≤ 1 / (1 - M.γ))
    (hf_curr_bdd : ∀ sa, |f_curr sa| ≤ 1 / (1 - M.γ)) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (sa : S × A) : |discountedBellmanOp M π f_next sa - f_curr sa| ≤ 2 / (1 - M.γ) := by
  exact (abs_sub _ _).trans ((add_le_add
    (abs_discountedBellmanOp_le hf_next_meas hf_next_bdd hπ sa) (hf_curr_bdd sa)).trans_eq
    (by ring))

private theorem abs_disc_td_factor_le {f_next f_curr : S × A → ℝ}
    (hf_next_meas : Measurable f_next) (hf_next_bdd : ∀ sa, |f_next sa| ≤ 1 / (1 - M.γ))
    (hf_curr_bdd : ∀ sa, |f_curr sa| ≤ 1 / (1 - M.γ)) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (sa : S × A) (s' : S) :
    |(discountedBellmanOp M π f_next sa - f_curr sa) + 2 * M.γ *
      (discountedProxyV f_next π s' - ∫ s'', discountedProxyV f_next π s'' ∂(M.P sa))| ≤
      4 / (1 - M.γ) := by
  have hv := abs_le.mp (abs_discountedProxyV_le hπ fun a' ↦ hf_next_bdd (s', a'))
  have hμ := abs_le.mp (abs_integral_discountedProxyV_le (M := M) hf_next_meas hf_next_bdd hπ sa)
  have hf := abs_le.mp (hf_curr_bdd sa)
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have hγ0 : 0 ≤ M.γ := M.γ_nonneg
  have hγ1 : M.γ < 1 := M.γ_lt_one
  have hmul_v1 : -(M.γ / (1 - M.γ)) ≤ M.γ * discountedProxyV f_next π s' := by
    have := mul_le_mul_of_nonneg_left hv.1 hγ0; linarith [show M.γ * -(1 / (1 - M.γ)) =
      -(M.γ / (1 - M.γ)) by ring]
  have hmul_v2 : M.γ * discountedProxyV f_next π s' ≤ M.γ / (1 - M.γ) := by
    have := mul_le_mul_of_nonneg_left hv.2 hγ0; linarith [show M.γ * (1 / (1 - M.γ)) =
      M.γ / (1 - M.γ) by ring]
  have hmul_μ1 : -(M.γ / (1 - M.γ)) ≤ M.γ * ∫ s'', discountedProxyV f_next π s'' ∂(M.P sa) := by
    have := mul_le_mul_of_nonneg_left hμ.1 hγ0; linarith [show M.γ * -(1 / (1 - M.γ)) =
      -(M.γ / (1 - M.γ)) by ring]
  have hmul_μ2 : M.γ * ∫ s'', discountedProxyV f_next π s'' ∂(M.P sa) ≤ M.γ / (1 - M.γ) := by
    have := mul_le_mul_of_nonneg_left hμ.2 hγ0; linarith [show M.γ * (1 / (1 - M.γ)) =
      M.γ / (1 - M.γ) by ring]
  have hγ_le : M.γ / (1 - M.γ) ≤ 1 / (1 - M.γ) :=
    div_le_div_of_nonneg_right hγ1.le h1m.le
  have h1_le : (1 : ℝ) ≤ 1 / (1 - M.γ) := by
    rw [le_div_iff₀ h1m]; linarith
  have hsum_id : 1 + M.γ / (1 - M.γ) = 1 / (1 - M.γ) := by
    have := M.one_sub_γ_ne_zero; field_simp; ring
  have h4div : 4 / (1 - M.γ) =
      1 / (1 - M.γ) + 1 / (1 - M.γ) + 1 / (1 - M.γ) + 1 / (1 - M.γ) := by ring
  have h_eq : M.r sa + M.γ * (∫ s'', discountedProxyV f_next π s'' ∂(M.P sa)) - f_curr sa +
      2 * M.γ * (discountedProxyV f_next π s' -
        ∫ s'', discountedProxyV f_next π s'' ∂(M.P sa)) =
      M.r sa - f_curr sa + 2 * (M.γ * discountedProxyV f_next π s') -
        M.γ * (∫ s'', discountedProxyV f_next π s'' ∂(M.P sa)) := by ring
  rw [discountedBellmanOp_apply, h_eq]
  exact abs_le.mpr ⟨by linarith [M.r_nonneg sa], by linarith [M.r_le_one sa]⟩

private theorem abs_discTdSqDiffSample_le {f_next f_curr : S × A → ℝ}
    (hf_next_meas : Measurable f_next) (hf_next_bdd : ∀ sa, |f_next sa| ≤ 1 / (1 - M.γ))
    (hf_curr_bdd : ∀ sa, |f_curr sa| ≤ 1 / (1 - M.γ)) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (ξ : (S × A) × S) : |discTdSqDiffSample M f_next f_curr π ξ| ≤ 4 / (1 - M.γ) ^ 2 := by
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have hγ0 : 0 ≤ M.γ := M.γ_nonneg
  have hγ1 : M.γ < 1 := M.γ_lt_one
  have hμ := abs_le.mp (abs_integral_discountedProxyV_le (M := M) hf_next_meas hf_next_bdd hπ ξ.1)
  have hf_c := abs_le.mp (hf_curr_bdd ξ.1)
  have hsum_id : 1 + M.γ / (1 - M.γ) = 1 / (1 - M.γ) := by
    have := M.one_sub_γ_ne_zero; field_simp; ring
  have hγ_le : M.γ / (1 - M.γ) ≤ 1 / (1 - M.γ) := div_le_div_of_nonneg_right hγ1.le h1m.le
  have hsq : ∀ {x : ℝ}, |x| ≤ 2 / (1 - M.γ) → x ^ 2 ≤ 4 / (1 - M.γ) ^ 2 := fun {x} hx ↦ by
    have hp := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs, div_pow] at hp; linarith
  have hterm : ∀ a' : A, |discountedTDResidual M f_next f_curr ξ a' ^ 2 -
      discountedTDResidual M f_next (discountedBellmanOp M π f_next) ξ a' ^ 2| ≤
      4 / (1 - M.γ) ^ 2 := fun a' ↦ by
    have hf_n := abs_le.mp (hf_next_bdd (ξ.2, a'))
    have hmul_n1 : -(M.γ / (1 - M.γ)) ≤ M.γ * f_next (ξ.2, a') := by
      have := mul_le_mul_of_nonneg_left hf_n.1 hγ0; linarith [show M.γ * -(1 / (1 - M.γ)) =
        -(M.γ / (1 - M.γ)) by ring]
    have hmul_n2 : M.γ * f_next (ξ.2, a') ≤ M.γ / (1 - M.γ) := by
      have := mul_le_mul_of_nonneg_left hf_n.2 hγ0; linarith [show M.γ * (1 / (1 - M.γ)) =
        M.γ / (1 - M.γ) by ring]
    have hmul_μ1 : -(M.γ / (1 - M.γ)) ≤ M.γ * ∫ s'', discountedProxyV f_next π s'' ∂(M.P ξ.1) := by
      have := mul_le_mul_of_nonneg_left hμ.1 hγ0; linarith [show M.γ * -(1 / (1 - M.γ)) =
        -(M.γ / (1 - M.γ)) by ring]
    have hmul_μ2 : M.γ * ∫ s'', discountedProxyV f_next π s'' ∂(M.P ξ.1) ≤ M.γ / (1 - M.γ) := by
      have := mul_le_mul_of_nonneg_left hμ.2 hγ0; linarith [show M.γ * (1 / (1 - M.γ)) =
        M.γ / (1 - M.γ) by ring]
    have h2div : 2 / (1 - M.γ) = 1 / (1 - M.γ) + 1 / (1 - M.γ) := by ring
    have hu := hsq (x := discountedTDResidual M f_next f_curr ξ a') (by
      rw [discountedTDResidual_apply]
      exact abs_le.mpr ⟨by linarith [M.r_nonneg ξ.1], by linarith [M.r_le_one ξ.1]⟩)
    have hv := hsq (x := discountedTDResidual M f_next (discountedBellmanOp M π f_next) ξ a') (by
      rw [discountedTDResidual_bellmanOp, mul_sub]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (discountedTDResidual M f_next f_curr ξ a')],
      by nlinarith [sq_nonneg (discountedTDResidual M f_next
        (discountedBellmanOp M π f_next) ξ a')]⟩
  calc |discTdSqDiffSample M f_next f_curr π ξ|
      ≤ ∑ a' : A, |π ξ.2 a' * (discountedTDResidual M f_next f_curr ξ a' ^ 2 -
          discountedTDResidual M f_next (discountedBellmanOp M π f_next) ξ a' ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a' : A, π ξ.2 a' * |discountedTDResidual M f_next f_curr ξ a' ^ 2 -
          discountedTDResidual M f_next (discountedBellmanOp M π f_next) ξ a' ^ 2| :=
        Finset.sum_congr rfl fun a' _ ↦ by rw [abs_mul, abs_of_nonneg (hπ.nonneg ξ.2 a')]
    _ ≤ ∑ a' : A, π ξ.2 a' * (4 / (1 - M.γ) ^ 2) :=
        Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left (hterm a') (hπ.nonneg ξ.2 a')
    _ = 4 / (1 - M.γ) ^ 2 := by rw [← Finset.sum_mul, hπ.sum_eq_one ξ.2, one_mul]

private theorem sq_discTdSqDiffSample_le {f_next f_curr : S × A → ℝ}
    (hf_next_meas : Measurable f_next) (hf_next_bdd : ∀ sa, |f_next sa| ≤ 1 / (1 - M.γ))
    (hf_curr_bdd : ∀ sa, |f_curr sa| ≤ 1 / (1 - M.γ)) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (ξ : (S × A) × S) :
    (discTdSqDiffSample M f_next f_curr π ξ) ^ 2 ≤
      (16 / (1 - M.γ) ^ 2) * (discountedBellmanOp M π f_next ξ.1 - f_curr ξ.1) ^ 2 := by
  rcases ξ with ⟨sa, s'⟩
  rw [discTdSqDiffSample_eq_mul M f_next f_curr hπ sa s', mul_pow]
  have hfac := pow_le_pow_left₀ (abs_nonneg _)
    (abs_disc_td_factor_le hf_next_meas hf_next_bdd hf_curr_bdd hπ sa s') 2
  rw [sq_abs, div_pow] at hfac
  have h16 : (4 : ℝ) ^ 2 / (1 - M.γ) ^ 2 = 16 / (1 - M.γ) ^ 2 := by ring
  rw [h16] at hfac
  nlinarith [sq_nonneg (discountedBellmanOp M π f_next sa - f_curr sa)]

private theorem integral_discTdSqDiffSample {f_next f_curr : S × A → ℝ}
    (hf_next_meas : Measurable f_next) (hf_next_bdd : ∀ sa, |f_next sa| ≤ 1 / (1 - M.γ))
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (sa : S × A) :
    ∫ s', discTdSqDiffSample M f_next f_curr π (sa, s') ∂(M.P sa) =
      (discountedBellmanOp M π f_next sa - f_curr sa) ^ 2 := by
  simp_rw [discTdSqDiffSample_eq_mul M f_next f_curr hπ sa]
  have hint := integrable_of_meas_abs_le_inf
    (measurable_discountedProxyV hf_next_meas hπ.measurable)
    (C := 1 / (1 - M.γ)) (fun s' ↦ abs_discountedProxyV_le hπ fun a' ↦ hf_next_bdd (s', a'))
    (μ := M.P sa)
  let Δ := discountedBellmanOp M π f_next sa - f_curr sa
  let μ_v := ∫ s'', discountedProxyV f_next π s'' ∂(M.P sa)
  have h1 : Integrable (fun s' ↦ 2 * M.γ * (discountedProxyV f_next π s' - μ_v)) (M.P sa) :=
    (hint.sub (integrable_const μ_v)).const_mul (2 * M.γ)
  have h2 : ∫ s', (Δ + 2 * M.γ * (discountedProxyV f_next π s' - μ_v)) ∂(M.P sa) = Δ := by
    rw [integral_add (integrable_const Δ) h1, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub hint (integrable_const μ_v), integral_const,
      probReal_univ, one_smul, sub_self, mul_zero, add_zero]
  change ∫ s', Δ * (Δ + 2 * M.γ * (discountedProxyV f_next π s' - μ_v)) ∂(M.P sa) = Δ ^ 2
  rw [integral_const_mul, h2]; ring

private theorem measurable_discTdSqDiffSample (M : DiscountedMDP S A)
    {f_next f_curr : S × A → ℝ} (hf_next : Measurable f_next) (hf_curr : Measurable f_curr)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) :
    Measurable (discTdSqDiffSample M f_next f_curr π) := by
  refine Finset.measurable_sum Finset.univ fun a' _ ↦
    ((hπ.measurable a').comp measurable_snd).mul ?_
  have hr : ∀ {g : S × A → ℝ}, Measurable g → Measurable (fun ξ : (S × A) × S ↦
      M.r ξ.1 + M.γ * f_next (ξ.2, a') - g ξ.1) := fun hg ↦
    ((M.measurable_r.comp measurable_fst).add
      (measurable_const.mul (hf_next.comp (measurable_snd.prodMk measurable_const)))).sub
      (hg.comp measurable_fst)
  simp_rw [discountedTDResidual_apply]
  exact ((hr hf_curr).pow_const 2).sub
    ((hr (measurable_discountedBellmanOp M hπ hf_next)).pow_const 2)

section Perturb
variable {f₁ f₂ : S × A → ℝ} (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
  (hf₁_b : ∀ sa, |f₁ sa| ≤ 1 / (1 - M.γ)) (hf₂_b : ∀ sa, |f₂ sa| ≤ 1 / (1 - M.γ))
  {π₁ π₂ : S → A → ℝ} (hπ₁ : IsStationaryPolicy π₁) (hπ₂ : IsStationaryPolicy π₂)
  {ε : ℝ} (hε : 0 ≤ ε) (hf_diff : ∀ sa, |f₁ sa - f₂ sa| ≤ ε)
  (hπ_diff : ∀ s, ∑ a : A, |π₁ s a - π₂ s a| ≤ 2 * ε)

include hf₂_b hπ₁ hε hf_diff hπ_diff in
private theorem abs_discountedProxyV_sub_le (s' : S) :
    |discountedProxyV f₁ π₁ s' - discountedProxyV f₂ π₂ s'| ≤ 3 * ε / (1 - M.γ) := by
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have h1_le : (1 : ℝ) ≤ 1 / (1 - M.γ) := by rw [le_div_iff₀ h1m]; linarith [M.γ_nonneg]
  rw [discountedProxyV_apply, discountedProxyV_apply, show (∑ a' : A, π₁ s' a' * f₁ (s', a')) -
      (∑ a' : A, π₂ s' a' * f₂ (s', a')) =
    (∑ a' : A, π₁ s' a' * (f₁ (s', a') - f₂ (s', a'))) +
      ∑ a' : A, (π₁ s' a' - π₂ s' a') * f₂ (s', a') by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have ht1 : |∑ a' : A, π₁ s' a' * (f₁ (s', a') - f₂ (s', a'))| ≤ ε := by
    rw [← discountedProxyV_apply (f := fun sa ↦ f₁ sa - f₂ sa)]
    exact abs_discountedProxyV_le hπ₁ fun a' ↦ hf_diff (s', a')
  have ht2 : |∑ a' : A, (π₁ s' a' - π₂ s' a') * f₂ (s', a')| ≤ 2 * ε / (1 - M.γ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      calc ∑ a' : A, |(π₁ s' a' - π₂ s' a') * f₂ (s', a')|
          ≤ ∑ a' : A, |π₁ s' a' - π₂ s' a'| * (1 / (1 - M.γ)) :=
            Finset.sum_le_sum fun a' _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hf₂_b (s', a')) (abs_nonneg _)
        _ = (∑ a' : A, |π₁ s' a' - π₂ s' a'|) * (1 / (1 - M.γ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * ε) * (1 / (1 - M.γ)) :=
            mul_le_mul_of_nonneg_right (hπ_diff s') (one_div_nonneg.mpr h1m.le)
        _ = 2 * ε / (1 - M.γ) := by ring
  have hε_le : ε ≤ ε / (1 - M.γ) := by
    have := mul_le_mul_of_nonneg_left h1_le hε; linarith [show ε * (1 / (1 - M.γ)) =
      ε / (1 - M.γ) by ring]
  exact (abs_add_le _ _).trans (by linarith [add_le_add ht1 ht2,
    show ε / (1 - M.γ) + 2 * ε / (1 - M.γ) = 3 * ε / (1 - M.γ) by ring])

include hf₁_m hf₂_m hf₁_b hf₂_b hπ₁ hπ₂ hε hf_diff hπ_diff in
private theorem abs_integral_discountedProxyV_sub_le (sa : S × A) :
    |(∫ s'', discountedProxyV f₁ π₁ s'' ∂(M.P sa)) -
        ∫ s'', discountedProxyV f₂ π₂ s'' ∂(M.P sa)| ≤ 3 * ε / (1 - M.γ) := by
  have hi1 := integrable_of_meas_abs_le_inf (measurable_discountedProxyV hf₁_m hπ₁.measurable)
    (C := 1 / (1 - M.γ)) (fun s'' ↦ abs_discountedProxyV_le hπ₁ fun a' ↦ hf₁_b (s'', a'))
    (μ := M.P sa)
  have hi2 := integrable_of_meas_abs_le_inf (measurable_discountedProxyV hf₂_m hπ₂.measurable)
    (C := 1 / (1 - M.γ)) (fun s'' ↦ abs_discountedProxyV_le hπ₂ fun a' ↦ hf₂_b (s'', a'))
    (μ := M.P sa)
  rw [← integral_sub hi1 hi2]
  exact abs_integral_le_of_bdd_inf ((measurable_discountedProxyV hf₁_m hπ₁.measurable).sub
    (measurable_discountedProxyV hf₂_m hπ₂.measurable))
    (abs_discountedProxyV_sub_le hf₂_b hπ₁ hε hf_diff hπ_diff)

include hf₁_m hf₂_m hf₁_b hf₂_b hπ₁ hπ₂ hε hf_diff hπ_diff in
private theorem abs_discBellman_diff_sub_le (sa : S × A) :
    |(discountedBellmanOp M π₁ f₁ sa - f₁ sa) -
      (discountedBellmanOp M π₂ f₂ sa - f₂ sa)| ≤ 4 * ε / (1 - M.γ) := by
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have h1_le : (1 : ℝ) ≤ 1 / (1 - M.γ) := by rw [le_div_iff₀ h1m]; linarith [M.γ_nonneg]
  rw [show (discountedBellmanOp M π₁ f₁ sa - f₁ sa) -
      (discountedBellmanOp M π₂ f₂ sa - f₂ sa) =
    M.γ * ((∫ s'', discountedProxyV f₁ π₁ s'' ∂(M.P sa)) -
      ∫ s'', discountedProxyV f₂ π₂ s'' ∂(M.P sa)) - (f₁ sa - f₂ sa) by
    rw [discountedBellmanOp_apply, discountedBellmanOp_apply]; ring]
  have hμ := abs_integral_discountedProxyV_sub_le hf₁_m hf₂_m hf₁_b hf₂_b hπ₁ hπ₂ hε hf_diff
    hπ_diff sa
  have hγμ : |M.γ * ((∫ s'', discountedProxyV f₁ π₁ s'' ∂(M.P sa)) -
      ∫ s'', discountedProxyV f₂ π₂ s'' ∂(M.P sa))| ≤ 3 * ε / (1 - M.γ) := by
    rw [abs_mul, abs_of_nonneg M.γ_nonneg]
    exact (mul_le_mul_of_nonneg_left hμ M.γ_nonneg).trans
      (mul_le_of_le_one_left (by positivity) M.γ_lt_one.le)
  have hf_le : |f₁ sa - f₂ sa| ≤ ε / (1 - M.γ) := (hf_diff sa).trans (by
    have := mul_le_mul_of_nonneg_left h1_le hε
    linarith [show ε * (1 / (1 - M.γ)) = ε / (1 - M.γ) by ring])
  exact (abs_sub _ _).trans (by linarith [add_le_add hγμ hf_le,
    show 3 * ε / (1 - M.γ) + ε / (1 - M.γ) = 4 * ε / (1 - M.γ) by ring])

include hf₁_m hf₂_m hf₁_b hf₂_b hπ₁ hπ₂ hε hf_diff hπ_diff in
private theorem abs_discountedSqBellmanErr_sub_le (sa : S × A) :
    |discountedSqBellmanErr M f₁ sa π₁ - discountedSqBellmanErr M f₂ sa π₂| ≤
      16 * ε / (1 - M.γ) ^ 2 := by
  let Δ₁ := discountedBellmanOp M π₁ f₁ sa - f₁ sa
  let Δ₂ := discountedBellmanOp M π₂ f₂ sa - f₂ sa
  have hΔ_sum : |Δ₁ + Δ₂| ≤ 4 / (1 - M.γ) := (abs_add_le _ _).trans (by
    have h1 := abs_discBellman_diff_le hf₁_m hf₁_b hf₁_b hπ₁ sa
    have h2 := abs_discBellman_diff_le hf₂_m hf₂_b hf₂_b hπ₂ sa
    linarith [show 2 / (1 - M.γ) + 2 / (1 - M.γ) = 4 / (1 - M.γ) by ring])
  have hΔ_diff := abs_discBellman_diff_sub_le hf₁_m hf₂_m hf₁_b hf₂_b hπ₁ hπ₂ hε hf_diff hπ_diff sa
  have h1m := M.one_sub_γ_pos
  rw [discountedSqBellmanErr_apply, discountedSqBellmanErr_apply,
    show Δ₁ ^ 2 - Δ₂ ^ 2 = (Δ₁ + Δ₂) * (Δ₁ - Δ₂) by ring, abs_mul]
  exact (mul_le_mul hΔ_sum hΔ_diff (abs_nonneg _) (by positivity)).trans_eq
    (by field_simp [h1m.ne']; ring)

include hf₁_m hf₂_m hf₁_b hf₂_b hπ₁ hπ₂ hε hf_diff hπ_diff in
private theorem abs_discTdSqDiffSample_diag_sub_le (ξ : (S × A) × S) :
    |discTdSqDiffSample M f₁ f₁ π₁ ξ - discTdSqDiffSample M f₂ f₂ π₂ ξ| ≤
      36 * ε / (1 - M.γ) ^ 2 := by
  rcases ξ with ⟨sa, s'⟩
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have h1_le : (1 : ℝ) ≤ 1 / (1 - M.γ) := by rw [le_div_iff₀ h1m]; linarith [M.γ_nonneg]
  rw [discTdSqDiffSample_eq_mul M f₁ f₁ hπ₁ sa s', discTdSqDiffSample_eq_mul M f₂ f₂ hπ₂ sa s']
  let Δ₁ := discountedBellmanOp M π₁ f₁ sa - f₁ sa
  let Δ₂ := discountedBellmanOp M π₂ f₂ sa - f₂ sa
  let B₁ := Δ₁ + 2 * M.γ * (discountedProxyV f₁ π₁ s' -
    ∫ s'', discountedProxyV f₁ π₁ s'' ∂(M.P sa))
  let B₂ := Δ₂ + 2 * M.γ * (discountedProxyV f₂ π₂ s' -
    ∫ s'', discountedProxyV f₂ π₂ s'' ∂(M.P sa))
  have hV := abs_discountedProxyV_sub_le hf₂_b hπ₁ hε hf_diff hπ_diff s'
  have hμ := abs_integral_discountedProxyV_sub_le hf₁_m hf₂_m hf₁_b hf₂_b hπ₁ hπ₂ hε hf_diff
    hπ_diff sa
  have hΔ := abs_discBellman_diff_sub_le hf₁_m hf₂_m hf₁_b hf₂_b hπ₁ hπ₂ hε hf_diff hπ_diff sa
  have hB : |B₁ - B₂| ≤ 10 * ε / (1 - M.γ) := by
    rw [show B₁ - B₂ = (2 * M.γ) * (discountedProxyV f₁ π₁ s' - discountedProxyV f₂ π₂ s') -
        M.γ * ((∫ s'', discountedProxyV f₁ π₁ s'' ∂(M.P sa)) -
          ∫ s'', discountedProxyV f₂ π₂ s'' ∂(M.P sa)) - (f₁ sa - f₂ sa) by
      dsimp only [B₁, B₂, Δ₁, Δ₂]
      rw [discountedBellmanOp_apply, discountedBellmanOp_apply]; ring]
    have ht1 : |(2 * M.γ) * (discountedProxyV f₁ π₁ s' - discountedProxyV f₂ π₂ s')| ≤
        6 * ε / (1 - M.γ) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two M.γ_nonneg)]
      calc (2 * M.γ) * |discountedProxyV f₁ π₁ s' - discountedProxyV f₂ π₂ s'|
          ≤ (2 * 1) * (3 * ε / (1 - M.γ)) :=
            mul_le_mul (by linarith [M.γ_lt_one]) hV (abs_nonneg _) (by positivity)
        _ = 6 * ε / (1 - M.γ) := by ring
    have ht2 : |M.γ * ((∫ s'', discountedProxyV f₁ π₁ s'' ∂(M.P sa)) -
        ∫ s'', discountedProxyV f₂ π₂ s'' ∂(M.P sa))| ≤ 3 * ε / (1 - M.γ) := by
      rw [abs_mul, abs_of_nonneg M.γ_nonneg]
      exact (mul_le_mul_of_nonneg_left hμ M.γ_nonneg).trans
        (mul_le_of_le_one_left (by positivity) M.γ_lt_one.le)
    have ht3 : |f₁ sa - f₂ sa| ≤ ε / (1 - M.γ) := (hf_diff sa).trans (by
      have := mul_le_mul_of_nonneg_left h1_le hε
      linarith [show ε * (1 / (1 - M.γ)) = ε / (1 - M.γ) by ring])
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2)) ht3)).trans_eq
      (by ring)
  change |Δ₁ * B₁ - Δ₂ * B₂| ≤ 36 * ε / (1 - M.γ) ^ 2
  rw [show Δ₁ * B₁ - Δ₂ * B₂ = Δ₁ * (B₁ - B₂) + (Δ₁ - Δ₂) * B₂ by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact (add_le_add
    (mul_le_mul (abs_discBellman_diff_le hf₁_m hf₁_b hf₁_b hπ₁ sa) hB (abs_nonneg _)
      (by positivity))
    (mul_le_mul hΔ (abs_disc_td_factor_le hf₂_m hf₂_b hf₂_b hπ₂ sa s') (abs_nonneg _)
      (by positivity))).trans_eq (by field_simp [h1m.ne']; ring)

end Perturb

private theorem abs_discTdSqDiffSample_opt_sub_le [Nonempty A] {g₁ g₂ : S × A → ℝ}
    (hg₁_b : ∀ sa, |g₁ sa| ≤ 1 / (1 - M.γ)) (hg₂_b : ∀ sa, |g₂ sa| ≤ 1 / (1 - M.γ))
    {π_tilde : S → A → ℝ} (hπ : IsStationaryPolicy π_tilde) {ε : ℝ}
    (hg_diff : ∀ sa, |g₁ sa - g₂ sa| ≤ ε) (ξ : (S × A) × S) :
    |discTdSqDiffSample M (discountedOptQVal M) g₁ π_tilde ξ -
        discTdSqDiffSample M (discountedOptQVal M) g₂ π_tilde ξ| ≤ 4 * ε / (1 - M.γ) := by
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have hγ0 : 0 ≤ M.γ := M.γ_nonneg
  have hsum_id : 1 + M.γ / (1 - M.γ) = 1 / (1 - M.γ) := by
    have := M.one_sub_γ_ne_zero; field_simp; ring
  let R_next : A → ℝ := fun a' ↦ M.r ξ.1 + M.γ * discountedOptQVal M (ξ.2, a')
  rw [show discTdSqDiffSample M (discountedOptQVal M) g₁ π_tilde ξ -
      discTdSqDiffSample M (discountedOptQVal M) g₂ π_tilde ξ =
      ∑ a' : A, π_tilde ξ.2 a' * ((2 * R_next a' - g₁ ξ.1 - g₂ ξ.1) * (g₂ ξ.1 - g₁ ξ.1)) by
    dsimp only [discTdSqDiffSample]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a' _ ↦ by simp only [discountedTDResidual_apply, R_next]; ring]
  have hterm : ∀ a' : A, |(2 * R_next a' - g₁ ξ.1 - g₂ ξ.1) * (g₂ ξ.1 - g₁ ξ.1)| ≤
      4 * ε / (1 - M.γ) := fun a' ↦ by
    rw [abs_mul, abs_sub_comm (g₂ ξ.1)]
    have hq0 := discountedOptQVal_nonneg M (ξ.2, a')
    have hq1 := discountedOptQVal_le M (ξ.2, a')
    have hγq : M.γ * discountedOptQVal M (ξ.2, a') ≤ M.γ / (1 - M.γ) := by
      have := mul_le_mul_of_nonneg_left hq1 hγ0
      linarith [show M.γ * (1 / (1 - M.γ)) = M.γ / (1 - M.γ) by ring]
    have hg1 := abs_le.mp (hg₁_b ξ.1)
    have hg2 := abs_le.mp (hg₂_b ξ.1)
    have h4div : 4 / (1 - M.γ) =
        1 / (1 - M.γ) + 1 / (1 - M.γ) + 1 / (1 - M.γ) + 1 / (1 - M.γ) := by ring
    have h1m_nn : 0 ≤ 1 / (1 - M.γ) := one_div_nonneg.mpr h1m.le
    have hfac : |2 * R_next a' - g₁ ξ.1 - g₂ ξ.1| ≤ 4 / (1 - M.γ) := by
      dsimp only [R_next]
      exact abs_le.mpr ⟨by linarith [M.r_nonneg ξ.1, mul_nonneg hγ0 hq0],
        by linarith [M.r_le_one ξ.1]⟩
    exact (mul_le_mul hfac (hg_diff ξ.1) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc |∑ a' : A, π_tilde ξ.2 a' * ((2 * R_next a' - g₁ ξ.1 - g₂ ξ.1) * (g₂ ξ.1 - g₁ ξ.1))|
      ≤ ∑ a' : A, |π_tilde ξ.2 a' * ((2 * R_next a' - g₁ ξ.1 - g₂ ξ.1) * (g₂ ξ.1 - g₁ ξ.1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a' : A, π_tilde ξ.2 a' * |(2 * R_next a' - g₁ ξ.1 - g₂ ξ.1) * (g₂ ξ.1 - g₁ ξ.1)| :=
        Finset.sum_congr rfl fun a' _ ↦ by rw [abs_mul, abs_of_nonneg (hπ.nonneg ξ.2 a')]
    _ ≤ ∑ a' : A, π_tilde ξ.2 a' * (4 * ε / (1 - M.γ)) :=
        Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left (hterm a') (hπ.nonneg ξ.2 a')
    _ = 4 * ε / (1 - M.γ) := by rw [← Finset.sum_mul, hπ.sum_eq_one ξ.2, one_mul]

private theorem abs_discTdSqDiffSample_opt_diag_le [Nonempty A] {π_tilde : S → A → ℝ}
    (hπ : IsStationaryPolicy π_tilde) {B : ℝ} (hB : 0 < B)
    (hgap : ∀ s, 0 ≤ discountedOptVVal M s - discountedProxyV (discountedOptQVal M) π_tilde s ∧
      discountedOptVVal M s - discountedProxyV (discountedOptQVal M) π_tilde s ≤
        Real.log (Fintype.card A) / B) (ξ : (S × A) × S) :
    |discTdSqDiffSample M (discountedOptQVal M) (discountedOptQVal M) π_tilde ξ| ≤
      (4 * M.γ / (1 - M.γ)) * (Real.log (Fintype.card A) / B) := by
  rcases ξ with ⟨sa, s'⟩
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have hlog_nn : 0 ≤ Real.log (Fintype.card A) / B :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hB.le
  rw [discTdSqDiffSample_eq_mul M (discountedOptQVal M) (discountedOptQVal M) hπ sa s', abs_mul]
  have hΔ : |discountedBellmanOp M π_tilde (discountedOptQVal M) sa - discountedOptQVal M sa| ≤
      M.γ * (Real.log (Fintype.card A) / B) := by
    rw [discountedBellmanOp_apply, discountedOptQVal_eq_bellmanOpt M sa,
      show M.r sa + M.γ * (∫ s'', discountedProxyV (discountedOptQVal M) π_tilde s'' ∂(M.P sa)) -
          (M.r sa + M.γ * ∫ s'', discountedOptVVal M s'' ∂(M.P sa)) =
        M.γ * ((∫ s'', discountedProxyV (discountedOptQVal M) π_tilde s'' ∂(M.P sa)) -
          ∫ s'', discountedOptVVal M s'' ∂(M.P sa)) by ring,
      abs_mul, abs_of_nonneg M.γ_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
    have hi1 := integrable_of_meas_abs_le_inf
      (measurable_discountedProxyV (measurable_discountedOptQVal M) hπ.measurable)
      (C := 1 / (1 - M.γ)) (fun s'' ↦ abs_discountedProxyV_le hπ fun a' ↦
        abs_discountedOptQVal_le M (s'', a')) (μ := M.P sa)
    have hi2 := integrable_of_meas_abs_le_inf (measurable_discountedOptVVal M) (C := 1 / (1 - M.γ))
      (fun s'' ↦ by
        rw [abs_of_nonneg (discountedOptVVal_nonneg M s'')]; exact discountedOptVVal_le M s'')
      (μ := M.P sa)
    rw [← integral_sub hi1 hi2]
    refine abs_integral_le_of_bdd_inf
      ((measurable_discountedProxyV (measurable_discountedOptQVal M) hπ.measurable).sub
        (measurable_discountedOptVVal M)) fun s'' ↦ ?_
    rw [Pi.sub_apply, abs_sub_comm]
    exact abs_le.mpr ⟨by linarith [(hgap s'').1], (hgap s'').2⟩
  have hfac := abs_disc_td_factor_le (M := M) (measurable_discountedOptQVal M)
    (abs_discountedOptQVal_le M) (abs_discountedOptQVal_le M) hπ sa s'
  exact (mul_le_mul hΔ hfac (abs_nonneg _) (mul_nonneg M.γ_nonneg hlog_nn)).trans_eq (by ring)

private theorem integrable_discountedSqBellmanErr {f : S × A → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ sa, |f sa| ≤ 1 / (1 - M.γ)) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (ν : Measure (S × A)) [IsFiniteMeasure ν] :
    Integrable (fun sa ↦ discountedSqBellmanErr M f sa π) ν := by
  refine integrable_of_meas_abs_le_inf ?_ (C := 4 / (1 - M.γ) ^ 2) fun sa ↦ ?_
  · simp_rw [discountedSqBellmanErr_apply]
    exact ((measurable_discountedBellmanOp M hπ hf_meas).sub hf_meas).pow_const 2
  · rw [discountedSqBellmanErr_apply, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hp := pow_le_pow_left₀ (abs_nonneg _)
      (abs_discBellman_diff_le hf_meas hf_bdd hf_bdd hπ sa) 2
    rw [div_pow] at hp; linarith

private theorem freedman_discTdSqDiff_finite_net {T : ℕ} {ρ : Measure S} [IsProbabilityMeasure ρ]
    {Qcal : Set (S × A → ℝ)} {Pcal : Set (S → A → ℝ)}
    {hPcal_sub : Pcal ⊆ stationaryPolicySpace S A} {α δ : ℝ} (hδ0 : 0 < δ)
    (hQ_meas : ∀ f ∈ Qcal, Measurable f)
    (hQ_bdd : ∀ f ∈ Qcal, ∀ sa, |f sa| ≤ 1 / (1 - M.γ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ Qcal Pcal hPcal_sub α T μ ℱ)
    {ι : Type*} [Fintype ι]
    (fnNext fnCurr : ι → S × A → ℝ) (pol : ι → S → A → ℝ)
    (hfnNext_mem : ∀ a, fnNext a ∈ Qcal) (hfnCurr_mem : ∀ a, fnCurr a ∈ Qcal)
    (hpol_stat : ∀ a, IsStationaryPolicy (pol a)) :
    1 - δ ≤ μ.real {ω | ∀ a : ι, ∀ t (ht : t ≤ T),
      ∑ i : Fin t, ((∫ sa, (discountedBellmanOp M (pol a) (fnNext a) sa - fnCurr a sa) ^ 2
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)))) -
        discTdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (run.ξ i.1 ω)) ≤
      (1 / 2) * ∑ i : Fin t, (∫ sa, (discountedBellmanOp M (pol a) (fnNext a) sa - fnCurr a sa) ^ 2
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)))) +
        (24 / (1 - M.γ) ^ 2) * Real.log ((max 1 (Fintype.card ι) : ℝ) / δ)} := by
  classical
  let _ : IsProbabilityMeasure μ := run.isProb
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  let B_Z : ℝ := 4 / (1 - M.γ) ^ 2
  have hBZ_pos : 0 < B_Z := by dsimp only [B_Z]; positivity
  let err : ι → S × A → ℝ := fun a sa ↦
    (discountedBellmanOp M (pol a) (fnNext a) sa - fnCurr a sa) ^ 2
  let Z : ι → ℕ → Ω → ℝ := fun a i ω ↦
    if i < T then discTdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (run.ξ i ω) else 0
  let E : ι → ℕ → Ω → ℝ := fun a i ω ↦ if hi : i < T then
    ∫ sa, err a sa ∂(discountedVisitationMeasure M ρ (run.π i ω)
      (hPcal_sub (run.π_mem i hi ω))) else 0
  have h_err_meas : ∀ a, Measurable (err a) := fun a ↦
    ((measurable_discountedBellmanOp M (hpol_stat a) (hQ_meas _ (hfnNext_mem a))).sub
      (hQ_meas _ (hfnCurr_mem a))).pow_const 2
  have h_err_le : ∀ a sa, err a sa ≤ B_Z := fun a sa ↦ by
    have hp := pow_le_pow_left₀ (abs_nonneg _)
      (abs_discBellman_diff_le (hQ_meas _ (hfnNext_mem a)) (hQ_bdd _ (hfnNext_mem a))
        (hQ_bdd _ (hfnCurr_mem a)) (hpol_stat a) sa) 2
    rw [sq_abs, div_pow] at hp; dsimp only [B_Z, err]; linarith
  have hcond : ∀ a, ∀ i < T, μ[Z a i | ℱ i] =ᵐ[μ] E a i := fun a i hi ↦ by
    have hm := measurable_discTdSqDiffSample M (hQ_meas _ (hfnNext_mem a))
      (hQ_meas _ (hfnCurr_mem a)) (hpol_stat a)
    have hb := abs_discTdSqDiffSample_le (M := M) (hQ_meas _ (hfnNext_mem a))
      (hQ_bdd _ (hfnNext_mem a)) (hQ_bdd _ (hfnCurr_mem a)) (hpol_stat a)
    rw [show Z a i = fun ω ↦ discTdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (run.ξ i ω) by
      ext ω; simp [Z, hi]]
    filter_upwards [run.condExp_ξ_visitation hi hm ⟨B_Z, hb⟩] with ω hω
    rw [hω]; simp only [E, hi, ↓reduceDIte]
    exact integral_congr_ae (Filter.Eventually.of_forall fun sa ↦
      integral_discTdSqDiffSample (hQ_meas _ (hfnNext_mem a)) (hQ_bdd _ (hfnNext_mem a))
        (hpol_stat a) sa)
  have hsq : ∀ a, ∀ i < T, μ[fun ω ↦ (Z a i ω) ^ 2 | ℱ i] ≤ᵐ[μ] fun ω ↦ 4 * B_Z * E a i ω :=
    fun a i hi ↦ by
      have hm := (measurable_discTdSqDiffSample M (hQ_meas _ (hfnNext_mem a))
        (hQ_meas _ (hfnCurr_mem a)) (hpol_stat a)).pow_const 2
      have hb : ∀ ξ, |(discTdSqDiffSample M (fnNext a) (fnCurr a) (pol a) ξ) ^ 2| ≤ B_Z ^ 2 :=
        fun ξ ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_discTdSqDiffSample_le (hQ_meas _ (hfnNext_mem a)) (hQ_bdd _ (hfnNext_mem a))
              (hQ_bdd _ (hfnCurr_mem a)) (hpol_stat a) ξ) 2
      have hrm : Measurable (fun ξ : (S × A) × S ↦ 4 * B_Z * err a ξ.1) :=
        (measurable_const.mul (h_err_meas a)).comp measurable_fst
      have hrb : ∀ ξ : (S × A) × S, |4 * B_Z * err a ξ.1| ≤ 4 * B_Z ^ 2 := fun ξ ↦ by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]; nlinarith [h_err_le a ξ.1]
      rw [show (fun ω ↦ (Z a i ω) ^ 2) = fun ω ↦ (discTdSqDiffSample M (fnNext a) (fnCurr a)
          (pol a) (run.ξ i ω)) ^ 2 by ext ω; simp [Z, hi]]
      filter_upwards [run.condExp_ξ_visitation hi hm ⟨B_Z ^ 2, hb⟩] with ω hω
      rw [hω]; simp only [E, hi, ↓reduceDIte]
      have : IsProbabilityMeasure (discountedVisitationMeasure M ρ (run.π i ω)
          (hPcal_sub (run.π_mem i hi ω))) :=
        instIsProbabilityMeasureDiscountedVisitationMeasure M ρ _ _
      have hinner : ∀ sa : S × A,
          ∫ s', (discTdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (sa, s')) ^ 2 ∂(M.P sa) ≤
            4 * B_Z * err a sa := fun sa ↦ by
        have hm_s : Measurable (fun s' ↦
            (discTdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (sa, s')) ^ 2) :=
          hm.comp (measurable_const.prodMk measurable_id)
        exact (integral_mono (integrable_of_meas_abs_le_inf hm_s fun s' ↦ hb (sa, s'))
          (integrable_const (4 * B_Z * err a sa)) fun s' ↦ by
            have hle := sq_discTdSqDiffSample_le (hQ_meas _ (hfnNext_mem a))
              (hQ_bdd _ (hfnNext_mem a)) (hQ_bdd _ (hfnCurr_mem a)) (hpol_stat a) (sa, s')
            have h4B : 4 * B_Z = 16 / (1 - M.γ) ^ 2 := by dsimp only [B_Z]; ring
            rw [← h4B] at hle; exact hle).trans_eq (by simp)
      have h_lhs_int : Integrable (fun sa ↦
          ∫ s', (discTdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (sa, s')) ^ 2 ∂(M.P sa))
          (discountedVisitationMeasure M ρ (run.π i ω) (hPcal_sub (run.π_mem i hi ω))) :=
        integrable_of_meas_abs_le_inf hm.stronglyMeasurable.integral_kernel_prod_right.measurable
          (C := B_Z ^ 2) fun sa ↦ abs_integral_le_of_bdd_inf
            (hm.comp (measurable_const.prodMk measurable_id)) fun s' ↦ hb (sa, s')
      have h_rhs_int : Integrable (fun sa ↦ 4 * B_Z * err a sa)
          (discountedVisitationMeasure M ρ (run.π i ω) (hPcal_sub (run.π_mem i hi ω))) :=
        (integrable_of_meas_abs_le_inf (h_err_meas a) (C := B_Z) fun sa ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]; exact h_err_le a sa).const_mul (4 * B_Z)
      exact (integral_mono h_lhs_int h_rhs_int hinner).trans_eq (integral_const_mul _ _)
  have hZ_meas : ∀ a, ∀ i < T, StronglyMeasurable[ℱ (i + 1)] (Z a i) := fun a i hi ↦ by
    simp only [Z, hi, ↓reduceIte]
    exact ((measurable_discTdSqDiffSample M (hQ_meas _ (hfnNext_mem a))
      (hQ_meas _ (hfnCurr_mem a)) (hpol_stat a)).comp (run.measurable_ξ i hi)).stronglyMeasurable
  have hZ_bdd : ∀ a, ∀ i < T, ∀ ω, |Z a i ω| ≤ B_Z := fun a i hi ω ↦ by
    simp only [Z, hi, ↓reduceIte]
    exact abs_discTdSqDiffSample_le (hQ_meas _ (hfnNext_mem a)) (hQ_bdd _ (hfnNext_mem a))
      (hQ_bdd _ (hfnCurr_mem a)) (hpol_stat a) _
  have hE_meas : ∀ a, ∀ i < T, StronglyMeasurable[ℱ i] (E a i) := fun a i hi ↦ by
    simp only [E, hi, ↓reduceDIte]
    exact run.adapted_visitation i hi (err a) (h_err_meas a)
      ⟨B_Z, fun sa ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact h_err_le a sa⟩
  have hE_nn : ∀ a, ∀ i < T, ∀ ω, 0 ≤ E a i ω := fun a i hi ω ↦ by
    simp only [E, hi, ↓reduceDIte]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hE_le : ∀ a, ∀ i < T, ∀ ω, E a i ω ≤ B_Z := fun a i hi ω ↦ by
    simp only [E, hi, ↓reduceDIte]
    have : IsProbabilityMeasure (discountedVisitationMeasure M ρ (run.π i ω)
        (hPcal_sub (run.π_mem i hi ω))) :=
      instIsProbabilityMeasureDiscountedVisitationMeasure M ρ _ _
    exact (integral_mono (integrable_of_meas_abs_le_inf (h_err_meas a) (C := B_Z) fun sa ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact h_err_le a sa)
      (integrable_const B_Z) (h_err_le a)).trans_eq (by simp)
  refine (freedman_self_bounding_of_sq_le hBZ_pos hδ0 hZ_meas hZ_bdd hE_meas hE_nn hE_le
    hcond hsq).trans (measureReal_mono fun ω hω a t ht ↦ ?_)
  have hfr := hω a t ht; rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hfr
  have h6B : 6 * B_Z = 24 / (1 - M.γ) ^ 2 := by dsimp only [B_Z]; ring
  rw [h6B] at hfr
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans_le
    (hfr.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_congr rfl fun i _ ↦ ?_).le
      (by norm_num)) le_rfl))
  · simp only [E, Z, i.2.trans_le ht, ↓reduceDIte, ↓reduceIte]; rfl
  · simp only [E, i.2.trans_le ht, ↓reduceDIte]; rfl

end Helpers

/-! ### 2. Reusable Finite-Net Discounted Loss-Difference Bounds -/

/-- **Simultaneous finite-net discounted empirical loss-difference bound (uniform over
`Qcal × Pcal`)**. -/
theorem discounted_finite_net_loss_diff_uniform [Nonempty A] {T : ℕ} {M : DiscountedMDP S A}
    {ρ : Measure S}
    [IsProbabilityMeasure ρ] {Qcal : Set (S × A → ℝ)} {Pcal : Set (S → A → ℝ)}
    {hPcal_sub : Pcal ⊆ stationaryPolicySpace S A} {α B ε δ : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hQ_meas : ∀ f ∈ Qcal, Measurable f)
    (hQ_bdd : ∀ f ∈ Qcal, ∀ sa, |f sa| ≤ 1 / (1 - M.γ))
    (hQ_opt : discountedOptQVal M ∈ Qcal)
    (hQ_bell : ∀ f ∈ Qcal, ∀ π ∈ Pcal, discountedBellmanOp M π f ∈ Qcal)
    {π_tilde : S → A → ℝ} (hπ_tilde_mem : π_tilde ∈ Pcal)
    (hπ_tilde_gap : ∀ s,
      0 ≤ discountedOptVVal M s - discountedProxyV (discountedOptQVal M) π_tilde s ∧
        discountedOptVVal M s - discountedProxyV (discountedOptQVal M) π_tilde s ≤
          Real.log (Fintype.card A) / B)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ Qcal Pcal hPcal_sub α T μ ℱ)
    {Qnet : Finset (S × A → ℝ)} {Pnet : Finset (S → A → ℝ)} {K_Q K_P : ℕ}
    (hKQ1 : 1 ≤ K_Q) (hKP1 : 1 ≤ K_P)
    (hQnet_sub : (Qnet : Set (S × A → ℝ)) ⊆ Qcal) (hQnet_card : Qnet.card ≤ K_Q)
    (hQnet_cov : ∀ f ∈ Qcal, ∃ g ∈ Qnet, ∀ sa, |f sa - g sa| ≤ ε)
    (hPnet_sub : (Pnet : Set (S → A → ℝ)) ⊆ Pcal) (hPnet_card : Pnet.card ≤ K_P)
    (hPnet_cov : ∀ π ∈ Pcal, ∃ π' ∈ Pnet, ∀ s, ∑ a : A, |π s a - π' s a| ≤ 2 * ε) :
    1 - δ ≤ μ.real {ω | ∀ t (ht : t ≤ T), ∀ f ∈ Qcal, ∀ π ∈ Pcal,
      discountedEmpiricalLoss M Qcal (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω))
          (discountedOptQVal M) π_tilde -
        discountedEmpiricalLoss M Qcal (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω)) f π ≤
      -(1 / 2) * ∑ i : Fin t, (∫ sa, discountedSqBellmanErr M f sa π
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)))) +
        (96 / (1 - M.γ) ^ 2) *
          (Real.log (Real.exp 1 + ((K_Q : ℝ) * (K_P : ℝ)) / δ) +
            ε * (T : ℝ) + (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B)} := by
  classical
  let _ : IsProbabilityMeasure μ := run.isProb
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have hπ_tilde : IsStationaryPolicy π_tilde := hPcal_sub hπ_tilde_mem
  let ι₁ := ↥Qnet × ↥Pnet
  let ι₂ := ↥Qnet
  let ι := ι₁ ⊕ ι₂
  let fnNext : ι → S × A → ℝ := Sum.elim (fun a₁ : ι₁ ↦ a₁.1.1) (fun _ : ι₂ ↦ discountedOptQVal M)
  let fnCurr : ι → S × A → ℝ := Sum.elim (fun a₁ : ι₁ ↦ a₁.1.1) (fun a₂ : ι₂ ↦ a₂.1)
  let pol : ι → S → A → ℝ := Sum.elim (fun a₁ : ι₁ ↦ a₁.2.1) (fun _ : ι₂ ↦ π_tilde)
  have hfreed := freedman_discTdSqDiff_finite_net hδ0 hQ_meas hQ_bdd run fnNext fnCurr pol
    (by rintro (a₁ | a₂); exacts [hQnet_sub a₁.1.2, hQ_opt])
    (by rintro (a₁ | a₂); exacts [hQnet_sub a₁.1.2, hQnet_sub a₂.2])
    (by rintro (a₁ | a₂); exacts [hPcal_sub (hPnet_sub a₁.2.2), hπ_tilde])
  have hcard_ι : max 1 (Fintype.card ι) ≤ 2 * (K_Q * K_P) := by
    have h1 : Fintype.card ι₁ ≤ K_Q * K_P := by
      simp only [ι₁, Fintype.card_prod, Fintype.card_coe]
      exact Nat.mul_le_mul hQnet_card hPnet_card
    have h2 : Fintype.card ι₂ ≤ K_Q * K_P := by
      simp only [ι₂, Fintype.card_coe]
      exact hQnet_card.trans (Nat.le_mul_of_pos_right K_Q hKP1)
    exact max_le (by nlinarith) (by rw [Fintype.card_sum]; omega)
  let L_main := Real.log (Real.exp 1 + ((K_Q : ℝ) * (K_P : ℝ)) / δ)
  have hlog_ι : Real.log ((max 1 (Fintype.card ι) : ℝ) / δ) ≤ 2 * L_main := by
    have h1 : (1 : ℝ) ≤ K_Q := by exact_mod_cast hKQ1
    have h2 : (1 : ℝ) ≤ K_P := by exact_mod_cast hKP1
    have hcast : (max 1 (Fintype.card ι) : ℝ) ≤ 2 * ((K_Q : ℝ) * (K_P : ℝ)) := by
      have hn : (max 1 (Fintype.card ι) : ℝ) ≤ ((2 * (K_Q * K_P) : ℕ) : ℝ) := by
        exact_mod_cast hcard_ι
      push_cast at hn; linarith
    have hx : (0 : ℝ) < ((K_Q : ℝ) * (K_P : ℝ)) / δ := by positivity
    have he2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_log zero_lt_two he2.le).trans_eq (Real.log_exp 1)
    have h1L : 1 ≤ L_main := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith))
    have hlogx : Real.log (((K_Q : ℝ) * (K_P : ℝ)) / δ) ≤ L_main :=
      Real.log_le_log hx (by linarith [Real.exp_pos 1])
    refine (Real.log_le_log (div_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hδ0)
      ((div_le_div_of_nonneg_right hcast hδ0.le).trans_eq (mul_div_assoc _ _ _))).trans ?_
    rw [Real.log_mul two_ne_zero hx.ne']; linarith
  refine hfreed.trans (measureReal_mono fun ω hω t ht f hf π hπ_mem ↦ ?_)
  have hπ : IsStationaryPolicy π := hPcal_sub hπ_mem
  have ht_le_T : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hsum_T : ∀ C : ℝ, 0 ≤ C → (∑ _i : Fin t, C) ≤ C * (T : ℝ) := fun C hC ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith
  have hlogA_nn : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have h24log : (24 / (1 - M.γ) ^ 2) * Real.log ((max 1 (Fintype.card ι) : ℝ) / δ) ≤
      (48 / (1 - M.γ) ^ 2) * L_main := by
    have hpos : 0 ≤ 24 / (1 - M.γ) ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left hlog_ι hpos).trans_eq (by ring)
  let D_t : List ((S × A) × S) := List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω)
  have h_step1 : -discountedEmpiricalLoss M Qcal D_t f π ≤
      -(1 / 2) * ∑ i : Fin t, (∫ sa, discountedSqBellmanErr M f sa π
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)))) +
        (48 / (1 - M.γ) ^ 2) * L_main + (44 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) := by
    have hexcess := sub_le_discountedEmpiricalLoss_of_mem M D_t f (hQ_bell f hf π hπ_mem) hπ
    have hsum_eq : discountedEmpiricalTDLoss M D_t f f π -
        discountedEmpiricalTDLoss M D_t f (discountedBellmanOp M π f) π =
        ∑ i : Fin t, discTdSqDiffSample M f f π (run.ξ i.1 ω) := by
      dsimp only [D_t]
      rw [discountedEmpiricalTDLoss_ofFn, discountedEmpiricalTDLoss_ofFn, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (discTdSqDiffSample_eq_sub_expectedSqTD M f f π _).symm
    rw [hsum_eq] at hexcess
    obtain ⟨f_eps, hf_eps_in, hf_eps_dist⟩ := hQnet_cov f hf
    obtain ⟨π_eps, hπ_eps_in, hπ_eps_dist⟩ := hPnet_cov π hπ_mem
    have hf_eps_mem : f_eps ∈ Qcal := hQnet_sub hf_eps_in
    have hπ_eps_mem : π_eps ∈ Pcal := hPnet_sub hπ_eps_in
    have hπ_eps : IsStationaryPolicy π_eps := hPcal_sub hπ_eps_mem
    let α₁ : ι₁ := ⟨⟨f_eps, hf_eps_in⟩, ⟨π_eps, hπ_eps_in⟩⟩
    have hfr_α₁ := hω (Sum.inl α₁) t ht
    rw [Finset.sum_sub_distrib] at hfr_α₁
    simp only [fnNext, fnCurr, pol, Sum.elim_inl, α₁] at hfr_α₁
    have hpert_X : (-∑ i : Fin t, discTdSqDiffSample M f f π (run.ξ i.1 ω)) -
          (-∑ i : Fin t, discTdSqDiffSample M f_eps f_eps π_eps (run.ξ i.1 ω)) ≤
        (36 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) := by
      rw [show (-∑ i : Fin t, discTdSqDiffSample M f f π (run.ξ i.1 ω)) -
          (-∑ i : Fin t, discTdSqDiffSample M f_eps f_eps π_eps (run.ξ i.1 ω)) =
        ∑ i : Fin t, (discTdSqDiffSample M f_eps f_eps π_eps (run.ξ i.1 ω) -
          discTdSqDiffSample M f f π (run.ξ i.1 ω)) by rw [Finset.sum_sub_distrib]; ring]
      exact ((Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (by
        rw [abs_sub_comm]
        exact abs_discTdSqDiffSample_diag_sub_le (hQ_meas _ hf) (hQ_meas _ hf_eps_mem)
          (hQ_bdd _ hf) (hQ_bdd _ hf_eps_mem) hπ hπ_eps hε.le hf_eps_dist hπ_eps_dist
          (run.ξ i.1 ω))).trans (hsum_T _ (by positivity))).trans_eq (by ring)
    have hpert_E : (∑ i : Fin t, ∫ sa, discountedSqBellmanErr M f sa π
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)))) -
        (∑ i : Fin t, ∫ sa, discountedSqBellmanErr M f_eps sa π_eps
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)))) ≤
        (16 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine ((Finset.sum_le_sum fun i _ ↦ ?_).trans
        (hsum_T (16 * ε / (1 - M.γ) ^ 2) (by positivity))).trans_eq (by ring)
      let ν := discountedVisitationMeasure M ρ (run.π i.1 ω)
        (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω))
      have : IsProbabilityMeasure ν :=
        instIsProbabilityMeasureDiscountedVisitationMeasure M ρ _ _
      have hi1 := integrable_discountedSqBellmanErr (hQ_meas _ hf) (hQ_bdd _ hf) hπ ν
      have hi2 := integrable_discountedSqBellmanErr (hQ_meas _ hf_eps_mem)
        (hQ_bdd _ hf_eps_mem) hπ_eps ν
      rw [← integral_sub hi1 hi2]
      exact (integral_mono (hi1.sub hi2) (integrable_const _) fun sa ↦
        (le_abs_self _).trans (abs_discountedSqBellmanErr_sub_le (hQ_meas _ hf)
          (hQ_meas _ hf_eps_mem) (hQ_bdd _ hf) (hQ_bdd _ hf_eps_mem) hπ hπ_eps hε.le
          hf_eps_dist hπ_eps_dist sa)).trans_eq (by simp)
    have hE_eq : (∑ i : Fin t, ∫ sa, (discountedBellmanOp M π_eps f_eps sa - f_eps sa) ^ 2
        ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
          (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)))) =
        ∑ i : Fin t, ∫ sa, discountedSqBellmanErr M f_eps sa π_eps
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω))) := by
      refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Filter.Eventually.of_forall
        fun sa ↦ by dsimp only; rw [discountedSqBellmanErr_apply])
    rw [hE_eq] at hfr_α₁
    have h44 : (36 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) + (1 / 2) * ((16 / (1 - M.γ) ^ 2) *
        (ε * (T : ℝ))) = (44 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) := by ring
    linarith
  have h_step2 : discountedEmpiricalLoss M Qcal D_t (discountedOptQVal M) π_tilde ≤
      (48 / (1 - M.γ) ^ 2) * L_main + (4 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) +
        (4 / (1 - M.γ) ^ 2) * ((1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) := by
    let S_fn : (S × A → ℝ) → ℝ :=
      fun g ↦ discountedEmpiricalTDLoss M D_t (discountedOptQVal M) g π_tilde
    rw [show discountedEmpiricalLoss M Qcal D_t (discountedOptQVal M) π_tilde =
        S_fn (discountedOptQVal M) - sInf (S_fn '' Qcal) by
      rw [discountedEmpiricalLoss_def], sub_le_comm]
    refine le_csInf ⟨_, ⟨discountedOptQVal M, hQ_opt, rfl⟩⟩ ?_
    rintro _ ⟨g, hg_mem, rfl⟩; rw [sub_le_comm]
    obtain ⟨g_eps, hg_eps_in, hg_eps_dist⟩ := hQnet_cov g hg_mem
    have hg_eps_mem : g_eps ∈ Qcal := hQnet_sub hg_eps_in
    let α₂ : ι₂ := ⟨g_eps, hg_eps_in⟩
    have hfr_α₂ := hω (Sum.inr α₂) t ht
    rw [Finset.sum_sub_distrib] at hfr_α₂
    simp only [fnNext, fnCurr, pol, Sum.elim_inr, α₂] at hfr_α₂
    have hsum_E_nn : 0 ≤ ∑ i : Fin t, ∫ sa,
        (discountedBellmanOp M π_tilde (discountedOptQVal M) sa -
        g_eps sa) ^ 2 ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
          (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω))) :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have h1_le : (1 : ℝ) ≤ 1 / (1 - M.γ) := by rw [le_div_iff₀ h1m]; linarith [M.γ_nonneg]
    have hpert_Y : ∑ i : Fin t, (discTdSqDiffSample M (discountedOptQVal M) g_eps π_tilde
          (run.ξ i.1 ω) - discTdSqDiffSample M (discountedOptQVal M) g π_tilde (run.ξ i.1 ω)) ≤
        (4 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) := by
      have hle1 : ∑ i : Fin t, (discTdSqDiffSample M (discountedOptQVal M) g_eps π_tilde
            (run.ξ i.1 ω) - discTdSqDiffSample M (discountedOptQVal M) g π_tilde (run.ξ i.1 ω)) ≤
          (4 * ε / (1 - M.γ)) * (T : ℝ) :=
        (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (by
          rw [abs_sub_comm]
          exact abs_discTdSqDiffSample_opt_sub_le (hQ_bdd _ hg_mem) (hQ_bdd _ hg_eps_mem)
            hπ_tilde hg_eps_dist (run.ξ i.1 ω))).trans (hsum_T _ (by positivity))
      refine hle1.trans ?_
      have hfac : (4 * ε / (1 - M.γ)) * (T : ℝ) ≤
          ((4 * ε / (1 - M.γ)) * (T : ℝ)) * (1 / (1 - M.γ)) :=
        le_mul_of_one_le_right (by positivity) h1_le
      exact hfac.trans_eq (by field_simp [h1m.ne'])
    have hopt_diff : ∑ i : Fin t, discTdSqDiffSample M (discountedOptQVal M) (discountedOptQVal M)
          π_tilde (run.ξ i.1 ω) ≤
        (4 / (1 - M.γ) ^ 2) * ((1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) := by
      have h1 : ∑ i : Fin t, discTdSqDiffSample M (discountedOptQVal M) (discountedOptQVal M)
            π_tilde (run.ξ i.1 ω) ≤
          ((4 * M.γ / (1 - M.γ)) * (Real.log (Fintype.card A) / B)) * (T : ℝ) :=
        (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans
          (abs_discTdSqDiffSample_opt_diag_le hπ_tilde hB hπ_tilde_gap (run.ξ i.1 ω))).trans
          (hsum_T _ (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) M.γ_nonneg) h1m.le)
            (div_nonneg hlogA_nn hB.le)))
      have h2 : ((4 * M.γ / (1 - M.γ)) * (Real.log (Fintype.card A) / B)) * (T : ℝ) ≤
          ((4 * 1 / (1 - M.γ)) * (Real.log (Fintype.card A) / B)) * (T : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith [M.γ_lt_one]) h1m.le)
          (div_nonneg hlogA_nn hB.le)) (Nat.cast_nonneg T)
      refine (h1.trans h2).trans_eq ?_
      have := M.one_sub_γ_ne_zero; field_simp
    have hdecomp : S_fn (discountedOptQVal M) - S_fn g =
        (∑ i : Fin t, discTdSqDiffSample M (discountedOptQVal M) (discountedOptQVal M)
          π_tilde (run.ξ i.1 ω)) +
        ∑ i : Fin t, (-discTdSqDiffSample M (discountedOptQVal M) g π_tilde (run.ξ i.1 ω)) := by
      dsimp only [S_fn, D_t]
      rw [discountedEmpiricalTDLoss_ofFn, discountedEmpiricalTDLoss_ofFn,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [discTdSqDiffSample_eq_sub_expectedSqTD, discTdSqDiffSample_eq_sub_expectedSqTD]; ring
    have hneg_diff : (∑ i : Fin t, (-discTdSqDiffSample M (discountedOptQVal M) g π_tilde
          (run.ξ i.1 ω))) +
        (∑ i : Fin t, discTdSqDiffSample M (discountedOptQVal M) g_eps π_tilde (run.ξ i.1 ω)) =
        ∑ i : Fin t, (discTdSqDiffSample M (discountedOptQVal M) g_eps π_tilde (run.ξ i.1 ω) -
          discTdSqDiffSample M (discountedOptQVal M) g π_tilde (run.ξ i.1 ω)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hinv_nn : 0 ≤ 1 / (1 - M.γ) ^ 2 := by positivity
  have hεT_nn : 0 ≤ ε * (T : ℝ) := by positivity
  have hgap_nn : 0 ≤ (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B := by positivity
  have h48_le : (48 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) ≤ (96 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) := by
    have : 48 / (1 - M.γ) ^ 2 ≤ 96 / (1 - M.γ) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right this hεT_nn
  have h4_le : (4 / (1 - M.γ) ^ 2) * ((1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) ≤
      (96 / (1 - M.γ) ^ 2) * ((1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) := by
    have : 4 / (1 - M.γ) ^ 2 ≤ 96 / (1 - M.γ) ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right this hgap_nn
  change discountedEmpiricalLoss M Qcal D_t (discountedOptQVal M) π_tilde -
      discountedEmpiricalLoss M Qcal D_t f π ≤
    -(1 / 2) * ∑ i : Fin t, (∫ sa, discountedSqBellmanErr M f sa π
        ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
          (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)))) +
      (96 / (1 - M.γ) ^ 2) * (L_main + ε * (T : ℝ) +
        (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B)
  have hsplit : (96 / (1 - M.γ) ^ 2) * (L_main + ε * (T : ℝ) +
      (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) =
      (48 / (1 - M.γ) ^ 2) * L_main + (48 / (1 - M.γ) ^ 2) * L_main +
      (96 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) +
      (96 / (1 - M.γ) ^ 2) * ((1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) := by ring
  have h44_4 : (44 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) + (4 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) =
      (48 / (1 - M.γ) ^ 2) * (ε * (T : ℝ)) := by ring
  linarith

/-- **Simultaneous finite-net discounted empirical loss-difference bound along a
`DiscountedVACRun`**: specializes `discounted_finite_net_loss_diff_uniform` to
`(run.f t ω, run.π t ω)`. -/
theorem discounted_finite_net_loss_diff_bound [Nonempty A] {T : ℕ} {M : DiscountedMDP S A}
    {ρ : Measure S}
    [IsProbabilityMeasure ρ] {Qcal : Set (S × A → ℝ)} {Pcal : Set (S → A → ℝ)}
    {hPcal_sub : Pcal ⊆ stationaryPolicySpace S A} {α B ε δ : ℝ}
    (hB : 0 < B) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hQ_meas : ∀ f ∈ Qcal, Measurable f)
    (hQ_bdd : ∀ f ∈ Qcal, ∀ sa, |f sa| ≤ 1 / (1 - M.γ))
    (hQ_opt : discountedOptQVal M ∈ Qcal)
    (hQ_bell : ∀ f ∈ Qcal, ∀ π ∈ Pcal, discountedBellmanOp M π f ∈ Qcal)
    {π_tilde : S → A → ℝ} (hπ_tilde_mem : π_tilde ∈ Pcal)
    (hπ_tilde_gap : ∀ s,
      0 ≤ discountedOptVVal M s - discountedProxyV (discountedOptQVal M) π_tilde s ∧
        discountedOptVVal M s - discountedProxyV (discountedOptQVal M) π_tilde s ≤
          Real.log (Fintype.card A) / B)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ Qcal Pcal hPcal_sub α T μ ℱ)
    {Qnet : Finset (S × A → ℝ)} {Pnet : Finset (S → A → ℝ)} {K_Q K_P : ℕ}
    (hKQ1 : 1 ≤ K_Q) (hKP1 : 1 ≤ K_P)
    (hQnet_sub : (Qnet : Set (S × A → ℝ)) ⊆ Qcal) (hQnet_card : Qnet.card ≤ K_Q)
    (hQnet_cov : ∀ f ∈ Qcal, ∃ g ∈ Qnet, ∀ sa, |f sa - g sa| ≤ ε)
    (hPnet_sub : (Pnet : Set (S → A → ℝ)) ⊆ Pcal) (hPnet_card : Pnet.card ≤ K_P)
    (hPnet_cov : ∀ π ∈ Pcal, ∃ π' ∈ Pnet, ∀ s, ∑ a : A, |π s a - π' s a| ≤ 2 * ε) :
    1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      discountedEmpiricalLoss M Qcal (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω))
          (discountedOptQVal M) π_tilde -
        discountedEmpiricalLoss M Qcal (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω))
          (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, (∫ sa, discountedSqBellmanErr M (run.f t ω) sa (run.π t ω)
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)))) +
        (96 / (1 - M.γ) ^ 2) *
          (Real.log (Real.exp 1 + ((K_Q : ℝ) * (K_P : ℝ)) / δ) +
            ε * (T : ℝ) + (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B)} := by
  let _ : IsProbabilityMeasure μ := run.isProb
  exact (discounted_finite_net_loss_diff_uniform hB hε hδ0 hδ1 hQ_meas hQ_bdd hQ_opt hQ_bell
    hπ_tilde_mem hπ_tilde_gap run hKQ1 hKP1 hQnet_sub hQnet_card hQnet_cov hPnet_sub hPnet_card
    hPnet_cov).trans
    (measureReal_mono fun ω hω t ht ↦ hω t ht.le (run.f t ω) (run.f_mem t ht ω)
      (run.π t ω) (run.π_mem t ht ω))

/-! ### 3. Linear-MDP Covering Specializations (`lm:loss_diff_infinite`) -/

section LinearLossDiff
variable [Nonempty A]

/-- **Infinite-horizon linear-MDP empirical loss-difference bound (explicit covering-log form)**:
retains the explicit Euclidean covering logarithms for direct use in the regret proof. -/
theorem discounted_linear_loss_diff_bound_covering {d T : ℕ} {M : DiscountedMDP S A}
    {ρ : Measure S} [IsProbabilityMeasure ρ] {φ : S × A → EuclideanSpace ℝ (Fin d)}
    {ζ : EuclideanSpace ℝ (Fin d)} {μ_vec : Fin d → MeasureTheory.SignedMeasure S}
    {α B δ : ℝ} (hT : 0 < T) (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ (discountedLinearQClass M φ)
      (discountedLogLinearPolicyClass M φ B)
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B)
      α T μ ℱ) :
    1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      discountedEmpiricalLoss M (discountedLinearQClass M φ)
          (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω))
          (discountedOptQVal M) (discountedBoltzmannOptPolicy M φ ζ μ_vec B) -
        discountedEmpiricalLoss M (discountedLinearQClass M φ)
          (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, (∫ sa, discountedSqBellmanErr M (run.f t ω) sa (run.π t ω)
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B
              (run.π_mem i.1 (i.2.trans ht) ω)))) +
        (192 / (1 - M.γ) ^ 2) *
          ((d : ℝ) * Real.log (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
            (d : ℝ) * Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
            Real.log (Real.exp 1 + 1 / δ) +
            (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B)} := by
  classical
  let _ : IsProbabilityMeasure μ := run.isProb
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hε_pos : (0 : ℝ) < 1 / (T : ℝ) := one_div_pos.mpr hT_pos
  obtain ⟨Θ_net, hΘ_sub, hΘ_cov, hΘ_card⟩ :=
    exists_finset_norm_cover_subset_closedBall_euclidean
      (div_nonneg (Real.sqrt_nonneg d) h1m.le) hε_pos
      (discountedLinearQParamSet_subset_closedBall M φ)
  obtain ⟨Ω_net, hΩ_sub, hΩ_cov, hΩ_card⟩ :=
    exists_finset_norm_cover_subset_closedBall_euclidean
      (S := discountedLogLinearParamSet M d B)
      (div_nonneg (mul_nonneg hB.le (Real.sqrt_nonneg d)) h1m.le) hε_pos
      (by rw [discountedLogLinearParamSet_def])
  let Qnet : Finset (S × A → ℝ) := Θ_net.image (discountedLinearQFunc φ)
  let Pnet : Finset (S → A → ℝ) := Ω_net.image (discountedLogLinearPolicy φ)
  have hΘ_pos : 1 ≤ Θ_net.card := by
    obtain ⟨θ₀, hθ₀, _⟩ := hΘ_cov 0 (zero_mem_discountedLinearQParamSet M φ)
    exact Finset.one_le_card.mpr ⟨θ₀, hθ₀⟩
  have hΩ_pos : 1 ≤ Ω_net.card := by
    obtain ⟨w₀, hw₀, _⟩ := hΩ_cov 0 (zero_mem_discountedLogLinearParamSet M d hB.le)
    exact Finset.one_le_card.mpr ⟨w₀, hw₀⟩
  have hQnet_sub : (Qnet : Set (S × A → ℝ)) ⊆ discountedLinearQClass M φ := by
    rintro _ hmem
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨θ, hθ, rfl⟩
    exact mem_discountedLinearQClass_iff.mpr ⟨θ, hΘ_sub hθ, rfl⟩
  have hPnet_sub : (Pnet : Set (S → A → ℝ)) ⊆ discountedLogLinearPolicyClass M φ B := by
    rintro _ hmem
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨w, hw, rfl⟩
    exact mem_discountedLogLinearPolicyClass_iff.mpr ⟨w, hΩ_sub hw, rfl⟩
  have hQnet_cov : ∀ f ∈ discountedLinearQClass M φ,
      ∃ g ∈ Qnet, ∀ sa, |f sa - g sa| ≤ 1 / (T : ℝ) := fun f hf ↦ by
    rcases mem_discountedLinearQClass_iff.mp hf with ⟨θ, hθ, rfl⟩
    obtain ⟨θ', hθ', hdist⟩ := hΘ_cov θ hθ
    exact ⟨discountedLinearQFunc φ θ', Finset.mem_image_of_mem _ hθ',
      fun sa ↦ (abs_discountedLinearQFunc_sub_le hlin.norm_φ_le θ θ' sa).trans hdist⟩
  have hPnet_cov : ∀ π ∈ discountedLogLinearPolicyClass M φ B, ∃ π' ∈ Pnet,
      ∀ s, ∑ a : A, |π s a - π' s a| ≤ 2 * (1 / (T : ℝ)) := fun π hπ ↦ by
    rcases mem_discountedLogLinearPolicyClass_iff.mp hπ with ⟨w, hw, rfl⟩
    obtain ⟨w', hw', hdist⟩ := hΩ_cov w hw
    exact ⟨discountedLogLinearPolicy φ w', Finset.mem_image_of_mem _ hw',
      fun s ↦ (discountedLogLinearPolicy_l1_sub_le hlin.norm_φ_le w w' s).trans
        (mul_le_mul_of_nonneg_left hdist zero_le_two)⟩
  have hbase := discounted_finite_net_loss_diff_bound hB hε_pos hδ0 hδ1
    (fun _ hf ↦ measurable_of_mem_discountedLinearQClass hlin.measurable_φ hf)
    (fun _ hf ↦ abs_le_of_mem_discountedLinearQClass hf)
    hlin.discountedOptQVal_mem_linearQClass
    (fun _ hf _ hπ ↦ hlin.discountedBellmanOp_mem_linearQClass
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B hπ) hf)
    (hlin.discountedBoltzmannOptPolicy_mem_logLinearPolicyClass hB.le)
    (discounted_boltzmann_opt_value_gap hlin hB)
    run hΘ_pos hΩ_pos hQnet_sub Finset.card_image_le hQnet_cov
    hPnet_sub Finset.card_image_le hPnet_cov
  refine hbase.trans (measureReal_mono fun ω hω t ht ↦ (hω t ht).trans ?_)
  have hΘ_r : (1 : ℝ) ≤ (Θ_net.card : ℝ) := by exact_mod_cast hΘ_pos
  have hΩ_r : (1 : ℝ) ≤ (Ω_net.card : ℝ) := by exact_mod_cast hΩ_pos
  have hprod_ge : (1 : ℝ) ≤ (Θ_net.card : ℝ) * (Ω_net.card : ℝ) := by nlinarith
  have hlog_Q : Real.log (Θ_net.card : ℝ) ≤
      (d : ℝ) * Real.log (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ)) := by
    have hcard' : (Θ_net.card : ℝ) ≤ (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ)) ^ d := by
      refine hΘ_card.trans_eq ?_; congr 1
      have := h1m.ne'; have := hT_pos.ne'; field_simp
    refine (Real.log_le_log (by positivity) hcard').trans_eq ?_
    rw [Real.log_pow]
  have hlog_P : Real.log (Ω_net.card : ℝ) ≤
      (d : ℝ) * Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) := by
    have hcard' : (Ω_net.card : ℝ) ≤ (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) ^ d := by
      refine hΩ_card.trans_eq ?_; congr 1
      have := h1m.ne'; have := hT_pos.ne'; field_simp
    refine (Real.log_le_log (by positivity) hcard').trans_eq ?_
    rw [Real.log_pow]
  have hlog_split : Real.log (Real.exp 1 + ((Θ_net.card : ℝ) * (Ω_net.card : ℝ)) / δ) ≤
      Real.log (Θ_net.card : ℝ) + Real.log (Ω_net.card : ℝ) + Real.log (Real.exp 1 + 1 / δ) := by
    have harg : Real.exp 1 + ((Θ_net.card : ℝ) * (Ω_net.card : ℝ)) / δ ≤
        ((Θ_net.card : ℝ) * (Ω_net.card : ℝ)) * (Real.exp 1 + 1 / δ) := by
      have he_le : Real.exp 1 ≤ ((Θ_net.card : ℝ) * (Ω_net.card : ℝ)) * Real.exp 1 :=
        le_mul_of_one_le_left (Real.exp_pos 1).le hprod_ge
      have hdiv : ((Θ_net.card : ℝ) * (Ω_net.card : ℝ)) / δ =
          ((Θ_net.card : ℝ) * (Ω_net.card : ℝ)) * (1 / δ) := by ring
      linarith
    refine (Real.log_le_log (by positivity) harg).trans_eq ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have hepsT : (1 / (T : ℝ)) * (T : ℝ) = 1 := one_div_mul_cancel hT_pos.ne'
  have h1_le_log : 1 ≤ Real.log (Real.exp 1 + 1 / δ) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [show (0 : ℝ) ≤ 1 / δ by positivity]))
  have hlogQ_nn : 0 ≤ (d : ℝ) * Real.log (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ)) :=
    mul_nonneg (Nat.cast_nonneg d)
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hlogP_nn : 0 ≤ (d : ℝ) * Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) :=
    mul_nonneg (Nat.cast_nonneg d)
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hgap_nn : 0 ≤ (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B :=
    div_nonneg (mul_nonneg (mul_nonneg h1m.le (Nat.cast_nonneg T))
      (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))) hB.le
  rw [hepsT]
  have hinv_nn : 0 ≤ 96 / (1 - M.γ) ^ 2 := by positivity
  have hsum_le : Real.log (Real.exp 1 + ((Θ_net.card : ℝ) * (Ω_net.card : ℝ)) / δ) + 1 +
      (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B ≤
      2 * ((d : ℝ) * Real.log (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
        (d : ℝ) * Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
        Real.log (Real.exp 1 + 1 / δ) +
        (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le hinv_nn
  linarith [show (96 / (1 - M.γ) ^ 2) * (2 * ((d : ℝ) * Real.log (1 + 2 * Real.sqrt d * (T : ℝ) /
      (1 - M.γ)) + (d : ℝ) * Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
      Real.log (Real.exp 1 + 1 / δ) + (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B)) =
    (192 / (1 - M.γ) ^ 2) * ((d : ℝ) * Real.log (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
      (d : ℝ) * Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
      Real.log (Real.exp 1 + 1 / δ) + (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) by ring]

/-- **Repaired shifted-logarithm infinite-horizon linear-MDP empirical loss-difference bound
(`lm:loss_diff_infinite`)**: holds unconditionally for all `0 < d`, `0 < T`, `0 < B`, and
`δ ∈ (0, 1)`. -/
theorem discounted_linear_loss_diff_bound {d T : ℕ} {M : DiscountedMDP S A}
    {ρ : Measure S} [IsProbabilityMeasure ρ] {φ : S × A → EuclideanSpace ℝ (Fin d)}
    {ζ : EuclideanSpace ℝ (Fin d)} {μ_vec : Fin d → MeasureTheory.SignedMeasure S}
    {α B δ : ℝ} (hd : 0 < d) (hT : 0 < T) (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ (discountedLinearQClass M φ)
      (discountedLogLinearPolicyClass M φ B)
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B)
      α T μ ℱ) :
    1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      discountedEmpiricalLoss M (discountedLinearQClass M φ)
          (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω))
          (discountedOptQVal M) (discountedBoltzmannOptPolicy M φ ζ μ_vec B) -
        discountedEmpiricalLoss M (discountedLinearQClass M φ)
          (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, (∫ sa, discountedSqBellmanErr M (run.f t ω) sa (run.π t ω)
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B
              (run.π_mem i.1 (i.2.trans ht) ω)))) +
        (960 / (1 - M.γ) ^ 2) *
          ((d : ℝ) * Real.log (Real.exp 1 + (max 1 B) * (d : ℝ) * (T : ℝ) / ((1 - M.γ) * δ)) +
            (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B)} := by
  let _ : IsProbabilityMeasure μ := run.isProb
  have hbase := discounted_linear_loss_diff_bound_covering hT hB hδ0 hδ1 hlin run
  refine hbase.trans (measureReal_mono fun ω hω t ht ↦ (hω t ht).trans ?_)
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hsqrt_le : Real.sqrt d ≤ (d : ℝ) := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  let X : ℝ := max 1 B * (d : ℝ) * (T : ℝ) / ((1 - M.γ) * δ)
  let L_s : ℝ := Real.log (Real.exp 1 + X)
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  have he2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_log zero_lt_two he2.le).trans_eq (Real.log_exp 1)
  have h1_le_Ls : 1 ≤ L_s := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith))
  have hinvδ_le_X : 1 / δ ≤ X := by
    have hnum : (1 : ℝ) ≤ max 1 B * (d : ℝ) * (T : ℝ) := by
      have h12 : (1 : ℝ) ≤ max 1 B * (d : ℝ) := one_le_mul_of_one_le_of_one_le (le_max_left 1 B) hd1
      exact one_le_mul_of_one_le_of_one_le h12 hT1
    have hden : (1 - M.γ) * δ ≤ δ := by nlinarith [M.γ_nonneg]
    dsimp only [X]
    exact (div_le_div_of_nonneg_right hnum hδ0.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hlogδ : Real.log (Real.exp 1 + 1 / δ) ≤ (d : ℝ) * L_s :=
    (Real.log_le_log (by positivity) (by linarith)).trans
      (le_mul_of_one_le_left (by linarith) hd1)
  have hQ_arg : Real.sqrt d * (T : ℝ) / (1 - M.γ) ≤ X := by
    have hnum : Real.sqrt d * (T : ℝ) ≤ max 1 B * (d : ℝ) * (T : ℝ) := by
      have h12 : Real.sqrt d ≤ max 1 B * (d : ℝ) :=
        hsqrt_le.trans (le_mul_of_one_le_left (Nat.cast_nonneg d) (le_max_left 1 B))
      exact mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg T)
    have hden : (1 - M.γ) * δ ≤ 1 - M.γ := by nlinarith [hδ1]
    dsimp only [X]
    exact (div_le_div_of_nonneg_right hnum h1m.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hP_arg : B * Real.sqrt d * (T : ℝ) / (1 - M.γ) ≤ X := by
    have hnum : B * Real.sqrt d * (T : ℝ) ≤ max 1 B * (d : ℝ) * (T : ℝ) := by
      have h1 : B ≤ max 1 B := le_max_right 1 B
      have h2 : B * Real.sqrt d ≤ max 1 B * (d : ℝ) :=
        mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg d) (by positivity)
      exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg T)
    have hden : (1 - M.γ) * δ ≤ 1 - M.γ := by nlinarith [hδ1]
    dsimp only [X]
    exact (div_le_div_of_nonneg_right hnum h1m.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hlog_Q : Real.log (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ)) ≤ 2 * L_s := by
    have hle : 1 + 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ) ≤ 2 * (Real.exp 1 + X) := by
      linarith [show 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ) =
        2 * (Real.sqrt d * (T : ℝ) / (1 - M.γ)) by ring]
    refine (Real.log_le_log (by positivity) hle).trans ?_
    rw [Real.log_mul two_ne_zero (by positivity)]; linarith
  have hlog_P : Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) ≤ 2 * L_s := by
    have hle : 1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ) ≤ 2 * (Real.exp 1 + X) := by
      linarith [show 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ) =
        2 * (B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) by ring]
    refine (Real.log_le_log (by positivity) hle).trans ?_
    rw [Real.log_mul two_ne_zero (by positivity)]; linarith
  have hgap_nn : 0 ≤ (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B :=
    div_nonneg (mul_nonneg (mul_nonneg h1m.le (Nat.cast_nonneg T))
      (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))) hB.le
  have hsum_le : (d : ℝ) * Real.log (1 + 2 * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
      (d : ℝ) * Real.log (1 + 2 * B * Real.sqrt d * (T : ℝ) / (1 - M.γ)) +
      Real.log (Real.exp 1 + 1 / δ) + (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B ≤
      5 * ((d : ℝ) * L_s + (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_Q (Nat.cast_nonneg d)
    have h2 := mul_le_mul_of_nonneg_left hlog_P (Nat.cast_nonneg d)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 192 / (1 - M.γ) ^ 2 by positivity)
  linarith [show (192 / (1 - M.γ) ^ 2) * (5 * ((d : ℝ) * L_s +
      (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B)) =
    (960 / (1 - M.γ) ^ 2) * ((d : ℝ) * L_s +
      (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) by ring]

/-- **Verbatim unshifted-logarithm corollary of `discounted_linear_loss_diff_bound`** when `1 ≤ B`
and `Real.exp 1 ≤ B * d * T / ((1 - M.γ) * δ)`. -/
theorem discounted_linear_loss_diff_bound_of_one_le {d T : ℕ} {M : DiscountedMDP S A}
    {ρ : Measure S} [IsProbabilityMeasure ρ] {φ : S × A → EuclideanSpace ℝ (Fin d)}
    {ζ : EuclideanSpace ℝ (Fin d)} {μ_vec : Fin d → MeasureTheory.SignedMeasure S}
    {α B δ : ℝ} (hd : 0 < d) (hT : 0 < T) (hB1 : 1 ≤ B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hexp : Real.exp 1 ≤ B * (d : ℝ) * (T : ℝ) / ((1 - M.γ) * δ))
    (hlin : IsDiscountedLinearMDP M d φ ζ μ_vec)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : DiscountedVACRun M ρ (discountedLinearQClass M φ)
      (discountedLogLinearPolicyClass M φ B)
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B)
      α T μ ℱ) :
    1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      discountedEmpiricalLoss M (discountedLinearQClass M φ)
          (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω))
          (discountedOptQVal M) (discountedBoltzmannOptPolicy M φ ζ μ_vec B) -
        discountedEmpiricalLoss M (discountedLinearQClass M φ)
          (List.ofFn (fun i : Fin t ↦ run.ξ i.1 ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, (∫ sa, discountedSqBellmanErr M (run.f t ω) sa (run.π t ω)
          ∂(discountedVisitationMeasure M ρ (run.π i.1 ω)
            (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M hlin.measurable_φ B
              (run.π_mem i.1 (i.2.trans ht) ω)))) +
        (1920 / (1 - M.γ) ^ 2) *
          ((d : ℝ) * Real.log (B * (d : ℝ) * (T : ℝ) / ((1 - M.γ) * δ)) +
            (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B)} := by
  let _ : IsProbabilityMeasure μ := run.isProb
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hbase := discounted_linear_loss_diff_bound hd hT hB hδ0 hδ1 hlin run
  refine hbase.trans (measureReal_mono fun ω hω t ht ↦ (hω t ht).trans ?_)
  have h1m : 0 < 1 - M.γ := M.one_sub_γ_pos
  have he2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_log zero_lt_two he2.le).trans_eq (Real.log_exp 1)
  let X : ℝ := B * (d : ℝ) * (T : ℝ) / ((1 - M.γ) * δ)
  have h1_le : 1 ≤ Real.log X :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
  have hlog_shift : Real.log (Real.exp 1 + X) ≤ 2 * Real.log X := by
    have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hexp
    calc Real.log (Real.exp 1 + X)
        ≤ Real.log (2 * X) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log X := Real.log_mul two_ne_zero hX_pos.ne'
      _ ≤ 2 * Real.log X := by linarith
  have hgap_nn : 0 ≤ (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B :=
    div_nonneg (mul_nonneg (mul_nonneg h1m.le (Nat.cast_nonneg T))
      (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))) hB.le
  rw [max_eq_right hB1]
  have hsum : (d : ℝ) * Real.log (Real.exp 1 + X) +
      (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B ≤
      2 * ((d : ℝ) * Real.log X + (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) := by
    have hd_log := mul_le_mul_of_nonneg_left hlog_shift (Nat.cast_nonneg d)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 960 / (1 - M.γ) ^ 2 by positivity)
  linarith [show (960 / (1 - M.γ) ^ 2) * (2 * ((d : ℝ) * Real.log X +
      (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B)) =
    (1920 / (1 - M.γ) ^ 2) * ((d : ℝ) * Real.log X +
      (1 - M.γ) * (T : ℝ) * Real.log (Fintype.card A) / B) by ring]

end LinearLossDiff

end FiniteNetLossDiff

end Papers.arxiv_2506_22401
