module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.BlowUpTheorem
public import Papers.arxiv_2507_16411.BlowUpAndLifespan

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lifespan Upper Estimates (Theorems 1.5 and 1.6)

Defines the scaled lifespan $T_\varepsilon$ for initial data $\varepsilon u_0$ ($\varepsilon > 0$)
and establishes Theorems 1.5 and 1.6 of
`arXiv:2507.16411`: sharp algebraic and exponential upper bounds on $T_\varepsilon$ as
$\varepsilon \to 0^+$ for integrable nonnegative initial data (`lifespan_estimate_theorem`) and for
slowly decaying initial data $u_0(\eta) \ge (1 + |\eta|_{\mathbf{H}_n})^{-\kappa}$
(`lifespan_decay_estimate_theorem`).

## Main declarations

* `Papers.arxiv_2507_16411.scaledLifespan`,
  `Papers.arxiv_2507_16411.scaledLifespan_def`.
* `Papers.arxiv_2507_16411.lifespan_estimate_theorem`.
* `Papers.arxiv_2507_16411.lifespan_decay_estimate_theorem`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Theorem 1.5 (`\label{Lifespan}`, lines 243–252): polynomial lifespan bounds for
  $p_1 < p_{\mathrm{sc}_1}$ and $p_2 < p_2^*$, and exponential lifespan bound for $p_2 = p_2^*$.
* Theorem 1.6 (`\label{Lifespan-2}`, lines 254–262): relaxed polynomial lifespan bound under the
  pointwise decay lower bound $u_0(\eta) \ge (1 + |\eta|_{\mathbf{H}_n})^{-\kappa}$ with
  $0 < \kappa < 2(2 - \gamma)/(p_1 - 1)$.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

private instance instSigmaFiniteVolumeLifespan (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

private instance instIsHaarMeasureVolumeLifespan (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

/-! ### 1. Scaled Lifespan and Helper Estimates -/

section LifespanHelpers

/-- Maximal existence time $T_\varepsilon \in (0, \infty]$ of the mild solution starting from
scaled initial data $u_0^\varepsilon = \varepsilon u_0$ (`arXiv:2507.16411`, lines 240–241). -/
@[expose] noncomputable def scaledLifespan {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ : ℝ} (hp₁ : 1 < p₁)
    (hp₂ : 1 < p₂) (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) (ε : ℝ) : ℝ≥0∞ :=
  maximalExistenceTime hn
    (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
    (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ (ε • u₀)

/-- Definitional unfolding of `scaledLifespan`. -/
theorem scaledLifespan_def {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ : ℝ} (hp₁ : 1 < p₁)
    (hp₂ : 1 < p₂) (γ : ℝ) (u₀ : C₀(HeisenbergGroupN n, ℝ)) (ε : ℝ) :
    scaledLifespan hn hp₁ hp₂ γ u₀ ε =
      maximalExistenceTime hn
        (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
        (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ (ε • u₀) := rfl

private lemma scaledLifespan_le_of_forall {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ γ ε B : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ₁ : γ < 1) (hB : 0 ≤ B)
    (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (hno : ∀ T : ℝ, B < T → IsMildSolutionOn hn hp₁ hp₂ γ (ε • u₀) T
      (maximalMildSolution hn hp₁ hp₂ γ (ε • u₀)) → False) :
    scaledLifespan hn hp₁ hp₂ γ u₀ ε ≤ ENNReal.ofReal B := by
  by_contra! hlt
  have hloc := local_existence_theorem hn hp₁ hp₂ hγ₁ (ε • u₀)
  rw [scaledLifespan_def] at hlt
  by_cases htop : maximalExistenceTime hn (isPowerLipschitz_signedPower hp₁) hp₁
      (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ
      (ε • u₀) = ⊤
  · have hT_pos : 0 < B + 1 := by linarith
    have hT_lt : ENNReal.ofReal (B + 1) < maximalExistenceTime hn
        (isPowerLipschitz_signedPower hp₁) hp₁ (signedPower_zero p₁)
        (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ (ε • u₀) := by
      rw [htop]; exact ENNReal.ofReal_lt_top
    exact hno (B + 1) (by linarith) (hloc.2.2.1 (B + 1) hT_pos hT_lt)
  · have hB_lt : B < (maximalExistenceTime hn (isPowerLipschitz_signedPower hp₁) hp₁
        (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ
        (ε • u₀)).toReal := (ENNReal.ofReal_lt_iff_lt_toReal hB htop).mp hlt
    let T : ℝ := (B + (maximalExistenceTime hn (isPowerLipschitz_signedPower hp₁) hp₁
      (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ
      (ε • u₀)).toReal) / 2
    have hBT : B < T := by dsimp [T]; linarith
    have hT_pos : 0 < T := hB.trans_lt hBT
    have hT_lt : ENNReal.ofReal T < maximalExistenceTime hn (isPowerLipschitz_signedPower hp₁) hp₁
        (signedPower_zero p₁) (isPowerLipschitz_signedPower hp₂) hp₂ (signedPower_zero p₂) γ
        (ε • u₀) :=
      (ENNReal.ofReal_lt_iff_lt_toReal hT_pos.le htop).mpr (by dsimp [T]; linarith)
    exact hno T hBT (hloc.2.2.1 T hT_pos hT_lt)

private lemma pow_inv_lt_of_max_mul_rpow_lt {B_base Tmin θ ε T : ℝ}
    (hB : 0 < B_base) (hTmin : 1 ≤ Tmin) (hθ : 0 < θ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hT : max (B_base ^ θ) Tmin * ε ^ (-θ) < T) :
    Tmin < T ∧ B_base * ε⁻¹ < T ^ θ⁻¹ := by
  have h1_rpow : 1 ≤ ε ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε₀ hε₁ (neg_nonpos.mpr hθ.le)
  have hTmin_lt : Tmin < T := by
    have : Tmin ≤ max (B_base ^ θ) Tmin * ε ^ (-θ) :=
      (le_mul_of_one_le_right (by positivity : 0 ≤ Tmin) h1_rpow).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε₀.le _))
    exact this.trans_lt hT
  have hpow_lt : (B_base * ε⁻¹) ^ θ < T := by
    have heq : (B_base * ε⁻¹) ^ θ = B_base ^ θ * ε ^ (-θ) := by
      rw [Real.mul_rpow hB.le (inv_nonneg.mpr hε₀.le), Real.inv_rpow hε₀.le, Real.rpow_neg hε₀.le]
    exact (heq ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt hT
  refine ⟨hTmin_lt, ?_⟩
  have hrpow := Real.rpow_lt_rpow (by positivity) hpow_lt (inv_pos.mpr hθ)
  rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hθ.ne', Real.rpow_one] at hrpow

private lemma exists_ball_integral_lower_bound_of_memLp_one {n : ℕ}
    {u₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀_L1 : MemLp (u₀ : HeisenbergGroupN n → ℝ) 1 volume)
    (hu₀_int : 0 < ∫ η : HeisenbergGroupN n, u₀ η) :
    ∃ K : ℕ, 1 ≤ K ∧
      (∫ η : HeisenbergGroupN n, u₀ η) / 2 ≤
        ∫ η in closedBall (1 : HeisenbergGroupN n) (K : ℝ), u₀ η := by
  have hint : Integrable (u₀ : HeisenbergGroupN n → ℝ) volume :=
    memLp_one_iff_integrable.mp hu₀_L1
  let F : ℕ → HeisenbergGroupN n → ℝ := fun k η ↦
    (closedBall (1 : HeisenbergGroupN n) (k : ℝ)).indicator (fun x ↦ u₀ x) η
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k ↦
    (map_continuous u₀).aestronglyMeasurable.indicator isClosed_closedBall.measurableSet
  have hF_bound : ∀ k : ℕ, ∀ᵐ η ∂volume, ‖F k η‖ ≤ ‖u₀ η‖ := fun k ↦
    Eventually.of_forall fun η ↦ norm_indicator_le_norm_self _ _
  have hF_lim : ∀ᵐ η ∂volume, Tendsto (fun k : ℕ ↦ F k η) atTop (𝓝 (u₀ η)) := by
    refine Eventually.of_forall fun η ↦ tendsto_atTop_of_eventually_const (i₀ :=
      Nat.ceil (koranyiNorm η) + 1) fun k hk ↦ ?_
    refine Set.indicator_of_mem ?_ _
    rw [mem_closedBall, HeisenbergGroupN.dist_one_right]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 1).trans hk)
  have htend := tendsto_integral_of_dominated_convergence (fun η ↦ ‖u₀ η‖) hF_meas hint.norm
    hF_bound hF_lim
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (half_lt_self hu₀_int)))
  refine ⟨max K₀ 1, le_max_right _ _, ?_⟩
  have hmem := hK₀ (max K₀ 1) (le_max_left _ _)
  rw [integral_indicator isClosed_closedBall.measurableSet] at hmem
  exact hmem.le

private lemma scaled_initial_cutoff_integral_lower_bound {n : ℕ}
    {u₀ : C₀(HeisenbergGroupN n, ℝ)} (hu₀_int_L1 : Integrable (u₀ : HeisenbergGroupN n → ℝ) volume)
    (hu₀_nn : ∀ η : HeisenbergGroupN n, 0 ≤ u₀ η) {K m : ℕ} {R ε : ℝ}
    (hR : 0 < R) (hKR : (K : ℝ) ≤ R) (hε : 0 < ε) :
    ε * ∫ η in closedBall (1 : HeisenbergGroupN n) (K : ℝ), u₀ η ≤
      ∫ η : HeisenbergGroupN n, (ε • u₀) η * rescaledKoranyiCutoff R m η := by
  have hφ_int : Integrable (fun η : HeisenbergGroupN n ↦ u₀ η * rescaledKoranyiCutoff R m η) := by
    refine hu₀_int_L1.mono' ((map_continuous u₀).mul ((contDiff_rescaledKoranyiCutoff (n := n) R
      m).continuous.comp homeomorphProd.continuous)).aestronglyMeasurable
      (Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu₀_nn η),
      abs_of_nonneg (rescaledKoranyiCutoff_nonneg R m η)]
    exact mul_le_of_le_one_right (hu₀_nn η) (rescaledKoranyiCutoff_le_one R m η)
  have hball_le : ∫ η in closedBall (1 : HeisenbergGroupN n) (K : ℝ), u₀ η ≤
      ∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff R m η := by
    calc ∫ η in closedBall (1 : HeisenbergGroupN n) (K : ℝ), u₀ η
        ≤ ∫ η in closedBall (1 : HeisenbergGroupN n) (K : ℝ),
            u₀ η * rescaledKoranyiCutoff R m η := setIntegral_mono_on hu₀_int_L1.integrableOn
          hφ_int.integrableOn isClosed_closedBall.measurableSet fun η hη ↦ by
            have hη_le : koranyiNorm η ≤ R := by
              rw [mem_closedBall, HeisenbergGroupN.dist_one_right] at hη; exact hη.trans hKR
            rw [rescaledKoranyiCutoff_eq_one hR hη_le, mul_one]
      _ ≤ ∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff R m η :=
          setIntegral_le_integral hφ_int (Eventually.of_forall fun η ↦
            mul_nonneg (hu₀_nn η) (rescaledKoranyiCutoff_nonneg R m η))
  have heq : (∫ η : HeisenbergGroupN n, (ε • u₀) η * rescaledKoranyiCutoff R m η) =
      ε * ∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff R m η := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ by simp [smul_eq_mul, mul_assoc])
  rw [heq]; exact mul_le_mul_of_nonneg_left hball_le hε.le

private lemma ceil_add_two_mul_le_lifespan {a b : ℝ} (hb : 0 < b) :
    a ≤ ((Nat.ceil (a / b) + 2 : ℕ) : ℝ) * b :=
  (div_le_iff₀ hb).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2))

private lemma sqrt_pow_homDimNat_lifespan {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt s ^ (2 * n + 2) = s ^ ((homDimNat n : ℝ) / 2) := by
  have hQ_eq : (homDimNat n : ℝ) / 2 = ((n + 1 : ℕ) : ℝ) := by
    change ((2 * n + 2 : ℕ) : ℝ) / 2 = ((n + 1 : ℕ) : ℝ); push_cast; ring
  rw [hQ_eq, Real.rpow_natCast, show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, Real.sq_sqrt hs]

private lemma scaled_initial_decay_integral_lower_bound {n : ℕ} {u₀ : C₀(HeisenbergGroupN n, ℝ)}
    {κ T ε : ℝ} {m : ℕ} (hκ₀ : 0 < κ) (hm : 1 ≤ m) (hT : 1 ≤ T) (hε : 0 < ε)
    (hu₀_decay : ∀ η : HeisenbergGroupN n, (1 + koranyiNorm η) ^ (-κ) ≤ u₀ η) :
    (unitKoranyiBallVol n).toReal * (2 : ℝ) ^ (-κ) * ε *
        T ^ ((homDimNat n : ℝ) / 2 - κ / 2) ≤
      ∫ η : HeisenbergGroupN n, (ε • u₀) η * rescaledKoranyiCutoff (Real.sqrt T) m η := by
  let R : ℝ := Real.sqrt T
  have hR_ge : 1 ≤ R := by simpa [R] using Real.sqrt_le_sqrt hT
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hu₀_nn : ∀ η : HeisenbergGroupN n, 0 ≤ u₀ η := fun η ↦
    (Real.rpow_nonneg (by linarith [koranyiNorm_nonneg η]) _).trans (hu₀_decay η)
  let R₀ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) * R
  let B₀ : Set (HeisenbergGroupN n) := closedBall 1 R₀
  have hB₀_fin : volume B₀ < ⊤ := volume_closedBall_lt_top (1 : HeisenbergGroupN n) R₀
  have hφ_cont : Continuous (fun η : HeisenbergGroupN n ↦ u₀ η * rescaledKoranyiCutoff R m η) :=
    (map_continuous u₀).mul ((contDiff_rescaledKoranyiCutoff (n := n) R m).continuous.comp
      homeomorphProd.continuous)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall_one (n := n) R₀).exists_bound_of_continuousOn
    hφ_cont.continuousOn
  have hφ_int : Integrable (fun η : HeisenbergGroupN n ↦ u₀ η * rescaledKoranyiCutoff R m η) := by
    refine ((integrableOn_const (C := max M₀ 0) (hs := hB₀_fin.ne)).integrable_indicator
      isClosed_closedBall.measurableSet).mono' hφ_cont.aestronglyMeasurable
      (Eventually.of_forall fun η ↦ ?_)
    by_cases hη : η ∈ B₀
    · rw [Set.indicator_of_mem hη]; exact (hM₀ η hη).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hη]
      have hη' : (2 : ℝ) ^ (1 / 4 : ℝ) * R ≤ koranyiNorm η := le_of_lt (by
        simpa [B₀, R₀, mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη)
      rw [rescaledKoranyiCutoff_eq_zero hR_pos hm hη', mul_zero, norm_zero]
  let B : Set (HeisenbergGroupN n) := closedBall 1 R
  have hvol_B : volume.real B = (unitKoranyiBallVol n).toReal * T ^ ((homDimNat n : ℝ) / 2) := by
    rw [Measure.real_def, volume_closedBall_eq (1 : HeisenbergGroupN n) hR_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR_pos.le _),
      sqrt_pow_homDimNat_lifespan hT_pos.le]
  have hpow_eq : (2 * R) ^ (-κ) = (2 : ℝ) ^ (-κ) * T ^ (-κ / 2) := by
    rw [Real.mul_rpow zero_le_two hR_pos.le]
    congr 1; dsimp [R]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; congr 1; ring
  have hball_le : (unitKoranyiBallVol n).toReal * (2 : ℝ) ^ (-κ) *
        T ^ ((homDimNat n : ℝ) / 2 - κ / 2) ≤
      ∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff R m η := by
    calc (unitKoranyiBallVol n).toReal * (2 : ℝ) ^ (-κ) * T ^ ((homDimNat n : ℝ) / 2 - κ / 2)
        = ∫ _ in B, (2 : ℝ) ^ (-κ) * T ^ (-κ / 2) := by
          rw [setIntegral_const, smul_eq_mul, hvol_B]
          rw [show (unitKoranyiBallVol n).toReal * T ^ ((homDimNat n : ℝ) / 2) *
              ((2 : ℝ) ^ (-κ) * T ^ (-κ / 2)) = (unitKoranyiBallVol n).toReal * (2 : ℝ) ^ (-κ) *
              (T ^ ((homDimNat n : ℝ) / 2) * T ^ (-κ / 2)) by ring,
            ← Real.rpow_add hT_pos]; congr 2; ring
      _ ≤ ∫ η in B, u₀ η * rescaledKoranyiCutoff R m η := setIntegral_mono_on
          (integrableOn_const (hs := (volume_closedBall_lt_top (1 : HeisenbergGroupN n) R).ne))
          hφ_int.integrableOn isClosed_closedBall.measurableSet fun η hη ↦ by
            have hη_le : koranyiNorm η ≤ R := by
              rw [mem_closedBall, HeisenbergGroupN.dist_one_right] at hη; exact hη
            rw [rescaledKoranyiCutoff_eq_one hR_pos hη_le, mul_one, ← hpow_eq]
            have h1_le : (2 * R) ^ (-κ) ≤ (1 + koranyiNorm η) ^ (-κ) :=
              Real.rpow_le_rpow_of_nonpos (by linarith [koranyiNorm_nonneg η])
                (by linarith) (neg_nonpos.mpr hκ₀.le)
            exact h1_le.trans (hu₀_decay η)
      _ ≤ ∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff R m η :=
          setIntegral_le_integral hφ_int (Eventually.of_forall fun η ↦
            mul_nonneg (hu₀_nn η) (rescaledKoranyiCutoff_nonneg R m η))
  have heq : (∫ η : HeisenbergGroupN n, (ε • u₀) η * rescaledKoranyiCutoff R m η) =
      ε * ∫ η : HeisenbergGroupN n, u₀ η * rescaledKoranyiCutoff R m η := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ by simp [smul_eq_mul, mul_assoc])
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hball_le hε.le).trans_eq' (by ring)

end LifespanHelpers

/-! ### 2. Lifespan Estimate Theorems (Theorems 1.5 and 1.6) -/

section LifespanTheorems

/-- **Theorem 1.5 (Lifespan estimates for $L^1$ data)**: for $n \ge 1$,
$\gamma \in [0, 1)$, $p_1, p_2 > 1$, and nonnegative
$u_0 \in C_0(\mathbf{H}_n) \cap L^1(\mathbf{H}_n)$ with $\int_{\mathbf{H}_n} u_0(\eta)\,d\eta > 0$,
there exist $\varepsilon_0 > 0$ and $C > 0$ independent of $\varepsilon$ such that for all
$\varepsilon \in (0, \varepsilon_0]$, the scaled lifespan $T_\varepsilon$ of the mild solution
starting from $\varepsilon u_0$ satisfies the sub-scaling nonlocal bound for
$p_1 < p_{\mathrm{sc}_1}$, the subcritical local bound for $p_2 < p_2^*$, and the exponential
upper bound $C \exp(\varepsilon^{-(p_2 - 1)})$ for $p_2 = p_2^*$
(`FK22072025.tex`, lines 243–252). -/
theorem lifespan_estimate_theorem {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ γ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (hu₀_L1 : MemLp (u₀ : HeisenbergGroupN n → ℝ) 1 volume)
    (hu₀_nn : ∀ η : HeisenbergGroupN n, 0 ≤ u₀ η)
    (hu₀_int : 0 < ∫ η : HeisenbergGroupN n, u₀ η) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      (p₁ < pSc1 n γ → scaledLifespan hn hp₁ hp₂ γ u₀ ε ≤
        ENNReal.ofReal (C * ε ^ (-lifespanExpNonlocal n γ p₁))) ∧
      (p₂ < p2Star n → scaledLifespan hn hp₁ hp₂ γ u₀ ε ≤
        ENNReal.ofReal (C * ε ^ (-lifespanExpLocal n p₂))) ∧
      (p₂ = p2Star n → scaledLifespan hn hp₁ hp₂ γ u₀ ε ≤
        ENNReal.ofReal (C * Real.exp (ε ^ (-(p₂ - 1))))) := by
  let I₀ : ℝ := ∫ η : HeisenbergGroupN n, u₀ η
  have hI₀ : 0 < I₀ := hu₀_int
  have hu₀_L1_int : Integrable (u₀ : HeisenbergGroupN n → ℝ) volume :=
    memLp_one_iff_integrable.mp hu₀_L1
  obtain ⟨K, hK1, hK_int⟩ := exists_ball_integral_lower_bound_of_memLp_one hu₀_L1 hu₀_int
  have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁
  have hp₂_sub : 0 < p₂ - 1 := sub_pos.mpr hp₂
  let ℓ₁ := Nat.ceil ((p₁ + 1 - γ) / (p₁ - 1)) + 2
  let m₁ := Nat.ceil (2 * p₁ / (p₁ - 1)) + 2
  obtain ⟨C₁, hC₁, hcap₁⟩ := nonlinear_capacity_inequality_nonlocal hn hp₁ hp₂ hγ₀ hγ₁
    (ℓ := ℓ₁) (m := m₁) (by omega) (by omega) (ceil_add_two_mul_le_lifespan hp₁_sub)
    (ceil_add_two_mul_le_lifespan hp₁_sub)
  let ℓ₂ := Nat.ceil (p₂ / (p₂ - 1)) + 2
  let m₂ := Nat.ceil (2 * p₂ / (p₂ - 1)) + 2
  obtain ⟨C₂, hC₂, hcap₂⟩ := nonlinear_capacity_inequality_local hn hp₁ hp₂ hγ₀ hγ₁
    (ℓ := ℓ₂) (m := m₂) (by omega) (by omega) (ceil_add_two_mul_le_lifespan hp₂_sub)
    (ceil_add_two_mul_le_lifespan hp₂_sub)
  have hu₀_ne : ∃ η₀ : HeisenbergGroupN n, u₀ η₀ ≠ 0 := by
    by_contra! hzero
    have h0 : I₀ = 0 := by simp [I₀, hzero]
    linarith
  obtain ⟨η₀, r₀, m₀, hr₀, hm₀, hu₀_ball⟩ := exists_ball_lower_bound_of_nonneg_ne hu₀_nn hu₀_ne
  obtain ⟨c_b2, hc_b2, hlb_b2⟩ := local_capacity_integral_lower_bound hn hp₁ hr₀
  let θ₁ : ℝ := lifespanExpNonlocal n γ p₁
  let θ₂ : ℝ := lifespanExpLocal n p₂
  let C₁_bd : ℝ := max ((4 * C₁ / I₀) ^ θ₁) ((K : ℝ) ^ 2)
  let C₂_bd : ℝ := max ((4 * C₂ / I₀) ^ θ₂) ((K : ℝ) ^ 2)
  let Q : ℝ := (homDimNat n : ℝ)
  have hQ_pos : 0 < Q := by change 0 < ((2 * n + 2 : ℕ) : ℝ); positivity
  let α : ℝ := Q / 2 + p₂ * (1 - γ - Q / 2)
  let A_loc : ℝ := (unitKoranyiBallVol n).toReal * c_b2 ^ p₂ * (3 / 4 : ℝ) ^ ℓ₂
  let r_exp : ℝ := p₁ / (1 - γ)
  let N : ℕ := Nat.ceil (r_exp / (p₂ - 1))
  let Tmin₃ : ℝ := max 128 (4 * koranyiNorm η₀ ^ 2 + 4)
  let B_loc₃ : ℝ := (1 / 2) * (A_loc * m₀ ^ (p₁ * p₂)) / (p₂ * (1 - γ))
  let M_poly : ℝ := 16 ^ (p₂ * (1 - γ)) + (2 * C₂ + 1) / B_loc₃
  let C_poly : ℝ := 4 * M_poly ^ ((p₂ * (1 - γ))⁻¹)
  let C₃_bd : ℝ := max (C_poly * (Nat.factorial N : ℝ)) Tmin₃
  let C_all : ℝ := max C₁_bd (max C₂_bd C₃_bd)
  have hC₁_bd_pos : 0 < C₁_bd := lt_of_lt_of_le (sq_pos_of_pos (Nat.cast_pos.mpr hK1))
    (le_max_right _ _)
  have hC₂_bd_pos : 0 < C₂_bd := lt_of_lt_of_le (sq_pos_of_pos (Nat.cast_pos.mpr hK1))
    (le_max_right _ _)
  have hC₃_bd_pos : 0 < C₃_bd := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hC_all_pos : 0 < C_all := hC₁_bd_pos.trans_le (le_max_left _ _)
  refine ⟨1, zero_lt_one, C_all, hC_all_pos, fun {ε} hε₀ hε₁ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hsc₁
    have hθ₁ : 0 < θ₁ := lifespanExpNonlocal_pos hp₁ hsc₁
    have hε_nn : 0 ≤ C_all * ε ^ (-θ₁) := by positivity
    refine scaledLifespan_le_of_forall hn hp₁ hp₂ hγ₁ hε_nn u₀ fun T hBT hu ↦ ?_
    have hT_gt : C₁_bd * ε ^ (-θ₁) < T := (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hε₀.le _)).trans_lt hBT
    obtain ⟨hKT, hpow⟩ := pow_inv_lt_of_max_mul_rpow_lt (B_base := 4 * C₁ / I₀)
      (Tmin := (K : ℝ) ^ 2) (by positivity)
      (by have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1; nlinarith) hθ₁ hε₀ hε₁
      (by simpa [C₁_bd] using hT_gt)
    have hT_pos : 0 < T := lt_of_le_of_lt (sq_nonneg _) hKT
    have hR_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hKR : (K : ℝ) ≤ Real.sqrt T := by
      simpa [Real.sqrt_sq (Nat.cast_nonneg K)] using Real.sqrt_le_sqrt hKT.le
    have hinit := (mul_le_mul_of_nonneg_left hK_int hε₀.le).trans
      (scaled_initial_cutoff_integral_lower_bound hu₀_L1_int hu₀_nn hR_pos hKR hε₀ (m := m₁))
    have hineq := hcap₁ hT_pos hR_pos (fun η ↦ mul_nonneg hε₀.le (hu₀_nn η)) hu
    have hu_nn := nonneg_of_isMildSolutionOn hn hp₁ hp₂ hγ₁ hT_pos
      (fun η ↦ mul_nonneg hε₀.le (hu₀_nn η)) hu
    have hβ_pos := ProbabilityTheory.beta_pos (sub_pos.mpr hγ₁) (by positivity : (0 : ℝ) < ℓ₁ + 1)
    have hmem_nn : 0 ≤ (1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ₁ : ℝ) + 1) * T ^ (1 - γ) *
        ∫ s in (0 : ℝ)..T, ∫ η, (maximalMildSolution hn hp₁ hp₂ γ (ε • u₀) s η) ^ p₁ *
          (1 - s / T) ^ ((ℓ₁ : ℝ) + 1 - γ) * rescaledKoranyiCutoff (Real.sqrt T) m₁ η := by
      refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT_pos.le fun s hs ↦
        integral_nonneg fun η ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hu_nn s hs η) _)
          (Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one hT_pos).mpr hs.2)) _))
          (rescaledKoranyiCutoff_nonneg _ _ _))
    rw [cap_rhs_nonlocal_sqrt hp₁ hT_pos] at hineq
    have hexp_eq : (homDimNat n : ℝ) / 2 - (2 - γ) / (p₁ - 1) = -θ₁⁻¹ := by
      dsimp [θ₁]; rw [lifespanExpNonlocal_def, inv_inv]; ring
    rw [hexp_eq] at hineq
    have hεI₀_lt : 2 * C₁ < ε * (I₀ / 2) * T ^ (θ₁⁻¹) := by
      have := mul_lt_mul_of_pos_left hpow (by positivity : 0 < ε * (I₀ / 2))
      exact this.trans_eq' (by field_simp [hI₀.ne', hε₀.ne']; ring)
    have hmul_T := mul_le_mul_of_nonneg_right (by linarith : ε * (I₀ / 2) ≤ 2 * C₁ * T ^ (-θ₁⁻¹))
      (Real.rpow_nonneg hT_pos.le (θ₁⁻¹))
    rw [mul_assoc (2 * C₁), ← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero,
      mul_one] at hmul_T
    linarith
  · intro hsc₂
    have hθ₂ : 0 < θ₂ := lifespanExpLocal_pos hp₂ hsc₂
    have hε_nn : 0 ≤ C_all * ε ^ (-θ₂) := by positivity
    refine scaledLifespan_le_of_forall hn hp₁ hp₂ hγ₁ hε_nn u₀ fun T hBT hu ↦ ?_
    have hT_gt : C₂_bd * ε ^ (-θ₂) < T := (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hε₀.le _)).trans_lt hBT
    obtain ⟨hKT, hpow⟩ := pow_inv_lt_of_max_mul_rpow_lt (B_base := 4 * C₂ / I₀)
      (Tmin := (K : ℝ) ^ 2) (by positivity)
      (by have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1; nlinarith) hθ₂ hε₀ hε₁
      (by simpa [C₂_bd] using hT_gt)
    have hT_pos : 0 < T := lt_of_le_of_lt (sq_nonneg _) hKT
    have hR_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hKR : (K : ℝ) ≤ Real.sqrt T := by
      simpa [Real.sqrt_sq (Nat.cast_nonneg K)] using Real.sqrt_le_sqrt hKT.le
    have hinit := (mul_le_mul_of_nonneg_left hK_int hε₀.le).trans
      (scaled_initial_cutoff_integral_lower_bound hu₀_L1_int hu₀_nn hR_pos hKR hε₀ (m := m₂))
    have hineq := hcap₂ hT_pos hR_pos (fun η ↦ mul_nonneg hε₀.le (hu₀_nn η)) hu
    have hu_nn := nonneg_of_isMildSolutionOn hn hp₁ hp₂ hγ₁ hT_pos
      (fun η ↦ mul_nonneg hε₀.le (hu₀_nn η)) hu
    have hloc_nn : 0 ≤ (1 / 2) * ∫ t in (0 : ℝ)..T, ∫ η,
        (maximalMildSolution hn hp₁ hp₂ γ (ε • u₀) t η) ^ p₂ *
          rescaledSpaceTimeCutoff T (Real.sqrt T) ℓ₂ m₂ t η :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hT_pos.le fun t ht ↦
        integral_nonneg fun η ↦ mul_nonneg (Real.rpow_nonneg (hu_nn t ht η) _)
          (rescaledSpaceTimeCutoff_nonneg hT_pos ℓ₂ m₂ ht η))
    rw [cap_rhs_local_sqrt hp₂ hT_pos] at hineq
    have hexp_eq : (homDimNat n : ℝ) / 2 - 1 / (p₂ - 1) = -θ₂⁻¹ := by
      dsimp [θ₂]; rw [lifespanExpLocal_def, inv_inv]; ring
    rw [hexp_eq] at hineq
    have hεI₀_lt : 2 * C₂ < ε * (I₀ / 2) * T ^ (θ₂⁻¹) := by
      have := mul_lt_mul_of_pos_left hpow (by positivity : 0 < ε * (I₀ / 2))
      exact this.trans_eq' (by field_simp [hI₀.ne', hε₀.ne']; ring)
    have hmul_T := mul_le_mul_of_nonneg_right (by linarith : ε * (I₀ / 2) ≤ 2 * C₂ * T ^ (-θ₂⁻¹))
      (Real.rpow_nonneg hT_pos.le (θ₂⁻¹))
    rw [mul_assoc (2 * C₂), ← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero,
      mul_one] at hmul_T
    linarith
  · intro hp2
    have hε_nn : 0 ≤ C_all * Real.exp (ε ^ (-(p₂ - 1))) := by positivity
    refine scaledLifespan_le_of_forall hn hp₁ hp₂ hγ₁ hε_nn u₀ fun T hBT hu ↦ ?_
    have h1_exp : 1 ≤ Real.exp (ε ^ (-(p₂ - 1))) :=
      Real.one_le_exp (Real.rpow_nonneg hε₀.le _)
    have hT_gt : C₃_bd * Real.exp (ε ^ (-(p₂ - 1))) < T := (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le).trans_lt hBT
    have hTmin : Tmin₃ < T := by
      have : Tmin₃ ≤ C₃_bd * Real.exp (ε ^ (-(p₂ - 1))) :=
        (le_mul_of_one_le_right (by dsimp [Tmin₃]; positivity) h1_exp).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      exact this.trans_lt hT_gt
    have hT_pos : 0 < T := (by dsimp [Tmin₃]; positivity : 0 < Tmin₃).trans hTmin
    have hα_eq : α + 1 = p₂ * (1 - γ) := by
      dsimp [α]; rw [hp2, p2Star_def, show (homDimNat n : ℝ) = Q from rfl]
      field_simp [hQ_pos.ne']; ring
    have hα1_pos : 0 < p₂ * (1 - γ) := mul_pos (zero_lt_one.trans hp₂) (sub_pos.mpr hγ₁)
    have hα : -1 < α := by linarith
    have hB_pos : 0 < B_loc₃ := by
      have := ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne
      dsimp [B_loc₃, A_loc]; positivity
    have hε_exp : ε ^ (-r_exp) ≤ (Nat.factorial N : ℝ) * Real.exp (ε ^ (-(p₂ - 1))) := by
      have hr_le : r_exp ≤ (N : ℝ) * (p₂ - 1) := (div_le_iff₀ hp₂_sub).mp (Nat.le_ceil _)
      have hpow_le := Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁ (neg_le_neg hr_le)
      have hpow_eq : ε ^ (-((N : ℝ) * (p₂ - 1))) = (ε ^ (-(p₂ - 1))) ^ N := by
        rw [show -((N : ℝ) * (p₂ - 1)) = -(p₂ - 1) * (N : ℝ) by ring, Real.rpow_mul hε₀.le,
          Real.rpow_natCast]
      have hfact := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
        (Real.pow_div_factorial_le_exp (ε ^ (-(p₂ - 1))) (Real.rpow_nonneg hε₀.le _) N)
      rw [mul_comm] at hfact; exact hpow_le.trans (hpow_eq ▸ hfact)
    have hpoly_lt : C_poly * ε ^ (-r_exp) < T := by
      have h1 : C_poly * ε ^ (-r_exp) ≤ C₃_bd * Real.exp (ε ^ (-(p₂ - 1))) := by
        calc C_poly * ε ^ (-r_exp)
            ≤ C_poly * ((Nat.factorial N : ℝ) * Real.exp (ε ^ (-(p₂ - 1)))) :=
              mul_le_mul_of_nonneg_left hε_exp (by positivity)
          _ = (C_poly * (Nat.factorial N : ℝ)) * Real.exp (ε ^ (-(p₂ - 1))) := by ring
          _ ≤ C₃_bd * Real.exp (ε ^ (-(p₂ - 1))) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      exact h1.trans_lt hT_gt
    have hr_div_eq : (p₁ * p₂) / (p₂ * (1 - γ)) = r_exp := by
      dsimp [r_exp]; field_simp [(zero_lt_one.trans hp₂).ne', (sub_pos.mpr hγ₁).ne']
    have hM_lt : M_poly * ε ^ (-(p₁ * p₂)) < (T / 4) ^ (p₂ * (1 - γ)) := by
      have hdiv4 : (M_poly * ε ^ (-(p₁ * p₂))) ^ ((p₂ * (1 - γ))⁻¹) < T / 4 := by
        have heq : (M_poly * ε ^ (-(p₁ * p₂))) ^ ((p₂ * (1 - γ))⁻¹) =
            (C_poly / 4) * ε ^ (-r_exp) := by
          dsimp [C_poly]
          rw [Real.mul_rpow (by dsimp [M_poly]; positivity) (Real.rpow_nonneg hε₀.le _),
            ← Real.rpow_mul hε₀.le,
            show -(p₁ * p₂) * (p₂ * (1 - γ))⁻¹ = -r_exp by rw [← hr_div_eq]; ring]; ring
        rw [heq]; linarith
      have hrp := Real.rpow_lt_rpow (by positivity) hdiv4 hα1_pos
      rwa [← Real.rpow_mul (by dsimp [M_poly]; positivity), inv_mul_cancel₀ hα1_pos.ne',
        Real.rpow_one] at hrp
    have h1_p12 : 1 ≤ ε ^ (-(p₁ * p₂)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε₀ hε₁
      (neg_nonpos.mpr (mul_nonneg (zero_lt_one.trans hp₁).le (zero_lt_one.trans hp₂).le))
    have hdiff_gt : ((2 * C₂ + 1) / B_loc₃) * ε ^ (-(p₁ * p₂)) <
        (T / 4) ^ (p₂ * (1 - γ)) - 16 ^ (p₂ * (1 - γ)) := by
      have hM_ge : 16 ^ (p₂ * (1 - γ)) + ((2 * C₂ + 1) / B_loc₃) * ε ^ (-(p₁ * p₂)) ≤
          M_poly * ε ^ (-(p₁ * p₂)) := by
        dsimp [M_poly]; rw [add_mul]
        linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 16 ^ (p₂ * (1 - γ))) h1_p12]
      linarith
    have hlow_gt : 2 * C₂ + 1 < (B_loc₃ * ε ^ (p₁ * p₂)) *
        ((T / 4) ^ (p₂ * (1 - γ)) - 16 ^ (p₂ * (1 - γ))) := by
      have hm := mul_lt_mul_of_pos_left hdiff_gt
        (mul_pos hB_pos (Real.rpow_pos_of_pos hε₀ (p₁ * p₂)))
      refine hm.trans_eq' ?_
      rw [show (B_loc₃ * ε ^ (p₁ * p₂)) * (((2 * C₂ + 1) / B_loc₃) * ε ^ (-(p₁ * p₂))) =
          ((2 * C₂ + 1) * (B_loc₃ / B_loc₃)) * (ε ^ (p₁ * p₂) * ε ^ (-(p₁ * p₂))) by ring,
        div_self hB_pos.ne', mul_one, ← Real.rpow_add hε₀, add_neg_cancel, Real.rpow_zero, mul_one]
    have hlb_T := hlb_b2 hp₂ hγ₀ hγ₁ hα ℓ₂ m₂ (by omega) (mul_pos hε₀ hm₀) hTmin.le
      (fun η ↦ mul_nonneg hε₀.le (hu₀_nn η))
      (fun ξ hξ ↦ mul_le_mul_of_nonneg_left (hu₀_ball ξ hξ) hε₀.le) hu
    have hineq := hcap₂ hT_pos (Real.sqrt_pos.mpr hT_pos)
      (fun η ↦ mul_nonneg hε₀.le (hu₀_nn η)) hu
    have hinit_nn : 0 ≤ ∫ η : HeisenbergGroupN n,
        (ε • u₀) η * rescaledKoranyiCutoff (Real.sqrt T) m₂ η :=
      integral_nonneg fun η ↦
        mul_nonneg (mul_nonneg hε₀.le (hu₀_nn η)) (rescaledKoranyiCutoff_nonneg _ _ _)
    rw [cap_rhs_local_sqrt hp₂ hT_pos] at hineq
    have hexp_rhs : (homDimNat n : ℝ) / 2 - 1 / (p₂ - 1) = 0 := by
      rw [hp2, p2Star_def, show (homDimNat n : ℝ) = Q from rfl]; field_simp [hQ_pos.ne']; ring
    rw [hexp_rhs, Real.rpow_zero, mul_one] at hineq
    have hmul := mul_le_mul_of_nonneg_left hlb_T (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hB_eq : (B_loc₃ * ε ^ (p₁ * p₂)) * ((T / 4) ^ (p₂ * (1 - γ)) - 16 ^ (p₂ * (1 - γ))) =
        (1 / 2) * ((unitKoranyiBallVol n).toReal * c_b2 ^ p₂ * (3 / 4 : ℝ) ^ ℓ₂ *
          (ε * m₀) ^ (p₁ * p₂) * (((T / 4) ^ (α + 1) - 16 ^ (α + 1)) / (α + 1))) := by
      dsimp [B_loc₃, A_loc]
      rw [hα_eq, Real.mul_rpow hε₀.le hm₀.le]; ring
    dsimp only [Q, α] at hmul hB_eq ⊢; linarith

/-- **Theorem 1.6 (Lifespan estimate under slow spatial decay)**: for
$n \ge 1$, $\gamma \in [0, 1)$, $p_1, p_2 > 1$, $0 < \kappa < 2(2 - \gamma) / (p_1 - 1)$, and
$u_0 \in C_0(\mathbf{H}_n)$ satisfying $u_0(\eta) \ge (1 + |\eta|_{\mathbf{H}_n})^{-\kappa}$
for all $\eta \in \mathbf{H}_n$, there exist $\varepsilon_0 > 0$ and $C > 0$ independent of
$\varepsilon$ such that
$$T_\varepsilon \le C \varepsilon^{-\left(\frac{2-\gamma}{p_1-1}-\frac{\kappa}{2}\right)^{-1}}$$
for all $\varepsilon \in (0, \varepsilon_0]$ (`FK22072025.tex`, lines 254–262). -/
theorem lifespan_decay_estimate_theorem {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ γ κ : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 2 * (2 - γ) / (p₁ - 1))
    (u₀ : C₀(HeisenbergGroupN n, ℝ))
    (hu₀_decay : ∀ η : HeisenbergGroupN n, (1 + koranyiNorm η) ^ (-κ) ≤ u₀ η) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      scaledLifespan hn hp₁ hp₂ γ u₀ ε ≤
        ENNReal.ofReal (C * ε ^ (-lifespanExpDecay γ p₁ κ)) := by
  have hp₁_sub : 0 < p₁ - 1 := sub_pos.mpr hp₁
  let ℓ := Nat.ceil ((p₁ + 1 - γ) / (p₁ - 1)) + 2
  let m := Nat.ceil (2 * p₁ / (p₁ - 1)) + 2
  obtain ⟨C₁, hC₁, hcap⟩ := nonlinear_capacity_inequality_nonlocal hn hp₁ hp₂ hγ₀ hγ₁
    (ℓ := ℓ) (m := m) (by omega) (by omega) (ceil_add_two_mul_le_lifespan hp₁_sub)
    (ceil_add_two_mul_le_lifespan hp₁_sub)
  let c_d : ℝ := (unitKoranyiBallVol n).toReal * (2 : ℝ) ^ (-κ)
  have hc_d : 0 < c_d := by
    have := ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne
    dsimp [c_d]; positivity
  let θ_d : ℝ := lifespanExpDecay γ p₁ κ
  have hθ_d : 0 < θ_d := lifespanExpDecay_pos hp₁ hκ₁
  let C_bd : ℝ := max ((2 * C₁ / c_d) ^ θ_d) 1
  have hC_bd : 0 < C_bd := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1, zero_lt_one, C_bd, hC_bd, fun {ε} hε₀ hε₁ ↦ ?_⟩
  have hε_nn : 0 ≤ C_bd * ε ^ (-θ_d) := by positivity
  refine scaledLifespan_le_of_forall hn hp₁ hp₂ hγ₁ hε_nn u₀ fun T hBT hu ↦ ?_
  obtain ⟨hT1, hpow⟩ := pow_inv_lt_of_max_mul_rpow_lt (by positivity) le_rfl hθ_d hε₀ hε₁ hBT
  have hT_pos : 0 < T := zero_lt_one.trans hT1
  have hR_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hu₀_nn : ∀ η : HeisenbergGroupN n, 0 ≤ u₀ η := fun η ↦
    (Real.rpow_nonneg (by linarith [koranyiNorm_nonneg η]) _).trans (hu₀_decay η)
  have hinit := scaled_initial_decay_integral_lower_bound hκ₀ (by omega : 1 ≤ m) hT1.le hε₀
    hu₀_decay
  have hineq := hcap hT_pos hR_pos (fun η ↦ mul_nonneg hε₀.le (hu₀_nn η)) hu
  have hu_nn := nonneg_of_isMildSolutionOn hn hp₁ hp₂ hγ₁ hT_pos
    (fun η ↦ mul_nonneg hε₀.le (hu₀_nn η)) hu
  have hβ_pos := ProbabilityTheory.beta_pos (sub_pos.mpr hγ₁) (by positivity : (0 : ℝ) < ℓ + 1)
  have hmem_nn : 0 ≤ (1 / 2) * ProbabilityTheory.beta (1 - γ) ((ℓ : ℝ) + 1) * T ^ (1 - γ) *
      ∫ s in (0 : ℝ)..T, ∫ η, (maximalMildSolution hn hp₁ hp₂ γ (ε • u₀) s η) ^ p₁ *
        (1 - s / T) ^ ((ℓ : ℝ) + 1 - γ) * rescaledKoranyiCutoff (Real.sqrt T) m η := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT_pos.le fun s hs ↦
      integral_nonneg fun η ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (hu_nn s hs η) _)
        (Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one hT_pos).mpr hs.2)) _))
        (rescaledKoranyiCutoff_nonneg _ _ _))
  rw [cap_rhs_nonlocal_sqrt hp₁ hT_pos] at hineq
  have hexp_split : (homDimNat n : ℝ) / 2 - κ / 2 =
      ((homDimNat n : ℝ) / 2 - (2 - γ) / (p₁ - 1)) + θ_d⁻¹ := by
    dsimp [θ_d]; rw [lifespanExpDecay_def, inv_inv]; ring
  have hpow_split : T ^ ((homDimNat n : ℝ) / 2 - κ / 2) =
      T ^ ((homDimNat n : ℝ) / 2 - (2 - γ) / (p₁ - 1)) * T ^ (θ_d⁻¹) := by
    rw [hexp_split, Real.rpow_add hT_pos]
  have hbd_mul : (c_d * ε * T ^ (θ_d⁻¹)) * T ^ ((homDimNat n : ℝ) / 2 - (2 - γ) / (p₁ - 1)) ≤
      (2 * C₁) * T ^ ((homDimNat n : ℝ) / 2 - (2 - γ) / (p₁ - 1)) := by
    have hle : c_d * ε * T ^ ((homDimNat n : ℝ) / 2 - κ / 2) ≤
        2 * C₁ * T ^ ((homDimNat n : ℝ) / 2 - (2 - γ) / (p₁ - 1)) := by dsimp [c_d]; linarith
    rw [hpow_split] at hle; linarith
  have hcd_le := le_of_mul_le_mul_right hbd_mul (Real.rpow_pos_of_pos hT_pos _)
  have hlt : 2 * C₁ < c_d * ε * T ^ (θ_d⁻¹) := by
    have := mul_lt_mul_of_pos_left hpow (mul_pos hc_d hε₀)
    exact this.trans_eq' (by field_simp [hc_d.ne', hε₀.ne'])
  linarith

end LifespanTheorems

end Papers.arxiv_2507_16411
