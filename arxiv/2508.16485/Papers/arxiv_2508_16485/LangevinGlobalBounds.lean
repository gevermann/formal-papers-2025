module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.LangevinStationary
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Stationary Global `L_{2p}` Bounds for Underdamped Langevin Dynamics

This module formalizes Appendix A's stationary global `L_{2p}` moment bounds for underdamped
Langevin dynamics (`thm:global_Lp_bounds_nabla_f`, `eq:nabla_f_bounds`, `thm:global_Lp_bounds_v`,
`eq:v_bounds`, and Section 3.2 `thm:global_Lp_bounds`) under standard Lean axioms.

* `global_lp_bounds_v` (`thm:global_Lp_bounds_v`): uses `hasLaw_uldVel_coord_gaussianReal` and
  `WienerIntegrals.general_multivariate_bound` to establish
  `‖v_t‖_{L_{2p}} ≤ [(2p - 1)!!]^{1/(2p)} √(u d)`.
* `global_lp_bounds_nabla_f` (`thm:global_Lp_bounds_nabla_f`): proves the 1D Dalalyan–Karagulyan
  integration-by-parts induction for `M₁`-Lipschitz gradient potentials via Steklov mollification,
  lifts to coordinate slices of `EuclideanSpace ℝ (Fin d)` via `volume_preserving_piFinSuccAbove`,
  combines coordinates with `pow_sum_le_card_mul_sum_pow`, and transports to `uldPos` via
  `hasLaw_uldPos_targetGibbsMeasure`.
* `global_lp_bounds` (`thm:global_Lp_bounds`): packages both `L_{2p}` bounds together, along with
  the `L₂`, `L₄`, and `L₆` specializations (`eq:nabla_f_bounds`, `eq:v_bounds`).

## Source correspondence

* `thm:global_Lp_bounds`, `thm:global_Lp_bounds_nabla_f` (`eq:nabla_f_bounds_theorem`,
  `eq:nabla_f_bounds`), and `thm:global_Lp_bounds_v` (`eq:momentum_bounds_theorem`, `eq:v_bounds`)
  in Section 3.2 and Appendix A of `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

/-! ### Global `L_{2p}` Bounds for Stationary Momentum (`thm:global_Lp_bounds_v`) -/

section VelocityBounds

/-- Stationary `L_{2p}` bound for momentum (`thm:global_Lp_bounds_v`,
`eq:momentum_bounds_theorem`):
`lpNorm (uldVel f γ u W x₀ v₀ t) (2 * p) P ≤ ((2 * p - 1)!!) ^ (1 / (2 * p)) * √(u * d)`. -/
theorem global_lp_bounds_v {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : 1 ≤ p) :
    lpNorm (uldVel f γ u W x₀ v₀ t) ((2 * p : ℕ) : ℝ≥0∞) P ≤
      ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) * Real.sqrt (u * d) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hlaw_vec := hasLaw_uldVel_gaussianVec ha1 ha2 hγ hu hW hz₀ hind ht
  let V' := hlaw_vec.aemeasurable.mk (uldVel f γ u W x₀ v₀ t)
  have hV'_meas : Measurable V' := hlaw_vec.aemeasurable.measurable_mk
  have hae : uldVel f γ u W x₀ v₀ t =ᵐ[P] V' := hlaw_vec.aemeasurable.ae_eq_mk
  let s : ℝ := Real.sqrt u
  have hs_sq : s ^ 2 = u := Real.sq_sqrt hu.le
  have hs_nn : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) = u.toNNReal := by
    apply NNReal.eq
    change s ^ 2 = _
    rw [hs_sq, Real.coe_toNNReal u hu.le]
  have hlaw_coord : ∀ i : Fin d,
      HasLaw (fun ω ↦ V' ω i) (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩) P := fun i ↦ by
    have h0 := hasLaw_uldVel_coord_gaussianReal ha1 ha2 hγ hu hW hz₀ hind ht i
    rw [hs_nn]
    exact h0.congr (hae.symm.mono fun ω hω ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hω)
  have hbd := general_multivariate_bound hV'_meas hlaw_coord hp
  have hlp : lpNorm (uldVel f γ u W x₀ v₀ t) ((2 * p : ℕ) : ℝ≥0∞) P =
      lpNorm V' ((2 * p : ℕ) : ℝ≥0∞) P := by
    simp only [lpNorm, eLpNorm_congr_ae hae]
  rw [hlp]
  simpa only [hs_sq] using hbd

/-- Stationary `L₂`, `L₄`, and `L₆` momentum bounds (`eq:v_bounds`). -/
theorem global_lp_bounds_v_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    lpNorm (uldVel f γ u W x₀ v₀ t) 2 P ≤ Real.sqrt (u * d) := by
  have h := global_lp_bounds_v ha1 ha2 hγ hu hW hz₀ hind ht (p := 1) le_rfl
  simpa [Nat.doubleFactorial] using h

theorem global_lp_bounds_v_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    lpNorm (uldVel f γ u W x₀ v₀ t) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d) := by
  have h := global_lp_bounds_v ha1 ha2 hγ hu hW hz₀ hind ht (p := 2) (by omega)
  have hdf : Nat.doubleFactorial 3 = 3 := by decide
  norm_num [hdf] at h ⊢
  exact h

theorem global_lp_bounds_v_six {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    lpNorm (uldVel f γ u W x₀ v₀ t) 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d) := by
  have h := global_lp_bounds_v ha1 ha2 hγ hu hW hz₀ hind ht (p := 3) (by omega)
  have hdf : Nat.doubleFactorial 5 = 15 := by decide
  norm_num [hdf] at h ⊢
  exact h

end VelocityBounds

/-! ### 1D Integration-by-Parts Induction via Steklov Mollification -/

section OneDimIBP

private lemma doubleFactorial_two_mul_succ (n : ℕ) :
    Nat.doubleFactorial (2 * (n + 1) - 1) = (2 * n + 1) * Nat.doubleFactorial (2 * n - 1) := by
  cases n with
  | zero => decide
  | succ k =>
      have h1 : 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 2 := by omega
      have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h1, h2, Nat.doubleFactorial_add_two]
      ring

private lemma abs_pow_mul_exp_neg_quad_bound {c : ℝ} (hc : 0 < c) (k : ℕ) (x : ℝ) :
    |x| ^ k * Real.exp (-(c * x ^ 2)) ≤
      ((k.factorial : ℝ) * Real.exp (1 / c)) * Real.exp (-|x|) := by
  have hpow : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| := by
    have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rwa [div_le_iff₀ hfac, mul_comm] at h1
  have hquad : -(c * x ^ 2) ≤ -(2 * |x|) + 1 / c := by
    have hsq : 0 ≤ c * (|x| - 1 / c) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hid : c * (|x| - 1 / c) ^ 2 = c * x ^ 2 - 2 * |x| + 1 / c := by
      rw [sub_sq, sq_abs]
      field_simp [hc.ne']
    linarith
  have hexp : Real.exp (-(c * x ^ 2)) ≤ Real.exp (1 / c) * Real.exp (-(2 * |x|)) := by
    calc Real.exp (-(c * x ^ 2)) ≤ Real.exp (1 / c + -(2 * |x|)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1 / c) * Real.exp (-(2 * |x|)) := Real.exp_add _ _
  calc |x| ^ k * Real.exp (-(c * x ^ 2))
      ≤ ((k.factorial : ℝ) * Real.exp |x|) * (Real.exp (1 / c) * Real.exp (-(2 * |x|))) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = ((k.factorial : ℝ) * Real.exp (1 / c)) * (Real.exp |x| * Real.exp (-(2 * |x|))) := by ring
    _ = ((k.factorial : ℝ) * Real.exp (1 / c)) * Real.exp (-|x|) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma integrable_linear_bound_mul_exp_neg_quad {A B c C₀ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (A + B * |x|) ^ k * Real.exp (C₀ - c * x ^ 2)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (A + B * |x|) ^ k * Real.exp (C₀ - c * x ^ 2)) volume :=
    ((((continuous_const.add (continuous_const.mul continuous_abs)).pow k).mul
      (Real.continuous_exp.comp
        (continuous_const.sub (continuous_const.mul (continuous_pow 2)))))).measurable
      |>.aestronglyMeasurable
  have hbase : Integrable (fun x : ℝ ↦ Real.exp (-(1 * ‖x‖))) volume :=
    TauCeti.integrable_exp_neg_mul_norm volume one_pos
  let K0 : ℝ := (2 * A) ^ k
  let K1 : ℝ := (2 * B) ^ k * ((k.factorial : ℝ) * Real.exp (1 / c))
  let K : ℝ := Real.exp C₀ * (K0 * Real.exp (1 / c) + K1)
  refine (hbase.const_mul K).mono' hmeas (.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ (A + B * |x|) ^ k * Real.exp (C₀ - c * x ^ 2) :=
    mul_nonneg (pow_nonneg (by positivity) k) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have hAB : (A + B * |x|) ^ k ≤ (2 * A) ^ k + (2 * B) ^ k * |x| ^ k := by
    have hmax : A + B * |x| ≤ 2 * max A (B * |x|) := by
      have h1 := le_max_left A (B * |x|)
      have h2 := le_max_right A (B * |x|)
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hmax k
    rcases le_total A (B * |x|) with hle | hge
    · rw [max_eq_right hle, mul_pow, mul_pow] at hpow
      calc (A + B * |x|) ^ k ≤ (2 : ℝ) ^ k * (B ^ k * |x| ^ k) := hpow
        _ = (2 * B) ^ k * |x| ^ k := by rw [mul_pow]; ring
        _ ≤ (2 * A) ^ k + (2 * B) ^ k * |x| ^ k := le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hge] at hpow
      exact hpow.trans (le_add_of_nonneg_right (by positivity))
  have h0 := abs_pow_mul_exp_neg_quad_bound hc 0 x
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one] at h0
  have hk := abs_pow_mul_exp_neg_quad_bound hc k x
  have hexp_eq : Real.exp (C₀ - c * x ^ 2) = Real.exp C₀ * Real.exp (-(c * x ^ 2)) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have h1 : (A + B * |x|) ^ k * Real.exp (-(c * x ^ 2)) ≤
      (K0 * Real.exp (1 / c) + K1) * Real.exp (-|x|) := by
    calc (A + B * |x|) ^ k * Real.exp (-(c * x ^ 2))
        ≤ ((2 * A) ^ k + (2 * B) ^ k * |x| ^ k) * Real.exp (-(c * x ^ 2)) :=
          mul_le_mul_of_nonneg_right hAB (Real.exp_pos _).le
      _ = (2 * A) ^ k * Real.exp (-(c * x ^ 2)) +
            (2 * B) ^ k * (|x| ^ k * Real.exp (-(c * x ^ 2))) := by ring
      _ ≤ (2 * A) ^ k * (Real.exp (1 / c) * Real.exp (-|x|)) +
            (2 * B) ^ k * (((k.factorial : ℝ) * Real.exp (1 / c)) * Real.exp (-|x|)) :=
          add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
            (mul_le_mul_of_nonneg_left hk (by positivity))
      _ = (K0 * Real.exp (1 / c) + K1) * Real.exp (-|x|) := by dsimp only [K0, K1]; ring
  calc (A + B * |x|) ^ k * Real.exp (C₀ - c * x ^ 2)
      = Real.exp C₀ * ((A + B * |x|) ^ k * Real.exp (-(c * x ^ 2))) := by rw [hexp_eq]; ring
    _ ≤ Real.exp C₀ * ((K0 * Real.exp (1 / c) + K1) * Real.exp (-|x|)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = K * Real.exp (-(1 * ‖x‖)) := by
        simp only [K, Real.norm_eq_abs, one_mul]; ring

private lemma tendsto_abs_pow_mul_exp_neg_quad_zero {A B c C₀ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun R : ℝ ↦ (A + B * |R|) ^ k * Real.exp (C₀ - c * R ^ 2)) atTop (𝓝 0) := by
  have hexp_inv : ∀ R : ℝ, 0 < R → Real.exp (-R) ≤ R⁻¹ := fun R hR ↦ by
    have h1 := Real.add_one_le_exp R
    have hle : R ≤ Real.exp R := by linarith
    calc Real.exp (-R) = (Real.exp R)⁻¹ := Real.exp_neg R
      _ ≤ R⁻¹ := (inv_le_inv₀ (Real.exp_pos R) hR).mpr hle
  let K0 : ℝ := (2 * A) ^ k
  let K1 : ℝ := (2 * B) ^ k * ((k.factorial : ℝ) * Real.exp (1 / c))
  let K : ℝ := Real.exp C₀ * (K0 * Real.exp (1 / c) + K1)
  have hK : 0 ≤ K := by positivity
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).const_mul K)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hAB : (A + B * |R|) ^ k ≤ (2 * A) ^ k + (2 * B) ^ k * |R| ^ k := by
    have hmax : A + B * |R| ≤ 2 * max A (B * |R|) := by
      have h1 := le_max_left A (B * |R|)
      have h2 := le_max_right A (B * |R|)
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hmax k
    rcases le_total A (B * |R|) with hle | hge
    · rw [max_eq_right hle, mul_pow, mul_pow] at hpow
      calc (A + B * |R|) ^ k ≤ (2 : ℝ) ^ k * (B ^ k * |R| ^ k) := hpow
        _ = (2 * B) ^ k * |R| ^ k := by rw [mul_pow]; ring
        _ ≤ (2 * A) ^ k + (2 * B) ^ k * |R| ^ k := le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hge] at hpow
      exact hpow.trans (le_add_of_nonneg_right (by positivity))
  have h0 := abs_pow_mul_exp_neg_quad_bound hc 0 R
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one] at h0
  have hk := abs_pow_mul_exp_neg_quad_bound hc k R
  have hexp_eq : Real.exp (C₀ - c * R ^ 2) = Real.exp C₀ * Real.exp (-(c * R ^ 2)) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hr_abs : Real.exp (-|R|) = Real.exp (-R) := by rw [abs_of_pos hR]
  have hbd_r : (A + B * |R|) ^ k * Real.exp (C₀ - c * R ^ 2) ≤ K * Real.exp (-R) := by
    calc (A + B * |R|) ^ k * Real.exp (C₀ - c * R ^ 2)
        = Real.exp C₀ * ((A + B * |R|) ^ k * Real.exp (-(c * R ^ 2))) := by
          rw [hexp_eq]; ring
      _ ≤ Real.exp C₀ * (((2 * A) ^ k + (2 * B) ^ k * |R| ^ k) * Real.exp (-(c * R ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hAB (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp C₀ * ((2 * A) ^ k * Real.exp (-(c * R ^ 2)) +
            (2 * B) ^ k * (|R| ^ k * Real.exp (-(c * R ^ 2)))) := by ring
      _ ≤ Real.exp C₀ * ((2 * A) ^ k * (Real.exp (1 / c) * Real.exp (-|R|)) +
            (2 * B) ^ k * (((k.factorial : ℝ) * Real.exp (1 / c)) * Real.exp (-|R|))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
              (mul_le_mul_of_nonneg_left hk (by positivity))) (Real.exp_pos _).le
      _ = K * Real.exp (-R) := by rw [hr_abs]; dsimp only [K, K0, K1]; ring
  exact hbd_r.trans (mul_le_mul_of_nonneg_left (hexp_inv R hR) hK)

/-- Smooth 1D integration-by-parts induction (`L777–839`) for `C²` potentials with `|ψ''| ≤ M₁`. -/
private lemma ibp_moment_bound_1d_smooth {ψ ψ' ψ'' : ℝ → ℝ} {M₁ c C₀ : ℝ}
    (hM₁ : 0 ≤ M₁) (hc : 0 < c)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hψ''_cont : Continuous ψ'')
    (hψ''_bd : ∀ x, |ψ'' x| ≤ M₁)
    (hψ_low : ∀ x, c * x ^ 2 - C₀ ≤ ψ x) :
    ∀ n : ℕ, Integrable (fun x : ℝ ↦ ψ' x ^ (2 * n) * Real.exp (-ψ x)) volume ∧
      ∫ x : ℝ, ψ' x ^ (2 * n) * Real.exp (-ψ x) ≤
        (Nat.doubleFactorial (2 * n - 1) : ℝ) * M₁ ^ n * ∫ x : ℝ, Real.exp (-ψ x) := by
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦ (hψ x).continuousAt
  have hψ'_cont : Continuous ψ' := continuous_iff_continuousAt.mpr fun x ↦ (hψ' x).continuousAt
  have hψ'_bd : ∀ x, |ψ' x| ≤ |ψ' 0| + M₁ * |x| := fun x ↦ by
    have hftc : ψ' x - ψ' 0 = ∫ t in (0 : ℝ)..x, ψ'' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hψ' t)
        (hψ''_cont.intervalIntegrable _ _)).symm
    have hnorm : ‖ψ' x - ψ' 0‖ ≤ M₁ * |x - 0| := by
      rw [hftc]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ ↦ by
        simpa [Real.norm_eq_abs] using hψ''_bd t)).trans_eq (by ring)
    rw [Real.norm_eq_abs, sub_zero] at hnorm
    linarith [abs_sub_abs_le_abs_sub (ψ' x) (ψ' 0)]
  have hint_fn : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ ψ' x ^ k * Real.exp (-ψ x)) volume := fun k ↦ by
    refine (integrable_linear_bound_mul_exp_neg_quad (A := |ψ' 0|) (C₀ := C₀)
      (abs_nonneg (ψ' 0)) hM₁ hc k).mono'
      (((hψ'_cont.pow k).mul (Real.continuous_exp.comp hψ_cont.neg)).measurable
        |>.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, Real.norm_eq_abs]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hψ'_bd x) k) ?_
      (Real.exp_pos _).le (by positivity)
    exact Real.exp_le_exp.mpr (by linarith [hψ_low x])
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · simpa only [mul_zero, pow_zero, one_mul] using hint_fn 0
      · have hdf : Nat.doubleFactorial (2 * 0 - 1) = 1 := by decide
        rw [hdf]
        norm_num
  | succ n ih =>
      have hint_succ : Integrable (fun x : ℝ ↦ ψ' x ^ (2 * (n + 1)) * Real.exp (-ψ x)) volume :=
        hint_fn (2 * (n + 1))
      have hint_rhs : Integrable
          (fun x : ℝ ↦ ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x)) volume := by
        refine ((hint_fn (2 * n)).const_mul M₁).mono'
          (((hψ''_cont.mul (hψ'_cont.pow (2 * n))).mul
            (Real.continuous_exp.comp hψ_cont.neg)).measurable.aestronglyMeasurable)
          (.of_forall fun x ↦ ?_)
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        calc |ψ'' x| * |ψ' x ^ (2 * n)| * Real.exp (-ψ x)
            ≤ M₁ * |ψ' x ^ (2 * n)| * Real.exp (-ψ x) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hψ''_bd x) (abs_nonneg _)) (Real.exp_pos _).le
          _ = M₁ * (ψ' x ^ (2 * n) * Real.exp (-ψ x)) := by
              have hnn : 0 ≤ ψ' x ^ (2 * n) := by rw [pow_mul]; positivity
              rw [abs_of_nonneg hnn]; ring
      let F : ℝ → ℝ := fun x ↦ -(ψ' x ^ (2 * n + 1) * Real.exp (-ψ x))
      have hF_deriv : ∀ x, HasDerivAt F (ψ' x ^ (2 * (n + 1)) * Real.exp (-ψ x) -
          (2 * (n : ℝ) + 1) * (ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x))) x := fun x ↦ by
        have h1 : HasDerivAt (fun y ↦ ψ' y ^ (2 * n + 1))
            (((2 * n + 1 : ℕ) : ℝ) * ψ' x ^ (2 * n) * ψ'' x) x := by
          simpa using (hψ' x).fun_pow (2 * n + 1)
        have h2 : HasDerivAt (fun y ↦ Real.exp (-ψ y)) (Real.exp (-ψ x) * (-ψ' x)) x :=
          (hψ x).neg.exp
        refine ((h1.mul h2).neg).congr_deriv ?_
        push_cast
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
        ring
      have hftc : ∀ R : ℝ,
          (∫ x in (-R)..R, ψ' x ^ (2 * (n + 1)) * Real.exp (-ψ x)) -
            (2 * (n : ℝ) + 1) * (∫ x in (-R)..R, ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x)) =
          F R - F (-R) := fun R ↦ by
        have hi1 : IntervalIntegrable (fun x ↦ ψ' x ^ (2 * (n + 1)) * Real.exp (-ψ x))
            volume (-R) R :=
          ((hψ'_cont.pow (2 * (n + 1))).mul
            (Real.continuous_exp.comp hψ_cont.neg)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun x ↦
            (2 * (n : ℝ) + 1) * (ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x))) volume (-R) R :=
          (continuous_const.mul ((hψ''_cont.mul (hψ'_cont.pow (2 * n))).mul
            (Real.continuous_exp.comp hψ_cont.neg))).intervalIntegrable _ _
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x) (hi1.sub hi2)
      have hF_tend : Tendsto (fun R : ℝ ↦ F R - F (-R)) atTop (𝓝 0) := by
        have hF_abs : ∀ x : ℝ, ‖F x‖ ≤
            (|ψ' 0| + M₁ * |x|) ^ (2 * n + 1) * Real.exp (C₀ - c * x ^ 2) := fun x ↦ by
          dsimp only [F]
          rw [norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow,
            Real.norm_eq_abs]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hψ'_bd x) _)
            (Real.exp_le_exp.mpr (by linarith [hψ_low x])) (Real.exp_pos _).le (by positivity)
        have h1 : Tendsto F atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          exact squeeze_zero (fun _ ↦ norm_nonneg _) hF_abs
            (tendsto_abs_pow_mul_exp_neg_quad_zero (abs_nonneg (ψ' 0)) hM₁ hc (2 * n + 1))
        have h2 : Tendsto (fun R ↦ F (-R)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          exact squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun R ↦ by simpa [abs_neg] using hF_abs (-R))
            (tendsto_abs_pow_mul_exp_neg_quad_zero (abs_nonneg (ψ' 0)) hM₁ hc (2 * n + 1))
        simpa using h1.sub h2
      have hL_tend : Tendsto
          (fun R : ℝ ↦ ∫ x in (-R)..R, ψ' x ^ (2 * (n + 1)) * Real.exp (-ψ x)) atTop
          (𝓝 (∫ x : ℝ, ψ' x ^ (2 * (n + 1)) * Real.exp (-ψ x))) :=
        intervalIntegral_tendsto_integral hint_succ tendsto_neg_atTop_atBot tendsto_id
      have hR_tend : Tendsto (fun R : ℝ ↦ (2 * (n : ℝ) + 1) *
            ∫ x in (-R)..R, ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x)) atTop
          (𝓝 ((2 * (n : ℝ) + 1) * ∫ x : ℝ, ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x))) :=
        (intervalIntegral_tendsto_integral hint_rhs
          tendsto_neg_atTop_atBot tendsto_id).const_mul _
      have heq_sub :
          (∫ x : ℝ, ψ' x ^ (2 * (n + 1)) * Real.exp (-ψ x)) -
            (2 * (n : ℝ) + 1) * ∫ x : ℝ, ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x) = 0 :=
        tendsto_nhds_unique ((funext hftc) ▸ (hL_tend.sub hR_tend)) hF_tend
      have heq : ∫ x : ℝ, ψ' x ^ (2 * (n + 1)) * Real.exp (-ψ x) =
          (2 * (n : ℝ) + 1) * ∫ x : ℝ, ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x) :=
        sub_eq_zero.mp heq_sub
      have hmono : ∫ x : ℝ, ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x) ≤
          M₁ * ∫ x : ℝ, ψ' x ^ (2 * n) * Real.exp (-ψ x) := by
        rw [← integral_const_mul]
        refine integral_mono hint_rhs (ih.1.const_mul M₁) fun x ↦ ?_
        have hnn : 0 ≤ ψ' x ^ (2 * n) * Real.exp (-ψ x) := by
          rw [pow_mul]; positivity
        have hbd_x : ψ'' x ≤ M₁ := (le_abs_self _).trans (hψ''_bd x)
        calc ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x)
            = ψ'' x * (ψ' x ^ (2 * n) * Real.exp (-ψ x)) := by ring
          _ ≤ M₁ * (ψ' x ^ (2 * n) * Real.exp (-ψ x)) := mul_le_mul_of_nonneg_right hbd_x hnn
      refine ⟨hint_succ, ?_⟩
      calc ∫ x : ℝ, ψ' x ^ (2 * (n + 1)) * Real.exp (-ψ x)
          = (2 * (n : ℝ) + 1) * ∫ x : ℝ, ψ'' x * ψ' x ^ (2 * n) * Real.exp (-ψ x) := heq
        _ ≤ (2 * (n : ℝ) + 1) * (M₁ * ∫ x : ℝ, ψ' x ^ (2 * n) * Real.exp (-ψ x)) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ (2 * (n : ℝ) + 1) * (M₁ * ((Nat.doubleFactorial (2 * n - 1) : ℝ) * M₁ ^ n *
              ∫ x : ℝ, Real.exp (-ψ x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih.2 hM₁) (by positivity)
        _ = (Nat.doubleFactorial (2 * (n + 1) - 1) : ℝ) * M₁ ^ (n + 1) *
              ∫ x : ℝ, Real.exp (-ψ x) := by
            rw [doubleFactorial_two_mul_succ n, pow_succ]
            push_cast
            ring

/-- 1D integration-by-parts moment bound (`thm:global_Lp_bounds_nabla_f`, `d = 1`) for
differentiable potentials with `M₁`-Lipschitz derivative and quadratic lower bound, proved via
Steklov mollification `ψ_δ(x) = δ⁻¹ ∫_x^{x+δ} φ(s) ds`. -/
private lemma ibp_moment_bound_1d {φ : ℝ → ℝ} {M₁ c C₀ : ℝ}
    (hM₁ : 0 ≤ M₁) (hc : 0 < c)
    (hφ : Differentiable ℝ φ)
    (hφ_lip : ∀ x y : ℝ, |deriv φ x - deriv φ y| ≤ M₁ * |x - y|)
    (hφ_low : ∀ x : ℝ, c * x ^ 2 - C₀ ≤ φ x) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (deriv φ x) ^ (2 * n) * Real.exp (-φ x)) volume ∧
      ∫ x : ℝ, (deriv φ x) ^ (2 * n) * Real.exp (-φ x) ≤
        (Nat.doubleFactorial (2 * n - 1) : ℝ) * M₁ ^ n * ∫ x : ℝ, Real.exp (-φ x) := by
  have hφ'_cont : Continuous (deriv φ) :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M₁ hM₁]
      exact hφ_lip x y).continuous
  have hφ'_bd : ∀ x, |deriv φ x| ≤ |deriv φ 0| + M₁ * |x| := fun x ↦ by
    have h1 := hφ_lip x 0
    rw [sub_zero] at h1
    linarith [abs_sub_abs_le_abs_sub (deriv φ x) (deriv φ 0)]
  have hint_fn : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ (deriv φ x) ^ k * Real.exp (-φ x)) volume := fun k ↦ by
    refine (integrable_linear_bound_mul_exp_neg_quad (A := |deriv φ 0|) (C₀ := C₀)
      (abs_nonneg _) hM₁ hc k).mono'
      (((hφ'_cont.pow k).mul
        (Real.continuous_exp.comp hφ.continuous.neg)).measurable.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hφ'_bd x) k)
      (Real.exp_le_exp.mpr (by linarith [hφ_low x])) (Real.exp_pos _).le (by positivity)
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-φ x)) volume := by
    simpa only [pow_zero, one_mul] using hint_fn 0
  let Φ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, φ t
  have hΦ : ∀ x, HasDerivAt Φ (φ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable 0 x)
      (hφ.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hφ.continuous.continuousAt
  let ψ : ℝ → ℝ → ℝ := fun δ x ↦ δ⁻¹ * (Φ (x + δ) - Φ x)
  let ψ' : ℝ → ℝ → ℝ := fun δ x ↦ δ⁻¹ * (φ (x + δ) - φ x)
  let ψ'' : ℝ → ℝ → ℝ := fun δ x ↦ δ⁻¹ * (deriv φ (x + δ) - deriv φ x)
  have hψ_deriv : ∀ δ x, HasDerivAt (ψ δ) (ψ' δ x) x := fun δ x ↦ by
    have ha : HasDerivAt (fun y ↦ Φ (y + δ)) (φ (x + δ)) x := by
      have hid : HasDerivAt (fun y : ℝ ↦ y + δ) 1 x := by
        simpa using (hasDerivAt_id x).add_const δ
      simpa [Function.comp_def, mul_one] using (hΦ (x + δ)).comp x hid
    exact ((ha.sub (hΦ x)).const_mul δ⁻¹)
  have hψ'_deriv : ∀ δ x, HasDerivAt (ψ' δ) (ψ'' δ x) x := fun δ x ↦ by
    have ha : HasDerivAt (fun y ↦ φ (y + δ)) (deriv φ (x + δ)) x := by
      have hid : HasDerivAt (fun y : ℝ ↦ y + δ) 1 x := by
        simpa using (hasDerivAt_id x).add_const δ
      simpa [Function.comp_def, mul_one] using (hφ (x + δ)).hasDerivAt.comp x hid
    exact ((ha.sub (hφ x).hasDerivAt).const_mul δ⁻¹)
  have hψ''_cont : ∀ δ, Continuous (ψ'' δ) := fun δ ↦
    continuous_const.mul ((hφ'_cont.comp (continuous_id.add continuous_const)).sub hφ'_cont)
  have hψ''_bd : ∀ {δ : ℝ}, 0 < δ → ∀ x, |ψ'' δ x| ≤ M₁ := fun {δ} hδ x ↦ by
    dsimp only [ψ'']
    rw [abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    have h1 := hφ_lip (x + δ) x
    rw [add_sub_cancel_left, abs_of_pos hδ] at h1
    calc δ⁻¹ * |deriv φ (x + δ) - deriv φ x| ≤ δ⁻¹ * (M₁ * δ) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hδ).le
      _ = M₁ := by field_simp [hδ.ne']
  have hψ_eq_int : ∀ δ x, Φ (x + δ) - Φ x = ∫ s in x..(x + δ), φ s := fun δ x ↦ by
    dsimp only [Φ]
    rw [← intervalIntegral.integral_interval_sub_left
      (hφ.continuous.intervalIntegrable 0 (x + δ)) (hφ.continuous.intervalIntegrable 0 x)]
  have hψ_low : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ x, (c / 2) * x ^ 2 - (C₀ + c) ≤ ψ δ x :=
    fun {δ} hδ hδ1 x ↦ by
      dsimp only [ψ]
      rw [hψ_eq_int, ← mul_le_mul_iff_right₀ hδ, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      have hconst : δ * ((c / 2) * x ^ 2 - (C₀ + c)) =
          ∫ _ in x..(x + δ), ((c / 2) * x ^ 2 - (C₀ + c)) := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (hφ.continuous.intervalIntegrable _ _)
        fun s hs ↦ ?_
      have hsq : x ^ 2 ≤ 2 * (s - x) ^ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (x - 2 * s)]
      have hsx : (s - x) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ s - x := by linarith [hs.1]
        have h2 : s - x ≤ 1 := by linarith [hs.2]
        nlinarith
      have hsc : (c / 2) * x ^ 2 - c ≤ c * s ^ 2 := by nlinarith
      linarith [hφ_low s]
  have hψ'_diff_bd : ∀ {δ : ℝ}, 0 < δ → ∀ x, |ψ' δ x - deriv φ x| ≤ M₁ * δ := fun {δ} hδ x ↦ by
    have hftc : φ (x + δ) - φ x = ∫ s in x..(x + δ), deriv φ s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hφ s).hasDerivAt)
        (hφ'_cont.intervalIntegrable _ _)).symm
    have hsub : ψ' δ x - deriv φ x = δ⁻¹ * ∫ s in x..(x + δ), (deriv φ s - deriv φ x) := by
      dsimp only [ψ']
      rw [hftc, intervalIntegral.integral_sub (hφ'_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
        add_sub_cancel_left, smul_eq_mul]
      field_simp [hδ.ne']
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    have hbd_int : ‖∫ s in x..(x + δ), (deriv φ s - deriv φ x)‖ ≤ (M₁ * δ) * |x + δ - x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le (by linarith : x ≤ x + δ)] at hs
      rw [Real.norm_eq_abs]
      refine (hφ_lip s x).trans (mul_le_mul_of_nonneg_left ?_ hM₁)
      rw [abs_of_nonneg (by linarith [hs.1.le])]
      linarith [hs.2]
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hδ] at hbd_int
    calc δ⁻¹ * |∫ s in x..(x + δ), (deriv φ s - deriv φ x)|
        ≤ δ⁻¹ * ((M₁ * δ) * δ) := mul_le_mul_of_nonneg_left hbd_int (inv_pos.mpr hδ).le
      _ = M₁ * δ := by field_simp [hδ.ne']
  have hψ_diff_bd : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ x,
      |ψ δ x - φ x| ≤ (|deriv φ 0| + M₁ * (|x| + 1)) * δ := fun {δ} hδ hδ1 x ↦ by
    have hsub : ψ δ x - φ x = δ⁻¹ * ∫ s in x..(x + δ), (φ s - φ x) := by
      dsimp only [ψ]
      rw [hψ_eq_int, intervalIntegral.integral_sub (hφ.continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
        add_sub_cancel_left, smul_eq_mul]
      field_simp [hδ.ne']
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    have hbd_int : ‖∫ s in x..(x + δ), (φ s - φ x)‖ ≤
        ((|deriv φ 0| + M₁ * (|x| + 1)) * δ) * |x + δ - x| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le (by linarith : x ≤ x + δ)] at hs
      have hftc : φ s - φ x = ∫ t in x..s, deriv φ t :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hφ t).hasDerivAt)
          (hφ'_cont.intervalIntegrable _ _)).symm
      rw [Real.norm_eq_abs, hftc]
      have hbd_t : ‖∫ t in x..s, deriv φ t‖ ≤ (|deriv φ 0| + M₁ * (|x| + 1)) * |s - x| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le hs.1.le] at ht
        rw [Real.norm_eq_abs]
        have htx : |t| ≤ |x| + 1 := by
          have ht1 : x ≤ t := ht.1.le
          have ht2 : t ≤ x + 1 := ht.2.trans (by linarith [hs.2])
          rw [abs_le]
          constructor <;> linarith [neg_abs_le x, le_abs_self x]
        exact (hφ'_bd t).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htx hM₁))
      have hsx_abs : |s - x| = s - x := abs_of_nonneg (by linarith [hs.1.le])
      rw [hsx_abs] at hbd_t
      exact hbd_t.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity))
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hδ] at hbd_int
    calc δ⁻¹ * |∫ s in x..(x + δ), (φ s - φ x)|
        ≤ δ⁻¹ * (((|deriv φ 0| + M₁ * (|x| + 1)) * δ) * δ) :=
          mul_le_mul_of_nonneg_left hbd_int (inv_pos.mpr hδ).le
      _ = (|deriv φ 0| + M₁ * (|x| + 1)) * δ := by field_simp [hδ.ne']
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos one_pos (by positivity)
  have hδ_le : ∀ k, δ k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_seq : ∀ k,
      ∫ x : ℝ, ψ' (δ k) x ^ (2 * n) * Real.exp (-ψ (δ k) x) ≤
        (Nat.doubleFactorial (2 * n - 1) : ℝ) * M₁ ^ n * ∫ x : ℝ, Real.exp (-ψ (δ k) x) :=
    fun k ↦ (ibp_moment_bound_1d_smooth hM₁ (half_pos hc)
      (hψ_deriv (δ k)) (hψ'_deriv (δ k)) (hψ''_cont (δ k))
      (hψ''_bd (hδ_pos k)) (hψ_low (hδ_pos k) (hδ_le k)) n).2
  have hψ_cont : ∀ k, Continuous (ψ (δ k)) := fun k ↦
    continuous_iff_continuousAt.mpr fun x ↦ (hψ_deriv (δ k) x).continuousAt
  have hψ'_cont : ∀ k, Continuous (ψ' (δ k)) := fun k ↦
    continuous_iff_continuousAt.mpr fun x ↦ (hψ'_deriv (δ k) x).continuousAt
  have h_tend_lhs : Tendsto
      (fun k ↦ ∫ x : ℝ, ψ' (δ k) x ^ (2 * n) * Real.exp (-ψ (δ k) x)) atTop
      (𝓝 (∫ x : ℝ, (deriv φ x) ^ (2 * n) * Real.exp (-φ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : ℝ ↦ ((|deriv φ 0| + M₁) + M₁ * |x|) ^ (2 * n) *
        Real.exp ((C₀ + c) - (c / 2) * x ^ 2))
      (fun k ↦ (((hψ'_cont k).pow (2 * n)).mul
        (Real.continuous_exp.comp (hψ_cont k).neg)).measurable.aestronglyMeasurable)
      (integrable_linear_bound_mul_exp_neg_quad (by positivity) hM₁ (half_pos hc) (2 * n))
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, Real.norm_eq_abs]
      have h1 : |ψ' (δ k) x| ≤ (|deriv φ 0| + M₁) + M₁ * |x| := by
        have hsub := hψ'_diff_bd (hδ_pos k) x
        have hle : M₁ * δ k ≤ M₁ := mul_le_of_le_one_right hM₁ (hδ_le k)
        linarith [abs_sub_abs_le_abs_sub (ψ' (δ k) x) (deriv φ x), hφ'_bd x]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 _)
        (Real.exp_le_exp.mpr (by linarith [hψ_low (hδ_pos k) (hδ_le k) x]))
        (Real.exp_pos _).le (by positivity)
    · have hp1 : Tendsto (fun k ↦ ψ' (δ k) x) atTop (𝓝 (deriv φ x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hψ'_diff_bd (hδ_pos k) x)
          (by simpa using hδ_tend.const_mul M₁)
      have hp2 : Tendsto (fun k ↦ ψ (δ k) x) atTop (𝓝 (φ x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ hψ_diff_bd (hδ_pos k) (hδ_le k) x) (by simpa using hδ_tend.const_mul _)
      exact (hp1.pow (2 * n)).mul ((Real.continuous_exp.tendsto _).comp hp2.neg)
  have h_tend_rhs : Tendsto (fun k ↦ ∫ x : ℝ, Real.exp (-ψ (δ k) x)) atTop
      (𝓝 (∫ x : ℝ, Real.exp (-φ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : ℝ ↦ ((|deriv φ 0| + M₁) + M₁ * |x|) ^ 0 *
        Real.exp ((C₀ + c) - (c / 2) * x ^ 2))
      (fun k ↦ (Real.continuous_exp.comp (hψ_cont k).neg).measurable.aestronglyMeasurable)
      (integrable_linear_bound_mul_exp_neg_quad (by positivity) hM₁ (half_pos hc) 0)
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [pow_zero, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith [hψ_low (hδ_pos k) (hδ_le k) x])
    · have hp2 : Tendsto (fun k ↦ ψ (δ k) x) atTop (𝓝 (φ x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ hψ_diff_bd (hδ_pos k) (hδ_le k) x) (by simpa using hδ_tend.const_mul _)
      exact (Real.continuous_exp.tendsto _).comp hp2.neg
  refine ⟨hint_fn (2 * n), le_of_tendsto_of_tendsto h_tend_lhs (h_tend_rhs.const_mul _)
    (.of_forall h_seq)⟩

end OneDimIBP

/-! ### Coordinate-Slice Lift and Stationary `∇f(x_t)` Bounds (`thm:global_Lp_bounds_nabla_f`) -/

section GradientBounds

private lemma hasDerivAt_insertNth_line {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 (i.insertNth s y) : EuclideanSpace ℝ (Fin (n + 1))))
      (EuclideanSpace.single i (1 : ℝ)) t := by
  have heq' : (fun s : ℝ ↦ (WithLp.toLp 2 (i.insertNth s y) : EuclideanSpace ℝ (Fin (n + 1)))) =
      fun s : ℝ ↦ (WithLp.toLp 2 (i.insertNth t y) : EuclideanSpace ℝ (Fin (n + 1))) +
        (s - t) • EuclideanSpace.single i (1 : ℝ) := by
    ext s j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rcases eq_or_ne j i with rfl | hji
    · simp [Fin.insertNth_apply_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [Fin.insertNth_apply_succAbove]
  rw [heq']
  simpa using (((hasDerivAt_id t).sub_const t).smul_const
    (EuclideanSpace.single i (1 : ℝ))).const_add
    (WithLp.toLp 2 (i.insertNth t y) : EuclideanSpace ℝ (Fin (n + 1)))

/-- Stationary `L_{2p}` coordinate bound for `gradient f` against `targetGibbsMeasure f`. -/
private theorem coord_moment_targetGibbsMeasure {d : ℕ} {m M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (p : ℕ) (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), (gradient f x i) ^ (2 * p) ∂(targetGibbsMeasure f) ≤
      (Nat.doubleFactorial (2 * p - 1) : ℝ) * M₁ ^ p := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
      have : IsProbabilityMeasure (targetGibbsMeasure f) :=
        ha1.isProbabilityMeasure_targetGibbsMeasure
      have hgrad_cont : Continuous (gradient f) :=
        (LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M₁ ha2.nonneg]
          exact ha2.lipschitz x y).continuous
      have hgrad_mem : MemLp (gradient f) ((2 * p : ℕ) : ℝ≥0∞) (targetGibbsMeasure f) :=
        ha1.memLp_gradient_targetGibbsMeasure ha2 (ENNReal.natCast_ne_top _)
      have hint_lhs_euc : Integrable
          (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (gradient f x i) ^ (2 * p) * Real.exp (-f x)) volume := by
        have hint_p : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
            ‖gradient f x‖ ^ (2 * p)) (targetGibbsMeasure f) := by
          rcases eq_or_ne p 0 with rfl | hp0
          · simp
          · exact hgrad_mem.integrable_norm_pow (by omega)
        have hint_comp : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (gradient f x i) ^ (2 * p)) (targetGibbsMeasure f) := by
          refine hint_p.mono'
            ((((PiLp.continuous_apply 2 _ i).comp hgrad_cont).pow (2 * p)).measurable
              |>.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) _
        rw [ha1.targetGibbsMeasure_eq_withDensity] at hint_comp
        have hρ_m : AEMeasurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (targetGibbsZ f)⁻¹ * Real.exp (-f x)) volume :=
          (measurable_const.mul
            (Real.continuous_exp.comp ha1.differentiable.continuous.neg).measurable).aemeasurable
        have hρ_nn : 0 ≤ᵐ[volume] fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (targetGibbsZ f)⁻¹ * Real.exp (-f x) :=
          .of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr ha1.targetGibbsZ_pos.le) (Real.exp_pos _).le
        rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_m hρ_nn] at hint_comp
        have heq : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
            (gradient f x i) ^ (2 * p) * Real.exp (-f x)) =
            fun x ↦ targetGibbsZ f * (((targetGibbsZ f)⁻¹ * Real.exp (-f x)) •
              ((gradient f x i) ^ (2 * p))) := by
          ext x
          simp only [smul_eq_mul]
          field_simp [ha1.targetGibbsZ_pos.ne']
        rw [heq]
        exact hint_comp.const_mul _
      let e₁ : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (Fin (n + 1) → ℝ) :=
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
      let e₂ : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) := e₁.trans e₂
      have he₁ : MeasurePreserving e₁ volume volume :=
        EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (n + 1))
      have he₂ : MeasurePreserving e₂ volume volume :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      have he : MeasurePreserving e volume volume := he₂.comp he₁
      have he_symm_apply : ∀ q : ℝ × (Fin n → ℝ),
          e.symm q = WithLp.toLp 2 (i.insertNth q.1 q.2) := fun q ↦ rfl
      have h_slice_int : ∀ (G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          Integrable G volume →
          ∫ x : EuclideanSpace ℝ (Fin (n + 1)), G x ∂volume =
            ∫ y : Fin n → ℝ, ∫ t : ℝ, G (WithLp.toLp 2 (i.insertNth t y)) ∂volume ∂volume :=
        fun G hG ↦ by
          have hG' : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ G (e.symm q))
              ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
            rw [← MeasureTheory.Measure.volume_eq_prod ℝ (Fin n → ℝ)]
            exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG
          rw [← (he.symm).integral_comp' G]
          simpa only [MeasureTheory.Measure.volume_eq_prod, he_symm_apply] using
            MeasureTheory.integral_prod_symm (fun q : ℝ × (Fin n → ℝ) ↦ G (e.symm q)) hG'
      have h_slice_prod_int : ∀ (G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
          Integrable G volume →
          Integrable (fun y : Fin n → ℝ ↦
            ∫ t : ℝ, G (WithLp.toLp 2 (i.insertNth t y)) ∂volume) volume :=
        fun G hG ↦ by
          have hG' : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ G (e.symm q))
              ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
            rw [← MeasureTheory.Measure.volume_eq_prod ℝ (Fin n → ℝ)]
            exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG
          simpa only [he_symm_apply] using hG'.integral_prod_right
      have h_1d : ∀ y : Fin n → ℝ,
          ∫ t : ℝ, (gradient f (WithLp.toLp 2 (i.insertNth t y)) i) ^ (2 * p) *
              Real.exp (-f (WithLp.toLp 2 (i.insertNth t y))) ≤
            (Nat.doubleFactorial (2 * p - 1) : ℝ) * M₁ ^ p *
              ∫ t : ℝ, Real.exp (-f (WithLp.toLp 2 (i.insertNth t y))) := fun y ↦ by
        let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ WithLp.toLp 2 (i.insertNth t y)
        let φ : ℝ → ℝ := fun t ↦ f (γ t)
        have hγ_deriv : ∀ t, HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) t :=
          hasDerivAt_insertNth_line i y
        have hφ_deriv : ∀ t, HasDerivAt φ (gradient f (γ t) i) t := fun t ↦ by
          have hf := hasGradientAt_iff_hasFDerivAt.mp (ha1.differentiable (γ t)).hasGradientAt
          have hc := hf.comp_hasDerivAt t (hγ_deriv t)
          simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply,
            EuclideanSpace.inner_single_right, conj_trivial, one_mul] using hc
        have hderiv_eq : deriv φ = fun t ↦ gradient f (γ t) i :=
          funext fun t ↦ (hφ_deriv t).deriv
        have hγ_norm : ∀ t₁ t₂ : ℝ, ‖γ t₁ - γ t₂‖ = |t₁ - t₂| := fun t₁ t₂ ↦ by
          have hsub : γ t₁ - γ t₂ = (t₁ - t₂) • EuclideanSpace.single i (1 : ℝ) := by
            ext j
            simp only [γ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
            rcases eq_or_ne j i with rfl | hji
            · simp [Fin.insertNth_apply_same]
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
              simp [Fin.insertNth_apply_succAbove]
          rw [hsub, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        have hφ_lip : ∀ t₁ t₂ : ℝ, |deriv φ t₁ - deriv φ t₂| ≤ M₁ * |t₁ - t₂| := fun t₁ t₂ ↦ by
          rw [hderiv_eq]
          calc |gradient f (γ t₁) i - gradient f (γ t₂) i|
              ≤ ‖gradient f (γ t₁) - gradient f (γ t₂)‖ :=
                PiLp.norm_apply_le (gradient f (γ t₁) - gradient f (γ t₂)) i
            _ ≤ M₁ * ‖γ t₁ - γ t₂‖ := ha2.lipschitz _ _
            _ = M₁ * |t₁ - t₂| := by rw [hγ_norm]
        let C₀ : ℝ := ‖gradient f 0‖ ^ 2 / m - f 0
        have hφ_low : ∀ t : ℝ, (m / 4) * t ^ 2 - C₀ ≤ φ t := fun t ↦ by
          have hlow := ha1.quadratic_lower_bound (γ t)
          have hcoord : t ^ 2 ≤ ‖γ t‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            have hmem : i ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ i
            have hle := Finset.single_le_sum (s := Finset.univ)
              (f := fun j : Fin (n + 1) ↦ (γ t j) ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
            simpa [γ, Fin.insertNth_apply_same] using hle
          have hm_le : (m / 4) * t ^ 2 ≤ (m / 4) * ‖γ t‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hcoord (by linarith [ha1.pos])
          exact (sub_le_sub_right hm_le C₀).trans hlow
        have hibp := (ibp_moment_bound_1d ha2.nonneg (by linarith [ha1.pos])
          (fun t ↦ (hφ_deriv t).differentiableAt) hφ_lip hφ_low p).2
        simpa only [hderiv_eq] using hibp
      have h_euc_ineq :
          ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
              (gradient f x i) ^ (2 * p) * Real.exp (-f x) ≤
            (Nat.doubleFactorial (2 * p - 1) : ℝ) * M₁ ^ p * targetGibbsZ f := by
        rw [h_slice_int _ hint_lhs_euc, targetGibbsZ_def, h_slice_int _ ha1.integrable_exp_neg,
          ← integral_const_mul]
        exact integral_mono (h_slice_prod_int _ hint_lhs_euc)
          ((h_slice_prod_int _ ha1.integrable_exp_neg).const_mul _) h_1d
      rw [ha1.targetGibbsMeasure_eq_withDensity]
      have hρ_m : AEMeasurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (targetGibbsZ f)⁻¹ * Real.exp (-f x)) volume :=
        (measurable_const.mul
          (Real.continuous_exp.comp ha1.differentiable.continuous.neg).measurable).aemeasurable
      have hρ_nn : 0 ≤ᵐ[volume] fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (targetGibbsZ f)⁻¹ * Real.exp (-f x) :=
        .of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr ha1.targetGibbsZ_pos.le) (Real.exp_pos _).le
      rw [TauCeti.Probability.integral_withDensity_ofReal hρ_m hρ_nn]
      have heq : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ((targetGibbsZ f)⁻¹ * Real.exp (-f x)) • ((gradient f x i) ^ (2 * p))) =
          fun x ↦ (targetGibbsZ f)⁻¹ * ((gradient f x i) ^ (2 * p) * Real.exp (-f x)) := by
        ext x; simp only [smul_eq_mul]; ring
      rw [heq, integral_const_mul, inv_mul_le_iff₀ ha1.targetGibbsZ_pos]
      simpa only [mul_comm (targetGibbsZ f)] using h_euc_ineq

/-- Target Gibbs `L_{2p}` gradient bound:
`lpNorm (gradient f) (2 * p) (targetGibbsMeasure f) ≤ [(2p - 1)!!]^{1/(2p)} √(M₁ d)`. -/
theorem targetGibbsMeasure_lpNorm_gradient_le {d : ℕ} {m M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {p : ℕ} (hp : 1 ≤ p) :
    lpNorm (gradient f) ((2 * p : ℕ) : ℝ≥0∞) (targetGibbsMeasure f) ≤
      ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) * Real.sqrt (M₁ * d) := by
  have : IsProbabilityMeasure (targetGibbsMeasure f) := ha1.isProbabilityMeasure_targetGibbsMeasure
  have hgrad_cont : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M₁ ha2.nonneg]
      exact ha2.lipschitz x y).continuous
  have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  have h2p_coe : ((2 * p : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (p : ℝ)) := by norm_cast
  rw [h2p_coe, lpNorm_eq_integral_rpow h2p_pos hgrad_cont.measurable.aestronglyMeasurable]
  rcases eq_or_ne d 0 with rfl | hd0
  · have hzero : ∀ x : EuclideanSpace ℝ (Fin 0), gradient f x = 0 :=
      fun x ↦ Subsingleton.elim _ _
    simp only [hzero, norm_zero, Real.zero_rpow h2p_pos.ne', integral_zero]
    rw [Real.zero_rpow (by positivity)]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _)
  · have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖gradient f x‖ ^ (2 * (p : ℝ)) ≤
          (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (gradient f x i) ^ (2 * p) :=
      fun x ↦ by
        have hnat : ‖gradient f x‖ ^ (2 * (p : ℝ)) = ‖gradient f x‖ ^ (2 * p) := by norm_cast
        rw [hnat, pow_mul, EuclideanSpace.real_norm_sq_eq]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
        have hpow := pow_sum_le_card_mul_sum_pow
          (s := Finset.univ) (f := fun i : Fin d ↦ (gradient f x i) ^ 2) (fun _ _ ↦ sq_nonneg _) k
        simp only [Finset.card_univ, Fintype.card_fin] at hpow
        refine hpow.trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← pow_mul, mul_comm 2 (k + 1)]
    have hmem := ha1.memLp_gradient_targetGibbsMeasure ha2 (ENNReal.natCast_ne_top (2 * p))
    have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖gradient f x‖ ^ (2 * (p : ℝ))) (targetGibbsMeasure f) := by
      have hm := hmem.integrable_norm_pow'
      refine hm.congr (.of_forall fun x ↦ ?_)
      norm_cast
    have hint_coord : ∀ i : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (gradient f x i) ^ (2 * p)) (targetGibbsMeasure f) := fun i ↦ by
      have hm := (hmem.integrable_norm_pow (by omega : 2 * p ≠ 0))
      refine hm.mono' ((((PiLp.continuous_apply 2 _ i).comp hgrad_cont).pow (2 * p)).measurable
        |>.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) _
    have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (gradient f x i) ^ (2 * p)) (targetGibbsMeasure f) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).const_mul _
    have hmoment : ∫ x : EuclideanSpace ℝ (Fin d), ‖gradient f x‖ ^ (2 * (p : ℝ))
          ∂(targetGibbsMeasure f) ≤
        (Nat.doubleFactorial (2 * p - 1) : ℝ) * (M₁ * d) ^ p := by
      calc ∫ x, ‖gradient f x‖ ^ (2 * (p : ℝ)) ∂(targetGibbsMeasure f)
          ≤ ∫ x, (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (gradient f x i) ^ (2 * p)
              ∂(targetGibbsMeasure f) := integral_mono hint_lhs hint_rhs hpt
        _ = (d : ℝ) ^ (p - 1) * ∑ i : Fin d,
              ∫ x, (gradient f x i) ^ (2 * p) ∂(targetGibbsMeasure f) := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
        _ ≤ (d : ℝ) ^ (p - 1) * ∑ _i : Fin d,
              ((Nat.doubleFactorial (2 * p - 1) : ℝ) * M₁ ^ p) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ coord_moment_targetGibbsMeasure ha1 ha2 p i)
              (by positivity)
        _ = (Nat.doubleFactorial (2 * p - 1) : ℝ) * (M₁ ^ p * ((d : ℝ) ^ (p - 1) * d)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = (Nat.doubleFactorial (2 * p - 1) : ℝ) * (M₁ * d) ^ p := by
            congr 1; rw [mul_pow, ← pow_succ (d : ℝ) (p - 1), Nat.sub_add_cancel hp]
    have hrpow : (∫ x, ‖gradient f x‖ ^ (2 * (p : ℝ)) ∂(targetGibbsMeasure f)) ^
          (1 / (2 * (p : ℝ))) ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ) * (M₁ * d) ^ p) ^ (1 / (2 * (p : ℝ))) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hmoment (by positivity)
    refine hrpow.trans_eq ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg ha2.nonneg (Nat.cast_nonneg _)) _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg ha2.nonneg (Nat.cast_nonneg _)),
      Real.sqrt_eq_rpow]
    congr 1
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

/-- Stationary `L_{2p}` bound for `∇f(x_t)` (`thm:global_Lp_bounds_nabla_f`,
`eq:nabla_f_bounds_theorem`):
`lpNorm (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ t ω)) (2 * p) P ≤
  ((2 * p - 1)!!) ^ (1 / (2 * p)) * √(M₁ * d)`. -/
theorem global_lp_bounds_nabla_f {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : 1 ≤ p) :
    lpNorm (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ t ω)) ((2 * p : ℕ) : ℝ≥0∞) P ≤
      ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) * Real.sqrt (M₁ * d) := by
  have hlaw_pos := hasLaw_uldPos_targetGibbsMeasure ha1 ha2 hγ hu hW hz₀ hind ht
  have hgrad_cont : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M₁ ha2.nonneg]
      exact ha2.lipschitz x y).continuous
  have hcomp :
      HasLaw (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ t ω))
        ((targetGibbsMeasure f).map (gradient f)) P :=
    ⟨(hgrad_cont.measurable.aemeasurable.comp_aemeasurable hlaw_pos.aemeasurable), by
      change Measure.map ((gradient f) ∘ uldPos f γ u W x₀ v₀ t) P = _
      rw [← AEMeasurable.map_map_of_aemeasurable hgrad_cont.measurable.aemeasurable
        hlaw_pos.aemeasurable, hlaw_pos.map_eq]⟩
  have hlp : lpNorm (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ t ω)) ((2 * p : ℕ) : ℝ≥0∞) P =
      lpNorm (gradient f) ((2 * p : ℕ) : ℝ≥0∞) (targetGibbsMeasure f) := by
    simp only [lpNorm]
    congr 1
    calc eLpNorm (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ t ω)) ((2 * p : ℕ) : ℝ≥0∞) P
        = eLpNorm id ((2 * p : ℕ) : ℝ≥0∞)
            (P.map (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ t ω))) :=
          (eLpNorm_map_measure aestronglyMeasurable_id
            (hgrad_cont.measurable.aemeasurable.comp_aemeasurable
              hlaw_pos.aemeasurable)).symm
      _ = eLpNorm id ((2 * p : ℕ) : ℝ≥0∞) ((targetGibbsMeasure f).map (gradient f)) := by
          rw [hcomp.map_eq]
      _ = eLpNorm (gradient f) ((2 * p : ℕ) : ℝ≥0∞) (targetGibbsMeasure f) :=
          eLpNorm_map_measure aestronglyMeasurable_id hgrad_cont.measurable.aemeasurable
  rw [hlp]
  exact targetGibbsMeasure_lpNorm_gradient_le ha1 ha2 hp

/-- Stationary `L₂`, `L₄`, and `L₆` gradient bounds (`eq:nabla_f_bounds`). -/
theorem global_lp_bounds_nabla_f_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    lpNorm (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ t ω)) 2 P ≤ Real.sqrt (M₁ * d) := by
  have h := global_lp_bounds_nabla_f ha1 ha2 hγ hu hW hz₀ hind ht (p := 1) le_rfl
  simpa [Nat.doubleFactorial] using h

theorem global_lp_bounds_nabla_f_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    lpNorm (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ t ω)) 4 P ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d) := by
  have h := global_lp_bounds_nabla_f ha1 ha2 hγ hu hW hz₀ hind ht (p := 2) (by omega)
  have hdf : Nat.doubleFactorial 3 = 3 := by decide
  norm_num [hdf] at h ⊢
  exact h

theorem global_lp_bounds_nabla_f_six {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) :
    lpNorm (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ t ω)) 6 P ≤
      (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (M₁ * d) := by
  have h := global_lp_bounds_nabla_f ha1 ha2 hγ hu hW hz₀ hind ht (p := 3) (by omega)
  have hdf : Nat.doubleFactorial 5 = 15 := by decide
  norm_num [hdf] at h ⊢
  exact h

/-- Combined stationary global `L_{2p}` bounds for ULD (`thm:global_Lp_bounds`, Section 3.2):
both `‖v_t‖_{L_{2p}}` and `‖∇f(x_t)‖_{L_{2p}}` for all `p ≥ 1`. -/
theorem global_lp_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : 1 ≤ p) :
    lpNorm (uldVel f γ u W x₀ v₀ t) ((2 * p : ℕ) : ℝ≥0∞) P ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) * Real.sqrt (u * d) ∧
      lpNorm (fun ω ↦ gradient f (uldPos f γ u W x₀ v₀ t ω)) ((2 * p : ℕ) : ℝ≥0∞) P ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) * Real.sqrt (M₁ * d) :=
  ⟨global_lp_bounds_v ha1 ha2 hγ hu hW hz₀ hind ht hp,
    global_lp_bounds_nabla_f ha1 ha2 hγ hu hW hz₀ hind ht hp⟩

/-- `SolvesULD` form of `thm:global_Lp_bounds`. -/
theorem SolvesULD.global_lp_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t : ℝ} (ht : t ∈ Icc 0 T) {p : ℕ} (hp : 1 ≤ p) :
    lpNorm (v t) ((2 * p : ℕ) : ℝ≥0∞) P ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) * Real.sqrt (u * d) ∧
      lpNorm (fun ω ↦ gradient f (x t ω)) ((2 * p : ℕ) : ℝ≥0∞) P ≤
        ((Nat.doubleFactorial (2 * p - 1) : ℝ) ^ (1 / (2 * (p : ℝ)))) * Real.sqrt (M₁ * d) := by
  have hsol_flow := solvesULD_uldPos_uldVel T ha2 γ u hW.continuous_path x₀ v₀
  have heq : ∀ ω, x t ω = uldPos f γ u W x₀ v₀ t ω ∧ v t ω = uldVel f γ u W x₀ v₀ t ω :=
    fun ω ↦ let h := eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω; ⟨h.1 ht, h.2 ht⟩
  have hvt : v t = uldVel f γ u W x₀ v₀ t := funext fun ω ↦ (heq ω).2
  have hxt : x t = uldPos f γ u W x₀ v₀ t := funext fun ω ↦ (heq ω).1
  rw [hvt, hxt]
  exact Papers.arxiv_2508_16485.global_lp_bounds ha1 ha2 hγ hu hW hz₀ hind ht.1 hp

end GradientBounds

end Papers.arxiv_2508_16485

end
