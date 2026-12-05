module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Yousuf Baker, Bolun Xu, "Online
   Convex Optimization for Coordinated Long-Term and Short-Term Isolated Microgrid Dispatch",
   arXiv:2507.02636 (v2), https://arxiv.org/abs/2507.02636, DOI:
   https://doi.org/10.1016/j.apenergy.2026.127725. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02636.Regret

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overall Regret Bounds, Rescaled Schedule Bounds, and Non-Vacuity Witnesses

Formalization of the combined overall dynamic regret bound (`\eqref{overall_regret}`,
`OCO.tex:735–737`), stepsize-rescaled overall and scheduled dynamic regret bounds, and positive
joint non-vacuity witnesses for Theorem 1 (`\label{tm}`, `OCO.tex:294, 315–332`) of Ning Qi,
Yousuf Baker, and Bolun Xu, *"Online Convex Optimization for Coordinated Long-Term and Short-Term
Isolated Microgrid Dispatch"* (`arXiv:2507.02636v2`), using standard Lean axioms.

## Main Results

1. **Un-substituted overall regret (`\eqref{overall_regret}`)**: `theorem1_overall_regret_bound`,
   `theorem1_overall_regret_bound_rescaled`, and `theorem1_all_params_nonvacuity_witness`.
2. **Rescaled schedule bound and joint recovery witness**:
   `theorem1_rescaled_schedule_dynamic_regret` and `theorem1_rescaled_joint_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2507_02636

open Filter
open scoped BigOperators Topology

/-! ### Private Algebraic, Asymptotic, and Witness Helpers -/

private theorem one_div_sub_one_sq_le_four_div_sq {M : ℕ} (hM : 2 ≤ M) :
    1 / ((M : ℝ) - 1) ^ 2 ≤ 4 / (M : ℝ) ^ 2 := by
  have hM_ge : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hsq : ((M : ℝ) / 2) ^ 2 ≤ ((M : ℝ) - 1) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hinv := one_div_le_one_div_of_le (sq_pos_of_pos (by linarith : (0 : ℝ) < M / 2)) hsq
  have heq : 1 / ((M : ℝ) / 2) ^ 2 = 4 / (M : ℝ) ^ 2 := by field_simp [hM_pos.ne']; ring
  linarith

private theorem errCurve_abs_le {M : ℕ} (hM : 2 ≤ M) :
    let fCurve : ℝ → ℝ := fun t ↦ t ^ 2
    let err : ℝ := fCurve (1 / 2) - (IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 2)
      (M - 1) (Nat.sub_pos_of_lt hM)).piecewiseLinear fCurve (1 / 2)
    |err| ≤ 1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2 := by
  intro fCurve _
  have hf_cont : ContinuousOn fCurve (Set.Icc 0 2) := by dsimp only [fCurve]; fun_prop
  have hf' : ∀ x ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt fCurve (2 * x) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * x + x * 1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    rw [show (fun t : ℝ ↦ t * t) = fCurve from funext fun t ↦ (sq t).symm] at hmul
    convert hmul using 1; ring
  have hsec := approxError_per_period_le_of_c2_secant (by norm_num : (0 : ℝ) ≤ 2) hM hf_cont hf'
    (fun x _ ↦ by simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2)
    (fun _ _ ↦ by norm_num : ∀ x ∈ Set.Ioo (0 : ℝ) 2, |(2 : ℝ)| ≤ 2)
    (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_sub : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hM1 : 0 < ((M : ℝ) - 1) ^ 2 := by positivity
  have hcalc : (2 / 8 : ℝ) * ((2 - 0 : ℝ) / ((M : ℝ) - 1)) ^ 2 = 1 / ((M : ℝ) - 1) ^ 2 := by
    field_simp [hM_sub.ne']; ring
  exact hsec.trans (hcalc ▸ div_le_div_of_nonneg_right (by norm_num) hM1.le)

private theorem theorem1_overall_regret_core
    {cLDES Z pMin pMax B Λf Λh CApprox μ₂ Λ νsq RK π₀ ι : ℝ}
    (hcLDES : 0 ≤ cLDES) (hZ : 0 ≤ Z) (hB : 0 ≤ B)
    (hΛf : 0 ≤ Λf) (hΛh : 0 ≤ Λh) (hCApprox : 0 ≤ CApprox)
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀) (hι : 0 < ι)
    {E : Type*} [NormedAddCommGroup E] {M T : ℕ} (hM : 2 ≤ M) {θ S ocoBound : ℝ}
    (hθ : 0 < θ) (hS : 0 < S) (fOED fReform fTED : ℕ → E → ℝ) (h : E → ℝ)
    (hRef hTilde : ℕ → ℝ) (xAgg zDag zStar : ℕ → E)
    (hTED : ∀ t < T, ∀ u : E, fTED t u = fReform t u + θ * (h u - hRef t) ^ 2)
    (hOco : ocoRegret fTED xAgg zDag T ≤ ocoBound)
    (hErrZ : ∀ t < T, |fOED t (xAgg t) - fReform t (xAgg t)| ≤
      cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2)
    (hErrStar : ∀ t < T, |fOED t (zStar t) - fReform t (zStar t)| ≤
      cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2)
    (hTrack : ∀ t < T, |h (zDag t) - hRef t| ≤ B / (2 * θ))
    (hLf : ∀ t < T, fReform t (zDag t) - fReform t (zStar t) ≤ Λf * ‖zDag t - zStar t‖)
    (hLh : ∀ t < T, ‖zDag t - zStar t‖ ≤ Λh * |h (zDag t) - h (zStar t)|)
    (hKern : ∀ t < T, |hRef t - hTilde t| ≤ Real.sqrt (ProbabilityTheory.kernelRegressionMSE
      μ₂ Λ νsq RK π₀ S ι (ProbabilityTheory.optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι)))
    (hHull : ∀ t < T, |hTilde t - h (zStar t)| ≤ CApprox / ((M : ℝ) - 1) ^ 2) :
    let cRmse := Real.sqrt (((ι + 4) / (4 * ι)) * μ₂ ^ 2 * Λ ^ 2 *
      (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ (4 / (4 + ι)))
    dynamicRegret fOED xAgg zStar T ≤
      ocoBound + max 1 (Λf * Λh * cRmse) * ((T : ℝ) / S ^ (2 / (4 + ι))) +
        max 1 (B ^ 2 / 4 + Λf * Λh * B / 2) * ((T : ℝ) / θ) +
        max 1 (4 * (2 * cLDES * Z * (pMax - pMin) ^ 2 + Λf * Λh * CApprox)) *
          ((T : ℝ) / (M : ℝ) ^ 2) := by
  intro cRmse
  have hDecomp := dynamicRegret_decomposition fOED fReform fTED xAgg zDag zStar h hRef θ T hTED
  have hApprox := approxErrorRegret_le hErrZ hErrStar
  have hPen := trackingPenaltyRegret_le (h := fun t ↦ h (xAgg t)) (hDag := fun t ↦ h (zDag t))
    hθ hB hTrack
  have hOpt := optimalityGap_deterministic_le hΛf hΛh hμ₂ hΛ hν hRK hπ hS hι
    hLf hLh hTrack hKern hHull
  dsimp only at hOpt
  have hT_nn : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hS_le : Λf * Λh * cRmse * ((T : ℝ) / S ^ (2 / (4 + ι))) ≤
      max 1 (Λf * Λh * cRmse) * ((T : ℝ) / S ^ (2 / (4 + ι))) :=
    mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (Λf * Λh * cRmse))
      (div_nonneg hT_nn (Real.rpow_pos_of_pos hS (2 / (4 + ι))).le)
  dsimp only [cRmse] at hS_le ⊢
  have hθ_eq : (B ^ 2 / (4 * θ)) * (T : ℝ) + (Λf * Λh * B / 2) * ((T : ℝ) / θ) =
      (B ^ 2 / 4 + Λf * Λh * B / 2) * ((T : ℝ) / θ) := by field_simp [hθ.ne']
  have hθ_le := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (B ^ 2 / 4 + Λf * Λh * B / 2))
    (div_nonneg hT_nn hθ.le)
  have hM_nn : 0 ≤ 2 * cLDES * Z * (pMax - pMin) ^ 2 + Λf * Λh * CApprox := by positivity
  have hM_eq : 2 * cLDES * Z * (pMax - pMin) ^ 2 * (T : ℝ) / ((M : ℝ) - 1) ^ 2 +
      (Λf * Λh * CApprox) * ((T : ℝ) / ((M : ℝ) - 1) ^ 2) =
      (2 * cLDES * Z * (pMax - pMin) ^ 2 + Λf * Λh * CApprox) * (T : ℝ) *
        (1 / ((M : ℝ) - 1) ^ 2) := by ring
  have hM_le : (2 * cLDES * Z * (pMax - pMin) ^ 2 + Λf * Λh * CApprox) * (T : ℝ) *
      (1 / ((M : ℝ) - 1) ^ 2) ≤ max 1 (4 * (2 * cLDES * Z * (pMax - pMin) ^ 2 +
        Λf * Λh * CApprox)) * ((T : ℝ) / (M : ℝ) ^ 2) :=
    ((mul_le_mul_of_nonneg_left (one_div_sub_one_sq_le_four_div_sq hM)
      (mul_nonneg hM_nn hT_nn)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hT_nn (sq_nonneg _)))
  linarith only [hDecomp, hOco, hApprox, hPen, hOpt, hS_le, hθ_eq, hθ_le, hM_eq, hM_le]

private theorem linear_witness_checks {T M : ℕ} {θ S : ℝ} (hM : 2 ≤ M) (hθ_ge : 1 / 2 ≤ θ) :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let fCurve : ℝ → ℝ := fun t ↦ t ^ 2
    let errCurve : ℕ → ℝ := fun M' ↦ if hM' : 2 ≤ M' then fCurve (1 / 2) -
      (IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 2) (M' - 1)
        (Nat.sub_pos_of_lt hM')).piecewiseLinear fCurve (1 / 2) else 0
    let fReform : ℕ → ℝ → ℝ := fun _ x ↦ x
    let fTED : ℕ → ℝ → ℝ := fun _ x ↦ x + θ * x ^ 2
    let subgrad : ℕ → ℝ → ℝ := fun _ x ↦ 1 + 2 * θ * x
    let g : ℕ → ℝ → Fin 1 → ℝ := fun _ x _ ↦ x
    let zDag : ℕ → ℝ := fun _ ↦ -(1 / (2 * θ))
    let zStar : ℕ → ℝ := fun _ ↦ 0
    IsCompact X ∧ X.Nonempty ∧ Convex ℝ X ∧ (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ 2) ∧
    (∀ t < T, ∀ u : ℝ, fTED t u = fReform t u + θ * (id u - (0 : ℝ)) ^ 2) ∧
    |errCurve M| ≤ 1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2 ∧
    (∀ t < T, ∀ k : Fin 1, ConvexOn ℝ X (fun x ↦ g t x k)) ∧
    (∀ t < T, ∀ k : Fin 1, ContinuousOn (fun x ↦ g t x k) X) ∧
    (∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (fTED t) x) ∧
    (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ 1 + 2 * θ) ∧ (∀ t < T, zDag t ≠ zStar t) ∧
    (∀ t < T, zDag t ∈ X) ∧ (∀ t < T, ∀ k : Fin 1, g t (zDag t) k ≤ 0) ∧
    (∀ t < T, |id (zDag t) - (0 : ℝ)| ≤ 1 / (2 * θ)) ∧
    (∀ t < T, fReform t (zDag t) - fReform t (zStar t) ≤ 1 * ‖zDag t - zStar t‖) ∧
    (∀ t < T, ‖zDag t - zStar t‖ ≤ 1 * |id (zDag t) - id (zStar t)|) ∧
    (∀ t < T, |(0 : ℝ) - 0| ≤ Real.sqrt (ProbabilityTheory.kernelRegressionMSE 1 1 1 1 1 S 1
      (ProbabilityTheory.optimalKernelBandwidth 1 1 1 1 1 S 1))) ∧
    (∀ t < T, |(0 : ℝ) - id (zStar t)| ≤ 1 / ((M : ℝ) - 1) ^ 2) := by
  intro X fCurve errCurve fReform fTED subgrad g zDag zStar
  have hθ : 0 < θ := by linarith
  have hXcv : Convex ℝ X := convex_Icc (-1) 1
  have hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ (2 : ℝ) := fun u hu v hv ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have hdiv_pos : 0 < 1 / (2 * θ) := one_div_pos.mpr (by linarith)
  have hdiv_le : 1 / (2 * θ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have herr_m : |errCurve M| ≤ 1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2 := by
    dsimp only [errCurve]; simp only [hM, ↓reduceDIte]; exact errCurve_abs_le hM
  refine ⟨isCompact_Icc, ⟨0, by norm_num, by norm_num⟩, hXcv, hdiam,
    fun _ _ u ↦ by simp only [fTED, fReform, id_eq, sub_zero], herr_m,
    fun _ _ _ ↦ convexOn_id hXcv, fun _ _ _ ↦ continuousOn_id,
    fun _ _ x _ ↦ Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ by
      simp only [fTED, subgrad, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (y - x)],
    fun _ _ x hx ↦ by
      rw [Real.norm_eq_abs]
      have h2x : |2 * θ * x| ≤ 2 * θ := by
        rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_le.mpr hx]
      have h1 : |(1 : ℝ)| = 1 := abs_one
      exact (abs_add_le 1 (2 * θ * x)).trans (by linarith),
    fun _ _ ↦ neg_ne_zero.mpr hdiv_pos.ne',
    fun _ _ ↦ ⟨by dsimp [zDag]; linarith, by dsimp [zDag]; linarith⟩,
    fun _ _ _ ↦ by dsimp [g, zDag]; linarith,
    fun _ _ ↦ by dsimp [zDag]; rw [sub_zero, abs_neg, abs_of_pos hdiv_pos],
    fun _ _ ↦ by
      dsimp only [fReform, zDag, zStar]; rw [sub_zero, one_mul, Real.norm_eq_abs]
      exact le_abs_self _,
    fun _ _ ↦ by rw [Real.norm_eq_abs, one_mul]; exact le_rfl,
    fun _ _ ↦ by simp only [sub_self, abs_zero, Real.sqrt_nonneg],
    fun _ _ ↦ by simp only [zStar, id_eq, sub_zero, abs_zero]; positivity⟩

private theorem rpow_schedule_term_le {C₁ C S₀ S a b : ℝ} {T : ℕ}
    (hT : 0 < (T : ℝ)) (hC₁ : 0 ≤ C₁) (hS₀ : 0 < S₀) (ha : 0 ≤ a)
    (hS : S₀ * (T : ℝ) ^ b ≤ S) (hC : C₁ / S₀ ^ a ≤ C) :
    C₁ * ((T : ℝ) / S ^ a) ≤ C * (T : ℝ) ^ (1 - b * a) := by
  have hS0_base : 0 < S₀ * (T : ℝ) ^ b := mul_pos hS₀ (Real.rpow_pos_of_pos hT _)
  have hdiv := div_le_div_of_nonneg_left hT.le (Real.rpow_pos_of_pos hS0_base a)
    (Real.rpow_le_rpow hS0_base.le hS ha)
  have hsplit : (T : ℝ) / (S₀ * (T : ℝ) ^ b) ^ a = (1 / S₀ ^ a) * (T : ℝ) ^ (1 - b * a) := by
    calc
      (T : ℝ) / (S₀ * (T : ℝ) ^ b) ^ a
        = (1 / S₀ ^ a) * ((T : ℝ) ^ (1 : ℝ) / (T : ℝ) ^ (b * a)) := by
            rw [Real.mul_rpow hS₀.le (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le,
              Real.rpow_one]; ring
      _ = (1 / S₀ ^ a) * (T : ℝ) ^ (1 - b * a) := by rw [← Real.rpow_sub hT]
  exact ((mul_le_mul_of_nonneg_left (hdiv.trans_eq hsplit) hC₁).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hT.le _))

private theorem tendsto_rpow_atTop_local {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ ↦ x ^ y) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 (b ^ y⁻¹), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
  exact (le_or_gt b 0).elim (fun hb ↦ hb.trans (Real.rpow_nonneg hx0 y)) fun hb ↦
    (Real.rpow_inv_le_iff_of_pos hb.le hx0 hy).mp ((le_max_right _ _).trans hx)

private theorem tendsto_rpow_neg_atTop_local {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ ↦ x ^ (-y)) atTop (𝓝 0) := by
  refine (tendsto_rpow_atTop_local hy).inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (Real.rpow_neg hx y).symm

private theorem tendsto_rpow_one_sub_div_nat {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 - a) / (T : ℝ)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop_local ha).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  calc
    ((fun x : ℝ ↦ x ^ (-a)) ∘ Nat.cast) T = (T : ℝ) ^ (-a) := rfl
    _ = (T : ℝ) ^ ((1 - a) - 1) := by congr 1; ring
    _ = (T : ℝ) ^ (1 - a) / (T : ℝ) ^ (1 : ℝ) := Real.rpow_sub hT_pos _ _
    _ = (T : ℝ) ^ (1 - a) / (T : ℝ) := by rw [Real.rpow_one]

/-! ### 1. Un-substituted Overall Regret Bounds (`\eqref{overall_regret}`) -/

/-- Un-substituted overall dynamic regret bound (`\eqref{overall_regret}`, `OCO.tex:735–737`)
with explicit `(1 + G ^ 2)` gradient-norm factor and `O(T / M ^ 2)` convex-hull sample term. -/
theorem theorem1_overall_regret_bound
    {d cLDES Z pMin pMax B Λf Λh CApprox μ₂ Λ νsq RK π₀ ι : ℝ}
    (hd : 0 < d) (hcLDES : 0 ≤ cLDES) (hZ : 0 ≤ Z) (hB : 0 ≤ B)
    (hΛf : 0 ≤ Λf) (hΛh : 0 ≤ Λh) (hCApprox : 0 ≤ CApprox)
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀) (hι : 0 < ι)
    (dp : DispatchParams) (hα₀ : 0 < dp.α₀) (hβ₀ : 0 ≤ dp.β₀) (hγ₀ : 0 < dp.γ₀)
    (hc0 : 0 < dp.c) (hc1 : dp.c < 1) (hκ0 : 0 ≤ dp.κ) (hκc : dp.κ ≤ dp.c) :
    ∃ C_oco > 0, ∃ C_S > 0, ∃ C_θ > 0, ∃ C_M > 0,
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E},
        IsCompact X → X.Nonempty → Convex ℝ X → (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) →
        ∀ {m T M : ℕ}, 1 ≤ T → 2 ≤ M → ∀ {G θ S : ℝ}, 0 ≤ G → 0 < θ → 0 < S →
        ∀ (fOED fReform fTED : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
          (h : E → ℝ) (hRef hTilde : ℕ → ℝ)
          (xInit : Fin (scheduleNumExperts dp T) → E) (zDag zStar : ℕ → E),
          let xAgg := coordinatedDispatchDecision X dp T subgrad g xInit
          (∀ t < T, ∀ u : E, fTED t u = fReform t u + θ * (h u - hRef t) ^ 2) →
          (∀ t < T, |fOED t (xAgg t) - fReform t (xAgg t)| ≤
            cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2) →
          (∀ t < T, |fOED t (zStar t) - fReform t (zStar t)| ≤
            cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2) →
          (∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k)) →
          (∀ t < T, ∀ k : Fin m, ContinuousOn (fun x ↦ g t x k) X) →
          (∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (fTED t) x) →
          (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) →
          (∀ i, xInit i ∈ X) → (∀ t < T, zDag t ∈ X) →
          (∀ t < T, ∀ k : Fin m, g t (zDag t) k ≤ 0) →
          (∀ t < T, |h (zDag t) - hRef t| ≤ B / (2 * θ)) →
          (∀ t < T, fReform t (zDag t) - fReform t (zStar t) ≤ Λf * ‖zDag t - zStar t‖) →
          (∀ t < T, ‖zDag t - zStar t‖ ≤ Λh * |h (zDag t) - h (zStar t)|) →
          (∀ t < T, |hRef t - hTilde t| ≤
            Real.sqrt (ProbabilityTheory.kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι
              (ProbabilityTheory.optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι))) →
          (∀ t < T, |hTilde t - h (zStar t)| ≤ CApprox / ((M : ℝ) - 1) ^ 2) →
          dynamicRegret fOED xAgg zStar T ≤
            C_oco * (1 + G ^ 2) *
                ((T : ℝ) ^ dp.c * (1 + Optimization.pathLength zDag T) ^ (1 - dp.κ) +
                  (T : ℝ) ^ (1 - dp.c) * (1 + Optimization.pathLength zDag T) ^ dp.κ) +
              C_S * ((T : ℝ) / S ^ (2 / (4 + ι))) + C_θ * ((T : ℝ) / θ) +
              C_M * ((T : ℝ) / (M : ℝ) ^ 2) := by
  obtain ⟨C_oco, hC_oco, hOco⟩ := ocoRegret_uniform_g_factor_le hd dp hα₀ hβ₀ hγ₀ hc0 hc1 hκ0 hκc
  let cRmse := Real.sqrt (((ι + 4) / (4 * ι)) * μ₂ ^ 2 * Λ ^ 2 *
    (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ (4 / (4 + ι)))
  refine ⟨C_oco, hC_oco, max 1 (Λf * Λh * cRmse), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max 1 (B ^ 2 / 4 + Λf * Λh * B / 2), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max 1 (4 * (2 * cLDES * Z * (pMax - pMin) ^ 2 + Λf * Λh * CApprox)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro E _ _ X hXc hXn hXcv hdiam m T M hT hM G θ S hG hθ hS fOED fReform fTED subgrad g h
    hRef hTilde xInit zDag zStar xAgg hTED hErrZ hErrStar hg_conv hg_cont hsub_mem hsub_bd hxInit
    hzDag hfeas hTrack hLf hLh hKern hHull
  exact theorem1_overall_regret_core hcLDES hZ hB hΛf hΛh hCApprox hμ₂ hΛ hν hRK hπ hι hM hθ hS
    fOED fReform fTED h hRef hTilde xAgg zDag zStar hTED (hOco hXc hXn hXcv hdiam hT hG fTED
    subgrad g hg_conv hg_cont hsub_mem hsub_bd xInit hxInit zDag hzDag hfeas) hErrZ hErrStar hTrack
    hLf hLh hKern hHull

/-- Un-substituted overall dynamic regret bound under `1 / s` primal and Hedge stepsize rescaling
with `0 ≤ G ≤ s`. -/
theorem theorem1_overall_regret_bound_rescaled
    {d cLDES Z pMin pMax B Λf Λh CApprox μ₂ Λ νsq RK π₀ ι : ℝ}
    (hd : 0 < d) (hcLDES : 0 ≤ cLDES) (hZ : 0 ≤ Z) (hB : 0 ≤ B)
    (hΛf : 0 ≤ Λf) (hΛh : 0 ≤ Λh) (hCApprox : 0 ≤ CApprox)
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀) (hι : 0 < ι)
    (dp : DispatchParams) (hα₀ : 0 < dp.α₀) (hβ₀ : 0 ≤ dp.β₀) (hγ₀ : 0 < dp.γ₀)
    (hc0 : 0 < dp.c) (hc1 : dp.c < 1) (hκ0 : 0 ≤ dp.κ) (hκc : dp.κ ≤ dp.c) :
    ∃ C_oco > 0, ∃ C_S > 0, ∃ C_θ > 0, ∃ C_M > 0,
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E},
        IsCompact X → X.Nonempty → Convex ℝ X → (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) →
        ∀ {m T M : ℕ}, 1 ≤ T → 2 ≤ M → ∀ {G s θ S : ℝ}, 0 ≤ G → 0 < s → G ≤ s → 0 < θ → 0 < S →
        let dp' : DispatchParams := { dp with α₀ := dp.α₀ / s, γ₀ := dp.γ₀ / s }
        ∀ (fOED fReform fTED : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
          (h : E → ℝ) (hRef hTilde : ℕ → ℝ)
          (xInit : Fin (scheduleNumExperts dp' T) → E) (zDag zStar : ℕ → E),
          let xAgg := coordinatedDispatchDecision X dp' T subgrad g xInit
          (∀ t < T, ∀ u : E, fTED t u = fReform t u + θ * (h u - hRef t) ^ 2) →
          (∀ t < T, |fOED t (xAgg t) - fReform t (xAgg t)| ≤
            cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2) →
          (∀ t < T, |fOED t (zStar t) - fReform t (zStar t)|
            ≤ cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2) →
          (∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (g t · k)) →
          (∀ t < T, ∀ k : Fin m, ContinuousOn (g t · k) X) →
          (∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (fTED t) x) →
          (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) →
          (∀ i, xInit i ∈ X) →
          (∀ t < T, zDag t ∈ X) →
          (∀ t < T, ∀ k : Fin m, g t (zDag t) k ≤ 0) →
          (∀ t < T, |h (zDag t) - hRef t| ≤ B / (2 * θ)) →
          (∀ t < T,
            fReform t (zDag t) - fReform t (zStar t) ≤ Λf * ‖zDag t - zStar t‖) →
          (∀ t < T, ‖zDag t - zStar t‖ ≤ Λh * |h (zDag t) - h (zStar t)|) →
          (∀ t < T, |hRef t - hTilde t|
            ≤ Real.sqrt (ProbabilityTheory.kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι
              (ProbabilityTheory.optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι))) →
          (∀ t < T, |hTilde t - h (zStar t)| ≤ CApprox / ((M : ℝ) - 1) ^ 2) →
          dynamicRegret fOED xAgg zStar T ≤
            C_oco * s *
                ((T : ℝ) ^ dp.c * (1 + Optimization.pathLength zDag T) ^ (1 - dp.κ) +
                  (T : ℝ) ^ (1 - dp.c) * (1 + Optimization.pathLength zDag T) ^ dp.κ) +
              C_S * ((T : ℝ) / S ^ (2 / (4 + ι))) + C_θ * ((T : ℝ) / θ) +
              C_M * ((T : ℝ) / (M : ℝ) ^ 2) := by
  obtain ⟨C_oco, hC_oco, hOco⟩ := ocoRegret_rescaled_uniform_le hd dp hα₀ hβ₀ hγ₀ hc0 hc1 hκ0 hκc
  let cRmse := Real.sqrt (((ι + 4) / (4 * ι)) * μ₂ ^ 2 * Λ ^ 2 *
    (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ (4 / (4 + ι)))
  refine ⟨C_oco, hC_oco, max 1 (Λf * Λh * cRmse), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max 1 (B ^ 2 / 4 + Λf * Λh * B / 2), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max 1 (4 * (2 * cLDES * Z * (pMax - pMin) ^ 2 + Λf * Λh * CApprox)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro E _ _ X hXc hXn hXcv hdiam m T M hT hM G s θ S hG hs hGs hθ hS dp' fOED fReform fTED
    subgrad g h hRef hTilde xInit zDag zStar xAgg hTED hErrZ hErrStar hg_conv hg_cont hsub_mem
    hsub_bd hxInit hzDag hfeas hTrack hLf hLh hKern hHull
  exact theorem1_overall_regret_core hcLDES hZ hB hΛf hΛh hCApprox hμ₂ hΛ hν hRK hπ hι hM hθ hS
    fOED fReform fTED h hRef hTilde xAgg zDag zStar hTED (hOco hXc hXn hXcv hdiam hT hG hs hGs
    fTED subgrad g hg_conv hg_cont hsub_mem hsub_bd xInit hxInit zDag hzDag hfeas) hErrZ hErrStar
    hTrack hLf hLh hKern hHull

/-- Joint non-vacuity witness demonstrating that all hypotheses and conclusions of both
`theorem1_overall_regret_bound` and `theorem1_overall_regret_bound_rescaled` hold simultaneously
for every `T ≥ 1`, `M ≥ 2`, `θ ≥ 1 / 2`, and `S > 0` with `zDag t ≠ zStar t`. -/
theorem theorem1_all_params_nonvacuity_witness :
    let dp : DispatchParams :=
      { α₀ := 1, β₀ := 1, γ₀ := 1, M₀ := 1, θ₀ := 1, S₀ := 1, c := 1 / 2, κ := 1 / 4 }
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let fCurve : ℝ → ℝ := fun t ↦ t ^ 2
    let errCurve : ℕ → ℝ := fun M ↦ if hM : 2 ≤ M then fCurve (1 / 2) -
      (IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 2) (M - 1)
        (Nat.sub_pos_of_lt hM)).piecewiseLinear fCurve (1 / 2) else 0
    let fOED : ℕ → ℕ → ℝ → ℝ := fun M _ x ↦ x + errCurve M
    let fReform : ℕ → ℝ → ℝ := fun _ x ↦ x
    let h : ℝ → ℝ := id
    let hRef : ℕ → ℝ := fun _ ↦ 0
    let hTilde : ℕ → ℝ := fun _ ↦ 0
    let zStar : ℕ → ℝ := fun _ ↦ 0
    let g : ℕ → ℝ → Fin 1 → ℝ := fun _ x _ ↦ x
    ∃ C_oco > 0, ∃ C_S > 0, ∃ C_θ > 0, ∃ C_M > 0,
      ∃ C_oco' > 0, ∃ C_S' > 0, ∃ C_θ' > 0, ∃ C_M' > 0,
        IsCompact X ∧ X.Nonempty ∧ Convex ℝ X ∧ (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ 2) ∧
        ∀ {T M : ℕ}, 1 ≤ T → 2 ≤ M → ∀ {θ S : ℝ}, 1 / 2 ≤ θ → 0 < S →
          let G := 1 + 2 * θ
          let s := 1 + 2 * θ
          let dp' : DispatchParams := { dp with α₀ := dp.α₀ / s, γ₀ := dp.γ₀ / s }
          let fTED : ℕ → ℝ → ℝ := fun _ x ↦ x + θ * x ^ 2
          let subgrad : ℕ → ℝ → ℝ := fun _ x ↦ 1 + 2 * θ * x
          let xInit : Fin (scheduleNumExperts dp T) → ℝ := fun _ ↦ 0
          let xInit' : Fin (scheduleNumExperts dp' T) → ℝ := fun _ ↦ 0
          let zDag : ℕ → ℝ := fun _ ↦ -(1 / (2 * θ))
          let xAgg := coordinatedDispatchDecision X dp T subgrad g xInit
          let xAgg' := coordinatedDispatchDecision X dp' T subgrad g xInit'
          0 ≤ G ∧ 0 < s ∧ G ≤ s ∧ 0 < θ ∧ (∀ t < T, zDag t ≠ zStar t) ∧
          (∀ t < T, ∀ u : ℝ, fTED t u = fReform t u + θ * (h u - hRef t) ^ 2) ∧
          (∀ t < T, |fOED M t (xAgg t) - fReform t (xAgg t)| ≤
            1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2) ∧
          (∀ t < T, |fOED M t (xAgg' t) - fReform t (xAgg' t)| ≤
            1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2) ∧
          (∀ t < T, |fOED M t (zStar t) - fReform t (zStar t)| ≤
            1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2) ∧
          (∀ t < T, ∀ k : Fin 1, ConvexOn ℝ X (fun x ↦ g t x k)) ∧
          (∀ t < T, ∀ k : Fin 1, ContinuousOn (fun x ↦ g t x k) X) ∧
          (∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (fTED t) x) ∧
          (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) ∧ (∀ i, xInit i ∈ X) ∧ (∀ i, xInit' i ∈ X) ∧
          (∀ t < T, zDag t ∈ X) ∧ (∀ t < T, ∀ k : Fin 1, g t (zDag t) k ≤ 0) ∧
          (∀ t < T, |h (zDag t) - hRef t| ≤ 1 / (2 * θ)) ∧
          (∀ t < T, fReform t (zDag t) - fReform t (zStar t) ≤ 1 * ‖zDag t - zStar t‖) ∧
          (∀ t < T, ‖zDag t - zStar t‖ ≤ 1 * |h (zDag t) - h (zStar t)|) ∧
          (∀ t < T, |hRef t - hTilde t| ≤
            Real.sqrt (ProbabilityTheory.kernelRegressionMSE 1 1 1 1 1 S 1
              (ProbabilityTheory.optimalKernelBandwidth 1 1 1 1 1 S 1))) ∧
          (∀ t < T, |hTilde t - h (zStar t)| ≤ 1 / ((M : ℝ) - 1) ^ 2) ∧
          dynamicRegret (fOED M) xAgg zStar T ≤
            C_oco * (1 + G ^ 2) *
                ((T : ℝ) ^ dp.c * (1 + Optimization.pathLength zDag T) ^ (1 - dp.κ) +
                  (T : ℝ) ^ (1 - dp.c) * (1 + Optimization.pathLength zDag T) ^ dp.κ) +
              C_S * ((T : ℝ) / S ^ (2 / (4 + 1 : ℝ))) + C_θ * ((T : ℝ) / θ) +
              C_M * ((T : ℝ) / (M : ℝ) ^ 2) ∧
          dynamicRegret (fOED M) xAgg' zStar T ≤
            C_oco' * s *
                ((T : ℝ) ^ dp.c * (1 + Optimization.pathLength zDag T) ^ (1 - dp.κ) +
                  (T : ℝ) ^ (1 - dp.c) * (1 + Optimization.pathLength zDag T) ^ dp.κ) +
              C_S' * ((T : ℝ) / S ^ (2 / (4 + 1 : ℝ))) + C_θ' * ((T : ℝ) / θ) +
              C_M' * ((T : ℝ) / (M : ℝ) ^ 2) := by
  intro dp X fCurve errCurve fOED fReform h hRef hTilde zStar g
  obtain ⟨C_oco, hC_oco, C_S, hC_S, C_θ, hC_θ, C_M, hC_M, hBnd⟩ :=
    theorem1_overall_regret_bound (d := 2) (cLDES := 1) (Z := 2) (pMin := 0) (pMax := 2) (B := 1)
      (Λf := 1) (Λh := 1) (CApprox := 1) (μ₂ := 1) (Λ := 1) (νsq := 1) (RK := 1) (π₀ := 1)
      (ι := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) one_ne_zero one_ne_zero (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) dp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_oco', hC_oco', C_S', hC_S', C_θ', hC_θ', C_M', hC_M', hBnd'⟩ :=
    theorem1_overall_regret_bound_rescaled (d := 2) (cLDES := 1) (Z := 2) (pMin := 0) (pMax := 2)
      (B := 1) (Λf := 1) (Λh := 1) (CApprox := 1) (μ₂ := 1) (Λ := 1) (νsq := 1) (RK := 1)
      (π₀ := 1) (ι := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) one_ne_zero one_ne_zero (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) dp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hXc, hXn, hXcv, hdiam, _⟩ := linear_witness_checks (T := 1) (M := 2) (θ := 1) (S := 1)
    (by decide) (by norm_num)
  refine ⟨C_oco, hC_oco, C_S, hC_S, C_θ, hC_θ, C_M, hC_M, C_oco', hC_oco', C_S', hC_S', C_θ',
    hC_θ', C_M', hC_M', hXc, hXn, hXcv, hdiam, ?_⟩
  intro T M hT hM θ S hθ_ge hS G s dp' fTED subgrad xInit xInit' zDag xAgg xAgg'
  obtain ⟨_, _, _, _, hTED, herr_m, hg_conv, hg_cont, hsub_mem, hsub_bd, hne, hzDag, hfeas,
    hTrack, hLf, hLh, hKern, hHull⟩ := linear_witness_checks (T := T) hM hθ_ge (S := S)
  have hθ : 0 < θ := by linarith
  have hG : 0 ≤ G := by dsimp [G]; linarith
  have hs : 0 < s := by dsimp [s]; linarith
  have hErrZ : ∀ t < T, |fOED M t (xAgg t) - fReform t (xAgg t)| ≤
      1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2 := fun _ _ ↦ by
    dsimp only [fOED, fReform]; rwa [add_sub_cancel_left]
  have hErrZ' : ∀ t < T, |fOED M t (xAgg' t) - fReform t (xAgg' t)| ≤
      1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2 := fun _ _ ↦ by
    dsimp only [fOED, fReform]; rwa [add_sub_cancel_left]
  have hErrStar : ∀ t < T, |fOED M t (zStar t) - fReform t (zStar t)| ≤
      1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2 := fun _ _ ↦ by
    dsimp only [fOED, fReform]; rwa [add_sub_cancel_left]
  have hxInit : ∀ i, xInit i ∈ X := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hxInit' : ∀ i, xInit' i ∈ X := fun _ ↦ ⟨by norm_num, by norm_num⟩
  exact ⟨hG, hs, le_rfl, hθ, hne, hTED, hErrZ, hErrZ', hErrStar, hg_conv, hg_cont, hsub_mem,
    hsub_bd, hxInit, hxInit', hzDag, hfeas, hTrack, hLf, hLh, hKern, hHull,
    hBnd hXc hXn hXcv hdiam hT hM hG hθ hS (fOED M) fReform fTED subgrad g h hRef hTilde xInit
      zDag zStar hTED hErrZ hErrStar hg_conv hg_cont hsub_mem hsub_bd hxInit hzDag hfeas hTrack
      hLf hLh hKern hHull,
    hBnd' hXc hXn hXcv hdiam hT hM hG hs le_rfl hθ hS (fOED M) fReform fTED subgrad g h hRef
      hTilde xInit' zDag zStar hTED hErrZ' hErrStar hg_conv hg_cont hsub_mem hsub_bd hxInit' hzDag
      hfeas hTrack hLf hLh hKern hHull⟩

/-! ### 2. Repaired Rescaled Schedule Bound and Joint Non-Vacuity Witness -/

/-- Repaired scheduled dynamic regret bound under `1 / s`-rescaled stepsizes (`s ≤ s₀ * T ^ c_θ`)
and `θ ≥ dp.θ₀ * T ^ c_θ` with `0 < c_θ < dp.c` and `dp.c + c_θ < 1`, replacing the literal
kernel-regression exponent `1 - c / 2` by `1 - 2 * c / (4 + ι)` and bounding regret by
`O(T^(c + c_θ) (1 + P_x)^(1 - κ) + T^(1 - c + c_θ) (1 + P_x)^κ + T^(1 - 2c/(4+ι)) + T^(1 - c_θ)
+ T^(1 - 2c))`. -/
theorem theorem1_rescaled_schedule_dynamic_regret
    {d cLDES Z pMin pMax B Λf Λh CApprox μ₂ Λ νsq RK π₀ ι c_θ s₀ : ℝ}
    (hd : 0 < d) (hcLDES : 0 ≤ cLDES) (hZ : 0 ≤ Z) (hB : 0 ≤ B)
    (hΛf : 0 ≤ Λf) (hΛh : 0 ≤ Λh) (hCApprox : 0 ≤ CApprox)
    (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq) (hRK : 0 < RK) (hπ : 0 < π₀) (hι : 0 < ι)
    (dp : DispatchParams) (hα₀ : 0 < dp.α₀) (hβ₀ : 0 ≤ dp.β₀) (hγ₀ : 0 < dp.γ₀)
    (hM₀ : 0 < dp.M₀) (hθ₀ : 0 < dp.θ₀) (hS₀ : 0 < dp.S₀)
    (hc0 : 0 < dp.c) (hc1 : dp.c < 1) (hκ0 : 0 ≤ dp.κ) (hκc : dp.κ ≤ dp.c)
    (hcθ0 : 0 < c_θ) (hcθ_lt_c : c_θ < dp.c) (hc_add : dp.c + c_θ < 1) (hs₀ : 0 < s₀) :
    ∃ C > 0,
      (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E},
        IsCompact X → X.Nonempty → Convex ℝ X → (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) →
        ∀ {m T M : ℕ}, 1 ≤ T → 2 ≤ M → ∀ {G s θ S : ℝ},
          0 ≤ G → 0 < s → G ≤ s → s ≤ s₀ * (T : ℝ) ^ c_θ →
          scheduleSamples dp T ≤ (M : ℝ) → dp.θ₀ * (T : ℝ) ^ c_θ ≤ θ →
          scheduleScenarios dp T ≤ S →
        let dp' : DispatchParams := { dp with α₀ := dp.α₀ / s, γ₀ := dp.γ₀ / s }
        ∀ (fOED fReform fTED : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
          (h : E → ℝ) (hRef hTilde : ℕ → ℝ)
          (xInit : Fin (scheduleNumExperts dp' T) → E) (zDag zStar : ℕ → E),
          let xAgg := coordinatedDispatchDecision X dp' T subgrad g xInit
          (∀ t < T,
            ∀ u : E, fTED t u = fReform t u + θ * (h u - hRef t) ^ 2) →
          (∀ t < T, |fOED t (xAgg t) - fReform t (xAgg t)| ≤
            cLDES * Z * (pMax - pMin) ^ 2 /
              ((M : ℝ) - 1) ^ 2) →
          (∀ t < T, |fOED t (zStar t) - fReform t (zStar t)| ≤
            cLDES * Z * (pMax - pMin) ^ 2 /
              ((M : ℝ) - 1) ^ 2) →
          (∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k)) →
          (∀ t < T, ∀ k : Fin m, ContinuousOn (fun x ↦ g t x k) X) →
          (∀ t < T, ∀ x ∈ X,
            subgrad t x ∈ Optimization.hilbertSubdiff (fTED t) x) →
          (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) → (∀ i, xInit i ∈ X) →
          (∀ t < T, zDag t ∈ X) → (∀ t < T, ∀ k : Fin m, g t (zDag t) k ≤ 0) →
          (∀ t < T, |h (zDag t) - hRef t| ≤ B / (2 * θ)) →
          (∀ t < T, fReform t (zDag t) - fReform t (zStar t) ≤ Λf * ‖zDag t - zStar t‖) →
          (∀ t < T, ‖zDag t - zStar t‖ ≤
            Λh * |h (zDag t) - h (zStar t)|) →
          (∀ t < T, |hRef t - hTilde t| ≤
            Real.sqrt (ProbabilityTheory.kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι
              (ProbabilityTheory.optimalKernelBandwidth μ₂ Λ νsq
                RK π₀ S ι))) →
          (∀ t < T, |hTilde t - h (zStar t)| ≤ CApprox / ((M : ℝ) - 1) ^ 2) →
          dynamicRegret fOED xAgg zStar T ≤
            C * ((T : ℝ) ^ (dp.c + c_θ) * (1 + Optimization.pathLength zDag T) ^ (1 - dp.κ) +
              (T : ℝ) ^ (1 - dp.c + c_θ) * (1 + Optimization.pathLength zDag T) ^ dp.κ +
              (T : ℝ) ^ (1 - 2 * dp.c / (4 + ι)) + (T : ℝ) ^ (1 - c_θ) +
              (T : ℝ) ^ (1 - 2 * dp.c))) ∧
      Tendsto (fun T : ℕ ↦
        C * ((T : ℝ) ^ (dp.c + c_θ) + (T : ℝ) ^ (1 - dp.c + c_θ) +
          (T : ℝ) ^ (1 - 2 * dp.c / (4 + ι)) + (T : ℝ) ^ (1 - c_θ) +
          (T : ℝ) ^ (1 - 2 * dp.c)) / (T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C_oco, hC_oco, C_S, hC_S, C_θ, hC_θ, C_M, hC_M, hBase⟩ :=
    theorem1_overall_regret_bound_rescaled hd hcLDES hZ hB hΛf hΛh hCApprox hμ₂ hΛ hν hRK hπ hι
      dp hα₀ hβ₀ hγ₀ hc0 hc1 hκ0 hκc
  let cExp : ℝ := 2 / (4 + ι)
  let C : ℝ := max (C_oco * s₀) (max (C_S / dp.S₀ ^ cExp) (max (C_θ / dp.θ₀) (C_M / dp.M₀ ^ 2)))
  refine ⟨C, lt_of_lt_of_le (mul_pos hC_oco hs₀) (le_max_left _ _), ?_, ?_⟩
  · intro E _ _ X hXc hXn hXcv hdiam m T M hT hM G s θ S hG hs hGs hs_bd hM_sched hθ_sched
      hS_sched dp' fOED fReform fTED subgrad g h hRef hTilde xInit zDag zStar xAgg hTED hErrZ
      hErrStar hg_conv hg_cont hsub_mem hsub_bd hxInit hzDag hfeas hTrack hLf hLh hKern hHull
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hS_pos : 0 < S := lt_of_lt_of_le (mul_pos hS₀ (Real.rpow_pos_of_pos hT_pos dp.c))
      (by simpa only [scheduleScenarios_apply] using hS_sched)
    have hθ_pos : 0 < θ := lt_of_lt_of_le (mul_pos hθ₀ (Real.rpow_pos_of_pos hT_pos c_θ)) hθ_sched
    have hBnd := hBase hXc hXn hXcv hdiam hT hM hG hs hGs hθ_pos hS_pos fOED fReform fTED subgrad
      g h hRef hTilde xInit zDag zStar hTED hErrZ hErrStar hg_conv hg_cont hsub_mem hsub_bd hxInit
      hzDag hfeas hTrack hLf hLh hKern hHull
    dsimp only at hBnd
    set P_x := Optimization.pathLength zDag T
    have hPx_nn : 0 ≤ P_x := Optimization.pathLength_nonneg zDag T
    have hpow1 : s * (T : ℝ) ^ dp.c ≤ s₀ * (T : ℝ) ^ (dp.c + c_θ) :=
      (mul_le_mul_of_nonneg_right hs_bd (Real.rpow_nonneg hT_pos.le _)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hT_pos, add_comm c_θ dp.c])
    have hpow2 : s * (T : ℝ) ^ (1 - dp.c) ≤ s₀ * (T : ℝ) ^ (1 - dp.c + c_θ) :=
      (mul_le_mul_of_nonneg_right hs_bd (Real.rpow_nonneg hT_pos.le _)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hT_pos]; congr 2; ring)
    have hOco_le : C_oco * s * ((T : ℝ) ^ dp.c * (1 + P_x) ^ (1 - dp.κ) +
          (T : ℝ) ^ (1 - dp.c) * (1 + P_x) ^ dp.κ) ≤
        C * ((T : ℝ) ^ (dp.c + c_θ) * (1 + P_x) ^ (1 - dp.κ) +
          (T : ℝ) ^ (1 - dp.c + c_θ) * (1 + P_x) ^ dp.κ) := by
      have h1 := mul_le_mul_of_nonneg_right hpow1 (by positivity : 0 ≤ (1 + P_x) ^ (1 - dp.κ))
      have h2 := mul_le_mul_of_nonneg_right hpow2 (by positivity : 0 ≤ (1 + P_x) ^ dp.κ)
      have h3 : C_oco * s₀ * ((T : ℝ) ^ (dp.c + c_θ) * (1 + P_x) ^ (1 - dp.κ) +
          (T : ℝ) ^ (1 - dp.c + c_θ) * (1 + P_x) ^ dp.κ) ≤ C * ((T : ℝ) ^ (dp.c + c_θ) *
            (1 + P_x) ^ (1 - dp.κ) + (T : ℝ) ^ (1 - dp.c + c_θ) * (1 + P_x) ^ dp.κ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      linarith only [h3, mul_le_mul_of_nonneg_left (by linarith only [h1, h2] :
        s * ((T : ℝ) ^ dp.c * (1 + P_x) ^ (1 - dp.κ) + (T : ℝ) ^ (1 - dp.c) * (1 + P_x) ^ dp.κ) ≤
        s₀ * ((T : ℝ) ^ (dp.c + c_θ) * (1 + P_x) ^ (1 - dp.κ) +
          (T : ℝ) ^ (1 - dp.c + c_θ) * (1 + P_x) ^ dp.κ)) hC_oco.le]
    have hS_le : C_S * ((T : ℝ) / S ^ cExp) ≤ C * (T : ℝ) ^ (1 - 2 * dp.c / (4 + ι)) := by
      rw [show 1 - 2 * dp.c / (4 + ι) = 1 - dp.c * cExp by dsimp [cExp]; ring]
      exact rpow_schedule_term_le hT_pos hC_S.le hS₀ (by dsimp [cExp]; positivity)
        (by simpa only [scheduleScenarios_apply] using hS_sched)
        ((le_max_left _ _).trans (le_max_right _ _))
    have hθ_le : C_θ * ((T : ℝ) / θ) ≤ C * (T : ℝ) ^ (1 - c_θ) := by
      simpa only [Real.rpow_one, mul_one] using rpow_schedule_term_le hT_pos hC_θ.le hθ₀ zero_le_one
        (by simpa only [Real.rpow_one] using hθ_sched)
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    have hM_le : C_M * ((T : ℝ) / (M : ℝ) ^ 2) ≤ C * (T : ℝ) ^ (1 - 2 * dp.c) := by
      rw [show (M : ℝ) ^ 2 = (M : ℝ) ^ (2 : ℝ) from (Real.rpow_two _).symm,
        show 1 - 2 * dp.c = 1 - dp.c * 2 by ring]
      have hC_M_le : C_M / dp.M₀ ^ (2 : ℝ) ≤ C := by
        rw [Real.rpow_two]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      exact rpow_schedule_term_le hT_pos hC_M.le hM₀ zero_le_two
        (by simpa only [scheduleSamples_apply] using hM_sched) hC_M_le
    linarith only [hBnd, hOco_le, hS_le, hθ_le, hM_le]
  · have h1 : dp.c + c_θ = 1 - (1 - dp.c - c_θ) := by ring
    have h2 : 1 - dp.c + c_θ = 1 - (dp.c - c_θ) := by ring
    have ht1 : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 - (1 - dp.c - c_θ)) / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_one_sub_div_nat (by linarith only [hc_add] : 0 < 1 - dp.c - c_θ)
    have ht2 : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 - (dp.c - c_θ)) / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_one_sub_div_nat (sub_pos.mpr hcθ_lt_c)
    have ht3 : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 - 2 * dp.c / (4 + ι)) / (T : ℝ))
        atTop (𝓝 0) :=
      tendsto_rpow_one_sub_div_nat (div_pos (mul_pos zero_lt_two hc0) (by linarith only [hι]))
    have ht4 : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 - c_θ) / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_one_sub_div_nat hcθ0
    have ht5 : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 - 2 * dp.c) / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_one_sub_div_nat (mul_pos zero_lt_two hc0)
    have hsum := (((ht1.add ht2).add ht3).add ht4).add ht5
    rw [add_zero, add_zero, add_zero, add_zero] at hsum
    have hmul := (tendsto_const_nhds (x := C)).mul hsum
    rw [mul_zero] at hmul
    refine hmul.congr fun T ↦ ?_
    rw [← h1, ← h2]
    ring

/-- Joint non-vacuity and sublinear recovery witness for
`theorem1_rescaled_schedule_dynamic_regret`: with `dp = { α₀ := 1, β₀ := 1, γ₀ := 1 / 2,
M₀ := 1, θ₀ := 1, S₀ := 1, c := 1 / 2, κ := 1 / 4 }`, `c_θ = 1 / 4`, `s₀ = 3`, `X = [-1, 1]`,
`fReform _ x = x`, `fOED M _ x = x + errCurve M`, `h = id`, `hRef _ = 0`, `zStar _ = 0`, and
`zDag _ = -(1 / (2 * θ))` (`zDag t ≠ zStar t`), ALL hypotheses and the regret bound of
`theorem1_rescaled_schedule_dynamic_regret` hold for every `T ≥ 1`, and the time-averaged bound
tends to `0` as `T → ∞`. -/
theorem theorem1_rescaled_joint_nonvacuity_witness :
    let dp : DispatchParams :=
      { α₀ := 1, β₀ := 1, γ₀ := 1 / 2, M₀ := 1, θ₀ := 1, S₀ := 1, c := 1 / 2, κ := 1 / 4 }
    let c_θ : ℝ := 1 / 4
    let s₀ : ℝ := 3
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let fCurve : ℝ → ℝ := fun t ↦ t ^ 2
    let errCurve : ℕ → ℝ := fun M' ↦ if hM' : 2 ≤ M' then fCurve (1 / 2) -
      (IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 2) (M' - 1)
        (Nat.sub_pos_of_lt hM')).piecewiseLinear fCurve (1 / 2) else 0
    let fReform : ℕ → ℝ → ℝ := fun _ x ↦ x
    let fOED : ℕ → ℕ → ℝ → ℝ := fun M' _ x ↦ x + errCurve M'
    let h : ℝ → ℝ := id
    let hRef : ℕ → ℝ := fun _ ↦ 0
    let zStar : ℕ → ℝ := fun _ ↦ 0
    let g : ℕ → ℝ → Fin 1 → ℝ := fun _ x _ ↦ x
    ∃ C > 0,
      (∀ T : ℕ, 1 ≤ T →
        let θ : ℝ := (T : ℝ) ^ c_θ
        let G : ℝ := 1 + 2 * θ
        let s : ℝ := 1 + 2 * θ
        let M : ℕ := Nat.ceil ((T : ℝ) ^ dp.c) + 2
        let S : ℝ := (T : ℝ) ^ dp.c
        let dp' : DispatchParams := { dp with α₀ := dp.α₀ / s, γ₀ := dp.γ₀ / s }
        let fTED : ℕ → ℝ → ℝ := fun _ x ↦ x + θ * x ^ 2
        let subgrad : ℕ → ℝ → ℝ := fun _ x ↦ 1 + 2 * θ * x
        let xInit : Fin (scheduleNumExperts dp' T) → ℝ := fun _ ↦ 0
        let zDag : ℕ → ℝ := fun _ ↦ -(1 / (2 * θ))
        let xAgg := coordinatedDispatchDecision X dp' T subgrad g xInit
        2 ≤ M ∧ 0 ≤ G ∧ 0 < s ∧ G ≤ s ∧ s ≤ s₀ * (T : ℝ) ^ c_θ ∧
        scheduleSamples dp T ≤ (M : ℝ) ∧ dp.θ₀ * (T : ℝ) ^ c_θ ≤ θ ∧ scheduleScenarios dp T ≤ S ∧
        (∀ t < T, zDag t ≠ zStar t) ∧
        (∀ t < T, ∀ u : ℝ, fTED t u = fReform t u + θ * (h u - hRef t) ^ 2) ∧
        (∀ t < T, |fOED M t (xAgg t) - fReform t (xAgg t)| ≤
          1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2) ∧
        (∀ t < T, |fOED M t (zStar t) - fReform t (zStar t)| ≤
          1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2) ∧
        (∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (fTED t) x) ∧
        (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) ∧
        (∀ t < T, zDag t ∈ X) ∧ (∀ t < T, ∀ k : Fin 1, g t (zDag t) k ≤ 0) ∧
        (∀ t < T, |h (zDag t) - hRef t| ≤ 1 / (2 * θ)) ∧
        dynamicRegret (fOED M) xAgg zStar T ≤
          C * ((T : ℝ) ^ (dp.c + c_θ) * (1 + Optimization.pathLength zDag T) ^ (1 - dp.κ) +
            (T : ℝ) ^ (1 - dp.c + c_θ) * (1 + Optimization.pathLength zDag T) ^ dp.κ +
            (T : ℝ) ^ (1 - 2 * dp.c / (4 + 1 : ℝ)) + (T : ℝ) ^ (1 - c_θ) +
            (T : ℝ) ^ (1 - 2 * dp.c))) ∧
      Tendsto (fun T : ℕ ↦
        C * ((T : ℝ) ^ (dp.c + c_θ) *
            (1 + Optimization.pathLength (fun _ : ℕ ↦ -(1 / (2 * (T : ℝ) ^ c_θ))) T) ^ (1 - dp.κ) +
          (T : ℝ) ^ (1 - dp.c + c_θ) *
            (1 + Optimization.pathLength (fun _ : ℕ ↦ -(1 / (2 * (T : ℝ) ^ c_θ))) T) ^ dp.κ +
          (T : ℝ) ^ (1 - 2 * dp.c / (4 + 1 : ℝ)) + (T : ℝ) ^ (1 - c_θ) +
          (T : ℝ) ^ (1 - 2 * dp.c)) / (T : ℝ)) atTop (𝓝 0) := by
  intro dp c_θ s₀ X fCurve errCurve fReform fOED h hRef zStar g
  let hTilde : ℕ → ℝ := fun _ ↦ 0
  obtain ⟨C, hC_pos, hBnd, hTend⟩ :=
    theorem1_rescaled_schedule_dynamic_regret (d := 2) (cLDES := 1) (Z := 2) (pMin := 0)
      (pMax := 2) (B := 1) (Λf := 1) (Λh := 1) (CApprox := 1) (μ₂ := 1) (Λ := 1) (νsq := 1)
      (RK := 1) (π₀ := 1) (ι := 1) (c_θ := c_θ) (s₀ := s₀) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_ne_zero
      one_ne_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num) dp (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  refine ⟨C, hC_pos, fun T hT ↦ ?_, ?_⟩
  · intro θ G s M S dp' fTED subgrad xInit zDag xAgg
    have hθ_ge1 : 1 ≤ θ := Real.one_le_rpow (by exact_mod_cast hT : (1 : ℝ) ≤ T) (by norm_num)
    have hM : 2 ≤ M := Nat.le_add_left 2 _
    obtain ⟨hXc, hXn, hXcv, hdiam, hTED, herr_m, hg_conv, hg_cont, hsub_mem, hsub_bd, hne,
      hzDag, hfeas, hTrack, hLf, hLh, hKern, hHull⟩ :=
      linear_witness_checks (T := T) hM (by linarith : 1 / 2 ≤ θ) (S := S)
    have hG : 0 ≤ G := by dsimp [G]; linarith
    have hs : 0 < s := by dsimp [s]; linarith
    have hs_bd : s ≤ s₀ * (T : ℝ) ^ c_θ := by dsimp [s, s₀, θ]; linarith
    have hM_sched : scheduleSamples dp T ≤ (M : ℝ) := by
      rw [scheduleSamples_apply]
      have hM_cast : (M : ℝ) = (Nat.ceil ((T : ℝ) ^ dp.c) : ℝ) + 2 := by
        simp only [M, Nat.cast_add, Nat.cast_ofNat]
      linarith only [Nat.le_ceil ((T : ℝ) ^ dp.c), hM_cast]
    have hθ_sched : dp.θ₀ * (T : ℝ) ^ c_θ ≤ θ := by simp only [dp, θ, one_mul, le_rfl]
    have hS_sched : scheduleScenarios dp T ≤ S := by
      simp only [scheduleScenarios_apply, dp, S, one_mul, le_rfl]
    have hErrZ : ∀ t < T, |fOED M t (xAgg t) - fReform t (xAgg t)| ≤
        1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2 := fun _ _ ↦ by
      dsimp only [fOED, fReform]; rwa [add_sub_cancel_left]
    have hErrStar : ∀ t < T, |fOED M t (zStar t) - fReform t (zStar t)| ≤
        1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2 := fun _ _ ↦ by
      dsimp only [fOED, fReform]; rwa [add_sub_cancel_left]
    have hxInit : ∀ i, xInit i ∈ X := fun _ ↦ ⟨by norm_num, by norm_num⟩
    exact ⟨hM, hG, hs, le_rfl, hs_bd, hM_sched, hθ_sched, hS_sched, hne, hTED, hErrZ, hErrStar,
      hsub_mem, hsub_bd, hzDag, hfeas, hTrack,
      hBnd hXc hXn hXcv hdiam hT hM hG hs le_rfl hs_bd hM_sched hθ_sched hS_sched (fOED M)
        fReform fTED subgrad g h hRef hTilde xInit zDag zStar hTED hErrZ hErrStar hg_conv hg_cont
        hsub_mem hsub_bd hxInit hzDag hfeas hTrack hLf hLh hKern hHull⟩
  · have hP0 : ∀ T : ℕ, ∀ x : ℝ, Optimization.pathLength (fun _ : ℕ ↦ x) T = 0 := fun T x ↦ by
      rw [Optimization.pathLength_def]; simp only [sub_self, norm_zero, Finset.sum_const_zero]
    refine hTend.congr fun T ↦ ?_
    simp only [hP0 T, add_zero, Real.one_rpow, mul_one]

end Papers.arxiv_2507_02636

end
