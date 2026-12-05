module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang
   Deng, "Complexity of normalized stochastic first-order methods with momentum under
   heavy-tailed noise", arXiv:2506.11214 (v2), https://arxiv.org/abs/2506.11214, DOI:
   https://doi.org/10.1287/moor.2025.1081. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2506_11214.MomentTools

import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2506_11214.AnalyticTools

/-!
# Normalized SFOM with Recursive Momentum under Heavy-Tailed Noise

Weakly average smoothness characterizations, gradient-estimator variance-reduction recursion,
Lyapunov potential descent, potential-weight step inequalities, and known-`α` and unknown-`α`
first-order oracle complexity bounds for Algorithm 3 (`recursiveIter`, `recursiveDir`) in
`arXiv:2506.11214v2` (`arXiv:2506.11214`, *Complexity of normalized stochastic first-order methods
with momentum under heavy-tailed noise*, Mathematics of Operations Research, DOI
`10.1287/moor.2025.1081`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_11214.weaklyAverageSmoothAssumption_two_iff`,
  `Papers.arxiv_2506_11214.weaklyAverageSmoothAssumption_of_ae_lipschitz`,
  `Papers.arxiv_2506_11214.basic_and_weaklyAverageSmooth_min_exponent`: Remark 4(i)&(ii).
- `Papers.arxiv_2506_11214.condExp_recursiveDir_sub_grad_rpow_le`,
  `Papers.arxiv_2506_11214.integral_recursiveDir_sub_grad_rpow_le`,
  `Papers.arxiv_2506_11214.condExp_potentialSeq_recursive_succ_le`,
  `Papers.arxiv_2506_11214.integral_potentialSeq_recursive_succ_le`: Lemmas 15 & 16.
- `Papers.arxiv_2506_11214.rmKnownPotWeight`, `Papers.arxiv_2506_11214.rmUnknownPotWeight`,
  `Papers.arxiv_2506_11214.rmKnownPotWeight_step_le`,
  `Papers.arxiv_2506_11214.rmKnownPotWeight_succ_le_two_mul`,
  `Papers.arxiv_2506_11214.rmUnknownPotWeight_step_le`,
  `Papers.arxiv_2506_11214.rmUnknownPotWeight_succ_le_two_mul`: Lemmas 17 & 18.
- `Papers.arxiv_2506_11214.integral_norm_grad_recursiveIter_uniformOutput`,
  `Papers.arxiv_2506_11214.recursive_known_rate_bound`,
  `Papers.arxiv_2506_11214.recursive_known_complexity`,
  `Papers.arxiv_2506_11214.recursive_unknown_rate_bound`,
  `Papers.arxiv_2506_11214.recursive_unknown_complexity`: Theorems 5 & 6.

## References

Read against `main.tex` (`arXiv:2506.11214v2`):
Section 3.3, Remark 4(i)–(ii) (`\label{asp:gen-ave-smth}`, lines 489–494) and
Theorems 5–6 (`\label{thm:known-rate-rm}`, lines 498–531);
Section 5.3, Lemmas 15–18 and proofs of Theorems 5–6 (`\label{lem:rec-rm}`, lines 1429–1609).
-/

public section
noncomputable section

namespace Papers.arxiv_2506_11214

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient InnerProductSpace Topology

/-! ### Weakly average smoothness characterizations and exponent unification -/

/-- At tail exponent `α = 2`, `WeaklyAverageSmoothAssumption G μ 2 L` is equivalent to standard
mean-squared smoothness `𝔼[‖G(x; ξ) - G(y; ξ)‖²] ≤ L² ‖x - y‖²` with `L > 0`. -/
theorem weaklyAverageSmoothAssumption_two_iff {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {μ : Measure Ξ} {L : ℝ} :
    WeaklyAverageSmoothAssumption G μ 2 L ↔
      0 < L ∧ (∀ x y, Integrable (fun z ↦ ‖G x z - G y z‖ ^ (2 : ℕ)) μ) ∧
        (∀ x y, (∫ z, ‖G x z - G y z‖ ^ (2 : ℕ) ∂μ) ≤ L ^ (2 : ℕ) * ‖x - y‖ ^ (2 : ℕ)) := by
  refine ⟨fun h ↦ ⟨h.L_pos, fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hL, hint, hbd⟩ ↦ ⟨hL, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · simpa only [Real.rpow_two] using h.integrable_diff_moment x y
  · simpa only [Real.rpow_two] using h.diff_moment_le x y
  · simpa only [Real.rpow_two] using hint x y
  · simpa only [Real.rpow_two] using hbd x y

/-- Almost-sure uniform `L`-Lipschitz continuity `‖G(x; ξ) - G(y; ξ)‖ ≤ L ‖x - y‖` on a
probability space implies `WeaklyAverageSmoothAssumption G μ α L` for any `α > 0`. -/
theorem weaklyAverageSmoothAssumption_of_ae_lipschitz {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {μ : Measure Ξ}
    [IsProbabilityMeasure μ] (hG : Measurable (Function.uncurry G)) {α L : ℝ} (hL : 0 < L)
    (hα : 0 < α) (hlip : ∀ x y, ∀ᵐ z ∂μ, ‖G x z - G y z‖ ≤ L * ‖x - y‖) :
    WeaklyAverageSmoothAssumption G μ α L := by
  have hG_r : ∀ x, Measurable (fun z ↦ G x z) :=
    fun x ↦ hG.comp (measurable_const.prodMk measurable_id)
  have hae : ∀ x y, ∀ᵐ z ∂μ, ‖G x z - G y z‖ ^ α ≤ L ^ α * ‖x - y‖ ^ α := fun x y ↦ by
    filter_upwards [hlip x y] with z hz
    exact (Real.rpow_le_rpow (norm_nonneg _) hz hα.le).trans_eq
      (Real.mul_rpow hL.le (norm_nonneg _))
  have hint : ∀ x y, Integrable (fun z ↦ ‖G x z - G y z‖ ^ α) μ := fun x y ↦ by
    refine (integrable_const (L ^ α * ‖x - y‖ ^ α)).mono'
      ((((hG_r x).sub (hG_r y)).norm).pow_const α).aestronglyMeasurable ?_
    filter_upwards [hae x y] with z hz
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
  refine ⟨hL, hint, fun x y ↦ ?_⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae (hint x y) (integrable_const _) (hae x y)

private theorem integrable_and_integral_rpow_le_of_le {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {g : Ξ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ z, 0 ≤ g z) {α β C : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hC_pos : 0 < C)
    (hint : Integrable (fun z ↦ g z ^ β) μ) (hle : (∫ z, g z ^ β ∂μ) ≤ C ^ β) :
    Integrable (fun z ↦ g z ^ α) μ ∧ (∫ z, g z ^ α ∂μ) ≤ C ^ α := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact ⟨hint, hle⟩
  have hβ : 0 < β := hα.trans hlt; set p : ℝ := α / β
  have hp₀ : 0 ≤ p := (div_pos hα hβ).le
  have hp₁ : 0 ≤ 1 - p := sub_nonneg.mpr ((div_lt_one hβ).mpr hlt).le
  have hCα := Real.rpow_pos_of_pos hC_pos α; have hCβ := Real.rpow_pos_of_pos hC_pos β
  have hpt : ∀ z, g z ^ α ≤ (p * C ^ α / C ^ β) * g z ^ β + (1 - p) * C ^ α := fun z ↦ by
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hp₀ hp₁
      (Real.rpow_nonneg (div_nonneg (hg_nn z) hC_pos.le) β) zero_le_one (add_sub_cancel p 1)
    rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul (div_nonneg (hg_nn z) hC_pos.le),
      show β * p = α from mul_div_cancel₀ α hβ.ne', Real.div_rpow (hg_nn z) hC_pos.le,
      Real.div_rpow (hg_nn z) hC_pos.le] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm hCα.le
    have hdiv_c := mul_div_cancel₀ (g z ^ α) hCα.ne'
    linarith [show C ^ α * (p * (g z ^ β / C ^ β) + (1 - p)) =
      (p * C ^ α / C ^ β) * g z ^ β + (1 - p) * C ^ α by ring]
  have hdom : Integrable (fun z ↦ (p * C ^ α / C ^ β) * g z ^ β + (1 - p) * C ^ α) μ :=
    (hint.const_mul _).add (integrable_const _)
  have hint_α : Integrable (fun z ↦ g z ^ α) μ :=
    hdom.mono' (hg_meas.pow_const α).aestronglyMeasurable (Filter.Eventually.of_forall
      fun z ↦ by rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn z) α)]; exact hpt z)
  have hmono := integral_mono hint_α hdom hpt
  rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  have hstep := mul_le_mul_of_nonneg_left hle (div_nonneg (mul_nonneg hp₀ hCα.le) hCβ.le)
  have hcancel : (p * C ^ α / C ^ β) * C ^ β + (1 - p) * C ^ α = C ^ α := by
    field_simp [hCβ.ne']; ring
  exact ⟨hint_α, by linarith⟩

/-- If `BasicAssumption` holds with tail exponent `α₁` and `WeaklyAverageSmoothAssumption` holds
with exponent `α₂ ∈ (1, 2]`, then both assumptions simultaneously hold at `min α₁ α₂`. -/
theorem basic_and_weaklyAverageSmooth_min_exponent {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {μ : Measure Ξ}
    {fLow L₁ σ α₁ α₂ L : ℝ} (hB : BasicAssumption f G μ fLow L₁ σ α₁)
    (hW : WeaklyAverageSmoothAssumption G μ α₂ L) (hα₂_gt : 1 < α₂) (hα₂_le : α₂ ≤ 2) :
    BasicAssumption f G μ fLow L₁ σ (min α₁ α₂) ∧
      WeaklyAverageSmoothAssumption G μ (min α₁ α₂) L := by
  have : IsProbabilityMeasure μ := hB.isProbabilityMeasure_μ
  have hα_gt : 1 < min α₁ α₂ := lt_min hB.one_lt_α hα₂_gt
  have hα_pos : 0 < min α₁ α₂ := zero_lt_one.trans hα_gt
  have hcent : ∀ x, Integrable (fun z ↦ ‖G x z - ∇ f x‖ ^ min α₁ α₂) μ ∧
      (∫ z, ‖G x z - ∇ f x‖ ^ min α₁ α₂ ∂μ) ≤ σ ^ min α₁ α₂ := fun x ↦
    integrable_and_integral_rpow_le_of_le (((hB.measurable_G_right x).sub measurable_const).norm)
      (fun _ ↦ norm_nonneg _) hα_pos (min_le_left α₁ α₂) hB.σ_pos
      (hB.integrable_central_moment x) (hB.central_moment_le x)
  have hdiff : ∀ x y, Integrable (fun z ↦ ‖G x z - G y z‖ ^ min α₁ α₂) μ ∧
      (∫ z, ‖G x z - G y z‖ ^ min α₁ α₂ ∂μ) ≤ L ^ min α₁ α₂ * ‖x - y‖ ^ min α₁ α₂ := fun x y ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · simp [Real.zero_rpow hα_pos.ne']
    · have hlyap := integrable_and_integral_rpow_le_of_le
        (((hB.measurable_G_right x).sub (hB.measurable_G_right y)).norm) (fun _ ↦ norm_nonneg _)
        hα_pos (min_le_right α₁ α₂) (mul_pos hW.L_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
        (hW.integrable_diff_moment x y)
        (by rw [Real.mul_rpow hW.L_pos.le (norm_nonneg _)]; exact hW.diff_moment_le x y)
      rwa [Real.mul_rpow hW.L_pos.le (norm_nonneg _)] at hlyap
  exact ⟨⟨hB.differentiable_f, hB.lower_bound, hB.L₁_pos, hB.grad_lipschitz, hB.σ_pos, hα_gt,
    (min_le_right α₁ α₂).trans hα₂_le, hB.isProbabilityMeasure_μ, hB.measurable_G,
    hB.unbiased, fun x ↦ (hcent x).1, fun x ↦ (hcent x).2⟩,
    ⟨hW.L_pos, fun x y ↦ (hdiff x y).1, fun x y ↦ (hdiff x y).2⟩⟩

/-! ### Potential weight schedules, step inequalities, and deterministic helpers -/

/-- Potential weight schedule `p_k = (k + 1)^{(α - 1)² / (2α - 1)}` for recursive momentum with
known tail exponent `α`. -/
def rmKnownPotWeight (α : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ ((α - 1) ^ 2 / (2 * α - 1))
/-- Definitional unfolding of `rmKnownPotWeight`. -/
theorem rmKnownPotWeight_def (α : ℝ) (k : ℕ) :
    rmKnownPotWeight α k = ((k : ℝ) + 1) ^ ((α - 1) ^ 2 / (2 * α - 1)) := by rfl
@[simp, grind =] theorem rmKnownPotWeight_apply (α : ℝ) (k : ℕ) :
    rmKnownPotWeight α k = ((k : ℝ) + 1) ^ ((α - 1) ^ 2 / (2 * α - 1)) := by rfl

/-- Potential weight schedule `p_k = (k + 1)^{2(α - 1)² / (3α)}` for recursive momentum with
unknown tail exponent `α`. -/
def rmUnknownPotWeight (α : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (2 * (α - 1) ^ 2 / (3 * α))
/-- Definitional unfolding of `rmUnknownPotWeight`. -/
theorem rmUnknownPotWeight_def (α : ℝ) (k : ℕ) :
    rmUnknownPotWeight α k = ((k : ℝ) + 1) ^ (2 * (α - 1) ^ 2 / (3 * α)) := by rfl
@[simp, grind =] theorem rmUnknownPotWeight_apply (α : ℝ) (k : ℕ) :
    rmUnknownPotWeight α k = ((k : ℝ) + 1) ^ (2 * (α - 1) ^ 2 / (3 * α)) := by rfl

private theorem potWeight_ratio_le {b : ℝ} (hb₁ : b ≤ 1 / 3) (k : ℕ) :
    (((k + 1 : ℕ) : ℝ) + 1) ^ b ≤ (1 + 1 / (3 * ((k : ℝ) + 1))) * ((k : ℝ) + 1) ^ b := by
  set t : ℝ := (k : ℝ) + 1; have ht_pos : 0 < t := by positivity
  rw [show (((k + 1 : ℕ) : ℝ) + 1) = t + 1 by dsimp only [t]; push_cast; ring]
  have h1 : ((t + 1) / t) ^ b ≤ (1 + 1 / t) ^ ((1 : ℝ) / 3) := by
    rw [show (t + 1) / t = 1 + 1 / t by field_simp [ht_pos.ne']]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [div_pos zero_lt_one ht_pos]) hb₁
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by positivity : 0 ≤ 1 + 1 / t) zero_le_one (by norm_num)
  rw [Real.one_rpow, mul_one, mul_one] at hamgm
  have hdiv_rpow := (Real.div_rpow (by positivity : 0 ≤ t + 1) ht_pos.le b).symm
  exact (div_le_iff₀ (Real.rpow_pos_of_pos ht_pos b)).mp
    (by linarith [show (1 : ℝ) / 3 * (1 + 1 / t) + 2 / 3 = 1 + 1 / (3 * t) by ring])

private theorem potWeight_step_and_two_mul {a b : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hb₁ : b ≤ 1 / 3) (k : ℕ) :
    (1 - 1 / ((k : ℝ) + 1) ^ a) * (((k + 1 : ℕ) : ℝ) + 1) ^ b ≤
        (1 - (1 / ((k : ℝ) + 1) ^ a) / 2) * ((k : ℝ) + 1) ^ b ∧
      (((k + 1 : ℕ) : ℝ) + 1) ^ b ≤ 2 * ((k : ℝ) + 1) ^ b := by
  have hinv_le : 1 / (3 * ((k : ℝ) + 1)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine ⟨?_, (potWeight_ratio_le hb₁ k).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _))⟩
  cases k with
  | zero =>
      simp only [CharP.cast_eq_zero, zero_add, Real.one_rpow, div_one, sub_self, zero_mul]
      norm_num
  | succ m =>
      set t : ℝ := ((m + 1 : ℕ) : ℝ) + 1
      have ht_gt : 1 < t := by
        dsimp only [t]; linarith [show (1 : ℝ) ≤ (m + 1 : ℕ) by exact_mod_cast Nat.succ_pos m]
      have ht_pos : 0 < t := zero_lt_one.trans ht_gt; set θ_k : ℝ := 1 / t ^ a
      have hta_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht_pos a
      have h1mθ_nn : 0 ≤ 1 - θ_k :=
        (sub_pos.mpr ((div_lt_one hta_pos).mpr (Real.one_lt_rpow ht_gt ha₀))).le
      have hθ_ge : 1 / t ≤ θ_k := one_div_le_one_div_of_le hta_pos
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht_gt.le ha₁)
      have h32 : 1 / (3 * t) ≤ (1 / t) / 2 := by
        rw [div_div, mul_comm]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hfactor : (1 - θ_k) * (1 + 1 / (3 * t)) ≤ 1 - θ_k / 2 :=
        (mul_le_mul_of_nonneg_left (show 1 + 1 / (3 * t) ≤ 1 + θ_k / 2 by linarith)
          h1mθ_nn).trans (by nlinarith [sq_nonneg θ_k])
      exact ((mul_le_mul_of_nonneg_left (potWeight_ratio_le hb₁ (m + 1)) h1mθ_nn).trans_eq
        (mul_assoc _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right hfactor (Real.rpow_pos_of_pos ht_pos b).le)

private theorem known_pot_exp_le {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    (α - 1) ^ 2 / (2 * α - 1) ≤ 1 / 3 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]; nlinarith

private theorem unknown_pot_exp_le {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    2 * (α - 1) ^ 2 / (3 * α) ≤ 1 / 3 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]; nlinarith

/-- Potential step contraction `(1 - θ_k) p_{k+1} ≤ (1 - θ_k / 2) p_k` for the known-`α`
recursive-momentum schedule (`rmKnownStep`, `rmKnownPotWeight`) when `α ∈ (1, 2]`. -/
theorem rmKnownPotWeight_step_le {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (k : ℕ) :
    (1 - rmKnownStep α k) * rmKnownPotWeight α (k + 1) ≤
      (1 - rmKnownStep α k / 2) * rmKnownPotWeight α k := by
  rw [rmKnownStep_apply, rmKnownPotWeight_apply, rmKnownPotWeight_apply]
  exact (potWeight_step_and_two_mul (div_pos (by linarith) (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith)) (known_pot_exp_le hα₁ hα₂) k).1

/-- Doubling bound `p_{k+1} ≤ 2 p_k` for `rmKnownPotWeight` when `α ∈ (1, 2]`. -/
theorem rmKnownPotWeight_succ_le_two_mul {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (k : ℕ) :
    rmKnownPotWeight α (k + 1) ≤ 2 * rmKnownPotWeight α k := by
  rw [rmKnownPotWeight_apply, rmKnownPotWeight_apply]
  exact (potWeight_step_and_two_mul (a := α / (2 * α - 1)) (div_pos (by linarith) (by linarith))
    ((div_le_one (by linarith)).mpr (by linarith)) (known_pot_exp_le hα₁ hα₂) k).2

/-- Potential step contraction `(1 - θ_k) p_{k+1} ≤ (1 - θ_k / 2) p_k` for the unknown-`α`
recursive-momentum schedule (`rmUnknownStep`, `rmUnknownPotWeight`) when `α ∈ (1, 2]`. -/
theorem rmUnknownPotWeight_step_le {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (k : ℕ) :
    (1 - rmUnknownStep k) * rmUnknownPotWeight α (k + 1) ≤
      (1 - rmUnknownStep k / 2) * rmUnknownPotWeight α k := by
  rw [rmUnknownStep_apply, rmUnknownPotWeight_apply, rmUnknownPotWeight_apply]
  exact (potWeight_step_and_two_mul (by norm_num) (by norm_num) (unknown_pot_exp_le hα₁ hα₂) k).1

/-- Doubling bound `p_{k+1} ≤ 2 p_k` for `rmUnknownPotWeight` when `α ∈ (1, 2]`. -/
theorem rmUnknownPotWeight_succ_le_two_mul {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (k : ℕ) :
    rmUnknownPotWeight α (k + 1) ≤ 2 * rmUnknownPotWeight α k := by
  rw [rmUnknownPotWeight_apply, rmUnknownPotWeight_apply]
  exact (potWeight_step_and_two_mul (a := (2 : ℝ) / 3) (by norm_num) (by norm_num)
    (unknown_pot_exp_le hα₁ hα₂) k).2

private theorem recursiveIter_and_Dir_eq_canonical {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    recursiveIter G x₀ η θ ξ k ω =
        recursiveIter G x₀ η θ (fun j (s : ℕ → Ξ) ↦ s j) k (fun j ↦ ξ j ω) ∧
      recursiveDir G x₀ η θ ξ k ω =
        recursiveDir G x₀ η θ (fun j (s : ℕ → Ξ) ↦ s j) k (fun j ↦ ξ j ω) := by
  induction k with
  | zero => simp
  | succ k ih => simp [recursiveIter_succ, recursiveDir_succ, ih.1, ih.2]

private theorem two_le_young_scaled {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    2 ≤ (2 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (1 / (α - 1)) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
      ((one_le_div (sub_pos.mpr hα₁)).mpr (by linarith))
  rw [mul_assoc]; simpa only [mul_one] using
    mul_le_mul h2 (one_le_young_alpha_const hα₁ hα₂) zero_le_one (by positivity)

private theorem rate_term_le_of_four_le {M β δ v : ℝ} (c : ℝ)
    (hM : 4 ≤ M) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hv₀ : 0 < v)
    (hc : c = 2 * M / (β * δ)) (hv : (c * Real.log c) ^ (1 / β) ≤ v) :
    M * Real.log v / v ^ β ≤ δ := by
  have hM₀ : 0 < M := by linarith
  set u : ℝ := β * δ / (2 * M); have hu₀ : 0 < u := by dsimp only [u]; positivity
  have hu₁ : u < Real.exp (-1) := by
    have hlt : u < 1 / 4 := by
      dsimp only [u]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    refine (hlt.trans_eq (by norm_num : (1 : ℝ) / 4 = ((1 : ℝ) / 2) ^ 2)).trans_le
      ((pow_le_pow_left₀ (b := Real.exp (-1 / 2)) (by norm_num) ?_ 2).trans_eq ?_)
    · linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    · rw [← Real.exp_nat_mul]; norm_num
  have hinv_u : u⁻¹ = c := by rw [hc]; dsimp only [u]; field_simp
  have hinv := rpow_neg_mul_log_le (v := v) hβ₀ hβ₁ hu₀ hu₁ (by rw [one_div u, hinv_u]; exact hv)
  calc M * Real.log v / v ^ β = M * (v ^ (-β) * Real.log v) := by
        rw [Real.rpow_neg hv₀.le, inv_mul_eq_div, mul_div_assoc']
    _ ≤ M * (2 * u / β) := mul_le_mul_of_nonneg_left hinv hM₀.le
    _ = δ := by dsimp only [u]; field_simp

/-! ### Variance-reduction recursion, potential descent, and oracle complexity bounds -/

section RecursiveAnalysis

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ σ α L : ℝ} {ξ : ℕ → Ω → Ξ}

private theorem integral_recursive_step_fiber_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hW : WeaklyAverageSmoothAssumption G μ α L)
    {x_k x_next m_k : EuclideanSpace ℝ (Fin n)} {η_k θ_k : ℝ}
    (hη : 0 < η_k) (hθ₀ : 0 < θ_k) (hθ₁ : θ_k ≤ 1) (hstep : ‖x_next - x_k‖ ≤ η_k) :
    (∫ z, ‖(1 - θ_k) • m_k + G x_next z - (1 - θ_k) • G x_k z - ∇ f x_next‖ ^ α ∂μ) ≤
      (1 - θ_k) * ‖m_k - ∇ f x_k‖ ^ α + 6 * (L₁ ^ α + L ^ α) * η_k ^ α + 6 * σ ^ α * θ_k ^ α := by
  have : IsProbabilityMeasure μ := hB.isProbabilityMeasure_μ
  have hα_pos : 0 < α := zero_lt_one.trans hB.one_lt_α
  set u : EuclideanSpace ℝ (Fin n) := (1 - θ_k) • (m_k - ∇ f x_k)
  let V := fun z ↦ (G x_next z - ∇ f x_next) - (1 - θ_k) • (G x_k z - ∇ f x_k)
  have hsplit : ∀ z, (1 - θ_k) • m_k + G x_next z - (1 - θ_k) • G x_k z - ∇ f x_next = u + V z :=
    fun z ↦ by simp only [u, V, smul_sub]; abel
  have h2 : Integrable (fun z ↦ (1 - θ_k) • (G x_k z - ∇ f x_k)) μ :=
    (hB.integrable_sub_grad x_k).smul (1 - θ_k)
  have h1 := hB.integrable_sub_grad x_next; have hV_int : Integrable V μ := h1.sub h2
  have hV_zero : (∫ z, V z ∂μ) = 0 := by
    dsimp only [V]; rw [integral_sub h1 h2, integral_smul, hB.integral_sub_grad_eq_zero x_next,
      hB.integral_sub_grad_eq_zero x_k, smul_zero, sub_zero]
  have hV_pt : ∀ z, ‖V z‖ ^ α ≤ 3 * (‖G x_next z - G x_k z‖ ^ α + ‖∇ f x_k - ∇ f x_next‖ ^ α +
      θ_k ^ α * ‖G x_k z - ∇ f x_k‖ ^ α) := fun z ↦ by
    rw [show V z = (G x_next z - G x_k z) + (∇ f x_k - ∇ f x_next) + (-θ_k) • (∇ f x_k - G x_k z)
      by simp only [V, sub_smul, one_smul, neg_smul, smul_sub]; abel]
    refine (norm_add_three_rpow_le hB.one_lt_α.le hB.α_le_two _ _ _).trans ?_
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hθ₀.le, norm_sub_rev (∇ f x_k) (G x_k z),
      Real.mul_rpow hθ₀.le (norm_nonneg _)]
  have hV_meas : Measurable V := ((hB.measurable_G_right x_next).sub measurable_const).sub
    (((hB.measurable_G_right x_k).sub measurable_const).const_smul (1 - θ_k))
  have hdom_12 : Integrable (fun z ↦ ‖G x_next z - G x_k z‖ ^ α + ‖∇ f x_k - ∇ f x_next‖ ^ α) μ :=
    (hW.integrable_diff_moment x_next x_k).add (integrable_const _)
  have hdom_3 : Integrable (fun z ↦ θ_k ^ α * ‖G x_k z - ∇ f x_k‖ ^ α) μ :=
    (hB.integrable_central_moment x_k).const_mul (θ_k ^ α)
  have hdom : Integrable (fun z ↦ 3 * (‖G x_next z - G x_k z‖ ^ α + ‖∇ f x_k - ∇ f x_next‖ ^ α +
      θ_k ^ α * ‖G x_k z - ∇ f x_k‖ ^ α)) μ := (hdom_12.add hdom_3).const_mul 3
  have hV_rpow : Integrable (fun z ↦ ‖V z‖ ^ α) μ :=
    hdom.mono' (hV_meas.norm.pow_const α).aestronglyMeasurable (Filter.Eventually.of_forall
      fun z ↦ by rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]; exact hV_pt z)
  have hmono := integral_mono hV_rpow hdom hV_pt
  rw [integral_const_mul, integral_add hdom_12 hdom_3,
    integral_add (hW.integrable_diff_moment x_next x_k) (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hmono
  have hdiff_le := (hW.diff_moment_le x_next x_k).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hstep hα_pos.le) (Real.rpow_nonneg hW.L_pos.le α))
  have hlip : ‖∇ f x_k - ∇ f x_next‖ ≤ L₁ * η_k := (norm_sub_rev _ _).trans_le
    ((hB.grad_lipschitz x_next x_k).trans (mul_le_mul_of_nonneg_left hstep hB.L₁_pos.le))
  have hgrad_le := (Real.rpow_le_rpow (norm_nonneg _) hlip hα_pos.le).trans_eq
    (Real.mul_rpow hB.L₁_pos.le hη.le)
  have hmain := (integral_norm_add_rpow_le_of_integral_eq_zero hB.one_lt_α hB.α_le_two u
    hV_int hV_zero hV_rpow).2
  simp_rw [hsplit]; have hs_nn : 0 ≤ 1 - θ_k := sub_nonneg.mpr hθ₁
  have hrpow_le : (1 - θ_k) ^ α ≤ 1 - θ_k := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hs_nn (by linarith) zero_le_one hB.one_lt_α.le
  have hu_le : ‖u‖ ^ α ≤ (1 - θ_k) * ‖m_k - ∇ f x_k‖ ^ α := by
    rw [norm_smul, Real.norm_of_nonneg hs_nn, Real.mul_rpow hs_nn (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg (norm_nonneg _) α)
  linarith [mul_le_mul_of_nonneg_left (hB.central_moment_le x_k) (Real.rpow_nonneg hθ₀.le α)]

/-- Conditional expectation variance-reduction recurrence for `recursiveDir` along
`recursiveIter`. -/
theorem condExp_recursiveDir_sub_grad_rpow_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hW : WeaklyAverageSmoothAssumption G μ α L)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {η θ : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1) (k : ℕ) :
    P[fun ω ↦ ‖recursiveDir G x₀ η θ ξ (k + 1) ω -
          ∇ f (recursiveIter G x₀ η θ ξ (k + 1) ω)‖ ^ α | sampleFiltration ξ k] ≤ᵐ[P]
      fun ω ↦ (1 - θ k) * ‖recursiveDir G x₀ η θ ξ k ω -
            ∇ f (recursiveIter G x₀ η θ ξ k ω)‖ ^ α +
        6 * (L₁ ^ α + L ^ α) * (η k) ^ α + 6 * σ ^ α * (θ k) ^ α := by
  let xSeq := recursiveIter G x₀ η θ ξ; let mSeq := recursiveDir G x₀ η θ ξ
  let Y := fun ω ↦ ((xSeq k ω, xSeq (k + 1) ω), mSeq k ω)
  let Φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) → Ξ → ℝ :=
    fun p z ↦ ‖(1 - θ k) • p.2 + G p.1.2 z - (1 - θ k) • G p.1.1 z - ∇ f p.1.2‖ ^ α
  have hY : Measurable[sampleFiltration ξ k] Y :=
    ((measurable_sampleFiltration_recursiveIter hB.measurable_G x₀ η θ ξ k).prodMk
      (measurable_sampleFiltration_recursiveIter_succ hB.measurable_G x₀ η θ ξ k)).prodMk
      (measurable_sampleFiltration_recursiveDir hB.measurable_G x₀ η θ ξ k)
  have hΦ : Measurable (Function.uncurry Φ) :=
    (((((measurable_fst.snd.const_smul (1 - θ k)).add
      (hB.measurable_G.comp (measurable_fst.fst.snd.prodMk measurable_snd))).sub
      ((hB.measurable_G.comp (measurable_fst.fst.fst.prodMk measurable_snd)).const_smul
        (1 - θ k))).sub
      (hB.continuous_grad.measurable.comp measurable_fst.fst.snd)).norm).pow_const α
  have hfun_eq : (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) =
      fun ω ↦ ‖mSeq (k + 1) ω - ∇ f (xSeq (k + 1) ω)‖ ^ α := by
    ext ω; simp [Y, Φ, xSeq, mSeq, recursiveDir_succ]
  have hdis := condExp_sampleFiltration_eq_integral hξ hY hΦ (by
    rw [hfun_eq]; exact integrable_recursiveDir_sub_grad_rpow hB hξ x₀ η θ (k + 1))
  rw [hfun_eq] at hdis; filter_upwards [hdis] with ω hω
  rw [hω]; refine integral_recursive_step_fiber_le hB hW (hη k) (hθ k).1 (hθ k).2 ?_
  dsimp only [Y, xSeq]
  rw [recursiveIter_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (hη k).le]
  exact mul_le_of_le_one_right (hη k).le (norm_normalizedDir_le_one _)

/-- Unconditional expectation recurrence for the recursive-momentum gradient estimator. -/
theorem integral_recursiveDir_sub_grad_rpow_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hW : WeaklyAverageSmoothAssumption G μ α L)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {η θ : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1) (k : ℕ) :
    (∫ ω, ‖recursiveDir G x₀ η θ ξ (k + 1) ω -
          ∇ f (recursiveIter G x₀ η θ ξ (k + 1) ω)‖ ^ α ∂P) ≤
      (1 - θ k) * (∫ ω, ‖recursiveDir G x₀ η θ ξ k ω -
            ∇ f (recursiveIter G x₀ η θ ξ k ω)‖ ^ α ∂P) +
        6 * (L₁ ^ α + L ^ α) * (η k) ^ α + 6 * σ ^ α * (θ k) ^ α := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  set C : ℝ := 6 * (L₁ ^ α + L ^ α) * (η k) ^ α + 6 * σ ^ α * (θ k) ^ α
  have herr := integrable_recursiveDir_sub_grad_rpow hB hξ x₀ η θ k
  have hrhs : Integrable (fun ω ↦ (1 - θ k) * ‖recursiveDir G x₀ η θ ξ k ω -
      ∇ f (recursiveIter G x₀ η θ ξ k ω)‖ ^ α + C) P :=
    (herr.const_mul (1 - θ k)).add (integrable_const C)
  have hle := integral_le_of_condExp_sampleFiltration_le hξ hrhs (by
    filter_upwards [condExp_recursiveDir_sub_grad_rpow_le hB hW hξ x₀ hη hθ k] with ω hω
    dsimp only [C]; linarith)
  rw [integral_add (herr.const_mul _) (integrable_const C), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hle
  dsimp only [C] at hle; linarith

/-- Conditional expectation Lyapunov descent inequality for `potentialSeq` along the
recursive-momentum iterates (`recursiveIter`, `recursiveDir`). -/
theorem condExp_potentialSeq_recursive_succ_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hW : WeaklyAverageSmoothAssumption G μ α L)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {η θ pSeq : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hp_pos : ∀ k, 0 < pSeq k)
    (hp_step : ∀ k, (1 - θ k) * pSeq (k + 1) ≤ (1 - θ k / 2) * pSeq k) (k : ℕ) :
    P[potentialSeq f α pSeq (recursiveIter G x₀ η θ ξ) (recursiveDir G x₀ η θ ξ) (k + 1) |
        sampleFiltration ξ k] ≤ᵐ[P]
      fun ω ↦ potentialSeq f α pSeq (recursiveIter G x₀ η θ ξ) (recursiveDir G x₀ η θ ξ) k ω -
        η k * ‖∇ f (recursiveIter G x₀ η θ ξ k ω)‖ + L₁ / 2 * (η k) ^ 2 +
        (α - 1) * (2 * η k) ^ (α / (α - 1)) /
          (α ^ (α / (α - 1)) * (θ k * pSeq k / 2) ^ (1 / (α - 1))) +
        6 * (L₁ ^ α + L ^ α) * (η k) ^ α * pSeq (k + 1) +
        6 * σ ^ α * (θ k) ^ α * pSeq (k + 1) := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hm := sampleFiltration_le hξ k
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let xSeq := recursiveIter G x₀ η θ ξ; let mSeq := recursiveDir G x₀ η θ ξ
  have hf_int := integrable_f_recursiveIter hB hξ x₀ η θ (k + 1)
  have herr_int := integrable_recursiveDir_sub_grad_rpow hB hξ x₀ η θ (k + 1)
  have hf_meas : StronglyMeasurable[sampleFiltration ξ k] (fun ω ↦ f (xSeq (k + 1) ω)) :=
    hB.continuous_f.stronglyMeasurable.comp_measurable
      (measurable_sampleFiltration_recursiveIter_succ hB.measurable_G x₀ η θ ξ k)
  rw [show potentialSeq f α pSeq xSeq mSeq (k + 1) = (fun ω ↦ f (xSeq (k + 1) ω)) +
      (pSeq (k + 1)) • (fun ω ↦ ‖mSeq (k + 1) ω - ∇ f (xSeq (k + 1) ω)‖ ^ α) by
    ext ω; simp [potentialSeq_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]]
  filter_upwards [condExp_add hf_int (herr_int.smul (pSeq (k + 1))) (sampleFiltration ξ k),
    condExp_smul (μ := P) (pSeq (k + 1))
      (fun ω ↦ ‖mSeq (k + 1) ω - ∇ f (xSeq (k + 1) ω)‖ ^ α) (sampleFiltration ξ k),
    condExp_recursiveDir_sub_grad_rpow_le hB hW hξ x₀ hη hθ k] with ω hadd hsmul hvr
  rw [hadd, Pi.add_apply, condExp_of_stronglyMeasurable hm hf_meas hf_int, hsmul,
    Pi.smul_apply, smul_eq_mul]
  have hmul_vr := mul_le_mul_of_nonneg_left hvr (hp_pos (k + 1)).le
  have hdesc := hB.apply_sub_normalizedDir_le (xSeq k ω) (mSeq k ω) (hη k)
  dsimp only [xSeq, mSeq] at hdesc; rw [← recursiveIter_succ, norm_sub_rev] at hdesc
  have hw_pos : 0 < θ k * pSeq k / 2 := by have := (hθ k).1; have := hp_pos k; positivity
  have hyoung := two_mul_mul_le_young hB.one_lt_α (hη k).le hw_pos
    (norm_nonneg (mSeq k ω - ∇ f (xSeq k ω)))
  have hp_err := mul_le_mul_of_nonneg_right (hp_step k)
    (Real.rpow_nonneg (norm_nonneg (mSeq k ω - ∇ f (xSeq k ω))) α)
  linarith [potentialSeq_apply f α pSeq xSeq mSeq k ω]

/-- Unconditional expectation Lyapunov descent inequality for `potentialSeq` along the
recursive-momentum iterates (`recursiveIter`, `recursiveDir`). -/
theorem integral_potentialSeq_recursive_succ_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hW : WeaklyAverageSmoothAssumption G μ α L)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {η θ pSeq : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hp_pos : ∀ k, 0 < pSeq k)
    (hp_step : ∀ k, (1 - θ k) * pSeq (k + 1) ≤ (1 - θ k / 2) * pSeq k) (k : ℕ) :
    (∫ ω, potentialSeq f α pSeq (recursiveIter G x₀ η θ ξ)
          (recursiveDir G x₀ η θ ξ) (k + 1) ω ∂P) ≤
      (∫ ω, potentialSeq f α pSeq (recursiveIter G x₀ η θ ξ)
            (recursiveDir G x₀ η θ ξ) k ω ∂P) -
        η k * (∫ ω, ‖∇ f (recursiveIter G x₀ η θ ξ k ω)‖ ∂P) + L₁ / 2 * (η k) ^ 2 +
        (α - 1) * (2 * η k) ^ (α / (α - 1)) /
          (α ^ (α / (α - 1)) * (θ k * pSeq k / 2) ^ (1 / (α - 1))) +
        6 * (L₁ ^ α + L ^ α) * (η k) ^ α * pSeq (k + 1) +
        6 * σ ^ α * (θ k) ^ α * pSeq (k + 1) := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  let xSeq := recursiveIter G x₀ η θ ξ; let mSeq := recursiveDir G x₀ η θ ξ
  set C : ℝ := L₁ / 2 * (η k) ^ 2 + (α - 1) * (2 * η k) ^ (α / (α - 1)) /
    (α ^ (α / (α - 1)) * (θ k * pSeq k / 2) ^ (1 / (α - 1))) +
    6 * (L₁ ^ α + L ^ α) * (η k) ^ α * pSeq (k + 1) + 6 * σ ^ α * (θ k) ^ α * pSeq (k + 1)
  have hpot := integrable_potentialSeq_recursive hB hξ x₀ η θ pSeq k
  have hgrad := integrable_norm_grad_recursiveIter hB hξ x₀ η θ k
  have hsub : Integrable (fun ω ↦ potentialSeq f α pSeq xSeq mSeq k ω -
      η k * ‖∇ f (xSeq k ω)‖) P := hpot.sub (hgrad.const_mul (η k))
  have hrhs : Integrable (fun ω ↦ (potentialSeq f α pSeq xSeq mSeq k ω -
      η k * ‖∇ f (xSeq k ω)‖) + C) P := hsub.add (integrable_const C)
  have hle := integral_le_of_condExp_sampleFiltration_le
    (X := potentialSeq f α pSeq xSeq mSeq (k + 1)) (k := k) hξ hrhs (by
      filter_upwards [condExp_potentialSeq_recursive_succ_le hB hW hξ x₀ hη hθ hp_pos hp_step k]
        with ω hω; dsimp only [xSeq, mSeq, C] at hω ⊢; linarith)
  rw [integral_add hsub (integrable_const C), integral_sub hpot (hgrad.const_mul (η k)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hle
  dsimp only [xSeq, mSeq, C] at hle; linarith

/-- Expectation identity `𝔼[‖∇ f(x^{ι_K})‖] = K⁻¹ ∑_{k=0}^{K-1} 𝔼[‖∇ f(x^k)‖]` for
`recursiveIter` under an independent uniform output index `ι_K`. -/
theorem integral_norm_grad_recursiveIter_uniformOutput
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hξ : IsIIDSample ξ μ P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) {K : ℕ} {ι_K : Ω → ℕ}
    (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (recursiveIter G x₀ η θ ξ (ι_K ω) ω)‖ ∂P) =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖∇ f (recursiveIter G x₀ η θ ξ k ω)‖ ∂P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  let ξCan : ℕ → (ℕ → Ξ) → Ξ := fun j s ↦ s j
  let ψ : ℕ → (ℕ → Ξ) → ℝ := fun k s ↦ ‖∇ f (recursiveIter G x₀ η θ ξCan k s)‖
  have hψ_meas : ∀ k < K, Measurable (ψ k) := fun k _ ↦ by
    have hle : sampleFiltration ξCan k ≤ (inferInstance : MeasurableSpace (ℕ → Ξ)) := by
      rw [sampleFiltration_def]
      exact TauCeti.Probability.blockSigma_le (Set.Iic k) (fun i _ ↦ measurable_pi_apply i)
    exact (hB.continuous_grad.measurable.comp
      ((measurable_sampleFiltration_recursiveIter hB.measurable_G x₀ η θ ξCan k).mono
        hle le_rfl)).norm
  have hψ_apply : ∀ k ω, ψ k (fun j ↦ ξ j ω) = ‖∇ f (recursiveIter G x₀ η θ ξ k ω)‖ :=
    fun k ω ↦ by simp only [ψ, ξCan, (recursiveIter_and_Dir_eq_canonical G x₀ η θ ξ k ω).1]
  have hψ_int : ∀ k < K, Integrable (fun ω ↦ ψ k (fun j ↦ ξ j ω)) P := fun k _ ↦ by
    simp_rw [hψ_apply k]; exact integrable_norm_grad_recursiveIter hB hξ x₀ η θ k
  simpa only [hψ_apply] using integral_comp_isUniformOutputIndex hξ.measurable hι hψ_meas hψ_int

private theorem young_equal_step_eq {θ p : ℝ} (hα : 1 < α) (hθ : 0 < θ) (hp : 0 < p) :
    (α - 1) * (2 * θ) ^ (α / (α - 1)) / (α ^ (α / (α - 1)) * (θ * p / 2) ^ (1 / (α - 1))) =
      (2 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) * (θ / p ^ (1 / (α - 1))) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα; set q : ℝ := α / (α - 1); set r : ℝ := 1 / (α - 1)
  have hθ_pow : θ ^ q = θ * θ ^ r := by
    nth_rw 2 [← Real.rpow_one θ]; rw [← Real.rpow_add hθ]; congr 1
    dsimp only [q, r]; field_simp (disch := linarith); ring
  have := (Real.rpow_pos_of_pos hα_pos q).ne'; have := (Real.rpow_pos_of_pos hθ r).ne'
  have := (Real.rpow_pos_of_pos hp r).ne'; have := (Real.rpow_pos_of_pos zero_lt_two r).ne'
  rw [Real.mul_rpow zero_le_two hθ.le, Real.div_rpow zero_le_two hα_pos.le q,
    Real.div_rpow (mul_nonneg hθ.le hp.le) zero_le_two r, Real.mul_rpow hθ.le hp.le, hθ_pow]
  field_simp

private theorem power_schedule_rate_le
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hW : WeaklyAverageSmoothAssumption G μ α L)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {θ pSeq : ℕ → ℝ} {a b d : ℝ} (hθ_eq : ∀ k, θ k = 1 / ((k : ℝ) + 1) ^ a)
    (hp_eq : ∀ k, pSeq k = ((k : ℝ) + 1) ^ b)
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (ha2 : 1 ≤ 2 * a) (hb₁ : b ≤ 1 / 3) (hd : 0 ≤ d)
    (hexp₁ : -a - b * (1 / (α - 1)) = d + (-1)) (hexp₂ : -a * α + b = d + (-1))
    {K : ℕ} (hK : 3 ≤ K) {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (recursiveIter G x₀ θ θ ξ (ι_K ω) ω)‖ ∂P) ≤
      2 * (f x₀ - fLow + σ ^ α + L₁ / 2) * Real.log (K : ℝ) / (K : ℝ) ^ (1 - a) +
        2 * ((2 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
            12 * (L₁ ^ α + L ^ α) + 12 * σ ^ α) * Real.log (K : ℝ) / (K : ℝ) ^ (1 - a - d) := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hα_pos : 0 < α := zero_lt_one.trans hB.one_lt_α
  have hsub_pos : 0 < α - 1 := sub_pos.mpr hB.one_lt_α
  have hθ_in : ∀ k, 0 < θ k ∧ θ k ≤ 1 := fun k ↦ by
    rw [hθ_eq k]
    have hr : 1 ≤ ((k : ℝ) + 1) ^ a :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) ha₀.le
    exact ⟨div_pos zero_lt_one (zero_lt_one.trans_le hr),
      (div_le_one (zero_lt_one.trans_le hr)).mpr hr⟩
  have hθ_anti : Antitone θ := fun i j hij ↦ by
    rw [hθ_eq i, hθ_eq j]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) a)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1) ha₀.le)
  have hp_pos : ∀ k, 0 < pSeq k := fun k ↦ (hp_eq k).symm ▸ Real.rpow_pos_of_pos (by positivity) b
  have hp_step : ∀ k, (1 - θ k) * pSeq (k + 1) ≤ (1 - θ k / 2) * pSeq k := fun k ↦ by
    rw [hθ_eq k, hp_eq (k + 1), hp_eq k]; exact (potWeight_step_and_two_mul ha₀ ha₁ hb₁ k).1
  have hp_two : ∀ k, pSeq (k + 1) ≤ 2 * pSeq k := fun k ↦ by
    rw [hp_eq (k + 1), hp_eq k]; exact (potWeight_step_and_two_mul ha₀ ha₁ hb₁ k).2
  let P_exp : ℕ → ℝ := fun k ↦
    ∫ ω, potentialSeq f α pSeq (recursiveIter G x₀ θ θ ξ) (recursiveDir G x₀ θ θ ξ) k ω ∂P
  let g_exp : ℕ → ℝ := fun k ↦ ∫ ω, ‖∇ f (recursiveIter G x₀ θ θ ξ k ω)‖ ∂P
  set C_YN : ℝ := (2 : ℝ) ^ (1 / (α - 1)) * (α - 1) * (2 / α) ^ (α / (α - 1)) +
    12 * (L₁ ^ α + L ^ α) + 12 * σ ^ α
  have hCYN_nn : 0 ≤ C_YN := by
    dsimp only [C_YN]; have := Real.rpow_nonneg hB.L₁_pos.le α
    have := Real.rpow_nonneg hW.L_pos.le α; have := Real.rpow_nonneg hB.σ_pos.le α; positivity
  set W : ℝ := (K : ℝ) ^ d; have h12a : (1 : ℝ) ≤ a * ((2 : ℕ) : ℝ) := by push_cast; linarith
  have hP0_le : P_exp 0 ≤ f x₀ + σ ^ α := by
    have hcent_int : Integrable (fun ω ↦ ‖G x₀ (ξ 0 ω) - ∇ f x₀‖ ^ α) P := by
      simpa [recursiveIter_zero, recursiveDir_zero] using
        integrable_recursiveDir_sub_grad_rpow hB hξ x₀ θ θ 0
    dsimp only [P_exp]; rw [show potentialSeq f α pSeq (recursiveIter G x₀ θ θ ξ)
        (recursiveDir G x₀ θ θ ξ) 0 = fun ω ↦ f x₀ + ‖G x₀ (ξ 0 ω) - ∇ f x₀‖ ^ α by
      ext ω; simp [potentialSeq_apply, hp_eq 0],
      integral_add (integrable_const (f x₀)) hcent_int, integral_const, probReal_univ, one_smul]
    linarith [integral_init_central_moment_le hB hξ x₀]
  have hPK_ge : fLow ≤ P_exp K := by
    simpa only [P_exp, integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const fLow)
        (integrable_potentialSeq_recursive hB hξ x₀ θ θ pSeq K) fun ω ↦ by
          rw [potentialSeq_apply]; linarith [hB.lower_bound (recursiveIter G x₀ θ θ ξ K ω),
            mul_nonneg (hp_pos K).le (Real.rpow_nonneg (norm_nonneg
              (recursiveDir G x₀ θ θ ξ K ω - ∇ f (recursiveIter G x₀ θ θ ξ K ω))) α)]
  have hstep_k : ∀ k ∈ Finset.range K, θ (K - 1) * g_exp k ≤
      P_exp k - P_exp (k + 1) + (L₁ / 2 + C_YN * W) * (1 / ((k : ℝ) + 1)) := fun k hk ↦ by
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hdesc := integral_potentialSeq_recursive_succ_le hB hW hξ x₀
      (fun j ↦ (hθ_in j).1) hθ_in hp_pos hp_step k
    rw [young_equal_step_eq hB.one_lt_α (hθ_in k).1 (hp_pos k)] at hdesc
    have hg_nn : 0 ≤ g_exp k := integral_nonneg fun _ ↦ norm_nonneg _
    have hθ_le := mul_le_mul_of_nonneg_right (hθ_anti (by omega : k ≤ K - 1)) hg_nn
    have hp2 := mul_le_mul_of_nonneg_left (hp_two k) (by
      have := Real.rpow_nonneg hB.L₁_pos.le α; have := Real.rpow_nonneg hW.L_pos.le α
      have := Real.rpow_nonneg hB.σ_pos.le α; have := Real.rpow_nonneg (hθ_in k).1.le α
      positivity : 0 ≤ (6 * (L₁ ^ α + L ^ α) + 6 * σ ^ α) * (θ k) ^ α)
    set t : ℝ := (k : ℝ) + 1; have ht_ge : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge
    have ht_le_K : t ≤ (K : ℝ) := by dsimp only [t]; exact_mod_cast Nat.succ_le_of_lt hk_lt
    have hsq : (θ k) ^ 2 ≤ 1 / t := by
      rw [hθ_eq k, one_div_pow, ← Real.rpow_natCast (t ^ a) 2, ← Real.rpow_mul ht_pos.le]
      exact one_div_le_one_div_of_le ht_pos
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht_ge h12a)
    have hy : θ k / (pSeq k) ^ (1 / (α - 1)) = t ^ d * (1 / t) := by
      rw [hθ_eq k, hp_eq k, ← Real.rpow_mul ht_pos.le, one_div (t ^ a), ← Real.rpow_neg ht_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos, ← sub_eq_add_neg,
        hexp₁, Real.rpow_add ht_pos, Real.rpow_neg_one, inv_eq_one_div]
    have hn : (θ k) ^ α * pSeq k = t ^ d * (1 / t) := by
      rw [hθ_eq k, hp_eq k, one_div (t ^ a), ← Real.rpow_neg ht_pos.le, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_add ht_pos, hexp₂, Real.rpow_add ht_pos, Real.rpow_neg_one, inv_eq_one_div]
    have htail : t ^ d * (1 / t) ≤ W * (1 / t) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht_pos.le ht_le_K hd) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hsq (div_nonneg hB.L₁_pos.le zero_le_two)
    have h2 := mul_le_mul_of_nonneg_left htail hCYN_nn
    dsimp only [P_exp, g_exp, t] at hdesc hθ_le hy hn h1 h2 ⊢; rw [hy] at hdesc
    have hnoise : (6 * (L₁ ^ α + L ^ α) + 6 * σ ^ α) * (θ k) ^ α * (2 * pSeq k) =
        (12 * (L₁ ^ α + L ^ α) + 12 * σ ^ α) * (((k : ℝ) + 1) ^ d * (1 / ((k : ℝ) + 1))) := by
      rw [← hn]; ring
    dsimp only [C_YN] at h2 ⊢; linarith
  have h1_log : 1 ≤ 2 * Real.log (K : ℝ) := by
    simpa using (Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega) : 0 ∈ Finset.range K)).trans
      (sum_range_inv_add_one_le_two_log hK)
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hnum_le : θ (K - 1) * ∑ k ∈ Finset.range K, g_exp k ≤
      (f x₀ - fLow + σ ^ α + L₁ / 2 + C_YN * W) * (2 * Real.log (K : ℝ)) := by
    have hsum := Finset.sum_le_sum hstep_k
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' P_exp K,
      ← Finset.mul_sum] at hsum
    have hC₀ := le_mul_of_one_le_right
      (show 0 ≤ f x₀ - fLow + σ ^ α by
        linarith [hB.lower_bound x₀, Real.rpow_pos_of_pos hB.σ_pos α]) h1_log
    have hCW := mul_le_mul_of_nonneg_left (sum_range_inv_add_one_le_two_log hK) (add_nonneg
      (div_nonneg hB.L₁_pos.le zero_le_two) (mul_nonneg hCYN_nn (Real.rpow_nonneg hK_pos.le d)))
    linarith
  have hKθ : (K : ℝ) * θ (K - 1) = (K : ℝ) ^ (1 - a) := by
    rw [hθ_eq (K - 1), show ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) by
      exact_mod_cast Nat.sub_add_cancel (by omega), one_div, ← Real.rpow_neg hK_pos.le]
    nth_rw 1 [← Real.rpow_one (K : ℝ)]; rw [← Real.rpow_add hK_pos, sub_eq_add_neg]
  set D₁ : ℝ := (K : ℝ) ^ (1 - a); have hD₁_pos : 0 < D₁ := Real.rpow_pos_of_pos hK_pos _
  have hW_div : W / D₁ = 1 / (K : ℝ) ^ (1 - a - d) := by
    dsimp only [W, D₁]; rw [div_eq_mul_inv, ← Real.rpow_neg hK_pos.le, ← Real.rpow_add hK_pos]
    symm; rw [one_div, ← Real.rpow_neg hK_pos.le]; congr 1; ring
  have hθ_ne := (hθ_in (K - 1)).1.ne'
  rw [integral_norm_grad_recursiveIter_uniformOutput hB hξ x₀ _ _ hι]
  calc (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, g_exp k
      = (θ (K - 1) * ∑ k ∈ Finset.range K, g_exp k) / D₁ := by rw [← hKθ]; field_simp
    _ ≤ (f x₀ - fLow + σ ^ α + L₁ / 2 + C_YN * W) * (2 * Real.log (K : ℝ)) / D₁ :=
          div_le_div_of_nonneg_right hnum_le hD₁_pos.le
    _ = 2 * (f x₀ - fLow + σ ^ α + L₁ / 2) * Real.log (K : ℝ) / D₁ +
          2 * C_YN * Real.log (K : ℝ) / (K : ℝ) ^ (1 - a - d) := by
          rw [← mul_one_div (2 * C_YN * Real.log (K : ℝ)), ← hW_div]; field_simp

/-- Expected gradient-norm rate bound `𝔼[‖∇ f(x^{ι_K})‖] ≤ M_α ln K / K^{(α - 1)/(2α - 1)}` for
the recursive-momentum iterates with known `α` and horizon `K ≥ 3`. -/
theorem recursive_known_rate_bound
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hW : WeaklyAverageSmoothAssumption G μ α L)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {K : ℕ} (hK : 3 ≤ K) {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (recursiveIter G x₀ (rmKnownStep α) (rmKnownStep α) ξ (ι_K ω) ω)‖ ∂P) ≤
      MAlphaRm f x₀ fLow L₁ L σ α * Real.log (K : ℝ) / (K : ℝ) ^ ((α - 1) / (2 * α - 1)) := by
  have hα₁ := hB.one_lt_α; have hden : 0 < 2 * α - 1 := by linarith
  have hrate := power_schedule_rate_le hB hW hξ x₀ (rmKnownStep_apply α)
    (rmKnownPotWeight_apply α) (div_pos (zero_lt_one.trans hα₁) hden)
    ((div_le_one hden).mpr (by linarith)) (by rw [mul_div_assoc', one_le_div hden]; linarith)
    (known_pot_exp_le hα₁ hB.α_le_two) le_rfl
    (by field_simp (disch := linarith); ring) (by field_simp (disch := linarith); ring) hK hι
  rw [sub_zero, show 1 - α / (2 * α - 1) = (α - 1) / (2 * α - 1) by
    field_simp (disch := linarith); ring, ← add_div] at hrate
  exact hrate.trans_eq (by rw [MAlphaRm_def]; ring)

/-- First-order oracle complexity bound for recursive momentum with known tail exponent `α`: for
any `ε ∈ (0, 1)` and any horizon `K` above the logarithmic complexity threshold, the uniformly
sampled iterate `x^{ι_K}` satisfies `𝔼[‖∇ f(x^{ι_K})‖] ≤ ε`. -/
theorem recursive_known_complexity
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hW : WeaklyAverageSmoothAssumption G μ α L)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {K : ℕ} {ι_K : Ω → ℕ}
    (hι : IsUniformOutputIndex P ξ K ι_K)
    (hK : max ((2 * (2 * α - 1) * MAlphaRm f x₀ fLow L₁ L σ α / ((α - 1) * ε) *
        Real.log (2 * (2 * α - 1) * MAlphaRm f x₀ fLow L₁ L σ α / ((α - 1) * ε))) ^
      ((2 * α - 1) / (α - 1))) 3 ≤ (K : ℝ)) :
    (∫ ω, ‖∇ f (recursiveIter G x₀ (rmKnownStep α) (rmKnownStep α) ξ (ι_K ω) ω)‖ ∂P) ≤ ε := by
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := (le_max_right _ _).trans hK
  have hsub : 0 < α - 1 := sub_pos.mpr hB.one_lt_α; have hden : 0 < 2 * α - 1 := by linarith
  have hM_ge : 4 ≤ MAlphaRm f x₀ fLow L₁ L σ α := by
    rw [MAlphaRm_def]; linarith [two_le_young_scaled hB.one_lt_α hB.α_le_two, hB.lower_bound x₀,
      Real.rpow_pos_of_pos hB.σ_pos α, hB.L₁_pos, Real.rpow_pos_of_pos hB.L₁_pos α,
      Real.rpow_pos_of_pos hW.L_pos α]
  refine (recursive_known_rate_bound hB hW hξ x₀ (by exact_mod_cast hK3) hι).trans
    (rate_term_le_of_four_le (2 * (2 * α - 1) * MAlphaRm f x₀ fLow L₁ L σ α / ((α - 1) * ε))
      hM_ge (div_pos hsub hden) ((div_lt_one hden).mpr (by linarith [hB.one_lt_α]))
      hε₀ hε₁ (by linarith) (by field_simp) ?_)
  rw [show 1 / ((α - 1) / (2 * α - 1)) = (2 * α - 1) / (α - 1) by field_simp]
  exact (le_max_left _ _).trans hK

/-- Expected gradient-norm rate bound
`𝔼[‖∇ f(x^{ι_K})‖] ≤ M̃_α ln K / K^{1/3} + M̂_α ln K / K^{2(α - 1)/(3α)}` for the
recursive-momentum iterates with unknown `α` and horizon `K ≥ 3`. -/
theorem recursive_unknown_rate_bound
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hW : WeaklyAverageSmoothAssumption G μ α L)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {K : ℕ} (hK : 3 ≤ K) {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (recursiveIter G x₀ rmUnknownStep rmUnknownStep ξ (ι_K ω) ω)‖ ∂P) ≤
      MAlphaRmTilde f x₀ fLow L₁ σ α * Real.log (K : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 3) +
        MAlphaRmHat L₁ L σ α * Real.log (K : ℝ) / (K : ℝ) ^ (2 * (α - 1) / (3 * α)) := by
  have hα₁ := hB.one_lt_α; have hα₂ := hB.α_le_two; have h3α : 0 < 3 * α := by linarith
  have hrate := power_schedule_rate_le hB hW hξ x₀ rmUnknownStep_apply
    (rmUnknownPotWeight_apply α) (by norm_num) (by norm_num) (by norm_num)
    (unknown_pot_exp_le hα₁ hα₂) (div_nonneg (sub_nonneg.mpr hα₂) h3α.le)
    (by field_simp (disch := linarith); ring) (by field_simp (disch := linarith); ring) hK hι
  rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num,
    show (1 : ℝ) / 3 - (2 - α) / (3 * α) = 2 * (α - 1) / (3 * α) by
      field_simp (disch := linarith); ring, ← MAlphaRmTilde_def, ← MAlphaRmHat_def] at hrate
  exact hrate

/-- First-order oracle complexity bound for recursive momentum without prior knowledge of the tail
exponent `α`: for any `ε ∈ (0, 1)` and any horizon `K` above the two-regime logarithmic complexity
threshold, the uniformly sampled iterate `x^{ι_K}` satisfies `𝔼[‖∇ f(x^{ι_K})‖] ≤ ε`. -/
theorem recursive_unknown_complexity
    (hB : BasicAssumption f G μ fLow L₁ σ α) (hW : WeaklyAverageSmoothAssumption G μ α L)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {K : ℕ} {ι_K : Ω → ℕ}
    (hι : IsUniformOutputIndex P ξ K ι_K)
    (hK : max (max ((12 * MAlphaRmTilde f x₀ fLow L₁ σ α / ε *
          Real.log (12 * MAlphaRmTilde f x₀ fLow L₁ σ α / ε)) ^ 3)
        ((6 * α * MAlphaRmHat L₁ L σ α / ((α - 1) * ε) *
          Real.log (6 * α * MAlphaRmHat L₁ L σ α / ((α - 1) * ε))) ^
          (3 * α / (2 * (α - 1))))) 3 ≤ (K : ℝ)) :
    (∫ ω, ‖∇ f (recursiveIter G x₀ rmUnknownStep rmUnknownStep ξ (ι_K ω) ω)‖ ∂P) ≤ ε := by
  have hK3 : (3 : ℝ) ≤ K := (le_max_right _ _).trans hK; have hK_pos : 0 < (K : ℝ) := by linarith
  have hrate := recursive_unknown_rate_bound hB hW hξ x₀ (by exact_mod_cast hK3) hι
  set M_tilde : ℝ := MAlphaRmTilde f x₀ fLow L₁ σ α
  have hMt_pos : 0 < M_tilde := by
    rw [show M_tilde = _ from MAlphaRmTilde_def ..]
    linarith [hB.lower_bound x₀, Real.rpow_pos_of_pos hB.σ_pos α, hB.L₁_pos]
  have hterm₁ : M_tilde * Real.log (K : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 3) ≤ ε / 2 := by
    set u₁ : ℝ := ε / (12 * M_tilde)
    have hinv₁ := rpow_neg_mul_log_le_of_one_le (β := (1 : ℝ) / 3) (u := u₁) (v := (K : ℝ))
      (by norm_num) (by norm_num) (by dsimp only [u₁]; positivity) (by linarith) (fun _ ↦ by
        rw [show (1 : ℝ) / ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          one_div, show u₁⁻¹ = 12 * M_tilde / ε by dsimp only [u₁]; field_simp]
        exact ((le_max_left _ _).trans (le_max_left _ _)).trans hK)
    calc M_tilde * Real.log (K : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 3)
        = M_tilde * ((K : ℝ) ^ (-((1 : ℝ) / 3)) * Real.log (K : ℝ)) := by
          rw [Real.rpow_neg hK_pos.le, inv_mul_eq_div, mul_div_assoc']
      _ ≤ M_tilde * (2 * u₁ / ((1 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hinv₁ hMt_pos.le
      _ = ε / 2 := by dsimp only [u₁]; field_simp; ring
  have hsub_pos : 0 < α - 1 := sub_pos.mpr hB.one_lt_α; have hα_pos : 0 < α := by linarith
  have hMh_ge : 4 ≤ MAlphaRmHat L₁ L σ α := by
    rw [MAlphaRmHat_def]; linarith [two_le_young_scaled hB.one_lt_α hB.α_le_two,
      Real.rpow_pos_of_pos hB.L₁_pos α, Real.rpow_pos_of_pos hW.L_pos α,
      Real.rpow_pos_of_pos hB.σ_pos α]
  have hterm₂ : MAlphaRmHat L₁ L σ α * Real.log (K : ℝ) /
      (K : ℝ) ^ (2 * (α - 1) / (3 * α)) ≤ ε / 2 := by
    refine rate_term_le_of_four_le (6 * α * MAlphaRmHat L₁ L σ α / ((α - 1) * ε))
      hMh_ge (by positivity) (by rw [div_lt_one (by positivity)]; linarith [hB.α_le_two])
      (half_pos hε₀) (by linarith) hK_pos (by field_simp; ring) ?_
    rw [show 1 / (2 * (α - 1) / (3 * α)) = 3 * α / (2 * (α - 1)) by field_simp]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  linarith

end RecursiveAnalysis

end Papers.arxiv_2506_11214
