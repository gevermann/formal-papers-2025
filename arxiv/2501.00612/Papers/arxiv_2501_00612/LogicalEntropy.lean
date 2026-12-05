module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Lastras, Barry M. Trager, Jonathan
   Lenchner, Wojciech Szpankowski, Chai Wah Wu, Mark S. Squillante, Alexander Gray, "Breaking
   through the classical Shannon entropy limit: A new frontier through logical semantics",
   arXiv:2501.00612 (v1), https://arxiv.org/abs/2501.00612v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen

/-!
# Logical Semantic Entropy and Analytic Bounds

This module defines the logical semantic entropy $\Lambda(a, b)$ introduced by Lastras et al.
(`arXiv:2501.00612v1`) and establishes its foundational analytic, convexity, combinatorial, and
information-theoretic properties:

1. **Definition and symmetries**: `Papers.arxiv_2501_00612.logicalSemanticEntropy`, boundary
   vanishing at zero, symmetry $\Lambda(a, b) = \Lambda(b, a)$, and diagonal normalization
   $\Lambda(a, a) = 2a$.
2. **Binary and $q$-ary entropy bridges**: exact identities relating $\Lambda(a, b)$ to
   `Real.binEntropy` and `Real.qaryEntropyBase`, plus the complement identity
   $\Lambda(p, 1 - p) = H_2(p)$.
3. **Positivity, upper bound, continuity, and derivatives**: $\Lambda(a, b) \ge 0$ with strict
   positivity for $a, b > 0$, sharp upper bound $\Lambda(a, b) \le a + b$ with equality iff
   $a = b$, joint continuity on $[0, \infty)^2$, and partial derivatives
   $\partial_a \Lambda(a, b) = \log_2((a + b) / a)$ and
   $\partial_b \Lambda(a, b) = \log_2((a + b) / b)$.
4. **Coordinate monotonicity**: weak and strict monotonicity of $\Lambda(a, b)$ in each argument.
5. **Homogeneity, superadditivity, concavity, and Jensen's inequality**: positive homogeneity
   $\Lambda(ca, cb) = c \Lambda(a, b)$, superadditivity
   $\Lambda(a_1, b_1) + \Lambda(a_2, b_2) \le \Lambda(a_1 + a_2, b_1 + b_2)$, joint concavity on
   $[0, \infty)^2$, and finite Jensen inequality.
6. **Combinatorial and information-theoretic inequalities**: binomial upper bound
   $\binom{a + b}{a} \le 2^{\Lambda(a, b)}$, the variational binary-entropy lower bound
   $\Lambda(p_s, p_r - p_q) \le p_r (h_2((p_s + (p_q - p_s)q)/p_r) - ((p_q - p_s)/p_r) h_2(q))$,
   the Less-is-More strict cost reduction and reconstructed kernel-size bounds, and the Price of
   Misinformation threshold $p_r < 1/2$ and divergence as $p_r \to p_s^+$.

## Main declarations
* `Papers.arxiv_2501_00612.logicalSemanticEntropy`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_def`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_zero_left`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_zero_right`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_symm`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_self`.
* `Papers.arxiv_2501_00612.logicalSemanticEntropy_eq_mul_binEntropy`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_eq_mul_qaryEntropyBase`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_complement`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_eq_sub_logb`.
* `Papers.arxiv_2501_00612.logicalSemanticEntropy_nonneg`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_pos`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_eq_zero_iff`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_le_add`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_eq_add_iff`,
  `Papers.arxiv_2501_00612.continuousOn_logicalSemanticEntropy`,
  `Papers.arxiv_2501_00612.hasDerivAt_logicalSemanticEntropy_left`,
  `Papers.arxiv_2501_00612.hasDerivAt_logicalSemanticEntropy_right`.
* `Papers.arxiv_2501_00612.logicalSemanticEntropy_mono_left`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_strictMono_left`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_mono_right`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_strictMono_right`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_mono`.
* `Papers.arxiv_2501_00612.logicalSemanticEntropy_smul`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_div`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_add_le`,
  `Papers.arxiv_2501_00612.logicalSemanticEntropy_concave`,
  `Papers.arxiv_2501_00612.concaveOn_logicalSemanticEntropy`,
  `Papers.arxiv_2501_00612.sum_mul_logicalSemanticEntropy_le`,
  `Papers.arxiv_2501_00612.sum_logicalSemanticEntropy_le`.
* `Papers.arxiv_2501_00612.choose_le_two_rpow_logicalSemanticEntropy`,
  `Papers.arxiv_2501_00612.binEntropy_convex_sub_ge_logicalSemanticEntropy`,
  `Papers.arxiv_2501_00612.less_is_more_strict_lt`,
  `Papers.arxiv_2501_00612.less_is_more_le`,
  `Papers.arxiv_2501_00612.less_is_more_reconstructed_size_between`,
  `Papers.arxiv_2501_00612.misinformation_gt_ignorance_iff`,
  `Papers.arxiv_2501_00612.tendsto_misinformation_div_ignorance_atTop`.

## Source correspondence
* `science_arxiv_submission_12-31-24.tex` (`arXiv:2501.00612v1`):
  * Eq. (1): `logicalSemanticEntropy` and basic monotonicity/symmetry identities.
  * `\label{thm:core}`: `choose_le_two_rpow_logicalSemanticEntropy`,
    `binEntropy_convex_sub_ge_logicalSemanticEntropy`, and `sum_mul_logicalSemanticEntropy_le`.
  * *The Less is More paradox*: `less_is_more_strict_lt`, `less_is_more_le`, and
    `less_is_more_reconstructed_size_between`.
  * *The price of misinformation*: `misinformation_gt_ignorance_iff` and
    `tendsto_misinformation_div_ignorance_atTop`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2501_00612

/-! ### Definition and Basic Identities -/

section Definition

/-- Logical semantic entropy $\Lambda(a, b) = a \log_2((a + b) / a) + b \log_2((a + b) / b)$. -/
noncomputable def logicalSemanticEntropy (a b : ℝ) : ℝ :=
  a * Real.logb 2 ((a + b) / a) + b * Real.logb 2 ((a + b) / b)

/-- Definitional expansion of `logicalSemanticEntropy`. -/
theorem logicalSemanticEntropy_def (a b : ℝ) :
    logicalSemanticEntropy a b =
      a * Real.logb 2 ((a + b) / a) + b * Real.logb 2 ((a + b) / b) := rfl

@[simp]
theorem logicalSemanticEntropy_zero_left (b : ℝ) : logicalSemanticEntropy 0 b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [logicalSemanticEntropy]
  · simp [logicalSemanticEntropy, div_self hb]

@[simp]
theorem logicalSemanticEntropy_zero_right (a : ℝ) : logicalSemanticEntropy a 0 = 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [logicalSemanticEntropy]
  · simp [logicalSemanticEntropy, div_self ha]

/-- Symmetry of logical semantic entropy in its two arguments. -/
theorem logicalSemanticEntropy_symm (a b : ℝ) :
    logicalSemanticEntropy a b = logicalSemanticEntropy b a := by
  simp only [logicalSemanticEntropy, add_comm]

@[simp]
theorem logicalSemanticEntropy_self {a : ℝ} (ha : 0 ≤ a) :
    logicalSemanticEntropy a a = 2 * a := by
  rcases ha.eq_or_lt with rfl | ha0
  · simp
  · have hdiv : (a + a) / a = 2 := by
      field_simp [ha0.ne']
      ring
    have hlog : Real.logb 2 2 = 1 := by
      rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
    rw [logicalSemanticEntropy_def, hdiv, hlog]
    ring

end Definition

/-! ### Binary and $q$-ary Entropy Bridges -/

section EntropyBridges

/-- Expresses `logicalSemanticEntropy a b` in terms of `Real.binEntropy` on `[0, ∞) × [0, ∞)`. -/
theorem logicalSemanticEntropy_eq_mul_binEntropy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logicalSemanticEntropy a b = (a + b) * Real.binEntropy (a / (a + b)) / Real.log 2 := by
  rcases ha.eq_or_lt with rfl | ha0
  · simp
  rcases hb.eq_or_lt with rfl | hb0
  · simp [div_self ha0.ne']
  have hab : 0 < a + b := add_pos ha0 hb0
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1sub : 1 - a / (a + b) = b / (a + b) := by
    rw [one_sub_div hab.ne', add_sub_cancel_left]
  rw [logicalSemanticEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1sub]
  simp only [Real.negMulLog_def, Real.logb, Real.log_div hab.ne' ha0.ne',
    Real.log_div hab.ne' hb0.ne', Real.log_div ha0.ne' hab.ne', Real.log_div hb0.ne' hab.ne']
  field_simp [hab.ne', hlog2]
  ring

/-- Expresses `logicalSemanticEntropy a b` in terms of base-`2` normalized entropy
`Real.qaryEntropyBase 2` on `[0, ∞) × [0, ∞)`. -/
theorem logicalSemanticEntropy_eq_mul_qaryEntropyBase {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logicalSemanticEntropy a b = (a + b) * Real.qaryEntropyBase 2 (a / (a + b)) := by
  rw [logicalSemanticEntropy_eq_mul_binEntropy ha hb, Real.qaryEntropyBase_def,
    Real.qaryEntropy_two, Nat.cast_ofNat, mul_div_assoc]

/-- Evaluates `logicalSemanticEntropy` on complementary probabilities `p` and `1 - p` in `[0, 1]`.
-/
theorem logicalSemanticEntropy_complement {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    logicalSemanticEntropy p (1 - p) = Real.qaryEntropyBase 2 p := by
  rw [logicalSemanticEntropy_eq_mul_qaryEntropyBase hp0 (sub_nonneg.mpr hp1), add_sub_cancel,
    div_one, one_mul]

/-- Expanded base-`2` logarithmic form of `logicalSemanticEntropy` on nonnegative arguments. -/
theorem logicalSemanticEntropy_eq_sub_logb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logicalSemanticEntropy a b =
      (a + b) * Real.logb 2 (a + b) - a * Real.logb 2 a - b * Real.logb 2 b := by
  rcases ha.eq_or_lt with rfl | ha0
  · simp
  rcases hb.eq_or_lt with rfl | hb0
  · simp
  have hab : 0 < a + b := add_pos ha0 hb0
  rw [logicalSemanticEntropy_def]
  simp only [Real.logb, Real.log_div hab.ne' ha0.ne', Real.log_div hab.ne' hb0.ne']
  ring

end EntropyBridges

/-! ### Nonnegativity, Upper Bound, Continuity, and Derivatives -/

section AnalyticProperties

/-- Logical semantic entropy is nonnegative on `[0, ∞) × [0, ∞)`. -/
theorem logicalSemanticEntropy_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ logicalSemanticEntropy a b := by
  rw [logicalSemanticEntropy_eq_mul_binEntropy ha hb]
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have hp0 : 0 ≤ a / (a + b) := div_nonneg ha hab
  have hp1 : a / (a + b) ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right hb) hab
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact div_nonneg (mul_nonneg hab (Real.binEntropy_nonneg hp0 hp1)) hlog

/-- Logical semantic entropy is strictly positive when both arguments are strictly positive. -/
theorem logicalSemanticEntropy_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < logicalSemanticEntropy a b := by
  rw [logicalSemanticEntropy_eq_mul_binEntropy ha.le hb.le]
  have hab : 0 < a + b := add_pos ha hb
  have hp0 : 0 < a / (a + b) := div_pos ha hab
  have hp1 : a / (a + b) < 1 := (div_lt_one hab).mpr (lt_add_of_pos_right a hb)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_pos (mul_pos hab (Real.binEntropy_pos hp0 hp1)) hlog

/-- On `[0, ∞) × [0, ∞)`, `logicalSemanticEntropy a b` vanishes iff `a = 0` or `b = 0`. -/
theorem logicalSemanticEntropy_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logicalSemanticEntropy a b = 0 ↔ a = 0 ∨ b = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    exact (logicalSemanticEntropy_pos (lt_of_le_of_ne ha (Ne.symm hne.1))
      (lt_of_le_of_ne hb (Ne.symm hne.2))).ne' h
  · rintro (rfl | rfl) <;> simp

/-- Linear upper bound `logicalSemanticEntropy a b ≤ a + b` on `[0, ∞) × [0, ∞)`. -/
theorem logicalSemanticEntropy_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logicalSemanticEntropy a b ≤ a + b := by
  rw [logicalSemanticEntropy_eq_mul_binEntropy ha hb]
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (a + b) * Real.binEntropy (a / (a + b)) / Real.log 2
      ≤ (a + b) * Real.log 2 / Real.log 2 := by
        gcongr
        exact Real.binEntropy_le_log_two
    _ = a + b := mul_div_cancel_right₀ (a + b) hlog.ne'

/-- On `[0, ∞) × [0, ∞)`, `logicalSemanticEntropy a b = a + b` if and only if `a = b`. -/
theorem logicalSemanticEntropy_eq_add_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logicalSemanticEntropy a b = a + b ↔ a = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
    · linarith
    · rw [logicalSemanticEntropy_eq_mul_binEntropy ha hb] at h
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hbin : Real.binEntropy (a / (a + b)) = Real.log 2 := by
        have hmul : (a + b) * Real.binEntropy (a / (a + b)) = (a + b) * Real.log 2 := by
          calc
            (a + b) * Real.binEntropy (a / (a + b))
              = (a + b) * Real.binEntropy (a / (a + b)) / Real.log 2 * Real.log 2 :=
                (div_mul_cancel₀ _ hlog.ne').symm
            _ = (a + b) * Real.log 2 := by rw [h]
        exact mul_left_cancel₀ hab_pos.ne' hmul
      have hhalf : a / (a + b) = 2⁻¹ := Real.binEntropy_eq_log_two.mp hbin
      rw [div_eq_iff hab_pos.ne'] at hhalf
      linarith
  · rintro rfl
    rw [logicalSemanticEntropy_self ha]
    ring

/-- Joint continuity of `logicalSemanticEntropy` on the nonnegative quadrant `[0, ∞) × [0, ∞)`. -/
theorem continuousOn_logicalSemanticEntropy :
    ContinuousOn (fun p : ℝ × ℝ ↦ logicalSemanticEntropy p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  intro p hp
  rcases hp with ⟨hp1, hp2⟩
  rw [Set.mem_Ici] at hp1 hp2
  rcases eq_or_lt_of_le (add_nonneg hp1 hp2) with hab0 | hab_pos
  · have hp0 : p = (0, 0) := Prod.ext (by linarith) (by linarith)
    rw [hp0, ContinuousWithinAt, logicalSemanticEntropy_zero_left]
    have hadd : ContinuousWithinAt (fun q : ℝ × ℝ ↦ q.1 + q.2)
        (Set.Ici 0 ×ˢ Set.Ici 0) (0, 0) :=
      (continuous_fst.add continuous_snd).continuousWithinAt
    rw [ContinuousWithinAt, zero_add] at hadd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hadd ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with q hq
      exact logicalSemanticEntropy_nonneg hq.1 hq.2
    · filter_upwards [eventually_mem_nhdsWithin] with q hq
      exact logicalSemanticEntropy_le_add hq.1 hq.2
  · let g : ℝ × ℝ → ℝ :=
      fun q ↦ (q.1 + q.2) * Real.binEntropy (q.1 / (q.1 + q.2)) / Real.log 2
    have hg_cont : ContinuousAt g p := by
      have hsum : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 + q.2) p :=
        (continuous_fst.add continuous_snd).continuousAt
      have hdiv : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 / (q.1 + q.2)) p :=
        continuous_fst.continuousAt.div hsum hab_pos.ne'
      exact (hsum.mul (Real.binEntropy_continuous.continuousAt.comp hdiv)).div_const _
    refine hg_cont.continuousWithinAt.congr ?_ ?_
    · intro q hq
      exact logicalSemanticEntropy_eq_mul_binEntropy hq.1 hq.2
    · exact logicalSemanticEntropy_eq_mul_binEntropy hp1 hp2

/-- Partial derivative of `logicalSemanticEntropy` with respect to its first argument on
`(0, ∞) × (0, ∞)`. -/
theorem hasDerivAt_logicalSemanticEntropy_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x ↦ logicalSemanticEntropy x b) (Real.logb 2 ((a + b) / a)) a := by
  let g : ℝ → ℝ :=
    fun x ↦ ((x + b) * Real.log (x + b) - x * Real.log x - b * Real.log b) / Real.log 2
  have heq : (fun x ↦ logicalSemanticEntropy x b) =ᶠ[𝓝 a] g := by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    rw [Set.mem_Ioi] at hx
    rw [logicalSemanticEntropy_eq_sub_logb hx.le hb.le]
    simp only [g, Real.logb]
    ring
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have h1 : HasDerivAt (fun x ↦ x + b) 1 a := (hasDerivAt_id a).add_const b
  have h2 : HasDerivAt (fun x ↦ Real.log (x + b)) (1 / (a + b)) a := h1.log hab
  have h3 : HasDerivAt (fun x ↦ (x + b) * Real.log (x + b))
      (1 * Real.log (a + b) + (a + b) * (1 / (a + b))) a := h1.mul h2
  have h4 : HasDerivAt (fun x ↦ x * Real.log x) (1 * Real.log a + a * a⁻¹) a :=
    (hasDerivAt_id a).mul (Real.hasDerivAt_log ha.ne')
  have h5 : HasDerivAt g
      ((1 * Real.log (a + b) + (a + b) * (1 / (a + b)) -
        (1 * Real.log a + a * a⁻¹)) / Real.log 2) a :=
    ((h3.sub h4).sub_const (b * Real.log b)).div_const (Real.log 2)
  have hval :
      (1 * Real.log (a + b) + (a + b) * (1 / (a + b)) -
        (1 * Real.log a + a * a⁻¹)) / Real.log 2 = Real.logb 2 ((a + b) / a) := by
    rw [Real.logb, Real.log_div hab ha.ne']
    field_simp [hab, ha.ne', hlog2]
    ring
  exact (hval ▸ h5).congr_of_eventuallyEq heq

/-- Partial derivative of `logicalSemanticEntropy` with respect to its second argument on
`(0, ∞) × (0, ∞)`. -/
theorem hasDerivAt_logicalSemanticEntropy_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun y ↦ logicalSemanticEntropy a y) (Real.logb 2 ((a + b) / b)) b := by
  simpa only [logicalSemanticEntropy_symm, add_comm] using
    hasDerivAt_logicalSemanticEntropy_left hb ha

end AnalyticProperties

/-! ### Monotonicity in Each Variable -/

section Monotonicity

/-- Strict monotonicity of `logicalSemanticEntropy` in its first argument when `0 < b`. -/
theorem logicalSemanticEntropy_strictMono_left {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ < a₂)
    (hb : 0 < b) : logicalSemanticEntropy a₁ b < logicalSemanticEntropy a₂ b := by
  have hmap : ContinuousOn (fun x : ℝ ↦ (x, b)) (Set.Ici 0) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hmaps : Set.MapsTo (fun x : ℝ ↦ (x, b)) (Set.Ici 0) (Set.Ici 0 ×ˢ Set.Ici 0) :=
    fun x hx ↦ ⟨hx, hb.le⟩
  have hcont : ContinuousOn (fun x ↦ logicalSemanticEntropy x b) (Set.Ici 0) :=
    continuousOn_logicalSemanticEntropy.comp hmap hmaps
  have hpos : ∀ x ∈ interior (Set.Ici 0), 0 < deriv (fun x ↦ logicalSemanticEntropy x b) x := by
    rw [interior_Ici]
    intro x hx
    rw [Set.mem_Ioi] at hx
    rw [(hasDerivAt_logicalSemanticEntropy_left hx hb).deriv, Real.logb]
    have hgt1 : 1 < (x + b) / x := (one_lt_div hx).mpr (lt_add_of_pos_right x hb)
    exact div_pos (Real.log_pos hgt1) (Real.log_pos (by norm_num))
  exact strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hpos ha₁ (ha₁.trans ha.le) ha

/-- Weak monotonicity of `logicalSemanticEntropy` in its first argument on `[0, ∞)`. -/
theorem logicalSemanticEntropy_mono_left {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hb : 0 ≤ b) : logicalSemanticEntropy a₁ b ≤ logicalSemanticEntropy a₂ b := by
  rcases hb.eq_or_lt with rfl | hb0
  · simp
  rcases ha.eq_or_lt with rfl | ha0
  · exact le_rfl
  · exact (logicalSemanticEntropy_strictMono_left ha₁ ha0 hb0).le

/-- Strict monotonicity of `logicalSemanticEntropy` in its second argument when `0 < a`. -/
theorem logicalSemanticEntropy_strictMono_right {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 ≤ b₁)
    (hb : b₁ < b₂) : logicalSemanticEntropy a b₁ < logicalSemanticEntropy a b₂ := by
  rw [logicalSemanticEntropy_symm a b₁, logicalSemanticEntropy_symm a b₂]
  exact logicalSemanticEntropy_strictMono_left hb₁ hb ha

/-- Weak monotonicity of `logicalSemanticEntropy` in its second argument on `[0, ∞)`. -/
theorem logicalSemanticEntropy_mono_right {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (hb₁ : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) : logicalSemanticEntropy a b₁ ≤ logicalSemanticEntropy a b₂ := by
  rw [logicalSemanticEntropy_symm a b₁, logicalSemanticEntropy_symm a b₂]
  exact logicalSemanticEntropy_mono_left hb₁ hb ha

/-- Joint monotonicity of `logicalSemanticEntropy` in both arguments on `[0, ∞) × [0, ∞)`. -/
theorem logicalSemanticEntropy_mono {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    logicalSemanticEntropy a₁ b₁ ≤ logicalSemanticEntropy a₂ b₂ :=
  (logicalSemanticEntropy_mono_left ha₁ ha hb₁).trans
    (logicalSemanticEntropy_mono_right (ha₁.trans ha) hb₁ hb)

end Monotonicity

/-! ### Homogeneity, Superadditivity, Concavity, and Jensen's Inequality -/

section Concavity

/-- Positive homogeneity of degree `1` for `logicalSemanticEntropy` on `[0, ∞) × [0, ∞)`. -/
theorem logicalSemanticEntropy_smul {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logicalSemanticEntropy (c * a) (c * b) = c * logicalSemanticEntropy a b := by
  rcases hc.eq_or_lt with rfl | hc0
  · simp
  rcases ha.eq_or_lt with rfl | ha0
  · simp
  rcases hb.eq_or_lt with rfl | hb0
  · simp
  have h1 : (c * a + c * b) / (c * a) = (a + b) / a := by
    rw [← mul_add, mul_div_mul_left _ _ hc0.ne']
  have h2 : (c * a + c * b) / (c * b) = (a + b) / b := by
    rw [← mul_add, mul_div_mul_left _ _ hc0.ne']
  rw [logicalSemanticEntropy_def, logicalSemanticEntropy_def, h1, h2]
  ring

/-- Scaling `logicalSemanticEntropy` by division by a nonnegative scalar `c`. -/
theorem logicalSemanticEntropy_div {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logicalSemanticEntropy (a / c) (b / c) = logicalSemanticEntropy a b / c := by
  simpa only [div_eq_inv_mul] using logicalSemanticEntropy_smul (inv_nonneg.mpr hc) ha hb

/-- Joint concavity of `logicalSemanticEntropy` on `[0, ∞) × [0, ∞)`. -/
theorem logicalSemanticEntropy_concave {θ a₁ b₁ a₂ b₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    θ * logicalSemanticEntropy a₁ b₁ + (1 - θ) * logicalSemanticEntropy a₂ b₂ ≤
      logicalSemanticEntropy (θ * a₁ + (1 - θ) * a₂) (θ * b₁ + (1 - θ) * b₂) := by
  rcases eq_or_lt_of_le (add_nonneg ha₁ hb₁) with hS1 | hS1
  · have ha10 : a₁ = 0 := by linarith
    have hb10 : b₁ = 0 := by linarith
    subst ha10; subst hb10
    simp only [logicalSemanticEntropy_zero_left, mul_zero, zero_add]
    rw [logicalSemanticEntropy_smul (sub_nonneg.mpr hθ1) ha₂ hb₂]
  rcases eq_or_lt_of_le (add_nonneg ha₂ hb₂) with hS2 | hS2
  · have ha20 : a₂ = 0 := by linarith
    have hb20 : b₂ = 0 := by linarith
    subst ha20; subst hb20
    simp only [logicalSemanticEntropy_zero_left, mul_zero, add_zero]
    rw [logicalSemanticEntropy_smul hθ0 ha₁ hb₁]
  rcases hθ0.eq_or_lt with rfl | hθ_pos
  · simp
  rcases hθ1.eq_or_lt with rfl | hθ_lt1
  · simp
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  set S₁ : ℝ := a₁ + b₁
  set S₂ : ℝ := a₂ + b₂
  set S : ℝ := (θ * a₁ + (1 - θ) * a₂) + (θ * b₁ + (1 - θ) * b₂)
  have hS_eq : S = θ * S₁ + (1 - θ) * S₂ := by
    dsimp [S, S₁, S₂]
    ring
  have hS_pos : 0 < S := by
    rw [hS_eq]
    positivity
  set α : ℝ := θ * S₁ / S
  set β : ℝ := (1 - θ) * S₂ / S
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    rw [← add_div, ← hS_eq, div_self hS_pos.ne']
  have hp₁ : a₁ / S₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha₁ hS1.le, div_le_one_of_le₀ (le_add_of_nonneg_right hb₁) hS1.le⟩
  have hp₂ : a₂ / S₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha₂ hS2.le, div_le_one_of_le₀ (le_add_of_nonneg_right hb₂) hS2.le⟩
  have hcomb : α * (a₁ / S₁) + β * (a₂ / S₂) = (θ * a₁ + (1 - θ) * a₂) / S := by
    dsimp [α, β]
    field_simp [hS_pos.ne', hS1.ne', hS2.ne']
  have hconc :=
    (Real.strictConcaveOn_qaryEntropyBase (q := 2) (by decide)).concaveOn.2
      hp₁ hp₂ hα_pos.le hβ_pos.le hαβ
  simp only [smul_eq_mul] at hconc
  rw [hcomb] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hS_pos.le
  rw [logicalSemanticEntropy_eq_mul_qaryEntropyBase ha₁ hb₁,
    logicalSemanticEntropy_eq_mul_qaryEntropyBase ha₂ hb₂,
    logicalSemanticEntropy_eq_mul_qaryEntropyBase
      (add_nonneg (mul_nonneg hθ0 ha₁) (mul_nonneg h1mθ.le ha₂))
      (add_nonneg (mul_nonneg hθ0 hb₁) (mul_nonneg h1mθ.le hb₂))]
  have hlhs : S * (α * Real.qaryEntropyBase 2 (a₁ / S₁) +
      β * Real.qaryEntropyBase 2 (a₂ / S₂)) =
      θ * (S₁ * Real.qaryEntropyBase 2 (a₁ / S₁)) +
        (1 - θ) * (S₂ * Real.qaryEntropyBase 2 (a₂ / S₂)) := by
    dsimp [α, β]
    field_simp [hS_pos.ne']
  linarith [hlhs, hmul]

/-- Superadditivity of `logicalSemanticEntropy` on `[0, ∞) × [0, ∞)`. -/
theorem logicalSemanticEntropy_add_le {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    logicalSemanticEntropy a₁ b₁ + logicalSemanticEntropy a₂ b₂ ≤
      logicalSemanticEntropy (a₁ + a₂) (b₁ + b₂) := by
  have h := logicalSemanticEntropy_concave (θ := 1 / 2) (by norm_num) (by norm_num)
    ha₁ hb₁ ha₂ hb₂
  have h1 : (1 / 2 : ℝ) * a₁ + (1 - 1 / 2) * a₂ = (1 / 2) * (a₁ + a₂) := by ring
  have h2 : (1 / 2 : ℝ) * b₁ + (1 - 1 / 2) * b₂ = (1 / 2) * (b₁ + b₂) := by ring
  rw [h1, h2, logicalSemanticEntropy_smul (by norm_num) (add_nonneg ha₁ ha₂)
    (add_nonneg hb₁ hb₂)] at h
  linarith

/-- `ConcaveOn` formulation of joint concavity of `logicalSemanticEntropy` on `[0, ∞) × [0, ∞)`. -/
theorem concaveOn_logicalSemanticEntropy :
    ConcaveOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0) (fun p : ℝ × ℝ ↦ logicalSemanticEntropy p.1 p.2) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ θ₁ θ₂ hθ₁ hθ₂ hsum
  have hθ₂_eq : θ₂ = 1 - θ₁ := by linarith
  subst hθ₂_eq
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
    logicalSemanticEntropy_concave hθ₁ (by linarith) ha₁ hb₁ ha₂ hb₂

/-- Finite Jensen inequality for `logicalSemanticEntropy` on `[0, ∞) × [0, ∞)`. -/
theorem sum_mul_logicalSemanticEntropy_le {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, w i * logicalSemanticEntropy (a i) (b i) ≤
      logicalSemanticEntropy (∑ i ∈ s, w i * a i) (∑ i ∈ s, w i * b i) := by
  have h := concaveOn_logicalSemanticEntropy.le_map_sum hw hsum
    (p := fun i ↦ (a i, b i)) (fun i hi ↦ ⟨ha i hi, hb i hi⟩)
  simpa only [smul_eq_mul, Prod.smul_mk, Prod.fst_sum, Prod.snd_sum] using h

/-- Finite-sum superadditivity of `logicalSemanticEntropy` on `[0, ∞) × [0, ∞)`. -/
theorem sum_logicalSemanticEntropy_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, logicalSemanticEntropy (a i) (b i) ≤
      logicalSemanticEntropy (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
    have ha_s : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hb_s : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    exact (add_le_add_right (ih ha_s hb_s) _).trans
      (logicalSemanticEntropy_add_le (ha x (Finset.mem_insert_self x s))
        (hb x (Finset.mem_insert_self x s)) (Finset.sum_nonneg ha_s) (Finset.sum_nonneg hb_s))

end Concavity

/-! ### Combinatorial and Information-Theoretic Inequalities -/

section InformationInequalities

/-- Exponential logical-entropy upper bound on binomial coefficients:
$\binom{a + b}{a} \le 2^{\Lambda(a, b)}$. -/
theorem choose_le_two_rpow_logicalSemanticEntropy (a b : ℕ) :
    (Nat.choose (a + b) a : ℝ) ≤ (2 : ℝ) ^ logicalSemanticEntropy (a : ℝ) (b : ℝ) := by
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simp
  · have hsp := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2)
      (n := a + b) (m := a) (by decide) hab (Nat.le_add_right a b)
    have hvol : (TauCeti.hammingSphereVolume 2 (a + b) a : ℝ) = (Nat.choose (a + b) a : ℝ) := by
      rw [TauCeti.hammingSphereVolume_def]
      simp
    rw [hvol, Nat.cast_add] at hsp
    rwa [logicalSemanticEntropy_eq_mul_qaryEntropyBase (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

/-- Variational binary-entropy lower bound used in the converse proof: for `0 ≤ p_s ≤ p_q ≤ p_r`,
`0 < p_r`, and `0 ≤ q ≤ 1`,
$\Lambda(p_s, p_r - p_q) \le p_r (h_2((p_s + (p_q - p_s)q)/p_r) - ((p_q - p_s)/p_r) h_2(q)) /
\log 2$. -/
theorem binEntropy_convex_sub_ge_logicalSemanticEntropy {p_s p_q p_r q : ℝ}
    (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) (hr : 0 < p_r)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    logicalSemanticEntropy p_s (p_r - p_q) ≤
      p_r * ((Real.binEntropy ((p_s + (p_q - p_s) * q) / p_r) -
        ((p_q - p_s) / p_r) * Real.binEntropy q) / Real.log 2) := by
  have hqp : 0 ≤ p_q - p_s := sub_nonneg.mpr hsq
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hadd := logicalSemanticEntropy_add_le hs (sub_nonneg.mpr hqr)
    (mul_nonneg hqp hq0) (mul_nonneg hqp h1q)
  have hsum1 : (p_s + (p_q - p_s) * q) + ((p_r - p_q) + (p_q - p_s) * (1 - q)) = p_r := by ring
  have hterm1 :
      logicalSemanticEntropy (p_s + (p_q - p_s) * q) ((p_r - p_q) + (p_q - p_s) * (1 - q)) =
        p_r * Real.binEntropy ((p_s + (p_q - p_s) * q) / p_r) / Real.log 2 := by
    rw [logicalSemanticEntropy_eq_mul_binEntropy
      (add_nonneg hs (mul_nonneg hqp hq0))
      (add_nonneg (sub_nonneg.mpr hqr) (mul_nonneg hqp h1q)), hsum1]
  have hterm2 :
      logicalSemanticEntropy ((p_q - p_s) * q) ((p_q - p_s) * (1 - q)) =
        p_r * (((p_q - p_s) / p_r) * Real.binEntropy q) / Real.log 2 := by
    rcases hqp.eq_or_lt with hqp0 | hqp_pos
    · rw [← hqp0]
      simp
    · have hsum2 : (p_q - p_s) * q + (p_q - p_s) * (1 - q) = p_q - p_s := by ring
      rw [logicalSemanticEntropy_eq_mul_binEntropy (mul_nonneg hqp hq0) (mul_nonneg hqp h1q),
        hsum2, mul_div_cancel_left₀ q hqp_pos.ne']
      have hpr_mul : p_r * ((p_q - p_s) / p_r) = p_q - p_s := mul_div_cancel₀ _ hr.ne'
      rw [← mul_assoc, hpr_mul]
  rw [hterm1, hterm2] at hadd
  have hrhs :
      p_r * ((Real.binEntropy ((p_s + (p_q - p_s) * q) / p_r) -
        ((p_q - p_s) / p_r) * Real.binEntropy q) / Real.log 2) =
        p_r * Real.binEntropy ((p_s + (p_q - p_s) * q) / p_r) / Real.log 2 -
          p_r * (((p_q - p_s) / p_r) * Real.binEntropy q) / Real.log 2 := by ring
  rw [hrhs]
  linarith

/-- Strict Less-is-More inequality: when `0 < p_s < p_q < p_r`, the semantic communication cost
$\Lambda(p_s, p_r - p_q)$ is strictly smaller than both sending the sender's full knowledge
$\Lambda(p_s, p_r - p_s)$ and sending the query directly $\Lambda(p_q, p_r - p_q)$. -/
theorem less_is_more_strict_lt {p_s p_q p_r : ℝ} (hs : 0 < p_s) (hsq : p_s < p_q)
    (hqr : p_q < p_r) :
    logicalSemanticEntropy p_s (p_r - p_q) <
      min (logicalSemanticEntropy p_s (p_r - p_s)) (logicalSemanticEntropy p_q (p_r - p_q)) :=
  lt_min
    (logicalSemanticEntropy_strictMono_right hs (sub_nonneg.mpr hqr.le) (by linarith))
    (logicalSemanticEntropy_strictMono_left hs.le hsq (sub_pos.mpr hqr))

/-- Weak Less-is-More inequality for `0 ≤ p_s ≤ p_q ≤ p_r`. -/
theorem less_is_more_le {p_s p_q p_r : ℝ} (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) :
    logicalSemanticEntropy p_s (p_r - p_q) ≤
      min (logicalSemanticEntropy p_s (p_r - p_s)) (logicalSemanticEntropy p_q (p_r - p_q)) :=
  le_min
    (logicalSemanticEntropy_mono_right hs (sub_nonneg.mpr hqr) (by linarith))
    (logicalSemanticEntropy_mono_left hs hsq (sub_nonneg.mpr hqr))

/-- In the Less-is-More regime `0 < p_s < p_q < p_r`, the effective reconstructed kernel size
$p_r p_s / (p_s + p_r - p_q)$ lies strictly between $p_s$ and $p_q$, so the receiver learns
strictly more than the query while strictly less than the sender's full knowledge. -/
theorem less_is_more_reconstructed_size_between {p_s p_q p_r : ℝ}
    (hs : 0 < p_s) (hsq : p_s < p_q) (hqr : p_q < p_r) :
    p_s < p_r * p_s / (p_s + p_r - p_q) ∧ p_r * p_s / (p_s + p_r - p_q) < p_q := by
  have hd : 0 < p_s + p_r - p_q := by linarith
  refine ⟨(lt_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩
  · nlinarith
  · have hprod : 0 < (p_r - p_q) * (p_q - p_s) := mul_pos (sub_pos.mpr hqr) (sub_pos.mpr hsq)
    linarith [show p_q * (p_s + p_r - p_q) - p_r * p_s = (p_r - p_q) * (p_q - p_s) by ring]

/-- Misinformation versus ignorance threshold: for `0 < p_s ≤ p_r` with `p_s + p_r ≤ 1`,
correcting misinformation costs strictly more than resolving ignorance
($\Lambda(p_s, p_r - p_s) < \Lambda(p_s, 1 - p_r - p_s)$) if and only if $p_r < 1 / 2$. -/
theorem misinformation_gt_ignorance_iff {p_s p_r : ℝ}
    (hs : 0 < p_s) (hsr : p_s ≤ p_r) (hsum : p_s + p_r ≤ 1) :
    logicalSemanticEntropy p_s (p_r - p_s) < logicalSemanticEntropy p_s (1 - p_r - p_s) ↔
      p_r < 1 / 2 := by
  refine ⟨fun hlt ↦ ?_, fun hr ↦ ?_⟩
  · by_contra! hge
    exact hlt.not_ge (logicalSemanticEntropy_mono_right hs.le (by linarith) (by linarith))
  · exact logicalSemanticEntropy_strictMono_right hs (sub_nonneg.mpr hsr) (by linarith)

/-- Divergence of the misinformation-to-ignorance cost ratio as the receiver becomes maximally
opinionated ($p_r \to p_s^+$) for $0 < p_s < 1/2$. -/
theorem tendsto_misinformation_div_ignorance_atTop {p_s : ℝ} (hs : 0 < p_s) (hs2 : 2 * p_s < 1) :
    Filter.Tendsto
      (fun p_r ↦
        logicalSemanticEntropy p_s (1 - p_r - p_s) / logicalSemanticEntropy p_s (p_r - p_s))
      (nhdsWithin p_s (Set.Ioi p_s)) Filter.atTop := by
  let L : ℝ := logicalSemanticEntropy p_s (1 - 2 * p_s)
  have hL : 0 < L := logicalSemanticEntropy_pos hs (by linarith)
  have hnum : Filter.Tendsto (fun p_r ↦ logicalSemanticEntropy p_s (1 - p_r - p_s))
      (nhdsWithin p_s (Set.Ioi p_s)) (𝓝 L) := by
    have hmem : Set.Ioo p_s (1 - p_s) ∈ nhdsWithin p_s (Set.Ioi p_s) :=
      Ioo_mem_nhdsGT (by linarith)
    have hmap : Filter.Tendsto (fun p_r : ℝ ↦ (p_s, 1 - p_r - p_s))
        (nhdsWithin p_s (Set.Ioi p_s))
        (nhdsWithin (p_s, 1 - 2 * p_s) (Set.Ici 0 ×ˢ Set.Ici 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun p_r : ℝ ↦ (p_s, 1 - p_r - p_s)) :=
          continuous_const.prodMk ((continuous_const.sub continuous_id).sub continuous_const)
        have hlim : Filter.Tendsto (fun p_r : ℝ ↦ (p_s, 1 - p_r - p_s))
            (𝓝 p_s) (𝓝 (p_s, 1 - 2 * p_s)) := by
          simpa [show 1 - p_s - p_s = 1 - 2 * p_s by ring] using hcont.tendsto p_s
        exact hlim.mono_left nhdsWithin_le_nhds
      · filter_upwards [hmem] with p_r hp
        rw [Set.mem_Ioo] at hp
        exact ⟨Set.mem_Ici.mpr hs.le, Set.mem_Ici.mpr (by linarith [hp.2])⟩
    have hc := continuousOn_logicalSemanticEntropy (p_s, 1 - 2 * p_s)
      ⟨Set.mem_Ici.mpr hs.le, Set.mem_Ici.mpr (by linarith)⟩
    exact hc.tendsto.comp hmap
  have hden : Filter.Tendsto (fun p_r ↦ logicalSemanticEntropy p_s (p_r - p_s))
      (nhdsWithin p_s (Set.Ioi p_s)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hmap : Filter.Tendsto (fun p_r : ℝ ↦ (p_s, p_r - p_s))
          (nhdsWithin p_s (Set.Ioi p_s)) (nhdsWithin (p_s, 0) (Set.Ici 0 ×ˢ Set.Ici 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hcont : Continuous (fun p_r : ℝ ↦ (p_s, p_r - p_s)) :=
            continuous_const.prodMk (continuous_id.sub continuous_const)
          have hlim : Filter.Tendsto (fun p_r : ℝ ↦ (p_s, p_r - p_s)) (𝓝 p_s) (𝓝 (p_s, 0)) := by
            simpa using hcont.tendsto p_s
          exact hlim.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with p_r hp
          rw [Set.mem_Ioi] at hp
          exact ⟨Set.mem_Ici.mpr hs.le, Set.mem_Ici.mpr (sub_nonneg.mpr hp.le)⟩
      have hc := continuousOn_logicalSemanticEntropy (p_s, 0)
        ⟨Set.mem_Ici.mpr hs.le, Set.mem_Ici.mpr le_rfl⟩
      have hcomp : Filter.Tendsto (fun p_r ↦ logicalSemanticEntropy p_s (p_r - p_s))
          (nhdsWithin p_s (Set.Ioi p_s)) (𝓝 (logicalSemanticEntropy p_s 0)) :=
        hc.tendsto.comp hmap
      rwa [logicalSemanticEntropy_zero_right] at hcomp
    · filter_upwards [self_mem_nhdsWithin] with p_r hp
      rw [Set.mem_Ioi] at hp ⊢
      exact logicalSemanticEntropy_pos hs (sub_pos.mpr hp)
  have hprod := hnum.pos_mul_atTop hL hden.inv_tendsto_nhdsGT_zero
  simpa only [div_eq_mul_inv, Pi.inv_apply] using hprod

end InformationInequalities

end Papers.arxiv_2501_00612
