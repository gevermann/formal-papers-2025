module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandip Kumar Maiti, Satyajit Sahoo,
   Gorachand Chakraborty, "Convexity of the Berezin range of operators on
   $\mathcal{H}_\gamma(\mathbb{D})$", arXiv:2505.24495, https://arxiv.org/abs/2505.24495. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24495.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.IntermediateValue

/-!
# Berezin Range and Convexity for Rank-One Monomial Operators on $\mathcal{H}_\gamma(\mathbb{D})$

Computes the Berezin transform, Berezin range, and convexity for
$T(f) = \langle f, z^m \rangle z^n$ on $\mathcal{H}_\gamma(\mathbb{D})$ ($\gamma > 0$), covering
$m = n$, $m \ne n$, Hardy/Bergman cases, $\gamma$-limits, symmetry, and Case-1 repairs.

## Main declarations

* Equal-power transforms and ranges (`berezinTransform_rankOneOp_monomial_one`, `thm_3_1`,
  `remark_3_1_hardy_bergman`, `remark_3_1_monotone_and_limits`,
  `berezinTransform_rankOneOp_monomial_same`, `thm_3_2`, `thm_3_2_zero`,
  `remark_3_2_hardy_bergman`, `remark_3_2_monotone_and_limit`, `table_1_scaled_monomial`).
* Projection counterexample and repair (`paperProjApprox`, `_def`, `_apply`,
  `opNorm_paperProjApprox`, `example_3_2_disproof`, `example_3_2_paper_berezinRange`,
  `trueOrthoProjMonomial`, `_def`, `_apply`, `example_3_2_repaired`).
* Distinct-power closed-disc theory and consequences (`diffPowerRadius`, `_def`, `_pos`, `_comm`,
  `berezinTransform_rankOneOp_monomial_lt`, `berezinTransform_rankOneOp_monomial_gt`,
  `thm_3_7_case2_formula_disproof`, `thm_3_7_open_disc_disproof`, `thm_3_7_ne`, `thm_3_7`,
  `remark_3_7_symmetry`, `remark_3_7_hardy_bergman`, `cor_3_2`, `cor_3_3`,
  `example_L802_disproof`, `example_L802_repaired`, `remark_L811_limit`).

## Source correspondence

* Thm 3.1 (`\label{th:(f,z)z}`, `main.tex:245-264`), Remarks 3.1–3.2 (`main.tex:265-270`):
  `berezinTransform_rankOneOp_monomial_one`, `thm_3_1`, `remark_3_1_*`.
* Thm 3.2 (`\label{th:same integral power}`, `main.tex:301-320`), Remarks 3.3–3.4
  (`main.tex:321-326`), Table 1 Row 3 (`main.tex:1031`): `berezinTransform_rankOneOp_monomial_same`,
  `thm_3_2`, `thm_3_2_zero`, `remark_3_2_*`, `table_1_scaled_monomial`.
* Ex 3.2 (`main.tex:671-686`): `paperProjApprox`, `example_3_2_*`, `trueOrthoProjMonomial`.
* Thm 3.7 (`\label{th:different integral power}`, `main.tex:715-781`), Remarks 3.8–3.10
  (`main.tex:782-789, 811-813`), Cors 3.2–3.3 (`main.tex:790-801`), Ex 3.3 (`main.tex:802-804`):
  `diffPowerRadius`, `berezinTransform_rankOneOp_monomial_{lt,gt}`, `thm_3_7*`, `remark_3_7_*`,
  `cor_3_2`, `cor_3_3`, `example_L802_*`, `remark_L811_limit`.

## Formalization Notes

* **Theorem 3.2 (`n = 0` convention edge case, `main.tex:301-303`)**: `thm_3_2_zero` records the
  $n = 0$ formula $(0, 1]$ under $\mathbb{N} = \{0, 1, \dots\}$ (paper uses $\mathbb{N}_{\ge 1}$).
* **Example 3.2 (`main.tex:671-686`)**: $(k+1)\langle f, z^k \rangle z^k$ is an orthogonal
  projection only for $\gamma = 2$ or $k = 0$; at $\gamma = 1, k = 1$, $\|P\| = 2 \ne 1$ and
  $P^2 \ne P$. Repair: $\beta_k(\gamma)^{-1}\langle f, z^k \rangle z^k$.
* **Theorem 3.7, Case 2, Remark 3.9, and Example 3.3 (`main.tex:715-804`)**: for $m \ne n$,
  radius $R = (2\gamma/(m+n+2\gamma))^\gamma ((m+n)/(m+n+2\gamma))^{(m+n)/2}$ is attained at
  $|\lambda| = \sqrt{(m+n)/(m+n+2\gamma)} < 1$, so the range is $\overline{B}(0, R)$ not
  $\mathbb{D}_R$ (likewise for $\gamma = 1, 2$ and $\gamma = 1/2, m = 2, n = 3$); Case 2
  (`main.tex:766`) prints $\lambda^{m-n}$ instead of $\overline{\lambda}^{m-n}$.
-/

public section

noncomputable section

open Complex (WeightedHardySpace)
open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Papers.arxiv_2505_24495

namespace Papers.arxiv_2505_24495

/-! ### Private Real-Calculus and Scaling Helpers -/

private lemma convex_ofReal_image_of_convex {s : Set ℝ} (hs : Convex ℝ s) :
    Convex ℝ (((↑) : ℝ → ℂ) '' s) := by
  simpa using hs.linear_image (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).toLinearMap

private lemma convex_real_mul_image {c : ℝ} {s : Set ℂ} (hs : Convex ℝ s) :
    Convex ℝ ((fun z : ℂ ↦ (c : ℂ) * z) '' s) :=
  hs.linear_image
    { toFun := fun z ↦ (c : ℂ) * z, map_add' := fun _ _ ↦ mul_add _ _ _,
      map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring }

private lemma rpow_one_sub_mul_rpow_le {α γ t : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ γ * t ^ α ≤ (γ / (α + γ)) ^ γ * (α / (α + γ)) ^ α := by
  have hS : 0 < α + γ := add_pos hα hγ
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · rw [Real.zero_rpow hα.ne', mul_zero]; positivity
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · rw [sub_self, Real.zero_rpow hγ.ne', zero_mul]; positivity
  have h1t : 0 < 1 - t := sub_pos.mpr ht1'
  let u : ℝ := (α + γ) * (1 - t) / γ
  let v : ℝ := (α + γ) * t / α
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hexp : u ^ γ * v ^ α ≤ 1 := by
    have hmul := add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hγ.le)
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv) hα.le)
    have hzero : γ * (u - 1) + α * (v - 1) = 0 := by
      dsimp only [u, v]; field_simp [hγ.ne', hα.ne']; ring
    rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv, ← Real.exp_add, ← Real.exp_zero,
      mul_comm (Real.log u) γ, mul_comm (Real.log v) α]
    exact Real.exp_le_exp.mpr (by linarith)
  have hdecomp : u ^ γ * v ^ α =
      ((α + γ) / γ) ^ γ * ((α + γ) / α) ^ α * ((1 - t) ^ γ * t ^ α) := by
    rw [show u = (α + γ) / γ * (1 - t) by dsimp only [u]; ring,
      show v = (α + γ) / α * t by dsimp only [v]; ring,
      Real.mul_rpow (by positivity) h1t.le, Real.mul_rpow (by positivity) ht0'.le]; ring
  calc (1 - t) ^ γ * t ^ α
      = (((α + γ) / γ) ^ γ * ((α + γ) / α) ^ α)⁻¹ * (u ^ γ * v ^ α) := by
        rw [hdecomp]; field_simp [(by positivity : ((α + γ) / γ) ^ γ ≠ 0),
          (by positivity : ((α + γ) / α) ^ α ≠ 0)]
    _ ≤ (((α + γ) / γ) ^ γ * ((α + γ) / α) ^ α)⁻¹ * 1 := by gcongr
    _ = (γ / (α + γ)) ^ γ * (α / (α + γ)) ^ α := by
        rw [mul_one, mul_inv, ← Real.inv_rpow (by positivity), inv_div,
          ← Real.inv_rpow (by positivity), inv_div]

private lemma same_power_peak_eq {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    (γ / ((n : ℝ) + γ)) ^ γ * ((n : ℝ) / ((n : ℝ) + γ)) ^ n =
      γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hng_pos : 0 < (n : ℝ) + γ := by positivity
  rw [Real.div_rpow hγ.le hng_pos.le, div_pow, div_mul_div_comm,
    ← Real.rpow_natCast ((n : ℝ) + γ) n, ← Real.rpow_add hng_pos, add_comm γ (n : ℝ)]

private lemma one_sub_rpow_mul_pow_le {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ γ * t ^ n ≤ γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ) := by
  have hle := rpow_one_sub_mul_rpow_le (Nat.cast_pos.mpr hn) hγ ht0 ht1
  rwa [Real.rpow_natCast, Real.rpow_natCast, same_power_peak_eq hγ hn] at hle

private lemma one_sub_rpow_mul_pow_at_peak {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    (1 - (n : ℝ) / ((n : ℝ) + γ)) ^ γ * ((n : ℝ) / ((n : ℝ) + γ)) ^ n =
      γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ) := by
  have hng : (n : ℝ) + γ ≠ 0 := by positivity
  rw [show 1 - (n : ℝ) / ((n : ℝ) + γ) = γ / ((n : ℝ) + γ) by field_simp [hng]; ring,
    same_power_peak_eq hγ hn]

private lemma same_power_max_strictAntiOn {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun γ : ℝ ↦ γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ))
      (Set.Ioi 0) := by
  intro γ₁ (hγ₁ : 0 < γ₁) γ₂ (hγ₂ : 0 < γ₂) hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t : ℝ := (n : ℝ) / ((n : ℝ) + γ₂)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hmid : (1 - t) ^ γ₂ * t ^ n < (1 - t) ^ γ₁ * t ^ n :=
    mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr ht1) (by linarith) hlt)
      (pow_pos ht0 n)
  linarith [(one_sub_rpow_mul_pow_at_peak hγ₂ hn).symm,
    one_sub_rpow_mul_pow_le hγ₁ hn ht0.le ht1.le]

private lemma same_power_max_tendsto_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun γ : ℝ ↦ γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ))
      atTop (𝓝 0) := by
  have hbound : ∀ᶠ γ : ℝ in atTop,
      γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ) ∈
        Set.Icc 0 (((n : ℝ) / ((n : ℝ) + γ)) ^ n) := by
    refine eventually_atTop.mpr ⟨1, fun γ hγ ↦ ?_⟩
    have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨by positivity, ?_⟩
    rw [← same_power_peak_eq hγ0 hn]
    exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hγ0.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [zero_pow (Nat.ne_zero_of_lt hn)] using
      (tendsto_const_nhds.div_atTop
        ((tendsto_const_nhds (x := (n : ℝ))).add_atTop tendsto_id)).pow n)
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private lemma berezinTransform_real_smul {β : ℕ → ℝ} [Complex.IsDiscWeight β] (c : ℝ)
    (T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β)
    {lam : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform ((c : ℂ) • T) lam = (c : ℂ) * berezinTransform T lam := by
  rw [berezinTransform_apply_of_mem_ball _ hlam, berezinTransform_apply_of_mem_ball _ hlam,
    smul_apply, inner_smul_right]

private lemma berezinRange_real_smul_eq {β : ℕ → ℝ} [Complex.IsDiscWeight β] (c : ℝ)
    (T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β) :
    berezinRange ((c : ℂ) • T) = (fun z : ℂ ↦ (c : ℂ) * z) '' berezinRange T := by
  refine Set.ext fun w ↦ ?_
  simp only [mem_berezinRange_iff, Set.mem_image]
  exact ⟨fun ⟨lam, hlam, h⟩ ↦ ⟨berezinTransform T lam, ⟨lam, hlam, rfl⟩,
      by rw [← h, berezinTransform_real_smul c T hlam]⟩,
    fun ⟨_, ⟨lam, hlam, rfl⟩, h⟩ ↦ ⟨lam, hlam, by rw [← h, berezinTransform_real_smul c T hlam]⟩⟩

/-! ### Equal-Power Rank-One Operators and Accompanying Remarks -/

/-- Exact formula for the Berezin transform of the rank-one monomial operator
$f \mapsto \langle f, z^n \rangle z^n$ on $\mathcal{H}_\gamma(\mathbb{D})$ for all $n$. -/
theorem berezinTransform_rankOneOp_monomial_same {γ : ℝ} (hγ : 0 < γ) (n : ℕ) {lam : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) n)
          (WeightedHardySpace.monomial (hγWeight γ) n)) lam =
      (((1 - ‖lam‖ ^ 2) ^ γ * ‖lam‖ ^ (2 * n) : ℝ) : ℂ) := by
  rw [berezinTransform_rankOneOp_hγWeight hγ _ _ hlam,
    WeightedHardySpace.monomial_apply_of_mem _ n hlam, map_pow, ← mul_pow,
    Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul,
    Complex.ofReal_mul]

/-- Exact formula for the Berezin transform of the rank-one monomial operator
$f \mapsto \langle f, z \rangle z$ on $\mathcal{H}_\gamma(\mathbb{D})$. -/
theorem berezinTransform_rankOneOp_monomial_one {γ : ℝ} (hγ : 0 < γ) {lam : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) 1)
          (WeightedHardySpace.monomial (hγWeight γ) 1)) lam =
      (((1 - ‖lam‖ ^ 2) ^ γ * ‖lam‖ ^ 2 : ℝ) : ℂ) := by
  simpa using berezinTransform_rankOneOp_monomial_same hγ 1 hlam

/-- Characterization and convexity of the Berezin range of $f \mapsto \langle f, z^n \rangle z^n$
on $\mathcal{H}_\gamma(\mathbb{D})$ for positive exponent $n \ge 1$. -/
theorem thm_3_2 {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    berezinRange
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) n)
          (WeightedHardySpace.monomial (hγWeight γ) n)) =
        ((↑) : ℝ → ℂ) ''
          Set.Icc 0 (γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ)) ∧
      Convex ℝ
        (berezinRange
          (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) n)
            (WeightedHardySpace.monomial (hγWeight γ) n))) := by
  let T := rankOneOp (WeightedHardySpace.monomial (hγWeight γ) n)
    (WeightedHardySpace.monomial (hγWeight γ) n)
  let M : ℝ := γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ)
  have hrange : berezinRange T = ((↑) : ℝ → ℂ) '' Set.Icc 0 M := by
    refine Set.ext fun w ↦ ?_
    simp only [mem_berezinRange_iff, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      have hlam_lt : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
      have h1 : 0 ≤ (1 - ‖lam‖ ^ 2) ^ γ := Real.rpow_nonneg (by nlinarith [norm_nonneg lam]) γ
      rw [berezinTransform_rankOneOp_monomial_same hγ n hlam]
      refine ⟨(1 - ‖lam‖ ^ 2) ^ γ * ‖lam‖ ^ (2 * n), ⟨mul_nonneg h1 (by positivity), ?_⟩, rfl⟩
      rw [pow_mul]
      exact one_sub_rpow_mul_pow_le hγ hn (sq_nonneg _) (by nlinarith [norm_nonneg lam])
    · rintro ⟨y, ⟨hy0, hyM⟩, rfl⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      let rPeak : ℝ := Real.sqrt ((n : ℝ) / ((n : ℝ) + γ))
      let f : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ γ * r ^ (2 * n)
      have hf_cont : ContinuousOn f (Set.Icc 0 rPeak) :=
        (((continuous_const.sub (continuous_id.pow 2)).rpow_const
          (fun _ ↦ Or.inr hγ.le)).mul (continuous_id.pow (2 * n))).continuousOn
      obtain ⟨r, ⟨hr0, hr_le⟩, hfr⟩ := intermediate_value_Icc (Real.sqrt_nonneg _) hf_cont
        (by rw [show f 0 = 0 by simp [f, zero_pow (by positivity : 2 * n ≠ 0)],
          show f rPeak = M by
            dsimp only [f]
            rw [pow_mul, Real.sq_sqrt (by positivity), one_sub_rpow_mul_pow_at_peak hγ hn]]
            exact ⟨hy0, hyM⟩)
      have hlam_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0, ← Real.sqrt_one]
        exact hr_le.trans_lt
          (Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr (by linarith)))
      refine ⟨(r : ℂ), hlam_ball, by
        rw [berezinTransform_rankOneOp_monomial_same hγ n hlam_ball, Complex.norm_real,
          Real.norm_of_nonneg hr0]
        exact congrArg ((↑) : ℝ → ℂ) hfr⟩
  exact ⟨hrange, hrange ▸ convex_ofReal_image_of_convex (convex_Icc 0 M)⟩

/-- At $n = 0$, the rank-one operator $f \mapsto \langle f, 1 \rangle 1$ has half-open
Berezin range $(0, 1]$, which is convex and strictly smaller than $[0, 1]$. -/
theorem thm_3_2_zero {γ : ℝ} (hγ : 0 < γ) :
    berezinRange
          (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) 0)
            (WeightedHardySpace.monomial (hγWeight γ) 0)) =
        ((↑) : ℝ → ℂ) '' Set.Ioc 0 1 ∧
      Convex ℝ
        (berezinRange
          (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) 0)
            (WeightedHardySpace.monomial (hγWeight γ) 0))) ∧
      berezinRange
          (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) 0)
            (WeightedHardySpace.monomial (hγWeight γ) 0)) ≠
        ((↑) : ℝ → ℂ) '' Set.Icc 0 1 := by
  let T := rankOneOp (WeightedHardySpace.monomial (hγWeight γ) 0)
    (WeightedHardySpace.monomial (hγWeight γ) 0)
  have hrange : berezinRange T = ((↑) : ℝ → ℂ) '' Set.Ioc 0 1 := by
    refine Set.ext fun w ↦ ?_
    simp only [mem_berezinRange_iff, Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      have hlam_lt : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
      have hpos : 0 < 1 - ‖lam‖ ^ 2 := by nlinarith [norm_nonneg lam]
      rw [berezinTransform_rankOneOp_monomial_same hγ 0 hlam, mul_zero, pow_zero, mul_one]
      exact ⟨(1 - ‖lam‖ ^ 2) ^ γ, ⟨Real.rpow_pos_of_pos hpos γ,
        Real.rpow_le_one hpos.le (by nlinarith [norm_nonneg lam]) hγ.le⟩, rfl⟩
    · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
      let r : ℝ := Real.sqrt (1 - y ^ (1 / γ))
      have hy_rpow_le : y ^ (1 / γ) ≤ 1 := Real.rpow_le_one hy0.le hy1 (by positivity)
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hlam_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
        have : 0 < y ^ (1 / γ) := Real.rpow_pos_of_pos hy0 _
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0, ← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hy_rpow_le) (by linarith)
      refine ⟨(r : ℂ), hlam_ball, ?_⟩
      rw [berezinTransform_rankOneOp_monomial_same hγ 0 hlam_ball, mul_zero, pow_zero, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr0, Real.sq_sqrt (sub_nonneg.mpr hy_rpow_le),
        sub_sub_cancel, ← Real.rpow_mul hy0.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
  refine ⟨hrange, hrange ▸ convex_ofReal_image_of_convex (convex_Ioc 0 1), fun heq ↦ ?_⟩
  have h0_mem : (0 : ℂ) ∈ ((↑) : ℝ → ℂ) '' Set.Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [← heq, hrange] at h0_mem
  obtain ⟨_, hx, hx0⟩ := h0_mem; linarith [hx.1, Complex.ofReal_injective hx0]

/-- Characterization and convexity of the Berezin range of $f \mapsto \langle f, z \rangle z$
on $\mathcal{H}_\gamma(\mathbb{D})$. -/
theorem thm_3_1 {γ : ℝ} (hγ : 0 < γ) :
    berezinRange
          (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) 1)
            (WeightedHardySpace.monomial (hγWeight γ) 1)) =
        ((↑) : ℝ → ℂ) '' Set.Icc 0 (γ ^ γ / (1 + γ) ^ (1 + γ)) ∧
      Convex ℝ
        (berezinRange
          (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) 1)
            (WeightedHardySpace.monomial (hγWeight γ) 1))) := by
  simpa using thm_3_2 hγ (le_refl 1)

/-- Hardy ($\gamma = 1$) and Bergman ($\gamma = 2$) specializations for the rank-one operator
$f \mapsto \langle f, z \rangle z$, including the conjugated `TauCeti.HardySpace` formulation. -/
theorem remark_3_1_hardy_bergman :
    let T1 := rankOneOp (WeightedHardySpace.monomial (hγWeight 1) 1)
      (WeightedHardySpace.monomial (hγWeight 1) 1)
    let T2 := rankOneOp (WeightedHardySpace.monomial (hγWeight 2) 1)
      (WeightedHardySpace.monomial (hγWeight 2) 1)
    berezinRange T1 = ((↑) : ℝ → ℂ) '' Set.Icc 0 (1 / 4) ∧
      TauCeti.HardySpace.berezinRange
          ((hγOneEquiv : WeightedHardySpace (hγWeight 1) →L[ℂ] TauCeti.HardySpace) ∘L T1 ∘L
            (hγOneEquiv.symm : TauCeti.HardySpace →L[ℂ] WeightedHardySpace (hγWeight 1))) =
        ((↑) : ℝ → ℂ) '' Set.Icc 0 (1 / 4) ∧
      berezinRange T2 = ((↑) : ℝ → ℂ) '' Set.Icc 0 (4 / 27) ∧
      Convex ℝ (berezinRange T1) ∧ Convex ℝ (berezinRange T2) := by
  intro T1 T2
  have h1 := thm_3_1 (γ := 1) zero_lt_one
  have h2 := thm_3_1 (γ := 2) (by norm_num : (0 : ℝ) < 2)
  rw [show (1 : ℝ) ^ (1 : ℝ) / (1 + 1) ^ (1 + 1 : ℝ) = 1 / 4 by norm_num] at h1
  rw [show (2 : ℝ) ^ (2 : ℝ) / (1 + 2) ^ (1 + 2 : ℝ) = 4 / 27 by norm_num] at h2
  exact ⟨h1.1, by rw [berezinRange_hγOneEquiv_conj T1]; exact h1.1, h2.1, h1.2, h2.2⟩

/-- Strict anti-monotonicity and boundary limits $\gamma \to 0^+$ and $\gamma \to \infty$ of the
upper endpoint $\gamma^\gamma / (1 + \gamma)^{1 + \gamma}$. -/
theorem remark_3_1_monotone_and_limits :
    StrictAntiOn (fun γ : ℝ ↦ γ ^ γ / (1 + γ) ^ (1 + γ)) (Set.Ioi 0) ∧
      Tendsto (fun γ : ℝ ↦ γ ^ γ / (1 + γ) ^ (1 + γ)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun γ : ℝ ↦ γ ^ γ / (1 + γ) ^ (1 + γ)) atTop (𝓝 0) := by
  refine ⟨by simpa using same_power_max_strictAntiOn (n := 1) (le_refl 1), ?_,
    by simpa using same_power_max_tendsto_atTop (n := 1) (le_refl 1)⟩
  have hnum : Tendsto (fun γ : ℝ ↦ γ ^ γ) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun γ : ℝ ↦ Real.exp (γ * Real.log γ) :=
      Real.continuous_exp.comp Real.continuous_mul_log
    refine (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds :
        Tendsto (fun γ : ℝ ↦ Real.exp (γ * Real.log γ)) (𝓝[>] 0) (𝓝 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [Real.rpow_def_of_pos hγ, mul_comm]
  have hden : Tendsto (fun γ : ℝ ↦ (1 + γ) ^ (1 + γ)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun γ : ℝ ↦ (1 + γ) ^ (1 + γ)) 0 :=
      (continuousAt_const.add continuousAt_id).rpow (continuousAt_const.add continuousAt_id)
        (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hquot := hnum.div hden one_ne_zero; rwa [div_one] at hquot

/-- Hardy ($\gamma = 1$) and Bergman ($\gamma = 2$) specializations for
$f \mapsto \langle f, z^n \rangle z^n$ ($n \ge 1$). -/
theorem remark_3_2_hardy_bergman {n : ℕ} (hn : 1 ≤ n) :
    let T1 := rankOneOp (WeightedHardySpace.monomial (hγWeight 1) n)
      (WeightedHardySpace.monomial (hγWeight 1) n)
    let T2 := rankOneOp (WeightedHardySpace.monomial (hγWeight 2) n)
      (WeightedHardySpace.monomial (hγWeight 2) n)
    berezinRange T1 =
        ((↑) : ℝ → ℂ) '' Set.Icc 0 ((n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)) ∧
      TauCeti.HardySpace.berezinRange
          ((hγOneEquiv : WeightedHardySpace (hγWeight 1) →L[ℂ] TauCeti.HardySpace) ∘L T1 ∘L
            (hγOneEquiv.symm : TauCeti.HardySpace →L[ℂ] WeightedHardySpace (hγWeight 1))) =
        ((↑) : ℝ → ℂ) '' Set.Icc 0 ((n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)) ∧
      berezinRange T2 =
        ((↑) : ℝ → ℂ) '' Set.Icc 0 (4 * (n : ℝ) ^ n / ((n : ℝ) + 2) ^ (n + 2)) ∧
      Convex ℝ (berezinRange T1) ∧ Convex ℝ (berezinRange T2) := by
  intro T1 T2
  have h1 := thm_3_2 (γ := 1) zero_lt_one hn
  have h2 := thm_3_2 (γ := 2) (by norm_num : (0 : ℝ) < 2) hn
  rw [show (1 : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ ((n : ℝ) + 1) =
      (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1) by
    rw [Real.rpow_one, one_mul, ← Nat.cast_succ, Real.rpow_natCast]] at h1
  rw [show (2 : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ n / ((n : ℝ) + 2) ^ ((n : ℝ) + 2) =
      4 * (n : ℝ) ^ n / ((n : ℝ) + 2) ^ (n + 2) by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      show ((n : ℝ) + 2) ^ ((n : ℝ) + 2) = ((n : ℝ) + 2) ^ (n + 2) by norm_cast]] at h2
  exact ⟨h1.1, by rw [berezinRange_hγOneEquiv_conj T1]; exact h1.1, h2.1, h1.2, h2.2⟩

/-- Strict anti-monotonicity and $\gamma \to \infty$ decay to $0$ for the upper endpoint of the
Berezin range of $f \mapsto \langle f, z^n \rangle z^n$ ($n \ge 1$). -/
theorem remark_3_2_monotone_and_limit {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun γ : ℝ ↦ γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ))
        (Set.Ioi 0) ∧
      Tendsto (fun γ : ℝ ↦ γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ)) atTop
        (𝓝 0) :=
  ⟨same_power_max_strictAntiOn hn, same_power_max_tendsto_atTop hn⟩

/-- Table 1 specialization for $T(f) = \langle f, a z^n \rangle a z^n$ ($n \ge 1, a \in \mathbb{C}$)
on $\mathcal{H}_\gamma(\mathbb{D})$, $H^2(\mathbb{D})$, and $A^2(\mathbb{D})$. -/
theorem table_1_scaled_monomial {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) (a : ℂ) :
    let T := rankOneOp (a • WeightedHardySpace.monomial (hγWeight γ) n)
      (a • WeightedHardySpace.monomial (hγWeight γ) n)
    let T1 := rankOneOp (a • WeightedHardySpace.monomial (hγWeight 1) n)
      (a • WeightedHardySpace.monomial (hγWeight 1) n)
    let T2 := rankOneOp (a • WeightedHardySpace.monomial (hγWeight 2) n)
      (a • WeightedHardySpace.monomial (hγWeight 2) n)
    berezinRange T =
        ((↑) : ℝ → ℂ) ''
          Set.Icc 0 (‖a‖ ^ 2 * (γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ))) ∧
      Convex ℝ (berezinRange T) ∧
      berezinRange T1 =
        ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖a‖ ^ 2 * ((n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1))) ∧
      TauCeti.HardySpace.berezinRange
          ((hγOneEquiv : WeightedHardySpace (hγWeight 1) →L[ℂ] TauCeti.HardySpace) ∘L T1 ∘L
            (hγOneEquiv.symm : TauCeti.HardySpace →L[ℂ] WeightedHardySpace (hγWeight 1))) =
        ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖a‖ ^ 2 * ((n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1))) ∧
      berezinRange T2 =
        ((↑) : ℝ → ℂ) ''
          Set.Icc 0 (‖a‖ ^ 2 * (4 * (n : ℝ) ^ n / ((n : ℝ) + 2) ^ (n + 2))) := by
  intro T T1 T2
  have hscale : ∀ (γ' : ℝ),
      rankOneOp (a • WeightedHardySpace.monomial (hγWeight γ') n)
          (a • WeightedHardySpace.monomial (hγWeight γ') n) =
        ((‖a‖ ^ 2 : ℝ) : ℂ) •
          rankOneOp (WeightedHardySpace.monomial (hγWeight γ') n)
            (WeightedHardySpace.monomial (hγWeight γ') n) := fun γ' ↦ by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [rankOneOp_apply, smul_apply, rankOneOp_apply, inner_smul_left, smul_smul, smul_smul,
      Complex.ofReal_pow, ← Complex.conj_mul' a]
    congr 1; ring
  have img_scale : ∀ {M : ℝ}, 0 ≤ M →
      (fun z : ℂ ↦ ((‖a‖ ^ 2 : ℝ) : ℂ) * z) '' (((↑) : ℝ → ℂ) '' Set.Icc 0 M) =
        ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖a‖ ^ 2 * M) := fun {M} hM ↦ by
    refine Set.ext fun w ↦ ?_
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨‖a‖ ^ 2 * x, ⟨mul_nonneg (sq_nonneg _) hx.1,
        mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)⟩, by push_cast; ring⟩
    · rintro ⟨y, ⟨hy0, hyM⟩, rfl⟩
      rcases eq_or_lt_of_le (sq_nonneg ‖a‖) with ha0 | ha_pos
      · have hy0' : y = 0 := by rw [← ha0, zero_mul] at hyM; linarith
        refine ⟨0, ⟨0, ⟨le_rfl, hM⟩, rfl⟩, ?_⟩
        simp [hy0']
      · exact ⟨((y / ‖a‖ ^ 2 : ℝ) : ℂ),
          ⟨y / ‖a‖ ^ 2, ⟨div_nonneg hy0 ha_pos.le, (div_le_iff₀' ha_pos).mpr hyM⟩, rfl⟩,
          by rw [← Complex.ofReal_mul, mul_div_cancel₀ _ ha_pos.ne']⟩
  have hT : berezinRange T = ((↑) : ℝ → ℂ) ''
      Set.Icc 0 (‖a‖ ^ 2 * (γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ))) := by
    rw [show T = _ from hscale γ, berezinRange_real_smul_eq, (thm_3_2 hγ hn).1,
      img_scale (by positivity)]
  have hT1 : berezinRange T1 =
      ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖a‖ ^ 2 * ((n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1))) := by
    rw [show T1 = _ from hscale 1, berezinRange_real_smul_eq, remark_3_2_hardy_bergman hn |>.1,
      img_scale (by positivity)]
  have hT2 : berezinRange T2 =
      ((↑) : ℝ → ℂ) '' Set.Icc 0 (‖a‖ ^ 2 * (4 * (n : ℝ) ^ n / ((n : ℝ) + 2) ^ (n + 2))) := by
    rw [show T2 = _ from hscale 2, berezinRange_real_smul_eq,
      remark_3_2_hardy_bergman hn |>.2.2.1, img_scale (by positivity)]
  exact ⟨hT, hT ▸ convex_ofReal_image_of_convex (convex_Icc 0 _), hT1,
    by rw [berezinRange_hγOneEquiv_conj T1, hT1], hT2⟩

/-! ### Projection Counterexample and Orthogonal Projection Repair -/

/-- The $(k+1)$-scaled monomial rank-one operator $f \mapsto (k+1)\langle f, z^k \rangle z^k$
considered as a projection onto $\mathbb{C} z^k$. -/
def paperProjApprox (γ : ℝ) (k : ℕ) :
    WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ) :=
  ((k : ℂ) + 1) •
    rankOneOp (WeightedHardySpace.monomial (hγWeight γ) k)
      (WeightedHardySpace.monomial (hγWeight γ) k)

theorem paperProjApprox_def (γ : ℝ) (k : ℕ) :
    paperProjApprox γ k =
      ((k : ℂ) + 1) •
        rankOneOp (WeightedHardySpace.monomial (hγWeight γ) k)
          (WeightedHardySpace.monomial (hγWeight γ) k) := by rfl

@[simp, grind =]
theorem paperProjApprox_apply (γ : ℝ) (k : ℕ) (f : WeightedHardySpace (hγWeight γ)) :
    paperProjApprox γ k f =
      ((k : ℂ) + 1) •
        ⟪WeightedHardySpace.monomial (hγWeight γ) k, f⟫_ℂ •
          WeightedHardySpace.monomial (hγWeight γ) k := by
  rw [paperProjApprox_def, smul_apply, rankOneOp_apply]

/-- Operator norm of `paperProjApprox γ k` is `(k + 1) * hγWeight γ k`. -/
theorem opNorm_paperProjApprox (γ : ℝ) (k : ℕ) :
    ‖paperProjApprox γ k‖ = ((k : ℝ) + 1) * hγWeight γ k := by
  rw [paperProjApprox_def, norm_smul, opNorm_rankOneOp,
    WeightedHardySpace.norm_monomial, Real.mul_self_sqrt (hγWeight_pos γ k).le,
    show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Counterexample refuting the norm-$1$ and projection claims for `paperProjApprox` outside
$\gamma = 2$: at $\gamma = 1, k = 1$, its norm is $2 \ne 1$ and it is not idempotent. -/
theorem example_3_2_disproof :
    ‖paperProjApprox 1 1‖ = 2 ∧ ‖paperProjApprox 1 1‖ ≠ 1 ∧
      paperProjApprox 1 1 ∘L paperProjApprox 1 1 ≠ paperProjApprox 1 1 := by
  have hnorm : ‖paperProjApprox 1 1‖ = 2 := by
    rw [opNorm_paperProjApprox, hγWeight_one, mul_one]; norm_num
  refine ⟨hnorm, by rw [hnorm]; norm_num, fun hidemp ↦ ?_⟩
  let e1 := WeightedHardySpace.monomial (hγWeight 1) 1
  have hsingle : paperProjApprox 1 1 e1 = (2 : ℂ) • e1 := by
    simp only [e1, paperProjApprox_apply, WeightedHardySpace.inner_monomial,
      hγWeight_one, Complex.ofReal_one]
    rw [smul_smul]; norm_num
  have hsub : (2 : ℂ) • e1 = 0 := by
    have h4 := DFunLike.congr_fun hidemp e1
    rw [ContinuousLinearMap.comp_apply, hsingle, map_smul, hsingle, smul_smul] at h4
    have : (2 * 2 : ℂ) • e1 - (2 : ℂ) • e1 = 0 := sub_eq_zero.mpr h4
    rwa [← sub_smul, show (2 * 2 : ℂ) - 2 = 2 by norm_num] at this
  exact (smul_eq_zero.mp hsub).elim (by norm_num) (WeightedHardySpace.monomial_ne_zero _ 1)

/-- Berezin range and convexity of `paperProjApprox γ k` for all $\gamma > 0$ and
$k \in \mathbb{N}$. -/
theorem example_3_2_paper_berezinRange {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    (1 ≤ k →
        berezinRange (paperProjApprox γ k) =
          ((↑) : ℝ → ℂ) ''
            Set.Icc 0 (((k : ℝ) + 1) * (γ ^ γ * (k : ℝ) ^ k / ((k : ℝ) + γ) ^ ((k : ℝ) + γ)))) ∧
      (k = 0 → berezinRange (paperProjApprox γ 0) = ((↑) : ℝ → ℂ) '' Set.Ioc 0 1) ∧
      Convex ℝ (berezinRange (paperProjApprox γ k)) := by
  have hk_pos : 0 < (k : ℝ) + 1 := by positivity
  have hge1 : 1 ≤ k →
      berezinRange (paperProjApprox γ k) =
        ((↑) : ℝ → ℂ) ''
          Set.Icc 0 (((k : ℝ) + 1) * (γ ^ γ * (k : ℝ) ^ k / ((k : ℝ) + γ) ^ ((k : ℝ) + γ))) := by
    intro hk
    rw [paperProjApprox_def, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      berezinRange_real_smul_eq, (thm_3_2 hγ hk).1]
    refine Set.ext fun w ↦ ?_
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨((k : ℝ) + 1) * x,
        ⟨mul_nonneg hk_pos.le hx.1, mul_le_mul_of_nonneg_left hx.2 hk_pos.le⟩,
        by push_cast; ring⟩
    · rintro ⟨y, ⟨hy0, hyM⟩, rfl⟩
      exact ⟨((y / ((k : ℝ) + 1) : ℝ) : ℂ),
        ⟨y / ((k : ℝ) + 1), ⟨div_nonneg hy0 hk_pos.le, (div_le_iff₀' hk_pos).mpr hyM⟩, rfl⟩,
        by push_cast; field_simp [hk_pos.ne']⟩
  have heq0 : k = 0 → berezinRange (paperProjApprox γ 0) = ((↑) : ℝ → ℂ) '' Set.Ioc 0 1 := by
    rintro rfl
    rw [show paperProjApprox γ 0 = rankOneOp (WeightedHardySpace.monomial (hγWeight γ) 0)
        (WeightedHardySpace.monomial (hγWeight γ) 0) by rw [paperProjApprox_def]; simp]
    exact (thm_3_2_zero hγ).1
  refine ⟨hge1, heq0, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos'
  · rw [heq0 rfl]; exact convex_ofReal_image_of_convex (convex_Ioc 0 1)
  · rw [hge1 hk_pos']; exact convex_ofReal_image_of_convex (convex_Icc 0 _)

/-- True orthogonal projection onto the one-dimensional subspace spanned by the monomial $z^k$
in $\mathcal{H}_\gamma(\mathbb{D})$. -/
def trueOrthoProjMonomial (γ : ℝ) (k : ℕ) :
    WeightedHardySpace (hγWeight γ) →L[ℂ] WeightedHardySpace (hγWeight γ) :=
  ((hγWeight γ k : ℂ)⁻¹) •
    rankOneOp (WeightedHardySpace.monomial (hγWeight γ) k)
      (WeightedHardySpace.monomial (hγWeight γ) k)

theorem trueOrthoProjMonomial_def (γ : ℝ) (k : ℕ) :
    trueOrthoProjMonomial γ k =
      ((hγWeight γ k : ℂ)⁻¹) •
        rankOneOp (WeightedHardySpace.monomial (hγWeight γ) k)
          (WeightedHardySpace.monomial (hγWeight γ) k) := by rfl

@[simp, grind =]
theorem trueOrthoProjMonomial_apply (γ : ℝ) (k : ℕ) (f : WeightedHardySpace (hγWeight γ)) :
    trueOrthoProjMonomial γ k f =
      ((hγWeight γ k : ℂ)⁻¹) •
        ⟪WeightedHardySpace.monomial (hγWeight γ) k, f⟫_ℂ •
          WeightedHardySpace.monomial (hγWeight γ) k := by
  rw [trueOrthoProjMonomial_def, smul_apply, rankOneOp_apply]

/-- Repaired properties of the true orthogonal projection onto $\mathbb{C} z^k$ in
$\mathcal{H}_\gamma(\mathbb{D})$: self-adjointness, idempotence, norm $1$, fixing $z^k$, and
convex Berezin range. -/
theorem example_3_2_repaired {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    (trueOrthoProjMonomial γ k).adjoint = trueOrthoProjMonomial γ k ∧
      trueOrthoProjMonomial γ k ∘L trueOrthoProjMonomial γ k = trueOrthoProjMonomial γ k ∧
      ‖trueOrthoProjMonomial γ k‖ = 1 ∧
      trueOrthoProjMonomial γ k (WeightedHardySpace.monomial (hγWeight γ) k) =
        WeightedHardySpace.monomial (hγWeight γ) k ∧
      Convex ℝ (berezinRange (trueOrthoProjMonomial γ k)) := by
  have hw_pos : 0 < hγWeight γ k := hγWeight_pos γ k
  have hfix : trueOrthoProjMonomial γ k (WeightedHardySpace.monomial (hγWeight γ) k) =
      WeightedHardySpace.monomial (hγWeight γ) k := by
    rw [trueOrthoProjMonomial_apply, WeightedHardySpace.inner_monomial,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hw_pos.ne'), one_smul]
  have hadj : (trueOrthoProjMonomial γ k).adjoint = trueOrthoProjMonomial γ k := by
    rw [trueOrthoProjMonomial_def, map_smulₛₗ, adjoint_rankOneOp, ← Complex.ofReal_inv,
      Complex.conj_ofReal]
  have hidemp :
      trueOrthoProjMonomial γ k ∘L trueOrthoProjMonomial γ k = trueOrthoProjMonomial γ k := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hf := trueOrthoProjMonomial_apply γ k f
    rw [ContinuousLinearMap.comp_apply, hf, map_smul, map_smul, hfix]
  have hnorm : ‖trueOrthoProjMonomial γ k‖ = 1 := by
    rw [trueOrthoProjMonomial_def, norm_smul, opNorm_rankOneOp, WeightedHardySpace.norm_monomial,
      Real.mul_self_sqrt hw_pos.le, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hconv : Convex ℝ (berezinRange (trueOrthoProjMonomial γ k)) := by
    rw [trueOrthoProjMonomial_def, ← Complex.ofReal_inv, berezinRange_real_smul_eq]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact convex_real_mul_image (thm_3_2_zero hγ).2.1
    · exact convex_real_mul_image (thm_3_2 hγ hk_pos).2
  exact ⟨hadj, hidemp, hnorm, hfix, hconv⟩

/-! ### Distinct-Power Rank-One Operators, Open-Disc Refutation, and Consequences -/

/-- Radius $(2\gamma / (m+n+2\gamma))^\gamma ((m+n)/(m+n+2\gamma))^{(m+n)/2}$ of the Berezin
range disc for rank-one monomial operators $f \mapsto \langle f, z^m \rangle z^n$ ($m \ne n$). -/
def diffPowerRadius (γ : ℝ) (m n : ℕ) : ℝ :=
  (2 * γ / ((m : ℝ) + n + 2 * γ)) ^ γ *
    (((m : ℝ) + n) / ((m : ℝ) + n + 2 * γ)) ^ (((m : ℝ) + n) / 2)

theorem diffPowerRadius_def (γ : ℝ) (m n : ℕ) :
    diffPowerRadius γ m n =
      (2 * γ / ((m : ℝ) + n + 2 * γ)) ^ γ *
        (((m : ℝ) + n) / ((m : ℝ) + n + 2 * γ)) ^ (((m : ℝ) + n) / 2) := by rfl

theorem diffPowerRadius_comm (γ : ℝ) (m n : ℕ) :
    diffPowerRadius γ m n = diffPowerRadius γ n m := by
  simp only [diffPowerRadius_def, add_comm (m : ℝ) (n : ℝ)]

theorem diffPowerRadius_pos {γ : ℝ} (hγ : 0 < γ) {m n : ℕ} (hmn : m ≠ n) :
    0 < diffPowerRadius γ m n := by
  have hmn_pos : 0 < (m : ℝ) + n := by exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hmn (by omega)
  rw [diffPowerRadius_def]; positivity

private lemma diffPowerRadius_eq_peak_params {γ : ℝ} (hγ : 0 < γ) {m n : ℕ} (hmn : m ≠ n) :
    let α : ℝ := ((m : ℝ) + n) / 2
    diffPowerRadius γ m n = (γ / (α + γ)) ^ γ * (α / (α + γ)) ^ α := by
  intro α
  have hmn_pos : 0 < (m : ℝ) + n := by exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hmn (by omega)
  have hsum_ne : (m : ℝ) + n + 2 * γ ≠ 0 := by positivity
  rw [diffPowerRadius_def,
    show 2 * γ / ((m : ℝ) + n + 2 * γ) = γ / (α + γ) by dsimp only [α]; field_simp [hsum_ne],
    show ((m : ℝ) + n) / ((m : ℝ) + n + 2 * γ) = α / (α + γ) by
      dsimp only [α]; field_simp [hsum_ne]]

private lemma one_sub_sq_rpow_mul_pow_le {γ : ℝ} (hγ : 0 < γ) {m n : ℕ} (hmn : m ≠ n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r ^ 2) ^ γ * r ^ (m + n) ≤ diffPowerRadius γ m n := by
  have hmn_pos : 0 < (m : ℝ) + n := by exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hmn (by omega)
  let α : ℝ := ((m : ℝ) + n) / 2
  rw [← Real.rpow_natCast r (m + n), show ((m + n : ℕ) : ℝ) = 2 * α by
    dsimp only [α]; push_cast; ring, Real.rpow_mul hr0, Real.rpow_two,
    diffPowerRadius_eq_peak_params hγ hmn]
  exact rpow_one_sub_mul_rpow_le (by positivity) hγ (sq_nonneg r) (by nlinarith)

private lemma one_sub_sq_rpow_mul_pow_at_peak {γ : ℝ} (hγ : 0 < γ) {m n : ℕ} (hmn : m ≠ n) :
    let rPeak : ℝ := Real.sqrt (((m : ℝ) + n) / ((m : ℝ) + n + 2 * γ))
    (1 - rPeak ^ 2) ^ γ * rPeak ^ (m + n) = diffPowerRadius γ m n := by
  intro rPeak
  have hmn_pos : 0 < (m : ℝ) + n := by exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hmn (by omega)
  have hden_pos : 0 < (m : ℝ) + n + 2 * γ := by positivity
  have hrPeak_sq : rPeak ^ 2 = ((m : ℝ) + n) / ((m : ℝ) + n + 2 * γ) :=
    Real.sq_sqrt (by positivity)
  rw [show 1 - rPeak ^ 2 = 2 * γ / ((m : ℝ) + n + 2 * γ) by
      rw [hrPeak_sq]; field_simp [hden_pos.ne']; ring,
    ← Real.rpow_natCast rPeak (m + n), show ((m + n : ℕ) : ℝ) = 2 * (((m : ℝ) + n) / 2) by
      push_cast; ring, Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, hrPeak_sq,
    diffPowerRadius_def]

/-- Exact formula for the Berezin transform of $f \mapsto \langle f, z^m \rangle z^n$ when
$m < n$. -/
theorem berezinTransform_rankOneOp_monomial_lt {γ : ℝ} (hγ : 0 < γ) {m n : ℕ} (hmn : m < n)
    {lam : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
          (WeightedHardySpace.monomial (hγWeight γ) n)) lam =
      (((1 - ‖lam‖ ^ 2) ^ γ * ‖lam‖ ^ (2 * m) : ℝ) : ℂ) * lam ^ (n - m) := by
  have hn_eq : lam ^ n = lam ^ m * lam ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn.le]
  rw [berezinTransform_rankOneOp_hγWeight hγ _ _ hlam,
    WeightedHardySpace.monomial_apply_of_mem _ m hlam,
    WeightedHardySpace.monomial_apply_of_mem _ n hlam, hn_eq, map_pow,
    ← mul_assoc (starRingEnd ℂ lam ^ m), ← mul_pow, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul, ← mul_assoc, Complex.ofReal_mul]

/-- Exact formula for the Berezin transform of $f \mapsto \langle f, z^m \rangle z^n$ when
$n < m$, carrying the conjugate power $\overline{\lambda}^{m - n}$. -/
theorem berezinTransform_rankOneOp_monomial_gt {γ : ℝ} (hγ : 0 < γ) {m n : ℕ} (hmn : n < m)
    {lam : ℂ} (hlam : lam ∈ ball (0 : ℂ) 1) :
    berezinTransform
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
          (WeightedHardySpace.monomial (hγWeight γ) n)) lam =
      (((1 - ‖lam‖ ^ 2) ^ γ * ‖lam‖ ^ (2 * n) : ℝ) : ℂ) * (starRingEnd ℂ lam) ^ (m - n) := by
  have hm_eq : (starRingEnd ℂ lam) ^ m =
      (starRingEnd ℂ lam) ^ n * (starRingEnd ℂ lam) ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn.le]
  rw [berezinTransform_rankOneOp_hγWeight hγ _ _ hlam,
    WeightedHardySpace.monomial_apply_of_mem _ m hlam,
    WeightedHardySpace.monomial_apply_of_mem _ n hlam, map_pow, hm_eq,
    mul_right_comm (starRingEnd ℂ lam ^ n) (starRingEnd ℂ lam ^ (m - n)),
    ← mul_pow, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul,
    ← mul_assoc, Complex.ofReal_mul]

/-- Refutation of the Case 2 sign typo `λ^{m - n}` (`main.tex:766`) when `n < m`: at `m = 1`,
`n = 0`, and `lam = I / 2`, the Berezin transform carries the conjugate `-I / 2`. -/
theorem thm_3_7_case2_formula_disproof {γ : ℝ} (hγ : 0 < γ) :
    let lam : ℂ := Complex.I / 2
    berezinTransform
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) 1)
          (WeightedHardySpace.monomial (hγWeight γ) 0)) lam ≠
      (((1 - ‖lam‖ ^ 2) ^ γ * ‖lam‖ ^ (2 * 0) : ℝ) : ℂ) * lam ^ (1 - 0) := by
  intro lam
  have hlam : lam ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; simp [lam]; norm_num
  rw [berezinTransform_rankOneOp_monomial_gt hγ (by decide : (0 : ℕ) < 1) hlam]
  have hpos : ((((1 - ‖lam‖ ^ 2) ^ γ * ‖lam‖ ^ (2 * 0) : ℝ) : ℂ)) ≠ 0 := by
    have hnorm : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
    have h1 : 0 < 1 - ‖lam‖ ^ 2 := by nlinarith [norm_nonneg lam]
    simp only [mul_zero, pow_zero, mul_one, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.rpow_pos_of_pos h1 γ).ne'
  intro heq
  have hconj := mul_left_cancel₀ hpos heq
  have him := congrArg Complex.im hconj
  simp [lam, map_ofNat] at him; norm_num at him

/-- Refutation of the open-disc claim for $m \ne n$: the boundary point
`diffPowerRadius γ m n` lies in `berezinRange`, so the range is not `Metric.ball 0 R`. -/
theorem thm_3_7_open_disc_disproof {γ : ℝ} (hγ : 0 < γ) {m n : ℕ} (hmn : m ≠ n) :
    let T := rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
      (WeightedHardySpace.monomial (hγWeight γ) n)
    (diffPowerRadius γ m n : ℂ) ∈ berezinRange T ∧
      berezinRange T ≠ Metric.ball (0 : ℂ) (diffPowerRadius γ m n) := by
  intro T
  have hmn_pos : 0 < (m : ℝ) + n := by exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hmn (by omega)
  let rPeak : ℝ := Real.sqrt (((m : ℝ) + n) / ((m : ℝ) + n + 2 * γ))
  have hr0 : 0 ≤ rPeak := Real.sqrt_nonneg _
  have hlam : (rPeak : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
  have hmem : (diffPowerRadius γ m n : ℂ) ∈ berezinRange T := by
    refine mem_berezinRange_iff.mpr ⟨(rPeak : ℂ), hlam, ?_⟩
    rw [berezinTransform_rankOneOp_hγWeight hγ _ _ hlam,
      WeightedHardySpace.monomial_apply_of_mem _ m hlam,
      WeightedHardySpace.monomial_apply_of_mem _ n hlam,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← pow_add, Complex.norm_real, Real.norm_of_nonneg hr0, ← Complex.ofReal_mul,
      one_sub_sq_rpow_mul_pow_at_peak hγ hmn]
  refine ⟨hmem, fun heq ↦ ?_⟩
  rw [heq, mem_ball_zero_iff, Complex.norm_real,
    Real.norm_of_nonneg (diffPowerRadius_pos hγ hmn).le] at hmem
  exact lt_irrefl _ hmem

private lemma exp_div_nat_pow {r θ : ℝ} {k : ℕ} (hk : k ≠ 0) :
    ((r : ℂ) * Complex.exp ((θ / (k : ℝ) : ℝ) * Complex.I)) ^ k =
      ((r ^ k : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]
  congr 2
  have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  push_cast; field_simp [hkc]

private lemma norm_ofReal_mul_exp_ofReal_mul_I {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Repaired closed-disc characterization and convexity of the Berezin range for
$f \mapsto \langle f, z^m \rangle z^n$ when $m \ne n$. -/
theorem thm_3_7_ne {γ : ℝ} (hγ : 0 < γ) {m n : ℕ} (hmn : m ≠ n) :
    berezinRange
          (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
            (WeightedHardySpace.monomial (hγWeight γ) n)) =
        Metric.closedBall (0 : ℂ) (diffPowerRadius γ m n) ∧
      Convex ℝ
        (berezinRange
          (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
            (WeightedHardySpace.monomial (hγWeight γ) n))) := by
  let T := rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
    (WeightedHardySpace.monomial (hγWeight γ) n)
  let R : ℝ := diffPowerRadius γ m n
  have hrange : berezinRange T = Metric.closedBall (0 : ℂ) R := by
    refine Set.ext fun w ↦ ?_
    simp only [mem_berezinRange_iff, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      have hlam_lt : ‖lam‖ < 1 := mem_ball_zero_iff.mp hlam
      have h1_nonneg : 0 ≤ (1 - ‖lam‖ ^ 2) ^ γ :=
        Real.rpow_nonneg (by nlinarith [norm_nonneg lam]) γ
      rw [berezinTransform_rankOneOp_hγWeight hγ _ _ hlam,
        WeightedHardySpace.monomial_apply_of_mem _ m hlam,
        WeightedHardySpace.monomial_apply_of_mem _ n hlam,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1_nonneg,
        Complex.norm_conj, norm_pow, norm_pow, ← pow_add]
      exact one_sub_sq_rpow_mul_pow_le hγ hmn (norm_nonneg lam) hlam_lt.le
    · intro hw
      rcases eq_or_ne w 0 with rfl | _
      · refine ⟨0, mem_ball_self zero_lt_one, ?_⟩
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · rw [berezinTransform_rankOneOp_monomial_lt hγ hlt (mem_ball_self zero_lt_one)]
          simp [zero_pow (show n - m ≠ 0 by omega)]
        · rw [berezinTransform_rankOneOp_monomial_gt hγ hgt (mem_ball_self zero_lt_one)]
          simp [zero_pow (show m - n ≠ 0 by omega)]
      · have hmn_pos : 0 < (m : ℝ) + n := by
          exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hmn (by omega)
        let rPeak : ℝ := Real.sqrt (((m : ℝ) + n) / ((m : ℝ) + n + 2 * γ))
        let F : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ γ * r ^ (m + n)
        have hF_cont : ContinuousOn F (Set.Icc 0 rPeak) :=
          (((continuous_const.sub (continuous_id.pow 2)).rpow_const
            (fun _ ↦ Or.inr hγ.le)).mul (continuous_id.pow (m + n))).continuousOn
        have hF0 : F 0 = 0 := by simp [F, zero_pow (show m + n ≠ 0 by omega)]
        obtain ⟨r, ⟨hr0, hr_le⟩, hFr⟩ := intermediate_value_Icc (Real.sqrt_nonneg _) hF_cont
          (by change ‖w‖ ∈ Set.Icc (F 0) (F rPeak)
              rw [hF0]; dsimp only [F]; rw [one_sub_sq_rpow_mul_pow_at_peak hγ hmn]
              exact ⟨norm_nonneg w, hw⟩)
        dsimp only [F] at hFr
        let witness : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hwn (θ : ℝ) : ‖witness θ‖ = r := norm_ofReal_mul_exp_ofReal_mul_I hr0 θ
        have hwb (θ : ℝ) : witness θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, hwn, ← Real.sqrt_one]
          exact hr_le.trans_lt
            (Real.sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr (by linarith)))
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · let k := n - m
          refine ⟨witness (Complex.arg w / k), hwb _, ?_⟩
          rw [berezinTransform_rankOneOp_monomial_lt hγ hlt (hwb _), hwn,
            exp_div_nat_pow (by omega), ← mul_assoc, ← Complex.ofReal_mul, mul_assoc, ← pow_add,
            show 2 * m + k = m + n by omega, hFr, Complex.norm_mul_exp_arg_mul_I]
        · let k := m - n
          have hconj : starRingEnd ℂ (witness (-(Complex.arg w / k))) =
              witness (Complex.arg w / k) := by
            simp only [witness, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
            congr 2; push_cast; ring
          refine ⟨witness (-(Complex.arg w / k)), hwb _, ?_⟩
          rw [berezinTransform_rankOneOp_monomial_gt hγ hgt (hwb _), hwn, hconj,
            exp_div_nat_pow (by omega), ← mul_assoc, ← Complex.ofReal_mul, mul_assoc, ← pow_add,
            show 2 * n + k = m + n by omega, hFr, Complex.norm_mul_exp_arg_mul_I]
  exact ⟨hrange, hrange ▸ convex_closedBall 0 R⟩

/-- Unified Berezin range characterization and convexity for
$f \mapsto \langle f, z^m \rangle z^n$ on $\mathcal{H}_\gamma(\mathbb{D})$. -/
theorem thm_3_7 {γ : ℝ} (hγ : 0 < γ) (m n : ℕ) :
    let T := rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
      (WeightedHardySpace.monomial (hγWeight γ) n)
    (m ≠ n → berezinRange T = Metric.closedBall (0 : ℂ) (diffPowerRadius γ m n)) ∧
      (m = n → 1 ≤ n →
        berezinRange T =
          ((↑) : ℝ → ℂ) ''
            Set.Icc 0 (γ ^ γ * (n : ℝ) ^ n / ((n : ℝ) + γ) ^ ((n : ℝ) + γ))) ∧
      Convex ℝ (berezinRange T) := by
  intro T
  refine ⟨fun hmn ↦ (thm_3_7_ne hγ hmn).1, fun heq hn ↦ by subst heq; exact (thm_3_2 hγ hn).1, ?_⟩
  by_cases hmn : m = n
  · subst hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact (thm_3_2_zero hγ).2.1
    · exact (thm_3_2 hγ hm).2
  · exact (thm_3_7_ne hγ hmn).2

/-- Symmetry of the Berezin range under swapping $m$ and $n$. -/
theorem remark_3_7_symmetry {γ : ℝ} (hγ : 0 < γ) (m n : ℕ) :
    berezinRange
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
          (WeightedHardySpace.monomial (hγWeight γ) n)) =
      berezinRange
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) n)
          (WeightedHardySpace.monomial (hγWeight γ) m)) := by
  by_cases hmn : m = n
  · subst hmn; rfl
  · rw [(thm_3_7_ne hγ hmn).1, (thm_3_7_ne hγ (Ne.symm hmn)).1, diffPowerRadius_comm]

/-- Hardy ($\gamma = 1$) and Bergman ($\gamma = 2$) closed-disc specializations for $m \ne n$,
including the conjugated `TauCeti.HardySpace` formulation. -/
theorem remark_3_7_hardy_bergman {m n : ℕ} (hmn : m ≠ n) :
    let T1 := rankOneOp (WeightedHardySpace.monomial (hγWeight 1) m)
      (WeightedHardySpace.monomial (hγWeight 1) n)
    let T2 := rankOneOp (WeightedHardySpace.monomial (hγWeight 2) m)
      (WeightedHardySpace.monomial (hγWeight 2) n)
    let R1 : ℝ :=
      (2 / ((m : ℝ) + n + 2)) * (((m : ℝ) + n) / ((m : ℝ) + n + 2)) ^ (((m : ℝ) + n) / 2)
    let R2 : ℝ :=
      (4 / ((m : ℝ) + n + 4)) ^ 2 * (((m : ℝ) + n) / ((m : ℝ) + n + 4)) ^ (((m : ℝ) + n) / 2)
    berezinRange T1 = Metric.closedBall (0 : ℂ) R1 ∧
      TauCeti.HardySpace.berezinRange
          ((hγOneEquiv : WeightedHardySpace (hγWeight 1) →L[ℂ] TauCeti.HardySpace) ∘L T1 ∘L
            (hγOneEquiv.symm : TauCeti.HardySpace →L[ℂ] WeightedHardySpace (hγWeight 1))) =
        Metric.closedBall (0 : ℂ) R1 ∧
      berezinRange T2 = Metric.closedBall (0 : ℂ) R2 ∧
      Convex ℝ (berezinRange T1) ∧ Convex ℝ (berezinRange T2) := by
  intro T1 T2 R1 R2
  have h1 := thm_3_7_ne (γ := 1) zero_lt_one hmn
  have h2 := thm_3_7_ne (γ := 2) (by norm_num : (0 : ℝ) < 2) hmn
  rw [show diffPowerRadius 1 m n = R1 by simp only [diffPowerRadius_def, R1]; norm_num] at h1
  rw [show diffPowerRadius 2 m n = R2 by
    simp only [diffPowerRadius_def, R2, Real.rpow_two]; norm_num] at h2
  exact ⟨h1.1, by rw [berezinRange_hγOneEquiv_conj T1]; exact h1.1, h2.1, h1.2, h2.2⟩

/-- Corollary 3.2: symmetry of the Berezin range of $f \mapsto \langle f, z^m \rangle z^n$
about the real axis. -/
theorem cor_3_2 {γ : ℝ} (hγ : 0 < γ) (m n : ℕ) {w : ℂ}
    (hw : w ∈
      berezinRange
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
          (WeightedHardySpace.monomial (hγWeight γ) n))) :
    starRingEnd ℂ w ∈
      berezinRange
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
          (WeightedHardySpace.monomial (hγWeight γ) n)) := by
  by_cases hmn : m = n
  · subst hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [(thm_3_2_zero hγ).1] at hw ⊢; obtain ⟨x, hx, rfl⟩ := hw; exact ⟨x, hx, by simp⟩
    · rw [(thm_3_2 hγ hm).1] at hw ⊢; obtain ⟨x, hx, rfl⟩ := hw; exact ⟨x, hx, by simp⟩
  · rw [(thm_3_7_ne hγ hmn).1, mem_closedBall_zero_iff] at hw ⊢
    simpa [Complex.norm_conj] using hw

/-- Corollary 3.3: for every $\lambda \in \mathbb{D}$, the real part of $\widetilde{T}(\lambda)$
lies in the Berezin range of $f \mapsto \langle f, z^m \rangle z^n$. -/
theorem cor_3_3 {γ : ℝ} (hγ : 0 < γ) (m n : ℕ) {lam : ℂ}
    (hlam : lam ∈ ball (0 : ℂ) 1) :
    ((berezinTransform
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
          (WeightedHardySpace.monomial (hγWeight γ) n)) lam).re : ℂ) ∈
      berezinRange
        (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
          (WeightedHardySpace.monomial (hγWeight γ) n)) := by
  let w := berezinTransform (rankOneOp (WeightedHardySpace.monomial (hγWeight γ) m)
    (WeightedHardySpace.monomial (hγWeight γ) n)) lam
  have hw : w ∈ berezinRange _ := mem_berezinRange_iff.mpr ⟨lam, hlam, rfl⟩
  have hmid := (thm_3_7 hγ m n).2.2 hw (cor_3_2 hγ m n hw)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rwa [show ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • starRingEnd ℂ w) = (w.re : ℂ) by
    apply Complex.ext <;> simp [Complex.real_smul]; ring] at hmid

private lemma diffPowerRadius_half_two_three :
    diffPowerRadius (1 / 2) 2 3 = 25 * Real.sqrt 5 / 216 := by
  rw [diffPowerRadius_def]; push_cast
  rw [show (2 * (1 / 2 : ℝ) / (2 + 3 + 2 * (1 / 2))) = 1 / 6 by norm_num,
    show ((2 + 3 : ℝ) / (2 + 3 + 2 * (1 / 2))) = 5 / 6 by norm_num,
    show ((2 + 3 : ℝ) / 2) = 5 / 2 by norm_num, Real.div_rpow zero_le_one (by norm_num),
    Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, div_mul_div_comm, one_mul,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 6), show (1 / 2 : ℝ) + 5 / 2 = (3 : ℕ) by norm_num,
    Real.rpow_natCast, show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 5), Real.rpow_natCast, Real.sqrt_eq_rpow]
  norm_num

/-- Refutation of the open-disc claim at $\gamma = 1/2, m = 2, n = 3$. -/
theorem example_L802_disproof :
    let T := rankOneOp (WeightedHardySpace.monomial (hγWeight (1 / 2)) 2)
      (WeightedHardySpace.monomial (hγWeight (1 / 2)) 3)
    ((25 * Real.sqrt 5 / 216 : ℝ) : ℂ) ∈ berezinRange T ∧
      berezinRange T ≠ Metric.ball (0 : ℂ) (25 * Real.sqrt 5 / 216) := by
  have h := thm_3_7_open_disc_disproof (γ := (1 / 2 : ℝ)) (by norm_num) (by decide : (2 : ℕ) ≠ 3)
  rwa [diffPowerRadius_half_two_three] at h

/-- Closed-disc repair and convexity at $\gamma = 1/2, m = 2, n = 3$ with radius
$25\sqrt{5}/216$. -/
theorem example_L802_repaired :
    let T := rankOneOp (WeightedHardySpace.monomial (hγWeight (1 / 2)) 2)
      (WeightedHardySpace.monomial (hγWeight (1 / 2)) 3)
    diffPowerRadius (1 / 2) 2 3 = 25 * Real.sqrt 5 / 216 ∧
      berezinRange T = Metric.closedBall (0 : ℂ) (25 * Real.sqrt 5 / 216) ∧
      Convex ℝ (berezinRange T) := by
  have h := thm_3_7_ne (γ := (1 / 2 : ℝ)) (by norm_num) (by decide : (2 : ℕ) ≠ 3)
  rw [diffPowerRadius_half_two_three] at h; exact ⟨diffPowerRadius_half_two_three, h⟩

/-- Decay to $0$ of the disc radius `diffPowerRadius γ m n` as $\gamma \to \infty$ for fixed
$m \ne n$. -/
theorem remark_L811_limit {m n : ℕ} (hmn : m ≠ n) :
    Tendsto (fun γ : ℝ ↦ diffPowerRadius γ m n) atTop (𝓝 0) := by
  have hmn_pos : 0 < (m : ℝ) + n := by exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hmn (by omega)
  have hα : 0 < ((m : ℝ) + n) / 2 := by positivity
  have hbound : ∀ᶠ γ : ℝ in atTop, diffPowerRadius γ m n ∈
      Set.Icc 0 ((((m : ℝ) + n) / ((m : ℝ) + n + 2 * γ)) ^ (((m : ℝ) + n) / 2)) := by
    refine eventually_atTop.mpr ⟨1, fun γ hγ ↦ ⟨(diffPowerRadius_pos (zero_lt_one.trans_le hγ)
      hmn).le, ?_⟩⟩
    rw [diffPowerRadius_def]
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith)) (zero_lt_one.trans_le hγ).le)
  have hden : Tendsto (fun γ : ℝ ↦ (m : ℝ) + n + 2 * γ) atTop atTop :=
    (tendsto_const_nhds (x := (m : ℝ) + n)).add_atTop
      (Filter.Tendsto.const_mul_atTop (zero_lt_two : (0 : ℝ) < 2) tendsto_id)
  have hbase : Tendsto (fun γ : ℝ ↦ ((m : ℝ) + n) / ((m : ℝ) + n + 2 * γ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hrpow :
      Tendsto (fun γ : ℝ ↦ (((m : ℝ) + n) / ((m : ℝ) + n + 2 * γ)) ^ (((m : ℝ) + n) / 2))
        atTop (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using hbase.rpow_const (Or.inr hα.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

end Papers.arxiv_2505_24495
