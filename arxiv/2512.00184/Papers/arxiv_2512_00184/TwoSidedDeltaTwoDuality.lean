module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze, "On
   Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions",
   arXiv:2512.00184 (v3), https://arxiv.org/abs/2512.00184. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00184.TwoSidedDeltaTwoChar

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Legendre–Fenchel Duality and Homogeneous Functions under the Two-Sided $\Delta_2$-Condition

This module formalizes Propositions 7.2 and 7.4 and Remark 7.3 (Section 7) of Sergey G. Bobkov and
Friedrich Götze, *On Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued
Functions* (`arXiv:2512.00184v3`).

## Main declarations

- `Papers.arxiv_2512_00184.HasTwoSidedDelta2.legendre` and
  `Papers.arxiv_2512_00184.prop_7_2_nonempty_witness`: Proposition 7.2 (eq. (7.3)), preservation
  of the two-sided $\Delta_2$-condition under Legendre–Fenchel conjugation when $p_- > 1$, with
  bounds $\Phi_{L^*}'(1+) \le p_- / (p_- - 1)$ and $\Phi_{L^*}'(1-) \le p_+ / (p_+ - 1)$,
  together with a concrete non-vacuity witness on $\mathbb{R}$.
- `Papers.arxiv_2512_00184.legendre_eq_zero_of_linear_lower_bound`,
  `Papers.arxiv_2512_00184.eventually_legendre_eq_zero_of_linear_lower_bound`,
  `Papers.arxiv_2512_00184.example_remark_7_3`, and
  `Papers.arxiv_2512_00184.remark_7_3_printed_formula_counterexample`: Remark 7.3 (line 1036),
  vanishing of $L^*$ near $0$ under a linear lower bound $L(y) \ge c \|y\|$, the explicit conjugate
  of $L(x) = \|x\| \max(\|x\|, 1)$, and a counterexample to the printed $\max$ formula on
  $0 < \|x\| < 2$.
- `Papers.arxiv_2512_00184.hasTwoSidedDelta2_of_posHomogeneous`,
  `Papers.arxiv_2512_00184.posHomogeneous_legendre_of_one_lt`,
  `Papers.arxiv_2512_00184.posHomogeneous_one_legendre_dichotomy`,
  `Papers.arxiv_2512_00184.posHomogeneous_legendre_ereal_delta2_iff`, and
  `Papers.arxiv_2512_00184.posHomogeneous_legendre_iff`: Proposition 7.4 (line 1065),
  two-sided $\Delta_2$, $p = 1$ $\{0, \infty\}$-dichotomy, and conjugation for positively
  homogeneous convex functions.

## Source correspondence

- `Orlicz-norms6-Revision2.tex`, Section 7 (lines 975–1070):
  - Proposition 7.2 (lines 985–1022, eq. (7.3)): `HasTwoSidedDelta2.legendre`,
    `prop_7_2_nonempty_witness`.
  - Remark 7.3 (lines 1026–1038): `legendre_eq_zero_of_linear_lower_bound`,
    `eventually_legendre_eq_zero_of_linear_lower_bound`, `example_remark_7_3`,
    `remark_7_3_printed_formula_counterexample`.
  - Proposition 7.4 (lines 1044–1069): `hasTwoSidedDelta2_of_posHomogeneous`,
    `posHomogeneous_legendre_of_one_lt`, `posHomogeneous_one_legendre_dichotomy`,
    `posHomogeneous_legendre_ereal_delta2_iff`, `posHomogeneous_legendre_iff`.

## Formalization notes

- In Remark 7.3 (`Orlicz-norms6-Revision2.tex:1036`, `arXiv:2512.00184v3`), the Legendre conjugate
  of $L(x) = \|x\| \max(\|x\|, 1)$ is written as $L^*(x) = \max\{0, \|x\| - 1, \|x\|^2 / 4\}$.
  Since $r - 1 \le r^2 / 4$ for all $r \in \mathbb{R}$, that maximum equals $\|x\|^2 / 4$
  everywhere and differs from $L^*(x)$ on $0 < \|x\| < 2$ (for example, at $\|x\| = 1$,
  $L^*(x) = 0 \neq 1/4$). The exact formula is $0$ for $\|x\| \le 1$, $\|x\| - 1$ for
  $1 \le \|x\| \le 2$, and $\|x\|^2 / 4$ for $\|x\| \ge 2$ (`example_remark_7_3`,
  `remark_7_3_printed_formula_counterexample`).
-/

public section

namespace Papers.arxiv_2512_00184

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Legendre–Fenchel Conjugate Helpers -/

section LegendreHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma tendsto_slope_nhdsGT_zero {f : ℝ → ℝ} {f' : ℝ} (hder : HasDerivAt f f' 0) :
    Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 f') := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hder
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
  refine (hslope.mono_left hle).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [slope, sub_zero, div_eq_inv_mul]

private lemma legendre_nonneg {L : E → ℝ} (hL0 : L 0 = 0) (x : E) : (0 : EReal) ≤ legendre L x := by
  have h := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (L z : EReal)) 0 x
  simpa [legendre_def, hL0] using h

private lemma legendre_ne_bot (L : E → ℝ) (x : E) : legendre L x ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top _) x

private lemma toReal_legendre_nonneg {L : E → ℝ} (hL0 : L 0 = 0) (x : E) :
    0 ≤ (legendre L x).toReal :=
  EReal.toReal_nonneg (legendre_nonneg hL0 x)

private lemma le_toReal_legendre_of_ne_top {L : E → ℝ} {x : E} (hne : legendre L x ≠ ⊤) (y : E) :
    ⟪y, x⟫ - L y ≤ (legendre L x).toReal := by
  have h := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (L z : EReal)) y x
  rw [← legendre_def] at h
  have hcoe : (((⟪y, x⟫ - L y : ℝ) : EReal)) ≤ legendre L x := by
    simpa [EReal.coe_sub] using h
  have htr := EReal.toReal_le_toReal hcoe (EReal.coe_ne_bot _) hne
  rwa [EReal.toReal_coe] at htr

private lemma toReal_legendre_le_of_forall_le {L : E → ℝ} {x : E} {c : ℝ}
    (h : ∀ y : E, ⟪y, x⟫ - L y ≤ c) :
    (legendre L x).toReal ≤ c := by
  have hle : legendre L x ≤ (c : EReal) := by
    rw [legendre_def]
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
    have hy := EReal.coe_le_coe_iff.mpr (h y)
    simpa [EReal.coe_sub] using hy
  have htr := EReal.toReal_le_toReal hle (legendre_ne_bot L x) (EReal.coe_ne_top c)
  rwa [EReal.toReal_coe] at htr

private lemma legendre_ne_top_of_forall_le {L : E → ℝ} {x : E} {c : ℝ}
    (h : ∀ y : E, ⟪y, x⟫ - L y ≤ c) :
    legendre L x ≠ ⊤ := by
  have hle : legendre L x ≤ (c : EReal) := by
    rw [legendre_def]
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
    have hy := EReal.coe_le_coe_iff.mpr (h y)
    simpa [EReal.coe_sub] using hy
  exact ne_top_of_le_ne_top (EReal.coe_ne_top c) hle

private lemma legendre_scaling_le {L : E → ℝ} {r p : ℝ} (hr : 0 < r)
    (hscale : ∀ y : E, L (r⁻¹ • y) ≤ r ^ (-p) * L y)
    {x : E} (hne : legendre L (r • x) ≠ ⊤) :
    (legendre L ((r ^ p) • x)).toReal ≤ r ^ p * (legendre L (r • x)).toReal := by
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  refine toReal_legendre_le_of_forall_le fun y ↦ ?_
  set w : E := r⁻¹ • y
  have hyw : r • w = y := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hLw : r ^ p * L w ≤ L y := by
    have h1 := mul_le_mul_of_nonneg_left (hscale y) hrp_pos.le
    rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul] at h1
    exact h1
  have hinner : ⟪y, (r ^ p) • x⟫ = r ^ p * ⟪w, r • x⟫ := by
    rw [← hyw, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    ring
  have hsup : ⟪w, r • x⟫ - L w ≤ (legendre L (r • x)).toReal :=
    le_toReal_legendre_of_ne_top hne w
  calc ⟪y, (r ^ p) • x⟫ - L y
      ≤ r ^ p * ⟪w, r • x⟫ - r ^ p * L w := by linarith
    _ = r ^ p * (⟪w, r • x⟫ - L w) := by ring
    _ ≤ r ^ p * (legendre L (r • x)).toReal :=
        mul_le_mul_of_nonneg_left hsup hrp_pos.le

private lemma legendre_biconjugate_toReal_eq [FiniteDimensional ℝ E] {L : E → ℝ}
    (hL : IsRadialConvexCost L) (hfin : ∀ z : E, legendre L z ≠ ⊤) (x : E) :
    (legendre (fun z ↦ (legendre L z).toReal) x).toReal = L x := by
  have hbic := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (f := fun z ↦ (L z : EReal)) ?_ ?_ (fun z ↦ EReal.coe_ne_bot _)
  · have hfun : (fun z ↦ ((legendre L z).toReal : EReal)) =
        TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (L z : EReal)) := by
      ext z
      by_cases htop : legendre L z = ⊤
      · exact (hfin z htop).elim
      · rw [← legendre_def]
        exact EReal.coe_toReal htop (legendre_ne_bot L z)
    have hx := congrFun hbic x
    rw [← hfun, ← legendre_def] at hx
    simpa using congrArg EReal.toReal hx
  · have hepi : {p : E × ℝ | ((L p.1 : EReal) ≤ (p.2 : EReal))} = {p : E × ℝ | L p.1 ≤ p.2} := by
      ext p; simp
    rw [hepi]
    simpa using hL.1.convex_epigraph
  · exact continuous_coe_real_ereal.comp_lowerSemicontinuous
      (continuous_of_convexOn_univ hL.1).lowerSemicontinuous
      (fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h)

end LegendreHelpers

/-! ### 2. Proposition 7.2: Preservation of Two-Sided $\Delta_2$ under Legendre Conjugation -/

section Proposition72

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma legendre_aux [FiniteDimensional ℝ E] [Nontrivial E] {L : E → ℝ}
    (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L)
    (hp_minus : 1 < leftDirDeriv (youngRatio L) 1 1) :
    (∀ x : E, Papers.arxiv_2512_00184.legendre L x ≠ ⊤) ∧
      IsRadialConvexCost (fun x ↦ (Papers.arxiv_2512_00184.legendre L x).toReal) ∧
      HasTwoSidedDelta2 (fun x ↦ (Papers.arxiv_2512_00184.legendre L x).toReal) ∧
      dirDeriv (youngRatio (fun x ↦ (Papers.arxiv_2512_00184.legendre L x).toReal)) 1 1 ≤
        leftDirDeriv (youngRatio L) 1 1 / (leftDirDeriv (youngRatio L) 1 1 - 1) ∧
      dirDeriv (youngRatio L) 1 1 / (dirDeriv (youngRatio L) 1 1 - 1) ≤
        leftDirDeriv (youngRatio
          (fun x ↦ (Papers.arxiv_2512_00184.legendre L x).toReal)) 1 1 := by
  set L_star : E → ℝ := fun x ↦ (Papers.arxiv_2512_00184.legendre L x).toReal
  set p_minus : ℝ := leftDirDeriv (youngRatio L) 1 1
  set p_plus : ℝ := dirDeriv (youngRatio L) 1 1
  have hp_le : p_minus ≤ p_plus := leftDirDeriv_le_rightDirDeriv_youngRatio hL hΔ
  have hp_plus : 1 < p_plus := hp_minus.trans_le hp_le
  have hp_minus_pos : 0 < p_minus := zero_lt_one.trans hp_minus
  have hp_plus_pos : 0 < p_plus := zero_lt_one.trans hp_plus
  have hp_minus_sub : 0 < p_minus - 1 := sub_pos.mpr hp_minus
  have hp_plus_sub : 0 < p_plus - 1 := sub_pos.mpr hp_plus
  have hL_le_pow : ∀ (s : ℝ) (w : E), 0 ≤ s → s ≤ 1 → L (s • w) ≤ s ^ p_minus * L w := by
    intro s w hs0 hs1
    rcases eq_or_ne w 0 with rfl | hw
    · simp [hL.2.2.1]
    · have hbdd := (hasTwoSidedDelta2_iff_bddAbove_youngRatio hL).mp hΔ
      have hrat : L (s • w) / L w ≤ s ^ p_minus := by
        rcases hs0.eq_or_lt with rfl | hs_pos
        · simp [hL.2.2.1, Real.zero_rpow hp_minus_pos.ne']
        · have h1 : L (s • w) / L w ≤ youngRatio L s := by
            simp only [youngRatio_def, hs0, ↓reduceIte]
            exact le_csSup (hbdd s hs_pos) ⟨w, hw, rfl⟩
          exact h1.trans (youngRatio_le_rpow_of_le_one hL hΔ hs0 hs1)
      exact (div_le_iff₀ (hL.2.2.2 w hw)).mp hrat
  have hL_ge_pow : ∀ (s : ℝ) (w : E), 0 ≤ s → 1 ≤ s → L (s • w) ≤ s ^ p_plus * L w := by
    intro s w hs0 hs1
    rcases eq_or_ne w 0 with rfl | hw
    · simp [hL.2.2.1]
    · have hs_pos : 0 < s := zero_lt_one.trans_le hs1
      have hbdd := (hasTwoSidedDelta2_iff_bddAbove_youngRatio hL).mp hΔ s hs_pos
      have hrat : L (s • w) / L w ≤ s ^ p_plus := by
        have h1 : L (s • w) / L w ≤ youngRatio L s := by
          simp only [youngRatio_def, hs0, ↓reduceIte]
          exact le_csSup (hbdd) ⟨w, hw, rfl⟩
        exact h1.trans (youngRatio_le_rpow_of_one_le hL hΔ hs1)
      exact (div_le_iff₀ (hL.2.2.2 w hw)).mp hrat
  have hL_coercive : ∃ c > 0, ∀ y : E, 1 ≤ ‖y‖ → c * ‖y‖ ^ p_minus ≤ L y := by
    have hcont : Continuous L := continuous_of_convexOn_univ hL.1
    have hs_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hs_ne hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu₀_mem
      norm_num at hu₀_mem
    refine ⟨L u₀, hL.2.2.2 u₀ hu₀_ne, fun y hy ↦ ?_⟩
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy
    set u : E := ‖y‖⁻¹ • y
    have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
        inv_mul_cancel₀ hy_pos.ne']
    have hLu : L u₀ ≤ L u := hu₀_min hu_mem
    have h1 := hL_le_pow ‖y‖⁻¹ y (inv_nonneg.mpr hy_pos.le) (inv_le_one_of_one_le₀ hy)
    have h2 : L u₀ ≤ ‖y‖ ^ (-p_minus) * L y := by
      have hinv_rpow : (‖y‖⁻¹) ^ p_minus = ‖y‖ ^ (-p_minus) := by
        rw [Real.inv_rpow hy_pos.le, Real.rpow_neg hy_pos.le]
      rw [hinv_rpow] at h1
      exact hLu.trans h1
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hy_pos p_minus).le
    rw [← mul_assoc, ← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero, one_mul] at h3
    rwa [mul_comm] at h3
  have hleg_ne_top : ∀ x : E, Papers.arxiv_2512_00184.legendre L x ≠ ⊤ := by
    intro x
    obtain ⟨c, hc_pos, hc_coerc⟩ := hL_coercive
    set R : ℝ := max 1 ((‖x‖ / c) ^ (1 / (p_minus - 1)) + 1)
    have hR_ge_one : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
    have hcont : Continuous (fun y : E ↦ ⟪y, x⟫ - L y) :=
      (continuous_id.inner continuous_const).sub (continuous_of_convexOn_univ hL.1)
    have hbdd_ball : BddAbove ((fun y : E ↦ ⟪y, x⟫ - L y) '' Metric.closedBall (0 : E) R) :=
      ((isCompact_closedBall (0 : E) R).image hcont).bddAbove
    set M : ℝ := max 0 (sSup ((fun y : E ↦ ⟪y, x⟫ - L y) '' Metric.closedBall (0 : E) R))
    refine legendre_ne_top_of_forall_le (c := M) fun y ↦ ?_
    by_cases hyR : ‖y‖ ≤ R
    · have hmem : y ∈ Metric.closedBall (0 : E) R := by simp [hyR]
      exact (le_csSup hbdd_ball ⟨y, hmem, rfl⟩).trans (le_max_right _ _)
    · push Not at hyR
      have hy_ge1 : 1 ≤ ‖y‖ := hR_ge_one.trans hyR.le
      have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy_ge1
      have hpow_ge : ‖x‖ / c ≤ ‖y‖ ^ (p_minus - 1) := by
        have hbase : (‖x‖ / c) ^ (1 / (p_minus - 1)) ≤ ‖y‖ :=
          (le_add_of_nonneg_right zero_le_one).trans ((le_max_right _ _).trans hyR.le)
        have hpow := Real.rpow_le_rpow (by positivity) hbase hp_minus_sub.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_minus_sub.ne',
          Real.rpow_one] at hpow
        exact hpow
      have hcx_le : ‖x‖ * ‖y‖ ≤ c * ‖y‖ ^ p_minus := by
        have h1 : ‖x‖ ≤ ‖y‖ ^ (p_minus - 1) * c := (div_le_iff₀ hc_pos).mp hpow_ge
        calc ‖x‖ * ‖y‖ ≤ (‖y‖ ^ (p_minus - 1) * c) * ‖y‖ :=
              mul_le_mul_of_nonneg_right h1 hy_pos.le
          _ = c * (‖y‖ ^ (p_minus - 1) * ‖y‖) := by ring
          _ = c * ‖y‖ ^ p_minus := by
              rw [← Real.rpow_add_one hy_pos.ne', sub_add_cancel]
      have hinner_le : ⟪y, x⟫ ≤ ‖x‖ * ‖y‖ := by
        rw [real_inner_comm]
        exact real_inner_le_norm x y
      have hLy_ge : c * ‖y‖ ^ p_minus ≤ L y := hc_coerc y hy_ge1
      have hle0 : ⟪y, x⟫ - L y ≤ 0 := by linarith
      exact hle0.trans (le_max_left _ _)
  have hL_star_cost : IsRadialConvexCost L_star := by
    refine ⟨⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩,
      fun x ↦ toReal_legendre_nonneg hL.2.2.1 x, ?_, fun x hx ↦ ?_⟩
    · simp only [smul_eq_mul]
      refine toReal_legendre_le_of_forall_le fun y ↦ ?_
      have h1 : ⟪y, x⟫ - L y ≤ L_star x := le_toReal_legendre_of_ne_top (hleg_ne_top x) y
      have h2 : ⟪y, z⟫ - L y ≤ L_star z := le_toReal_legendre_of_ne_top (hleg_ne_top z) y
      have hlin : ⟪y, a • x + b • z⟫ - L y = a * (⟪y, x⟫ - L y) + b * (⟪y, z⟫ - L y) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        calc a * ⟪y, x⟫ + b * ⟪y, z⟫ - L y
            = a * ⟪y, x⟫ + b * ⟪y, z⟫ - (a + b) * L y := by rw [hab, one_mul]
          _ = a * (⟪y, x⟫ - L y) + b * (⟪y, z⟫ - L y) := by ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    · apply le_antisymm _ (toReal_legendre_nonneg hL.2.2.1 0)
      refine toReal_legendre_le_of_forall_le fun y ↦ ?_
      simp only [inner_zero_right, zero_sub, neg_nonpos]
      exact hL.2.1 y
    · have hLx_pos : 0 < L x := hL.2.2.2 x hx
      have hx_norm_sq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      set t : ℝ := min (1 / 2) ((‖x‖ ^ 2 / (2 * L x)) ^ (1 / (p_minus - 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
      have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have ht_pow_le : t ^ (p_minus - 1) ≤ ‖x‖ ^ 2 / (2 * L x) := by
        have hbase : t ≤ (‖x‖ ^ 2 / (2 * L x)) ^ (1 / (p_minus - 1)) := min_le_right _ _
        have hpow := Real.rpow_le_rpow ht_pos.le hbase hp_minus_sub.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_minus_sub.ne',
          Real.rpow_one] at hpow
        exact hpow
      have hLt_le : L (t • x) ≤ t * (‖x‖ ^ 2 / 2) := by
        have h1 : L (t • x) ≤ t ^ p_minus * L x := hL_le_pow t x ht_pos.le ht_le1
        have h2 : t ^ p_minus * L x = t * (t ^ (p_minus - 1) * L x) := by
          have hp_eq : t ^ p_minus = t * t ^ (p_minus - 1) := by
            calc t ^ p_minus = t ^ (1 + (p_minus - 1)) := by ring_nf
              _ = t ^ (1 : ℝ) * t ^ (p_minus - 1) := Real.rpow_add ht_pos 1 (p_minus - 1)
              _ = t * t ^ (p_minus - 1) := by rw [Real.rpow_one]
          rw [hp_eq, mul_assoc]
        have h3 : t ^ (p_minus - 1) * L x ≤ ‖x‖ ^ 2 / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L x)).mp ht_pow_le
          linarith
        calc L (t • x) ≤ t * (t ^ (p_minus - 1) * L x) := h2 ▸ h1
          _ ≤ t * (‖x‖ ^ 2 / 2) := mul_le_mul_of_nonneg_left h3 ht_pos.le
      have hsup := le_toReal_legendre_of_ne_top (hleg_ne_top x) (t • x)
      have hinner : ⟪t • x, x⟫ = t * ‖x‖ ^ 2 := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      dsimp [L_star]
      linarith [mul_pos ht_pos (half_pos hx_norm_sq)]
  set q_plus : ℝ := p_minus / (p_minus - 1)
  set q_minus : ℝ := p_plus / (p_plus - 1)
  have hq_plus_pos : 0 < q_plus := div_pos hp_minus_pos hp_minus_sub
  have hq_minus_pos : 0 < q_minus := div_pos hp_plus_pos hp_plus_sub
  have hL_star_rpow_ge : ∀ (s : ℝ) (z : E), 1 ≤ s → L_star (s • z) ≤ s ^ q_plus * L_star z := by
    intro s z hs1
    have hs_pos : 0 < s := zero_lt_one.trans_le hs1
    set r : ℝ := s ^ (1 / (p_minus - 1))
    have hr_ge1 : 1 ≤ r := Real.one_le_rpow hs1 (by positivity)
    have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
    have hscale : ∀ y : E, L (r⁻¹ • y) ≤ r ^ (-p_minus) * L y := by
      intro y
      have h1 := hL_le_pow r⁻¹ y (inv_nonneg.mpr hr_pos.le) (inv_le_one_of_one_le₀ hr_ge1)
      have hinv_rpow : (r⁻¹) ^ p_minus = r ^ (-p_minus) := by
        rw [Real.inv_rpow hr_pos.le, Real.rpow_neg hr_pos.le]
      rwa [hinv_rpow] at h1
    have hr_sub : r ^ (p_minus - 1) = s := by
      dsimp [r]
      rw [← Real.rpow_mul hs_pos.le, one_div_mul_cancel hp_minus_sub.ne', Real.rpow_one]
    have hrp_eq_sq : r ^ p_minus = s ^ q_plus := by
      dsimp [r, q_plus]
      rw [← Real.rpow_mul hs_pos.le, one_div_mul_eq_div]
    have hrp_smul : (r ^ p_minus) • (r⁻¹ • z) = s • z := by
      rw [smul_smul]
      congr 1
      have h1 : r ^ p_minus = r * r ^ (p_minus - 1) := by
        calc r ^ p_minus = r ^ (1 + (p_minus - 1)) := by ring_nf
          _ = r ^ (1 : ℝ) * r ^ (p_minus - 1) := Real.rpow_add hr_pos 1 (p_minus - 1)
          _ = r * r ^ (p_minus - 1) := by rw [Real.rpow_one]
      rw [h1, hr_sub]
      field_simp [hr_pos.ne']
    have hr_smul : r • (r⁻¹ • z) = z := by
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hsc' := legendre_scaling_le hr_pos hscale
      (by rw [hr_smul]; exact hleg_ne_top z)
    rw [hrp_smul, hr_smul, hrp_eq_sq] at hsc'
    exact hsc'
  have hΔ_star : HasTwoSidedDelta2 L_star :=
    ⟨(2 : ℝ) ^ q_plus, by positivity, fun z ↦ hL_star_rpow_ge 2 z one_le_two⟩
  have hright_bound : dirDeriv (youngRatio L_star) 1 1 ≤ q_plus := by
    rw [dirDeriv_def, TauCeti.rightDirDeriv_def]
    simp only [smul_eq_mul, mul_one]
    have hΦ1 : youngRatio L_star 1 = 1 := youngRatio_one hL_star_cost
    have hder : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ q_plus) q_plus 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ q_plus) q_plus (1 + 0) := by
        simpa using Real.hasDerivAt_rpow_const (p := q_plus) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
      simpa [Function.comp_def] using h2.comp 0 h1
    have htend : Tendsto (fun t : ℝ ↦ ((1 + t) ^ q_plus - 1) / t) (𝓝[>] 0) (𝓝 q_plus) := by
      simpa using tendsto_slope_nhdsGT_zero hder
    refine le_of_tendsto_of_tendsto
      (f := fun t : ℝ ↦ (youngRatio L_star (1 + t) - youngRatio L_star 1) / t) ?_ htend ?_
    · have h := TauCeti.tendsto_rightDirDerivOn (convexOn_youngRatio hL_star_cost hΔ_star)
        (x := (1 : ℝ)) (u := (1 : ℝ)) (by norm_num) ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩
      rw [TauCeti.rightDirDerivOn_def] at h
      simp only [smul_eq_mul, mul_one, mem_Ici] at h
      have hset : {t : ℝ | 0 < t ∧ 0 ≤ 1 + t} = Ioi (0 : ℝ) := by
        ext t
        simp only [mem_ofPred_eq, mem_Ioi]
        exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, by linarith⟩⟩
      rwa [hset] at h
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1t : 1 ≤ 1 + t := by linarith
      have hΦ_le : youngRatio L_star (1 + t) ≤ (1 + t) ^ q_plus := by
        simp only [youngRatio_def, (by linarith : (0 : ℝ) ≤ 1 + t), ↓reduceIte]
        refine csSup_le ?_ ?_
        · obtain ⟨z₀, hz₀⟩ := exists_ne (0 : E)
          exact ⟨L_star ((1 + t) • z₀) / L_star z₀, z₀, hz₀, rfl⟩
        · rintro _ ⟨z, hz, rfl⟩
          rw [div_le_iff₀ (hL_star_cost.2.2.2 z hz)]
          exact hL_star_rpow_ge (1 + t) z h1t
      rw [hΦ1]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hΦ_le 1) ht.le
  have hL_star_rpow_le :
      ∀ (s : ℝ) (z : E), 0 < s → s ≤ 1 → L_star (s • z) ≤ s ^ q_minus * L_star z := by
    intro s z hs_pos hs1
    set r : ℝ := s ^ (1 / (p_plus - 1))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hs_pos _
    have hr_le1 : r ≤ 1 := Real.rpow_le_one hs_pos.le hs1 (by positivity)
    have hr_ge1_inv : 1 ≤ r⁻¹ := one_le_inv₀ hr_pos |>.mpr hr_le1
    have hscale : ∀ y : E, L (r⁻¹ • y) ≤ r ^ (-p_plus) * L y := by
      intro y
      have h1 := hL_ge_pow r⁻¹ y (inv_nonneg.mpr hr_pos.le) hr_ge1_inv
      have hinv_rpow : (r⁻¹) ^ p_plus = r ^ (-p_plus) := by
        rw [Real.inv_rpow hr_pos.le, Real.rpow_neg hr_pos.le]
      rwa [hinv_rpow] at h1
    have hr_sub : r ^ (p_plus - 1) = s := by
      dsimp [r]
      rw [← Real.rpow_mul hs_pos.le, one_div_mul_cancel hp_plus_sub.ne', Real.rpow_one]
    have hrp_eq_sq : r ^ p_plus = s ^ q_minus := by
      dsimp [r, q_minus]
      rw [← Real.rpow_mul hs_pos.le, one_div_mul_eq_div]
    have hrp_smul : (r ^ p_plus) • (r⁻¹ • z) = s • z := by
      rw [smul_smul]
      congr 1
      have h1 : r ^ p_plus = r * r ^ (p_plus - 1) := by
        calc r ^ p_plus = r ^ (1 + (p_plus - 1)) := by ring_nf
          _ = r ^ (1 : ℝ) * r ^ (p_plus - 1) := Real.rpow_add hr_pos 1 (p_plus - 1)
          _ = r * r ^ (p_plus - 1) := by rw [Real.rpow_one]
      rw [h1, hr_sub]
      field_simp [hr_pos.ne']
    have hr_smul : r • (r⁻¹ • z) = z := by
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hsc' := legendre_scaling_le hr_pos hscale (by rw [hr_smul]; exact hleg_ne_top z)
    rw [hrp_smul, hr_smul, hrp_eq_sq] at hsc'
    exact hsc'
  have hq_minus_le_left : q_minus ≤ leftDirDeriv (youngRatio L_star) 1 1 := by
    rw [leftDirDeriv_def, TauCeti.leftDirDeriv_def]
    simp only [smul_eq_mul, mul_one]
    have hΦ1 : youngRatio L_star 1 = 1 := youngRatio_one hL_star_cost
    set Lder : ℝ := TauCeti.leftDirDerivOn (youngRatio L_star) (Set.Ici (0 : ℝ)) 1 1
    have hbdd : BddAbove ((fun t : ℝ ↦ (youngRatio L_star 1 - youngRatio L_star (1 - t)) / t) ''
        Ioi (0 : ℝ)) := by
      refine ⟨max Lder 1, ?_⟩
      rintro _ ⟨t, ht : 0 < t, rfl⟩
      dsimp only
      by_cases ht1 : t ≤ 1
      · have hsec := TauCeti.secant_le_leftDirDerivOn (convexOn_youngRatio hL_star_cost hΔ_star)
          (x := (1 : ℝ)) (u := (1 : ℝ)) ⟨1, zero_lt_one, by norm_num⟩ ht
          (by simp only [smul_eq_mul, mul_one]; exact mem_Ici.mpr (sub_nonneg.mpr ht1))
        simp only [smul_eq_mul, mul_one] at hsec
        exact hsec.trans (le_max_left _ _)
      · push Not at ht1
        have h0 : youngRatio L_star (1 - t) = 0 := by
          simp [youngRatio_def, (by linarith : ¬ (0 : ℝ) ≤ 1 - t)]
        rw [hΦ1, h0, sub_zero]
        exact ((div_le_one ht).mpr ht1.le).trans (le_max_right _ _)
    have hder : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ q_minus) (-q_minus) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ q_minus) q_minus (1 - 0) := by
        simpa using Real.hasDerivAt_rpow_const (p := q_minus) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
      have hcomp := h2.comp 0 h1
      simpa [Function.comp_def] using hcomp
    have hsl := hasDerivAt_iff_tendsto_slope.mp hder
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
    have htend : Tendsto (fun t : ℝ ↦ (1 - (1 - t) ^ q_minus) / t) (𝓝[>] 0) (𝓝 q_minus) := by
      have hneg : Tendsto (fun t : ℝ ↦ -slope (fun u : ℝ ↦ (1 - u) ^ q_minus) 0 t)
          (𝓝[>] 0) (𝓝 q_minus) := by
        simpa using (hsl.mono_left hle_nhds).neg
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with _ (_ : 0 < _)
      simp only [slope, vsub_eq_sub, sub_zero, Real.one_rpow, smul_eq_mul, div_eq_inv_mul]
      ring
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    have hΦ_le : youngRatio L_star (1 - t) ≤ (1 - t) ^ q_minus := by
      simp only [youngRatio_def, h1t_pos.le, ↓reduceIte]
      refine csSup_le ?_ ?_
      · obtain ⟨z₀, hz₀⟩ := exists_ne (0 : E)
        exact ⟨L_star ((1 - t) • z₀) / L_star z₀, z₀, hz₀, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        rw [div_le_iff₀ (hL_star_cost.2.2.2 z hz)]
        exact hL_star_rpow_le (1 - t) z h1t_pos (by linarith)
    have hmem : (youngRatio L_star 1 - youngRatio L_star (1 - t)) / t ∈
        (fun s : ℝ ↦ (youngRatio L_star 1 - youngRatio L_star (1 - s)) / s) '' Ioi (0 : ℝ) :=
      ⟨t, ht0, rfl⟩
    have hquot_le : (1 - (1 - t) ^ q_minus) / t ≤
        (youngRatio L_star 1 - youngRatio L_star (1 - t)) / t := by
      rw [hΦ1]
      exact div_le_div_of_nonneg_right (sub_le_sub_left hΦ_le 1) ht0.le
    exact hquot_le.trans (le_csSup hbdd hmem)
  exact ⟨hleg_ne_top, hL_star_cost, hΔ_star, hright_bound, hq_minus_le_left⟩

/-- **Proposition 7.2** (`Orlicz-norms6-Revision2.tex:985–1022`, `arXiv:2512.00184v3`, eq. (7.3)):
if $L$ satisfies the two-sided $\Delta_2$-condition with $p_- = \Phi_L'(1-) > 1$, then its
Legendre–Fenchel conjugate $L^*$ also satisfies the two-sided $\Delta_2$-condition, with
$\Phi_{L^*}'(1+) \le \frac{p_-}{p_- - 1}$ and $\Phi_{L^*}'(1-) \le \frac{p_+}{p_+ - 1}$. -/
theorem HasTwoSidedDelta2.legendre [FiniteDimensional ℝ E] [Nontrivial E] {L : E → ℝ}
    (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L)
    (hp_minus : 1 < leftDirDeriv (youngRatio L) 1 1) :
    IsRadialConvexCost (fun x ↦ (Papers.arxiv_2512_00184.legendre L x).toReal) ∧
      HasTwoSidedDelta2 (fun x ↦ (Papers.arxiv_2512_00184.legendre L x).toReal) ∧
      dirDeriv (youngRatio (fun x ↦ (Papers.arxiv_2512_00184.legendre L x).toReal)) 1 1 ≤
        leftDirDeriv (youngRatio L) 1 1 / (leftDirDeriv (youngRatio L) 1 1 - 1) ∧
      leftDirDeriv (youngRatio (fun x ↦ (Papers.arxiv_2512_00184.legendre L x).toReal)) 1 1 ≤
        dirDeriv (youngRatio L) 1 1 / (dirDeriv (youngRatio L) 1 1 - 1) := by
  set L_star : E → ℝ := fun x ↦ (Papers.arxiv_2512_00184.legendre L x).toReal
  obtain ⟨hleg_ne_top, hL_star_cost, hΔ_star, hright_bound, hq_minus_le_left⟩ :=
    legendre_aux hL hΔ hp_minus
  set p_plus : ℝ := dirDeriv (youngRatio L) 1 1
  have hp_plus : 1 < p_plus := hp_minus.trans_le (leftDirDeriv_le_rightDirDeriv_youngRatio hL hΔ)
  have hp_plus_sub : 0 < p_plus - 1 := sub_pos.mpr hp_plus
  set q_minus : ℝ := p_plus / (p_plus - 1)
  have hq_minus_gt_one : 1 < q_minus := by
    dsimp [q_minus]
    rw [one_lt_div hp_plus_sub]
    linarith
  have hp_star_gt_one : 1 < leftDirDeriv (youngRatio L_star) 1 1 :=
    hq_minus_gt_one.trans_le hq_minus_le_left
  set p_star : ℝ := leftDirDeriv (youngRatio L_star) 1 1
  have hp_star_sub : 0 < p_star - 1 := sub_pos.mpr hp_star_gt_one
  have hbic_eq : (fun x : E ↦ (Papers.arxiv_2512_00184.legendre L_star x).toReal) = L := by
    ext x
    exact legendre_biconjugate_toReal_eq hL hleg_ne_top x
  have hstep1 : dirDeriv (youngRatio L) 1 1 ≤ p_star / (p_star - 1) := by
    have h := (legendre_aux hL_star_cost hΔ_star hp_star_gt_one).2.2.2.1
    rw [hbic_eq] at h
    exact h
  have hmul : p_plus * (p_star - 1) ≤ p_star := (le_div_iff₀ hp_star_sub).mp hstep1
  have hleft_bound : leftDirDeriv (youngRatio L_star) 1 1 ≤ q_minus := by
    rw [le_div_iff₀ hp_plus_sub]
    linarith
  exact ⟨hL_star_cost, hΔ_star, hright_bound, hleft_bound⟩

/-- Non-vacuity witness for **Proposition 7.2** (`Orlicz-norms6-Revision2.tex:985–1022`,
`arXiv:2512.00184v3`): on $\mathbb{R}$, $L(x) = \|x\|^2 \max(\|x\|, 1)$ satisfies
`IsRadialConvexCost L`, `HasTwoSidedDelta2 L`, and $1 < \Phi_L'(1-) = 2$. -/
theorem prop_7_2_nonempty_witness :
    ∃ L : ℝ → ℝ,
      IsRadialConvexCost L ∧ HasTwoSidedDelta2 L ∧ 1 < leftDirDeriv (youngRatio L) 1 1 := by
  obtain ⟨_, _, hL, hΔ, _, hleft, _, _⟩ := example_6_5 (E := ℝ) (p := 2) one_le_two
  exact ⟨_, hL, hΔ, by linarith⟩

end Proposition72

/-! ### 3. Remark 7.3: Vanishing Near Zero and Explicit Conjugate of $L(x) =
  \|x\| \max(\|x\|, 1)$ -/

section Remark73

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Remark 7.3** (`Orlicz-norms6-Revision2.tex:1026–1028`, `arXiv:2512.00184v3`): if
$L(0) = 0$ and $L(y) \ge c \|y\|$ for all $y \in E$, then $L^*(x) = 0$ whenever $\|x\| \le c$. -/
theorem legendre_eq_zero_of_linear_lower_bound {L : E → ℝ} (hL0 : L 0 = 0) {c : ℝ}
    (hlb : ∀ y : E, c * ‖y‖ ≤ L y) {x : E} (hx : ‖x‖ ≤ c) :
    legendre L x = 0 := by
  apply le_antisymm _ (legendre_nonneg hL0 x)
  rw [legendre_def]
  refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
  have h1 : ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
  have h2 : ‖y‖ * ‖x‖ ≤ c * ‖y‖ := by
    rw [mul_comm c ‖y‖]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg y)
  have hsub : ⟪y, x⟫ - L y ≤ 0 := by linarith [hlb y]
  simpa [EReal.coe_sub] using EReal.coe_le_coe_iff.mpr hsub

/-- **Remark 7.3** (`Orlicz-norms6-Revision2.tex:1026–1028`, `arXiv:2512.00184v3`): if
$L(0) = 0$ and $L(y) \ge c \|y\|$ for all $y \in E$ with $c > 0$, then $L^*(x) = 0$ for all
sufficiently small $\|x\|$. -/
theorem eventually_legendre_eq_zero_of_linear_lower_bound {L : E → ℝ} (hL0 : L 0 = 0) {c : ℝ}
    (hc : 0 < c) (hlb : ∀ y : E, c * ‖y‖ ≤ L y) :
    ∀ᶠ x in 𝓝 (0 : E), legendre L x = 0 := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) hc] with x hx
  exact legendre_eq_zero_of_linear_lower_bound hL0 hlb (by simpa using hx)

/-- **Remark 7.3** (`Orlicz-norms6-Revision2.tex:1026–1038`, `arXiv:2512.00184v3`):
for $L(x) = \|x\| \max(\|x\|, 1)$, we have $p_- = 1$, $p_+ = 2$, and $L^*(x) = 0$ for
$\|x\| \le 1$, $\|x\| - 1$ for $1 \le \|x\| \le 2$, and $\|x\|^2 / 4$ for $\|x\| \ge 2$. -/
theorem example_remark_7_3 [Nontrivial E] :
    let L : E → ℝ := fun x ↦ ‖x‖ * max ‖x‖ 1
    IsRadialConvexCost L ∧ HasTwoSidedDelta2 L ∧
      leftDirDeriv (youngRatio L) 1 1 = 1 ∧
      dirDeriv (youngRatio L) 1 1 = 2 ∧
      (∀ x : E, legendre L x =
        ((max 0 (if ‖x‖ ≤ 2 then ‖x‖ - 1 else ‖x‖ ^ 2 / 4) : ℝ) : EReal)) ∧
      (∀ x : E, ‖x‖ ≤ 1 → legendre L x = 0) := by
  intro L
  obtain ⟨_, _, hL_cost, hΔ, _, hleft, hright, _⟩ := example_6_5 (E := E) (p := 1) le_rfl
  have hL_eq : (fun x : E ↦ (fun r : ℝ ↦ r ^ (1 : ℝ) * max r 1) ‖x‖) = L := by
    ext x
    simp [L]
  rw [hL_eq] at hL_cost hΔ hleft hright
  norm_num at hright
  have hleg_eq : ∀ x : E, legendre L x =
      ((max 0 (if ‖x‖ ≤ 2 then ‖x‖ - 1 else ‖x‖ ^ 2 / 4) : ℝ) : EReal) := by
    intro x
    set r : ℝ := ‖x‖
    have hr0 : 0 ≤ r := norm_nonneg x
    set rhs : ℝ := max 0 (if r ≤ 2 then r - 1 else r ^ 2 / 4)
    have hrhs_nonneg : 0 ≤ rhs := le_max_left _ _
    have hub : ∀ y : E, ⟪y, x⟫ - L y ≤ rhs := by
      intro y
      set t : ℝ := ‖y‖
      have ht0 : 0 ≤ t := norm_nonneg y
      have hinner : ⟪y, x⟫ ≤ r * t := by
        rw [real_inner_comm]
        exact real_inner_le_norm x y
      have hLy : L y = t * max t 1 := rfl
      have h1d : r * t - t * max t 1 ≤ rhs := by
        by_cases hr1 : r ≤ 1
        · have hmax_ge : 1 ≤ max t 1 := le_max_right t 1
          have hrt : r * t ≤ t * max t 1 := by nlinarith
          linarith
        · push Not at hr1
          by_cases hr2 : r ≤ 2
          · have hite : (if r ≤ 2 then r - 1 else r ^ 2 / 4) = r - 1 :=
              ite_eq_left_iff.mpr fun h ↦ (h hr2).elim
            have hrhs_val : rhs = r - 1 := by
              dsimp [rhs]
              rw [hite, max_eq_right (by linarith)]
            rw [hrhs_val]
            by_cases ht1 : t ≤ 1
            · rw [max_eq_right ht1, mul_one]
              nlinarith
            · push Not at ht1
              rw [max_eq_left ht1.le]
              have hsq : 0 ≤ (t - 1) * (t - (r - 1)) := mul_nonneg (by linarith) (by linarith)
              linarith
          · push Not at hr2
            have hite : (if r ≤ 2 then r - 1 else r ^ 2 / 4) = r ^ 2 / 4 :=
              ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hr2 h).elim
            have hrhs_val : rhs = r ^ 2 / 4 := by
              dsimp [rhs]
              rw [hite, max_eq_right (by positivity)]
            rw [hrhs_val]
            by_cases ht1 : t ≤ 1
            · rw [max_eq_right ht1, mul_one]
              have h1 : (r - 1) * t ≤ r - 1 := by nlinarith
              have h2 : 0 ≤ (r - 2) ^ 2 / 4 := by positivity
              linarith
            · push Not at ht1
              rw [max_eq_left ht1.le]
              have hsq : 0 ≤ (t - r / 2) ^ 2 := sq_nonneg _
              linarith
      linarith
    have hne_top : legendre L x ≠ ⊤ := legendre_ne_top_of_forall_le hub
    have htoReal : (legendre L x).toReal = rhs := by
      apply le_antisymm (toReal_legendre_le_of_forall_le hub)
      by_cases hr1 : r ≤ 1
      · have hite : (if r ≤ 2 then r - 1 else r ^ 2 / 4) = r - 1 :=
          ite_eq_left_iff.mpr fun h ↦ (h (hr1.trans one_le_two)).elim
        have hrhs0 : rhs = 0 := by
          dsimp [rhs]
          rw [hite, max_eq_left (by linarith)]
        rw [hrhs0]
        exact toReal_legendre_nonneg hL_cost.2.2.1 x
      · push Not at hr1
        have hx_ne : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hr1)
        have hr_pos : 0 < r := norm_pos_iff.mpr hx_ne
        by_cases hr2 : r ≤ 2
        · have hite : (if r ≤ 2 then r - 1 else r ^ 2 / 4) = r - 1 :=
            ite_eq_left_iff.mpr fun h ↦ (h hr2).elim
          have hrhs_val : rhs = r - 1 := by
            dsimp [rhs]
            rw [hite, max_eq_right (by linarith)]
          rw [hrhs_val]
          set y₀ : E := r⁻¹ • x
          have hy₀_norm : ‖y₀‖ = 1 := by
            simp [y₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
              inv_mul_cancel₀ hr_pos.ne', r]
          have hsup := le_toReal_legendre_of_ne_top hne_top y₀
          have hinner : ⟪y₀, x⟫ = r := by
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
            dsimp [r]
            field_simp [hr_pos.ne']
          have hLy₀ : L y₀ = 1 := by
            dsimp [L]
            rw [hy₀_norm, max_self, mul_one]
          linarith
        · push Not at hr2
          have hite : (if r ≤ 2 then r - 1 else r ^ 2 / 4) = r ^ 2 / 4 :=
            ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hr2 h).elim
          have hrhs_val : rhs = r ^ 2 / 4 := by
            dsimp [rhs]
            rw [hite, max_eq_right (by positivity)]
          rw [hrhs_val]
          set y₀ : E := (1 / 2 : ℝ) • x
          have hy₀_norm : ‖y₀‖ = r / 2 := by
            simp [y₀, norm_smul, r]
            ring
          have hsup := le_toReal_legendre_of_ne_top hne_top y₀
          have hinner : ⟪y₀, x⟫ = r ^ 2 / 2 := by
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
            dsimp [r]
            ring
          have hLy₀ : L y₀ = r ^ 2 / 4 := by
            dsimp [L]
            rw [hy₀_norm, max_eq_left (by linarith)]
            ring
          linarith
    rw [← EReal.coe_toReal hne_top (legendre_ne_bot L x), htoReal]
  refine ⟨hL_cost, hΔ, hleft, hright, hleg_eq, fun x hx ↦ ?_⟩
  have hite : (if ‖x‖ ≤ 2 then ‖x‖ - 1 else ‖x‖ ^ 2 / 4) = ‖x‖ - 1 :=
    ite_eq_left_iff.mpr fun h ↦ (h (hx.trans one_le_two)).elim
  rw [hleg_eq x, hite, max_eq_left (by linarith), EReal.coe_zero]

/-- Counterexample to the printed formula $L^*(x) = \max\{0, \|x\| - 1, \|x\|^2 / 4\}$ in
Remark 7.3 (`Orlicz-norms6-Revision2.tex:1036`, `arXiv:2512.00184v3`): at any unit vector
$\|x\| = 1$, $L^*(x) = 0$ whereas $\max\{0, 1 - 1, 1/4\} = 1/4$. -/
theorem remark_7_3_printed_formula_counterexample [Nontrivial E] :
    let L : E → ℝ := fun x ↦ ‖x‖ * max ‖x‖ 1
    ∃ x : E, ‖x‖ = 1 ∧
      legendre L x ≠ ((max 0 (max (‖x‖ - 1) (‖x‖ ^ 2 / 4)) : ℝ) : EReal) := by
  intro L
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  set u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hvn]
  refine ⟨u, hu, ?_⟩
  have h0 := (example_remark_7_3 (E := E)).2.2.2.2.2 u hu.le
  rw [h0, hu]
  intro hEq
  have hreal := congrArg EReal.toReal hEq
  norm_num at hreal

end Remark73

/-! ### 4. Proposition 7.4: Homogeneous Convex Functions -/

section Proposition74

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma legendre_ne_top_of_isRadialConvexCost_toReal {L : E → ℝ}
    (hL_nonneg : ∀ y : E, 0 ≤ L y)
    (hL_star : IsRadialConvexCost (fun x : E ↦ (legendre L x).toReal)) (x : E) :
    legendre L x ≠ ⊤ := by
  by_contra htop
  have hx_ne : x ≠ 0 := by
    rintro rfl
    exact legendre_ne_top_of_forall_le (c := 0) (fun y ↦ by simp [hL_nonneg y]) htop
  have hpos : 0 < (legendre L x).toReal := hL_star.2.2.2 x hx_ne
  simp [htop] at hpos

private lemma legendre_eq_top_of_lt_inner_posHomogeneous_one {L : E → ℝ}
    (hL0 : L 0 = 0) (hhom : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r * L x)
    {x y₀ : E} (hy₀ : L y₀ < ⟪y₀, x⟫) : legendre L x = ⊤ := by
  rw [legendre_def, TauCeti.fenchelConjugate_apply, eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  induction a using EReal.rec with
  | bot =>
    have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (L z : EReal)) 0 x
    rw [TauCeti.fenchelConjugate_apply] at h0
    exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa [hL0] using h0)
  | top => exact (lt_irrefl ⊤ ha).elim
  | coe r =>
    have hdiff_pos : 0 < ⟪y₀, x⟫ - L y₀ := sub_pos.mpr hy₀
    set t : ℝ := max 1 ((r + 1) / (⟪y₀, x⟫ - L y₀))
    have ht_pos : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
    have hval : r < ⟪t • y₀, x⟫ - L (t • y₀) := by
      rw [real_inner_smul_left, hhom y₀ t ht_pos.le]
      have h1 : r + 1 ≤ t * (⟪y₀, x⟫ - L y₀) :=
        (div_le_iff₀ hdiff_pos).mp (le_max_right _ _)
      linarith
    have hle_iSup : (((⟪t • y₀, x⟫ - L (t • y₀) : ℝ) : EReal)) ≤
        ⨆ z : E, ((innerₗ E z x : EReal) - (L z : EReal)) := by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (L z : EReal)) (t • y₀) x
      rw [TauCeti.fenchelConjugate_apply, innerₗ_apply_apply] at h
      simpa [EReal.coe_sub] using h
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hval) hle_iSup

private lemma posHomogeneous_one_sphere_bounds [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hhom : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r * L x) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧
      (∀ y : E, c * ‖y‖ ≤ L y) ∧ (∀ y : E, L y ≤ C₀ * ‖y‖) := by
  have hcont : Continuous L := continuous_of_convexOn_univ hL.1
  have hs_ne : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn hs_ne hcont.continuousOn
  obtain ⟨u₁, hu₁_mem, hu₁_max⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMaxOn hs_ne hcont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu₀_mem
    norm_num at hu₀_mem
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu₁_mem
    norm_num at hu₁_mem
  refine ⟨L u₀, L u₁, hL.2.2.2 u₀ hu₀_ne, hL.2.2.2 u₁ hu₁_ne, fun y ↦ ?_, fun y ↦ ?_⟩
  · rcases eq_or_ne y 0 with rfl | hy
    · simp [hL.2.2.1]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      set u : E := ‖y‖⁻¹ • y
      have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      have hLy : L y = ‖y‖ * L u := by
        have hyu : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
        conv_lhs => rw [hyu]
        exact hhom u ‖y‖ hy_pos.le
      rw [hLy, mul_comm ‖y‖]
      exact mul_le_mul_of_nonneg_right (hu₀_min hu_mem) hy_pos.le
  · rcases eq_or_ne y 0 with rfl | hy
    · simp [hL.2.2.1]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      set u : E := ‖y‖⁻¹ • y
      have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      have hLy : L y = ‖y‖ * L u := by
        have hyu : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
        conv_lhs => rw [hyu]
        exact hhom u ‖y‖ hy_pos.le
      rw [hLy, mul_comm ‖y‖]
      exact mul_le_mul_of_nonneg_right (hu₁_max hu_mem) hy_pos.le

/-- **Proposition 7.4** (`Orlicz-norms6-Revision2.tex:1044–1069`, `arXiv:2512.00184v3`, first
claim): if $L$ is positively homogeneous of order $p$, it satisfies the two-sided
$\Delta_2$-condition. -/
theorem hasTwoSidedDelta2_of_posHomogeneous {L : E → ℝ} {p : ℝ}
    (hhom : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r ^ p * L x) :
    HasTwoSidedDelta2 L :=
  ⟨(2 : ℝ) ^ p, by positivity, fun x ↦ by rw [hhom x 2 zero_le_two]⟩

/-- **Proposition 7.4** (`Orlicz-norms6-Revision2.tex:1044–1069`, `arXiv:2512.00184v3`,
homogeneous conjugate when $p > 1$): if $L$ is positively homogeneous of order $p > 1$, then
$L^*$ satisfies `IsRadialConvexCost L_star`, `HasTwoSidedDelta2 L_star`, and is positively
homogeneous of order $q = p / (p - 1)$. -/
theorem posHomogeneous_legendre_of_one_lt [FiniteDimensional ℝ E] [Nontrivial E] {L : E → ℝ}
    (hL : IsRadialConvexCost L) {p : ℝ} (hp : 1 < p)
    (hhom : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r ^ p * L x) :
    let L_star : E → ℝ := fun x ↦ (legendre L x).toReal
    IsRadialConvexCost L_star ∧ HasTwoSidedDelta2 L_star ∧
      ∀ (x : E) (r : ℝ), 0 ≤ r → L_star (r • x) = r ^ (p / (p - 1)) * L_star x := by
  intro L_star
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  have hΔ : HasTwoSidedDelta2 L := hasTwoSidedDelta2_of_posHomogeneous hhom
  have hΦ_eq : Set.EqOn (youngRatio L) (fun r : ℝ ↦ r ^ p) (Ioi (0 : ℝ)) := by
    intro r (hr : 0 < r)
    simp only [youngRatio_def, hr.le, ↓reduceIte]
    have himg : ((fun x : E ↦ L (r • x) / L x) '' {x : E | x ≠ 0}) = {r ^ p} := by
      ext y
      simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
      · rw [hhom x r hr.le, mul_div_cancel_right₀ _ (hL.2.2.2 x hx).ne'] at hy
        exact hy.symm
      · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
        exact ⟨x₀, hx₀, by rw [hhom x₀ r hr.le, mul_div_cancel_right₀ _ (hL.2.2.2 x₀ hx₀).ne', hy]⟩
    rw [himg, csSup_singleton]
  have hev := hΦ_eq.eventuallyEq_of_mem (Ioi_mem_nhds zero_lt_one)
  have hdiff : DifferentiableAt ℝ (youngRatio L) 1 :=
    (Real.differentiableAt_rpow_const_of_ne p one_ne_zero).congr_of_eventuallyEq hev
  have hderiv : deriv (youngRatio L) 1 = p := by
    rw [hev.deriv_eq]
    have hder : HasDerivAt (fun r : ℝ ↦ r ^ p) p 1 := by
      simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
    exact hder.deriv
  have hleft_eq : leftDirDeriv (youngRatio L) 1 1 = p := by
    have h1 := ((youngRatio_differentiableAt_one_tfae hL hΔ).out 1 2).mp hdiff
    rw [hderiv] at h1
    have hΦ1 : youngRatio L 1 = 1 := youngRatio_one hL
    have hsl := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
    have hmap : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝 (1 - 0)) :=
          (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact ne_of_lt (sub_lt_self 1 ht)
    have htend : Tendsto (fun t : ℝ ↦ (youngRatio L 1 - youngRatio L (1 - t)) / t)
        (𝓝[>] 0) (𝓝 p) := by
      rw [← hderiv]
      refine (hsl.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with _ (_ : 0 < _)
      simp only [slope, vsub_eq_sub, sub_sub_cancel_left, smul_eq_mul, div_eq_inv_mul,
        Function.comp_apply, inv_neg]
      ring
    set Lder : ℝ := TauCeti.leftDirDerivOn (youngRatio L) (Set.Ici (0 : ℝ)) 1 1
    have hbdd : BddAbove ((fun t : ℝ ↦ (youngRatio L 1 - youngRatio L (1 - t)) / t) ''
        Ioi (0 : ℝ)) := by
      refine ⟨max Lder 1, ?_⟩
      rintro _ ⟨t, ht : 0 < t, rfl⟩
      dsimp only
      by_cases ht1 : t ≤ 1
      · have hsec := TauCeti.secant_le_leftDirDerivOn (convexOn_youngRatio hL hΔ)
          (x := (1 : ℝ)) (u := (1 : ℝ)) ⟨1, zero_lt_one, by norm_num⟩ ht
          (by simp only [smul_eq_mul, mul_one]; exact mem_Ici.mpr (sub_nonneg.mpr ht1))
        simp only [smul_eq_mul, mul_one] at hsec
        exact hsec.trans (le_max_left _ _)
      · push Not at ht1
        have h0 : youngRatio L (1 - t) = 0 := by
          simp [youngRatio_def, (by linarith : ¬ (0 : ℝ) ≤ 1 - t)]
        rw [hΦ1, h0, sub_zero]
        exact ((div_le_one ht).mpr ht1.le).trans (le_max_right _ _)
    have hge : p ≤ leftDirDeriv (youngRatio L) 1 1 := by
      rw [leftDirDeriv_def, TauCeti.leftDirDeriv_def]
      simp only [smul_eq_mul, mul_one]
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact le_csSup hbdd ⟨t, ht, rfl⟩
    have hle : leftDirDeriv (youngRatio L) 1 1 ≤ p := by
      have hline : HasLineDerivAt ℝ (youngRatio L) p 1 1 := by
        simpa [hderiv] using (hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt 1)
      have hdir := TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt
        (S := Set.Ici (0 : ℝ)) (convexOn_youngRatio hL hΔ)
        (by rw [interior_Ici]; exact zero_lt_one) hline
      have hr_eq : dirDeriv (youngRatio L) 1 1 = p := by
        rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ]
        have huniv : TauCeti.rightDirDerivOn (youngRatio L) univ 1 1 =
            TauCeti.rightDirDerivOn (youngRatio L) (Set.Ici (0 : ℝ)) 1 1 := by
          rw [TauCeti.rightDirDerivOn_def, TauCeti.rightDirDerivOn_def]
          simp only [smul_eq_mul, mul_one]
          congr 1
          ext y
          simp only [mem_image, mem_ofPred_eq, mem_univ, and_true, mem_Ici]
          exact ⟨fun ⟨t, ht, hy⟩ ↦ ⟨t, ⟨ht, by linarith⟩, hy⟩, fun ⟨t, ⟨ht, _⟩, hy⟩ ↦ ⟨t, ht, hy⟩⟩
        rw [huniv, hdir.2]
      exact (leftDirDeriv_le_rightDirDeriv_youngRatio hL hΔ).trans hr_eq.le
    exact le_antisymm hle hge
  obtain ⟨hL_star_cost, hΔ_star, _, _⟩ :=
    HasTwoSidedDelta2.legendre hL hΔ (hleft_eq.symm ▸ hp)
  have hleg_ne_top : ∀ x : E, legendre L x ≠ ⊤ :=
    legendre_ne_top_of_isRadialConvexCost_toReal hL.2.1 hL_star_cost
  have hhom_star : ∀ (x : E) (s : ℝ), 0 ≤ s → L_star (s • x) = s ^ (p / (p - 1)) * L_star x := by
    intro z s hs0
    rcases hs0.eq_or_lt with rfl | hs_pos
    · have hq_pos : 0 < p / (p - 1) := div_pos hp_pos hp_sub
      have h0 : L_star 0 = 0 := hL_star_cost.2.2.1
      rw [zero_smul, h0, Real.zero_rpow hq_pos.ne', zero_mul]
    · set r : ℝ := s ^ (1 / (p - 1))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hs_pos _
      have hr_sub : r ^ (p - 1) = s := by
        dsimp [r]
        rw [← Real.rpow_mul hs_pos.le, one_div_mul_cancel hp_sub.ne', Real.rpow_one]
      have hrp_eq_sq : r ^ p = s ^ (p / (p - 1)) := by
        dsimp [r]
        rw [← Real.rpow_mul hs_pos.le, one_div_mul_eq_div]
      have hr_smul : r • (r⁻¹ • z) = z := by
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      have hrp_smul : (r ^ p) • (r⁻¹ • z) = s • z := by
        rw [smul_smul]
        congr 1
        have h1 : r ^ p = r * r ^ (p - 1) := by
          calc r ^ p = r ^ (1 + (p - 1)) := by ring_nf
            _ = r ^ (1 : ℝ) * r ^ (p - 1) := Real.rpow_add hr_pos 1 (p - 1)
            _ = r * r ^ (p - 1) := by rw [Real.rpow_one]
        rw [h1, hr_sub]
        field_simp [hr_pos.ne']
      have hscale : ∀ y : E, L (r⁻¹ • y) ≤ r ^ (-p) * L y := by
        intro y
        rw [hhom y r⁻¹ (inv_nonneg.mpr hr_pos.le), Real.inv_rpow hr_pos.le, Real.rpow_neg hr_pos.le]
      have hle1 : L_star ((r ^ p) • (r⁻¹ • z)) ≤ r ^ p * L_star (r • (r⁻¹ • z)) :=
        legendre_scaling_le hr_pos hscale (by rw [hr_smul]; exact hleg_ne_top z)
      have hle2 : r ^ p * L_star (r • (r⁻¹ • z)) ≤ L_star ((r ^ p) • (r⁻¹ • z)) := by
        have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr_pos p
        have hdiv : L_star (r • (r⁻¹ • z)) ≤ L_star ((r ^ p) • (r⁻¹ • z)) / r ^ p := by
          refine toReal_legendre_le_of_forall_le fun w ↦ ?_
          set y : E := r • w
          have hLy : L y = r ^ p * L w := hhom w r hr_pos.le
          have hinner : ⟪y, (r ^ p) • (r⁻¹ • z)⟫ = r ^ p * ⟪w, r • (r⁻¹ • z)⟫ := by
            dsimp [y]
            rw [hr_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
            calc r * (r ^ p * (r⁻¹ * ⟪w, z⟫)) = r ^ p * ((r * r⁻¹) * ⟪w, z⟫) := by ring
              _ = r ^ p * ⟪w, z⟫ := by rw [mul_inv_cancel₀ hr_pos.ne', one_mul]
          have hsup := le_toReal_legendre_of_ne_top
            (hleg_ne_top ((r ^ p) • (r⁻¹ • z))) y
          rw [le_div_iff₀ hrp_pos]
          linarith
        have hmul := (le_div_iff₀ hrp_pos).mp hdiv
        rwa [mul_comm] at hmul
      have heq := le_antisymm hle1 hle2
      rwa [hrp_smul, hr_smul, hrp_eq_sq] at heq
  exact ⟨hL_star_cost, hΔ_star, hhom_star⟩

/-- **Proposition 7.4** ($p = 1$ dichotomy, `Orlicz-norms6-Revision2.tex:1068–1069`,
`arXiv:2512.00184v3`): if $L$ is a positively $1$-homogeneous radial convex cost on a nontrivial
finite-dimensional Euclidean space, then $L^*(x) \in \{0, \infty\}$ for every $x$, $L^*$ vanishes
at some nonzero vector, and $L^*$ attains $\infty$ at some vector. -/
theorem posHomogeneous_one_legendre_dichotomy [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hhom : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r * L x) :
    (∀ x : E, legendre L x = 0 ∨ legendre L x = ⊤) ∧
      (∃ x : E, x ≠ 0 ∧ legendre L x = 0) ∧
      (∃ x : E, legendre L x = ⊤) := by
  have hdich : ∀ x : E, legendre L x = 0 ∨ legendre L x = ⊤ := by
    intro x
    by_cases hall : ∀ y : E, ⟪y, x⟫ ≤ L y
    · left
      apply le_antisymm _ (legendre_nonneg hL.2.2.1 x)
      rw [legendre_def]
      refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
      have hsub : ⟪y, x⟫ - L y ≤ 0 := by linarith [hall y]
      simpa [EReal.coe_sub] using EReal.coe_le_coe_iff.mpr hsub
    · right
      push Not at hall
      obtain ⟨y₀, hy₀⟩ := hall
      exact legendre_eq_top_of_lt_inner_posHomogeneous_one hL.2.2.1 hhom hy₀
  obtain ⟨c, C₀, hc, hC₀, hlb, hub⟩ := posHomogeneous_one_sphere_bounds hL hhom
  obtain ⟨u, hu_mem⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1) |>.mpr zero_le_one
  have hu_norm : ‖u‖ = 1 := by simpa using hu_mem
  have hzero_ex : ∃ x : E, x ≠ 0 ∧ legendre L x = 0 := by
    refine ⟨c • u, ?_, ?_⟩
    · intro h0
      have hn : ‖c • u‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg hc.le, hu_norm, mul_one] at hn
      linarith
    · refine legendre_eq_zero_of_linear_lower_bound hL.2.2.1 hlb ?_
      rw [norm_smul, Real.norm_of_nonneg hc.le, hu_norm, mul_one]
  have htop_ex : ∃ x : E, legendre L x = ⊤ := by
    set x : E := (C₀ + 1) • u
    have hx_norm : ‖x‖ = C₀ + 1 := by
      simp [x, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ C₀ + 1), hu_norm]
    have hlt : L x < ⟪x, x⟫ := by
      have h1 : L x ≤ C₀ * (C₀ + 1) := by simpa [hx_norm] using hub x
      have h2 : ⟪x, x⟫ = (C₀ + 1) ^ 2 := by rw [real_inner_self_eq_norm_sq, hx_norm]
      nlinarith
    exact ⟨x, legendre_eq_top_of_lt_inner_posHomogeneous_one hL.2.2.1 hhom hlt⟩
  exact ⟨hdich, hzero_ex, htop_ex⟩

/-- **Proposition 7.4** ($E\mathbb{R}$-valued $\Delta_2$ equivalence,
`Orlicz-norms6-Revision2.tex:1044–1069`, `arXiv:2512.00184v3`): for a positively homogeneous radial
convex cost $L$ of order $p \ge 1$, its Legendre conjugate $L^* : E \to [-\infty, \infty]$
satisfies the doubling inequality $L^*(2x) \le C L^*(x)$ for some $C > 0$ if and only if
$p > 1$. -/
theorem posHomogeneous_legendre_ereal_delta2_iff [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} (hL : IsRadialConvexCost L) {p : ℝ} (hp : 1 ≤ p)
    (hhom : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r ^ p * L x) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : E, legendre L ((2 : ℝ) • x) ≤ (C : EReal) * legendre L x) ↔
      1 < p := by
  constructor
  · rintro ⟨C, _, hC⟩
    rcases hp.eq_or_lt with rfl | hp_gt
    · exfalso
      have hhom1 : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r * L x := fun x r hr ↦ by
        simpa using hhom x r hr
      obtain ⟨c, C₀, hc, _, hlb, hub⟩ := posHomogeneous_one_sphere_bounds hL hhom1
      obtain ⟨u, hu_mem⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1) |>.mpr zero_le_one
      have hu_norm : ‖u‖ = 1 := by simpa using hu_mem
      have hiter : ∀ n : ℕ, legendre L (((2 : ℝ) ^ n * c) • u) = 0 := by
        intro n
        induction n with
        | zero =>
          simp only [pow_zero, one_mul]
          refine legendre_eq_zero_of_linear_lower_bound hL.2.2.1 hlb ?_
          rw [norm_smul, Real.norm_of_nonneg hc.le, hu_norm, mul_one]
        | succ k ih =>
          have hsmul : ((2 : ℝ) ^ (k + 1) * c) • u = (2 : ℝ) • (((2 : ℝ) ^ k * c) • u) := by
            rw [smul_smul, pow_succ', mul_assoc]
          rw [hsmul]
          apply le_antisymm _ (legendre_nonneg hL.2.2.1 _)
          have hstep := hC (((2 : ℝ) ^ k * c) • u)
          rwa [ih, mul_zero] at hstep
      obtain ⟨n, hn⟩ := exists_nat_gt (C₀ / c)
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have hgt : C₀ < (2 : ℝ) ^ n * c := (div_lt_iff₀ hc).mp (hn.trans h2n)
      set x : E := ((2 : ℝ) ^ n * c) • u
      have hx_norm : ‖x‖ = (2 : ℝ) ^ n * c := by
        simp [x, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n * c),
          hu_norm]
      have hlt : L x < ⟪x, x⟫ := by
        have h1 : L x ≤ C₀ * ((2 : ℝ) ^ n * c) := by simpa [hx_norm] using hub x
        have h2 : ⟪x, x⟫ = ((2 : ℝ) ^ n * c) ^ 2 := by rw [real_inner_self_eq_norm_sq, hx_norm]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n * c by positivity]
      have htop : legendre L x = ⊤ :=
        legendre_eq_top_of_lt_inner_posHomogeneous_one hL.2.2.1 hhom1 hlt
      have h0 : legendre L x = 0 := hiter n
      rw [h0] at htop
      exact EReal.coe_ne_top 0 htop
    · exact hp_gt
  · intro hp_gt
    obtain ⟨hL_star, ⟨C, hC_pos, hC⟩, _⟩ := posHomogeneous_legendre_of_one_lt hL hp_gt hhom
    have hfin := legendre_ne_top_of_isRadialConvexCost_toReal hL.2.1 hL_star
    refine ⟨C, hC_pos, fun x ↦ ?_⟩
    have hx_eq : legendre L x = ((legendre L x).toReal : EReal) :=
      (EReal.coe_toReal (hfin x) (legendre_ne_bot L x)).symm
    have h2x_eq : legendre L ((2 : ℝ) • x) = ((legendre L ((2 : ℝ) • x)).toReal : EReal) :=
      (EReal.coe_toReal (hfin ((2 : ℝ) • x)) (legendre_ne_bot L _)).symm
    rw [h2x_eq, hx_eq, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (hC x)

/-- **Proposition 7.4** (equivalence, `Orlicz-norms6-Revision2.tex:1044–1069`,
`arXiv:2512.00184v3`): for a positively homogeneous radial convex cost $L$ of order $p \ge 1$,
its Legendre conjugate $L^*$ is finite, satisfies `IsRadialConvexCost`, and satisfies the
two-sided $\Delta_2$-condition if and only if $p > 1$. -/
theorem posHomogeneous_legendre_iff [FiniteDimensional ℝ E] [Nontrivial E] {L : E → ℝ}
    (hL : IsRadialConvexCost L) {p : ℝ} (hp : 1 ≤ p)
    (hhom : ∀ (x : E) (r : ℝ), 0 ≤ r → L (r • x) = r ^ p * L x) :
    ((∀ x : E, legendre L x ≠ ⊤) ∧
      IsRadialConvexCost (fun x : E ↦ (legendre L x).toReal) ∧
      HasTwoSidedDelta2 (fun x : E ↦ (legendre L x).toReal)) ↔ 1 < p := by
  constructor
  · rintro ⟨hfin, _, ⟨C, hC_pos, hC⟩⟩
    refine (posHomogeneous_legendre_ereal_delta2_iff hL hp hhom).mp ⟨C, hC_pos, fun x ↦ ?_⟩
    have hx_eq : legendre L x = ((legendre L x).toReal : EReal) :=
      (EReal.coe_toReal (hfin x) (legendre_ne_bot L x)).symm
    have h2x_eq : legendre L ((2 : ℝ) • x) = ((legendre L ((2 : ℝ) • x)).toReal : EReal) :=
      (EReal.coe_toReal (hfin ((2 : ℝ) • x)) (legendre_ne_bot L _)).symm
    rw [h2x_eq, hx_eq, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (hC x)
  · intro hp_gt
    obtain ⟨hL_star, hΔ_star, _⟩ := posHomogeneous_legendre_of_one_lt hL hp_gt hhom
    exact ⟨legendre_ne_top_of_isRadialConvexCost_toReal hL.2.1 hL_star, hL_star, hΔ_star⟩

end Proposition74

end Papers.arxiv_2512_00184
