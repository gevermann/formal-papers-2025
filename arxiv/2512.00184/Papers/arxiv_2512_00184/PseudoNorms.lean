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

public import Papers.arxiv_2512_00184.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Luxemburg and Orlicz Pseudo-Norms for Vector-Valued Functions

This module formalizes Section 8 of Sergey G. Bobkov and Friedrich Götze, *On Subgradients of
Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions* (`arXiv:2512.00184v3`).

## Main declarations

- `Papers.arxiv_2512_00184.luxemburgPseudoNorm`: the Luxemburg pseudo-norm $\|u\|_L$ of a
  vector-valued function $u : \Omega \to E$ with respect to an extended-nonnegative convex cost
  function $L : E \to [0, \infty]$ and measure $\mu$ (Definition 8.1, eq. (8.1)).
- `Papers.arxiv_2512_00184.orliczPseudoNorm`: the Orlicz pseudo-norm $|u|_L$ defined via
  duality against $\|v\|_{L^*} \le 1$ (Definition 8.1, eq. (8.2)).
- `Papers.arxiv_2512_00184.radial_monotone`,
  `Papers.arxiv_2512_00184.radial_continuousWithinAt_left`,
  `Papers.arxiv_2512_00184.radial_continuousOn_of_lt_top`,
  `Papers.arxiv_2512_00184.radial_continuousWithinAt_zero`, and
  `Papers.arxiv_2512_00184.lt_top_of_isExtConvexCost_of_two_smul_le`: monotonicity, radial
  continuity of $r \mapsto L(rx)$ on $[0, \infty)$, and global finiteness under a doubling bound.
- `Papers.arxiv_2512_00184.luxemburgPseudoNorm_le_coe_iff`,
  `Papers.arxiv_2512_00184.lintegral_div_luxemburgPseudoNorm_le_one`,
  `Papers.arxiv_2512_00184.lintegral_div_luxemburgPseudoNorm_eq_one`,
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_lintegral_lt_one_counterexample`, and
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_eq_zero_iff_ae_eq_zero`: attainment of the
  infimum at $r = \|u\|_L \in (0, \infty)$ by dominated convergence and characterization of the
  null space of $\|\cdot\|_L$.
- `Papers.arxiv_2512_00184.orliczPseudoNorm_eq_iSup_nonneg` and
  `Papers.arxiv_2512_00184.orliczPseudoNorm_eq_zero_iff_ae_eq_zero`: restriction of the dual
  supremum in eq. (8.2) to $\langle u, v \rangle \ge 0$ (eq. (8.3)) and null-space
  characterization of $|\cdot|_L$.
- `Papers.arxiv_2512_00184.luxemburgPseudoNorm_smul_of_nonneg`,
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_convex`,
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_add_le`,
  `Papers.arxiv_2512_00184.orliczPseudoNorm_smul_of_nonneg`,
  `Papers.arxiv_2512_00184.orliczPseudoNorm_convex`,
  `Papers.arxiv_2512_00184.orliczPseudoNorm_add_le`,
  `Papers.arxiv_2512_00184.luxemburgPseudoNorm_neg`, and
  `Papers.arxiv_2512_00184.orliczPseudoNorm_neg`: Proposition 8.2 (positive homogeneity,
  convexity, and subadditivity of both functionals) and symmetry for even $L$.

## Source correspondence

- `Orlicz-norms6-Revision2.tex`, Section 8 (lines 1079–1220):
  - Definition 8.1 (lines 1095–1105, Eq. (8.1)–(8.3), and lines 1119–1159):
    `luxemburgPseudoNorm`, `orliczPseudoNorm`, `luxemburgPseudoNorm_le_coe_iff`,
    `lintegral_div_luxemburgPseudoNorm_le_one`, `lintegral_div_luxemburgPseudoNorm_eq_one`,
    `luxemburgPseudoNorm_lintegral_lt_one_counterexample`,
    `luxemburgPseudoNorm_eq_zero_iff_ae_eq_zero`, `orliczPseudoNorm_eq_iSup_nonneg`,
    `orliczPseudoNorm_eq_zero_iff_ae_eq_zero`.
  - Proposition 8.2 (lines 1166–1185): `luxemburgPseudoNorm_smul_of_nonneg`,
    `luxemburgPseudoNorm_convex`, `luxemburgPseudoNorm_add_le`,
    `orliczPseudoNorm_smul_of_nonneg`, `orliczPseudoNorm_convex`,
    `orliczPseudoNorm_add_le`.
  - Evenness remark (lines 1217–1220): `extLegendre_neg`, `luxemburgPseudoNorm_neg`,
    `orliczPseudoNorm_neg`.

## Formalization notes

- At lines 1119–1124 of `Orlicz-norms6-Revision2.tex` (`arXiv:2512.00184v3`), the paper states
  $\int L(u / \|u\|_L)\,d\lambda = 1$ whenever $0 < \|u\|_L < \infty$, invoking dominated
  convergence near $r = \|u\|_L$. When $L$ can take the value $+\infty$, dominated convergence
  requires a local integrability condition $\int L(u / c)\,d\lambda < \infty$ for some
  $0 < c < \|u\|_L$: without it, only $\int L(u / \|u\|_L)\,d\lambda \le 1$ holds unconditionally
  (`lintegral_div_luxemburgPseudoNorm_le_one`), as illustrated by
  `luxemburgPseudoNorm_lintegral_lt_one_counterexample`. Equality
  (`lintegral_div_luxemburgPseudoNorm_eq_one`) holds under this local integrability condition
  (automatic when $L$ is finite everywhere and $u$ is bounded, or under a global $\Delta_2$-type
  doubling bound via `lt_top_of_isExtConvexCost_of_two_smul_le`).
-/

public section

namespace Papers.arxiv_2512_00184

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Definition 8.1: Luxemburg and Orlicz Pseudo-Norms -/

section Definitions

/-- The Luxemburg pseudo-norm $\|u\|_L = \inf \{r > 0 : \int L(u / r)\,d\mu \le 1\}$ of a
function $u : \Omega \to E$ with respect to $L : E \to [0, \infty]$ and measure $\mu$
(Definition 8.1, eq. (8.1)). -/
@[expose] noncomputable def luxemburgPseudoNorm {E Ω : Type*} [SMul ℝ E] [MeasurableSpace Ω]
    (L : E → ℝ≥0∞) (μ : Measure Ω) (u : Ω → E) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ ≤ 1), (c : ℝ≥0∞)

/-- Definitional unfolding of `luxemburgPseudoNorm`. -/
lemma luxemburgPseudoNorm_def {E Ω : Type*} [SMul ℝ E] [MeasurableSpace Ω]
    (L : E → ℝ≥0∞) (μ : Measure Ω) (u : Ω → E) :
    luxemburgPseudoNorm L μ u =
      ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ ≤ 1), (c : ℝ≥0∞) :=
  rfl

/-- The Orlicz pseudo-norm $|u|_L = \sup \{\int \langle u, v \rangle\,d\mu : v \text{ Borel
measurable},\, \|v\|_{L^*} \le 1\}$ defined via duality against `extLegendre L`
(Definition 8.1, eq. (8.2)). -/
@[expose] noncomputable def orliczPseudoNorm {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] (L : E → ℝ≥0∞) (μ : Measure Ω)
    (u : Ω → E) : ℝ≥0∞ :=
  ⨆ (v : Ω → E) (_ : @Measurable Ω E _ (borel E) v)
    (_ : luxemburgPseudoNorm (extLegendre L) μ v ≤ 1),
    ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ

/-- Definitional unfolding of `orliczPseudoNorm`. -/
lemma orliczPseudoNorm_def {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (L : E → ℝ≥0∞) (μ : Measure Ω) (u : Ω → E) :
    orliczPseudoNorm L μ u =
      ⨆ (v : Ω → E) (_ : @Measurable Ω E _ (borel E) v)
        (_ : luxemburgPseudoNorm (extLegendre L) μ v ≤ 1),
        ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ :=
  rfl

end Definitions

/-! ### 2. Radial Monotonicity, Radial Continuity, and Properties of `extLegendre` -/

section RadialAndConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For an extended convex cost function $L$, the radial profile $r \mapsto L(rx)$ is
monotone non-decreasing on $[0, \infty)$. -/
theorem radial_monotone {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (x : E) :
    MonotoneOn (fun r : ℝ ↦ L (r • x)) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rcases hr₂.eq_or_lt with rfl | hr₂_pos
  · have hr₁0 : r₁ = 0 := le_antisymm hr₁₂ hr₁
    rw [hr₁0]
  · set a : ℝ≥0 := ⟨r₁ / r₂, div_nonneg hr₁ hr₂_pos.le⟩
    set b : ℝ≥0 := ⟨1 - r₁ / r₂, sub_nonneg.mpr ((div_le_one hr₂_pos).mpr hr₁₂)⟩
    have hab : a + b = 1 :=
      NNReal.eq (by change r₁ / r₂ + (1 - r₁ / r₂) = 1; ring)
    have hx : a • (r₂ • x) + b • (0 : E) = r₁ • x := by
      simp only [NNReal.smul_def, smul_zero, add_zero, smul_smul]
      congr 1
      dsimp [a]
      exact div_mul_cancel₀ r₁ hr₂_pos.ne'
    have hconv := hL.2.1 (r₂ • x) 0 a b hab
    rw [hx, hL.2.2.1, mul_zero, add_zero] at hconv
    have ha_le : (a : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast (show a ≤ 1 by
        change r₁ / r₂ ≤ 1
        exact (div_le_one hr₂_pos).mpr hr₁₂)
    calc L (r₁ • x) ≤ (a : ℝ≥0∞) * L (r₂ • x) := hconv
      _ ≤ 1 * L (r₂ • x) := mul_le_mul_left ha_le _
      _ = L (r₂ • x) := one_mul _

/-- For an extended convex cost function $L$, $r \mapsto L(rx)$ is left-continuous at every
$r_0 > 0$. -/
theorem radial_continuousWithinAt_left {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (x : E)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousWithinAt (fun r : ℝ ↦ L (r • x)) (Iio r₀) r₀ := by
  have hlsc : LowerSemicontinuous (fun r : ℝ ↦ L (r • x)) :=
    hL.1.comp (continuous_id.smul continuous_const)
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact nhdsWithin_le_nhds (hlsc r₀ a ha)
  · filter_upwards [Ioo_mem_nhdsLT hr₀] with r hr
    exact (radial_monotone hL x hr.1.le hr₀.le hr.2.le).trans_lt hb

/-- For an extended convex cost function $L$, if $L(Rx) < \infty$ then $r \mapsto L(rx)$ is
continuous on $[0, R]$. -/
theorem radial_continuousOn_of_lt_top {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (x : E)
    {R : ℝ} (hR : L (R • x) < ∞) :
    ContinuousOn (fun r : ℝ ↦ L (r • x)) (Icc 0 R) := by
  have hlsc : LowerSemicontinuous (fun r : ℝ ↦ L (r • x)) :=
    hL.1.comp (continuous_id.smul continuous_const)
  intro r₀ hr₀
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha ↦ nhdsWithin_le_nhds (hlsc r₀ a ha), fun b hb ↦ ?_⟩
  rcases hr₀.2.eq_or_lt with hr₀R | hr₀R
  · rw [hr₀R] at hb ⊢
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (radial_monotone hL x hr.1 (hr₀.1.trans hr₀R.le) hr.2).trans_lt hb
  · set M : ℝ≥0 := (L (R • x)).toNNReal
    have hM : L (R • x) = (M : ℝ≥0∞) := (ENNReal.coe_toNNReal hR.ne).symm
    have hR_pos : 0 < R - r₀ := sub_pos.mpr hr₀R
    have hlin : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((r - r₀) / (R - r₀)) * (M : ℝ≥0∞))
        (𝓝 r₀) (𝓝 (ENNReal.ofReal ((r₀ - r₀) / (R - r₀)) * (M : ℝ≥0∞))) :=
      ENNReal.Tendsto.mul_const
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((continuous_id.sub continuous_const).div_const _).continuousAt.tendsto)
        (Or.inr ENNReal.coe_ne_top)
    have ht_lim : Tendsto
        (fun r : ℝ ↦ L (r₀ • x) + ENNReal.ofReal ((r - r₀) / (R - r₀)) * (M : ℝ≥0∞))
        (𝓝 r₀) (𝓝 (L (r₀ • x) + ENNReal.ofReal ((r₀ - r₀) / (R - r₀)) * (M : ℝ≥0∞))) :=
      tendsto_const_nhds.add hlin
    simp only [sub_self, zero_div, ENNReal.ofReal_zero, zero_mul, add_zero] at ht_lim
    have hev_lt : ∀ᶠ r in 𝓝 r₀,
        L (r₀ • x) + ENNReal.ofReal ((r - r₀) / (R - r₀)) * (M : ℝ≥0∞) < b :=
      ht_lim.eventually (gt_mem_nhds hb)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_lt,
      nhdsWithin_le_nhds (Iio_mem_nhds hr₀R)] with r hr hlt hr_ltR
    rcases le_total r r₀ with hle | hge
    · exact (radial_monotone hL x hr.1 hr₀.1 hle).trans_lt hb
    · set t : ℝ≥0 := ⟨(r - r₀) / (R - r₀), div_nonneg (sub_nonneg.mpr hge) hR_pos.le⟩
      set s : ℝ≥0 := ⟨1 - (r - r₀) / (R - r₀),
        sub_nonneg.mpr ((div_le_one hR_pos).mpr (sub_le_sub_right hr_ltR.le r₀))⟩
      have hst : s + t = 1 :=
        NNReal.eq (by change 1 - (r - r₀) / (R - r₀) + (r - r₀) / (R - r₀) = 1; ring)
      have hx : s • (r₀ • x) + t • (R • x) = r • x := by
        have hcomb : (s : ℝ) * r₀ + (t : ℝ) * R = r := by
          change (1 - (r - r₀) / (R - r₀)) * r₀ + ((r - r₀) / (R - r₀)) * R = r
          have hne : R - r₀ ≠ 0 := hR_pos.ne'
          field_simp [hne]
          ring
        calc s • (r₀ • x) + t • (R • x)
            = ((s : ℝ) * r₀ + (t : ℝ) * R) • x := by
              simp only [NNReal.smul_def, smul_smul, add_smul]
          _ = r • x := by rw [hcomb]
      have hconv := hL.2.1 (r₀ • x) (R • x) s t hst
      rw [hx, hM] at hconv
      have hs_le : (s : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast (show s ≤ 1 by
          change 1 - (r - r₀) / (R - r₀) ≤ 1
          exact sub_le_self _ (div_nonneg (sub_nonneg.mpr hge) hR_pos.le))
      have ht_coe : (t : ℝ≥0∞) = ENNReal.ofReal ((r - r₀) / (R - r₀)) :=
        (ENNReal.ofReal_eq_coe_nnreal (div_nonneg (sub_nonneg.mpr hge) hR_pos.le)).symm
      calc L (r • x) ≤ (s : ℝ≥0∞) * L (r₀ • x) + (t : ℝ≥0∞) * (M : ℝ≥0∞) := hconv
        _ ≤ 1 * L (r₀ • x) + ENNReal.ofReal ((r - r₀) / (R - r₀)) * (M : ℝ≥0∞) := by
          rw [ht_coe]
          exact add_le_add (mul_le_mul_left hs_le _) le_rfl
        _ = L (r₀ • x) + ENNReal.ofReal ((r - r₀) / (R - r₀)) * (M : ℝ≥0∞) := by
          rw [one_mul]
        _ < b := hlt

/-- For an extended convex cost function $L$, $r \mapsto L(rx)$ is right-continuous at $0$. -/
theorem radial_continuousWithinAt_zero {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (x : E) :
    ContinuousWithinAt (fun r : ℝ ↦ L (r • x)) (Ici 0) 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [smul_zero]
    exact continuousWithinAt_const
  · obtain ⟨δ, hδ, hδ_ball⟩ := hL.2.2.2.2
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set R : ℝ := δ / (2 * ‖x‖)
    have hR_pos : 0 < R := by positivity
    have hR_mem : R • x ∈ ball (0 : E) δ := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_pos.le]
      calc (δ / (2 * ‖x‖)) * ‖x‖ = δ / 2 := by field_simp [hx_pos.ne']
        _ < δ := half_lt_self hδ
    have hcont := radial_continuousOn_of_lt_top hL x (hδ_ball (R • x) hR_mem) 0
      ⟨le_rfl, hR_pos.le⟩
    exact hcont.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hR_pos)

/-- If an extended convex cost function $L : E \to [0, \infty]$ satisfies a global $\Delta_2$-type
doubling bound $L(2x) \le C L(x)$ with $C > 0$, then $L(x) < \infty$ for every $x \in E$. -/
theorem lt_top_of_isExtConvexCost_of_two_smul_le {L : E → ℝ≥0∞} (hL : IsExtConvexCost L)
    {C : ℝ} (hC : 0 < C) (hΔ₂ : ∀ x : E, L ((2 : ℝ) • x) ≤ ENNReal.ofReal C * L x) (x : E) :
    L x < ∞ := by
  obtain ⟨_, _, _, _, δ, hδ, hδ_ball⟩ := isExtConvexCost_iff.mp hL
  have hpow : ∀ (k : ℕ) (z : E), L ((2 : ℝ) ^ k • z) ≤ ENNReal.ofReal (C ^ k) * L z := by
    intro k
    induction k with
    | zero =>
      intro z
      simp
    | succ k ih =>
      intro z
      have hscale : (2 : ℝ) ^ (k + 1) • z = (2 : ℝ) • ((2 : ℝ) ^ k • z) := by
        rw [smul_smul, pow_succ']
      calc L ((2 : ℝ) ^ (k + 1) • z)
          = L ((2 : ℝ) • ((2 : ℝ) ^ k • z)) := by rw [hscale]
        _ ≤ ENNReal.ofReal C * L ((2 : ℝ) ^ k • z) := hΔ₂ _
        _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (C ^ k) * L z) := mul_le_mul_right (ih z) _
        _ = ENNReal.ofReal (C ^ (k + 1)) * L z := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, pow_succ']
  have htend : Tendsto (fun k : ℕ ↦ ‖((2 : ℝ)⁻¹ ^ k) • x‖) atTop (𝓝 0) := by
    have hnorm : (fun k : ℕ ↦ ‖((2 : ℝ)⁻¹ ^ k) • x‖) =
        fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ k) * ‖x‖ := by
      ext k
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const ‖x‖
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
  set z : E := ((2 : ℝ)⁻¹ ^ k) • x
  have hz_mem : z ∈ ball (0 : E) δ := by
    rw [mem_ball, dist_zero_right]
    exact hk
  have hx_eq : (2 : ℝ) ^ k • z = x := by
    dsimp only [z]
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_smul]
  calc L x = L ((2 : ℝ) ^ k • z) := by rw [hx_eq]
    _ ≤ ENNReal.ofReal (C ^ k) * L z := hpow k z
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hδ_ball z hz_mem)

/-- If $L(0) = 0$, then $L^*(0) = 0$. -/
lemma extLegendre_zero {L : E → ℝ≥0∞} (_hL0 : L 0 = 0) : extLegendre L 0 = 0 := by
  rw [extLegendre_def]
  simp

/-- If $L$ is even ($L(-x) = L(x)$), then its extended Legendre–Fenchel conjugate $L^*$ is
even. -/
lemma extLegendre_neg {L : E → ℝ≥0∞} (hL_even : ∀ x : E, L (-x) = L x) (x : E) :
    extLegendre L (-x) = extLegendre L x := by
  rw [extLegendre_def, extLegendre_def]
  refine le_antisymm (iSup_le fun y ↦ ?_) (iSup_le fun y ↦ ?_)
  · calc ENNReal.ofReal ⟪-x, y⟫ - L y
        = ENNReal.ofReal ⟪x, -y⟫ - L (-y) := by rw [inner_neg_left, ← inner_neg_right, hL_even]
      _ ≤ ⨆ z : E, ENNReal.ofReal ⟪x, z⟫ - L z :=
          le_iSup (fun z : E ↦ ENNReal.ofReal ⟪x, z⟫ - L z) (-y)
  · calc ENNReal.ofReal ⟪x, y⟫ - L y
        = ENNReal.ofReal ⟪-x, -y⟫ - L (-y) := by
            rw [inner_neg_left, inner_neg_right, neg_neg, hL_even]
      _ ≤ ⨆ z : E, ENNReal.ofReal ⟪-x, z⟫ - L z :=
          le_iSup (fun z : E ↦ ENNReal.ofReal ⟪-x, z⟫ - L z) (-y)

/-- Growth bound at infinity for an extended convex cost function on a finite-dimensional
space: there exists $c_0 > 0$ such that $c_0 \|y\| \le L(y)$ whenever $\|y\| \ge 1$. -/
private lemma exists_pos_norm_le_cost [FiniteDimensional ℝ E] [Nontrivial E] {L : E → ℝ≥0∞}
    (hL : IsExtConvexCost L) :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧ ∀ y : E, 1 ≤ ‖y‖ → (c₀ : ℝ≥0∞) * ENNReal.ofReal ‖y‖ ≤ L y := by
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hs_comp : IsCompact (sphere (0 : E) 1) := isCompact_sphere 0 1
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hs_ne hs_comp (hL.1.lowerSemicontinuousOn (sphere 0 1))
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu₀_mem
    norm_num at hu₀_mem
  have hpos : 0 < L u₀ := hL.2.2.2.1 u₀ hu₀_ne
  obtain ⟨c₀, hc₀_pos', hc₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hc₀_pos : 0 < c₀ := ENNReal.coe_pos.mp hc₀_pos'
  refine ⟨c₀, hc₀_pos, fun y hy ↦ ?_⟩
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy
  set t : ℝ≥0 := ⟨‖y‖⁻¹, inv_nonneg.mpr hy_pos.le⟩
  set s : ℝ≥0 := ⟨1 - ‖y‖⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ hy)⟩
  have hst : s + t = 1 :=
    NNReal.eq (by change 1 - ‖y‖⁻¹ + ‖y‖⁻¹ = 1; ring)
  have hty_norm : ‖(t : ℝ) • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ (t : ℝ) from t.2)]
    change ‖y‖⁻¹ * ‖y‖ = 1
    exact inv_mul_cancel₀ hy_pos.ne'
  have hty_mem : (t : ℝ) • y ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hty_norm
  have hconv := hL.2.1 y 0 t s (add_comm s t ▸ hst)
  rw [smul_zero, add_zero, hL.2.2.1, mul_zero, add_zero] at hconv
  have hc₀_le : (c₀ : ℝ≥0∞) ≤ L ((t : ℝ) • y) :=
    hc₀_lt.le.trans (hu₀_min hty_mem)
  have ht_coe : (t : ℝ≥0∞) = ENNReal.ofReal ‖y‖⁻¹ :=
    (ENNReal.ofReal_eq_coe_nnreal t.2).symm
  have hmul : (c₀ : ℝ≥0∞) * ENNReal.ofReal ‖y‖ ≤ L y := by
    calc (c₀ : ℝ≥0∞) * ENNReal.ofReal ‖y‖
        ≤ ((t : ℝ≥0∞) * L y) * ENNReal.ofReal ‖y‖ :=
          mul_le_mul_left (hc₀_le.trans hconv) _
      _ = ((t : ℝ≥0∞) * ENNReal.ofReal ‖y‖) * L y := by ring
      _ = 1 * L y := by
          rw [ht_coe, ← ENNReal.ofReal_mul (inv_nonneg.mpr hy_pos.le),
            inv_mul_cancel₀ hy_pos.ne', ENNReal.ofReal_one]
      _ = L y := one_mul _
  exact hmul

/-- On a finite-dimensional space, `extLegendre L x ≤ 1` for all sufficiently small `x`. -/
private lemma exists_pos_extLegendre_le_one [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) :
    ∃ r₀ : ℝ≥0, 0 < r₀ ∧ ∀ x : E, ‖x‖ ≤ (r₀ : ℝ) → extLegendre L x ≤ 1 := by
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := exists_pos_norm_le_cost hL
  refine ⟨min c₀ 1, lt_min hc₀_pos zero_lt_one, fun x hx ↦ ?_⟩
  have hxc₀ : ‖x‖ ≤ (c₀ : ℝ) := hx.trans (by exact_mod_cast min_le_left c₀ 1)
  have hx1 : ‖x‖ ≤ 1 := hx.trans (by exact_mod_cast min_le_right c₀ 1)
  rw [extLegendre_def]
  refine iSup_le fun y ↦ ?_
  rcases le_or_gt ‖y‖ 1 with hy1 | hy1
  · calc ENNReal.ofReal ⟪x, y⟫ - L y
        ≤ ENNReal.ofReal ⟪x, y⟫ := tsub_le_self
      _ ≤ ENNReal.ofReal (‖x‖ * ‖y‖) :=
          ENNReal.ofReal_le_ofReal (real_inner_le_norm x y)
      _ ≤ ENNReal.ofReal (1 * 1) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul hx1 hy1 (norm_nonneg y) zero_le_one)
      _ = 1 := by simp
  · have hinner : ENNReal.ofReal ⟪x, y⟫ ≤ L y := by
      calc ENNReal.ofReal ⟪x, y⟫
          ≤ ENNReal.ofReal (‖x‖ * ‖y‖) :=
            ENNReal.ofReal_le_ofReal (real_inner_le_norm x y)
        _ ≤ ENNReal.ofReal ((c₀ : ℝ) * ‖y‖) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hxc₀ (norm_nonneg y))
        _ = (c₀ : ℝ≥0∞) * ENNReal.ofReal ‖y‖ := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg c₀), ENNReal.ofReal_coe_nnreal]
        _ ≤ L y := hc₀_bound y hy1.le
    rw [tsub_eq_zero_of_le hinner]
    exact zero_le_one

end RadialAndConjugate

/-! ### 3. Key Properties of Luxemburg and Orlicz Pseudo-Norms (Section 8) -/

section PseudoNormProperties

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

/-- If $0 < \|u\|_L < \infty$, the infimum in eq. (8.1) is attained in the sense that
$\int L(u / \|u\|_L)\,d\mu \le 1$, by lower semicontinuity and monotone convergence. -/
theorem lintegral_div_luxemburgPseudoNorm_le_one [MeasurableSpace E] [BorelSpace E]
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) {μ : Measure Ω} {u : Ω → E} (hu : Measurable u)
    (hpos : 0 < luxemburgPseudoNorm L μ u) (htop : luxemburgPseudoNorm L μ u < ∞) :
    ∫⁻ ω, L (((luxemburgPseudoNorm L μ u).toReal)⁻¹ • u ω) ∂μ ≤ 1 := by
  set R : ℝ≥0∞ := luxemburgPseudoNorm L μ u
  have hR_ne_zero : R ≠ 0 := hpos.ne'
  have hR_ne_top : R ≠ ∞ := htop.ne
  set r₀ : ℝ := R.toReal
  have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hR_ne_zero hR_ne_top
  have hR_ofReal : ENNReal.ofReal r₀ = R := ENNReal.ofReal_toReal hR_ne_top
  have hmeas_scale : ∀ s : ℝ, Measurable (fun ω ↦ L (s • u ω)) := fun s ↦
    hL.1.measurable.comp (measurable_const.smul hu)
  have hex : ∀ n : ℕ, ∃ c : ℝ≥0,
      0 < c ∧ ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ ≤ 1 ∧ (c : ℝ) < r₀ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : R < ENNReal.ofReal (r₀ + 1 / ((n : ℝ) + 1)) := by
      rw [← hR_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    dsimp only [R] at hlt
    rw [luxemburgPseudoNorm_def] at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨c, hc_pos, hc_int, hc_lt⟩ := hlt
    refine ⟨c, hc_pos, hc_int, ?_⟩
    have hc_lt' : (ENNReal.ofReal (c : ℝ)) < ENNReal.ofReal (r₀ + 1 / ((n : ℝ) + 1)) := by
      simpa [ENNReal.ofReal_coe_nnreal] using hc_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hc_lt'
  choose c hc_pos hc_int hc_lt using hex
  have hc_ge_r₀ : ∀ n : ℕ, r₀ ≤ (c n).1 := by
    intro n
    have hR_le : ENNReal.ofReal r₀ ≤ ENNReal.ofNNReal (c n) := by
      rw [hR_ofReal]
      dsimp only [R]
      rw [luxemburgPseudoNorm_def]
      exact iInf₂_le_of_le (c n) (hc_pos n) (iInf_le_of_le (hc_int n) le_rfl)
    rw [← ENNReal.ofReal_coe_nnreal] at hR_le
    exact (ENNReal.ofReal_le_ofReal_iff (c n).2).mp hR_le
  have hc_tendsto : Tendsto (fun n : ℕ ↦ (c n).1) atTop (𝓝 r₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ ↦ r₀) (h := fun n : ℕ ↦ r₀ + 1 / ((n : ℝ) + 1))
      tendsto_const_nhds ?_ hc_ge_r₀ fun n ↦ (hc_lt n).le
    simpa using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  by_cases hex_eq : ∃ N : ℕ, (c N).1 = r₀
  · obtain ⟨N, hN⟩ := hex_eq
    rw [← hN]
    exact hc_int N
  · push Not at hex_eq
    have hc_gt : ∀ n : ℕ, r₀ < (c n).1 := fun n ↦
      lt_of_le_of_ne (hc_ge_r₀ n) (Ne.symm (hex_eq n))
    have hex_next : ∀ k : ℕ, ∃ m : ℕ, k < m ∧ (c m).1 < (c k).1 := by
      intro k
      have hev := (eventually_gt_atTop k).and (hc_tendsto.eventually (gt_mem_nhds (hc_gt k)))
      obtain ⟨m, hm⟩ := eventually_atTop.mp hev
      exact ⟨m, (hm m le_rfl).1, (hm m le_rfl).2⟩
    choose next hnext_gt hnext_lt using hex_next
    let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (φ n)
    have hd_anti : Antitone (fun n : ℕ ↦ (c (φ n)).1) :=
      antitone_nat_of_succ_le fun n ↦ (hnext_lt (φ n)).le
    have hd_tendsto : Tendsto (fun n : ℕ ↦ (c (φ n)).1) atTop (𝓝 r₀) :=
      hc_tendsto.comp hφ_strict.tendsto_atTop
    have hinv_mono : Monotone (fun n : ℕ ↦ ((c (φ n)).1)⁻¹) := fun m n hmn ↦
      inv_anti₀ (hr₀_pos.trans_le (hc_ge_r₀ (φ n))) (hd_anti hmn)
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((c (φ n)).1)⁻¹) atTop (𝓝 r₀⁻¹) :=
      hd_tendsto.inv₀ hr₀_pos.ne'
    have hpt_mono : ∀ ω : Ω, Monotone (fun n : ℕ ↦ L (((c (φ n)).1)⁻¹ • u ω)) :=
      fun ω m n hmn ↦ radial_monotone hL (u ω)
        (inv_nonneg.mpr (c (φ m)).2) (inv_nonneg.mpr (c (φ n)).2) (hinv_mono hmn)
    have hpt_tendsto : ∀ ω : Ω, Tendsto (fun n : ℕ ↦ L (((c (φ n)).1)⁻¹ • u ω))
        atTop (𝓝 (L (r₀⁻¹ • u ω))) := by
      intro ω
      have hwithin : Tendsto (fun n : ℕ ↦ ((c (φ n)).1)⁻¹) atTop (𝓝[<] r₀⁻¹) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_tendsto
          (Eventually.of_forall fun n ↦
            (inv_lt_inv₀ (by exact_mod_cast hc_pos (φ n)) hr₀_pos).mpr (hc_gt (φ n)))
      exact (radial_continuousWithinAt_left hL (u ω) (inv_pos.mpr hr₀_pos)).tendsto.comp
        hwithin
    have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
      (fun n ↦ (hmeas_scale ((c (φ n)).1)⁻¹).aemeasurable)
      (Eventually.of_forall hpt_mono) (Eventually.of_forall hpt_tendsto)
    exact le_of_tendsto' hlim fun n ↦ hc_int (φ n)

/-- If $0 < \|u\|_L < \infty$ and $\int L(u / c)\,d\mu < \infty$ for some $c \in (0, \|u\|_L)$
(which holds automatically whenever $L$ is finite everywhere and $u$ is bounded, or under
$\Delta_2$), then $\int L(u / \|u\|_L)\,d\mu = 1$ by dominated convergence
(`Orlicz-norms6-Revision2.tex`, lines 1119–1124). -/
theorem lintegral_div_luxemburgPseudoNorm_eq_one [MeasurableSpace E] [BorelSpace E]
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) {μ : Measure Ω} {u : Ω → E} (hu : Measurable u)
    (hpos : 0 < luxemburgPseudoNorm L μ u) (htop : luxemburgPseudoNorm L μ u < ∞)
    (hc_fin : ∃ c : ℝ, 0 < c ∧ c < (luxemburgPseudoNorm L μ u).toReal ∧
      ∫⁻ ω, L (c⁻¹ • u ω) ∂μ ≠ ∞) :
    ∫⁻ ω, L (((luxemburgPseudoNorm L μ u).toReal)⁻¹ • u ω) ∂μ = 1 := by
  refine le_antisymm (lintegral_div_luxemburgPseudoNorm_le_one hL hu hpos htop) ?_
  set R : ℝ≥0∞ := luxemburgPseudoNorm L μ u
  have hR_ne_zero : R ≠ 0 := hpos.ne'
  have hR_ne_top : R ≠ ∞ := htop.ne
  set r₀ : ℝ := R.toReal
  have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hR_ne_zero hR_ne_top
  have hR_ofReal : ENNReal.ofReal r₀ = R := ENNReal.ofReal_toReal hR_ne_top
  obtain ⟨c₀, hc₀_pos, hc₀_lt, hc₀_int⟩ := hc_fin
  by_contra hlt_one
  push Not at hlt_one
  have hmeas_scale : ∀ s : ℝ, Measurable (fun ω ↦ L (s • u ω)) := fun s ↦
    hL.1.measurable.comp (measurable_const.smul hu)
  have hinv_lt : r₀⁻¹ < c₀⁻¹ := (inv_lt_inv₀ hr₀_pos hc₀_pos).mpr hc₀_lt
  let s : ℕ → ℝ := fun n ↦ r₀⁻¹ + (c₀⁻¹ - r₀⁻¹) / ((n : ℝ) + 1)
  have hs_gt : ∀ n : ℕ, r₀⁻¹ < s n := by
    intro n
    dsimp only [s]
    have : 0 < (c₀⁻¹ - r₀⁻¹) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hinv_lt) (by positivity)
    linarith
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ (inv_pos.mpr hr₀_pos).trans (hs_gt n)
  have hs_le_c₀ : ∀ n : ℕ, s n ≤ c₀⁻¹ := by
    intro n
    dsimp only [s]
    have hdiv : (c₀⁻¹ - r₀⁻¹) / ((n : ℝ) + 1) ≤ c₀⁻¹ - r₀⁻¹ :=
      div_le_self (sub_nonneg.mpr hinv_lt.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hs_tendsto : Tendsto s atTop (𝓝 r₀⁻¹) := by
    have h0 : Tendsto (fun n : ℕ ↦ (c₀⁻¹ - r₀⁻¹) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c₀⁻¹ - r₀⁻¹)
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      ring
    simpa [s] using tendsto_const_nhds.add h0
  have hae_fin : ∀ᵐ ω ∂μ, L (c₀⁻¹ • u ω) < ∞ :=
    ae_lt_top (hmeas_scale c₀⁻¹) hc₀_int
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ L (s n • u ω)) atTop (𝓝 (L (r₀⁻¹ • u ω))) := by
    filter_upwards [hae_fin] with ω hω
    have hcont := radial_continuousOn_of_lt_top hL (u ω) hω
    have hwithin : Tendsto s atTop (𝓝[Icc 0 c₀⁻¹] r₀⁻¹) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tendsto
        (Eventually.of_forall fun n ↦ ⟨(hs_pos n).le, hs_le_c₀ n⟩)
    exact (hcont r₀⁻¹ ⟨inv_nonneg.mpr hr₀_pos.le, hinv_lt.le⟩).tendsto.comp hwithin
  have hdct := tendsto_lintegral_of_dominated_convergence
    (fun ω ↦ L (c₀⁻¹ • u ω))
    (fun n ↦ hmeas_scale (s n))
    (fun n ↦ Eventually.of_forall fun ω ↦
      radial_monotone hL (u ω) (hs_pos n).le (inv_nonneg.mpr hc₀_pos.le) (hs_le_c₀ n))
    hc₀_int hae_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdct.eventually (gt_mem_nhds hlt_one))
  set cN : ℝ≥0 := ⟨(s N)⁻¹, inv_nonneg.mpr (hs_pos N).le⟩
  have hcN_pos : 0 < cN := inv_pos.mpr (hs_pos N)
  have hcN_int : ∫⁻ ω, L ((cN : ℝ)⁻¹ • u ω) ∂μ ≤ 1 := by
    have heq : (cN : ℝ)⁻¹ = s N := inv_inv (s N)
    rw [heq]
    exact (hN N le_rfl).le
  have hR_le : R ≤ (cN : ℝ≥0∞) := by
    dsimp only [R]
    rw [luxemburgPseudoNorm_def]
    exact iInf₂_le_of_le cN hcN_pos (iInf_le_of_le hcN_int le_rfl)
  have hcN_lt : (cN : ℝ≥0∞) < R := by
    rw [← hR_ofReal, ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr ?_
    change (s N)⁻¹ < r₀
    exact (inv_lt_comm₀ hr₀_pos (hs_pos N)).mp (hs_gt N)
  exact not_lt_of_ge hR_le hcN_lt

private noncomputable def halfOnUnitBallCost : ℝ → ℝ≥0∞ :=
  fun x ↦ if |x| ≤ 1 then ENNReal.ofReal (|x| / 2) else ∞

private lemma isExtConvexCost_halfOnUnitBallCost : IsExtConvexCost halfOnUnitBallCost := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases eq_top_or_lt_top y with rfl | hy
    · have huniv : halfOnUnitBallCost ⁻¹' Iic ∞ = univ := by
        ext x; simp
      rw [huniv]
      exact isClosed_univ
    · have hpre : halfOnUnitBallCost ⁻¹' Iic y = closedBall (0 : ℝ) (min 1 (2 * y.toReal)) := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_closedBall, dist_zero_right, Real.norm_eq_abs,
          le_min_iff, halfOnUnitBallCost]
        split_ifs with hx
        · refine ⟨fun h ↦ ⟨hx, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
          · have hle : |x| / 2 ≤ y.toReal :=
              (ENNReal.ofReal_le_iff_le_toReal hy.ne).mp h
            linarith
          · exact (ENNReal.ofReal_le_iff_le_toReal hy.ne).mpr (by linarith)
        · exact ⟨fun h ↦ (not_le_of_gt hy h).elim, fun ⟨h, _⟩ ↦ (hx h).elim⟩
      rw [hpre]
      exact isClosed_closedBall
  · intro x y a b hab
    have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    by_cases hx : |x| ≤ 1
    · by_cases hy : |y| ≤ 1
      · have hxy : |a • x + b • y| ≤ 1 := by
          simp only [NNReal.smul_def, smul_eq_mul]
          calc |(a : ℝ) * x + (b : ℝ) * y|
              ≤ |(a : ℝ) * x| + |(b : ℝ) * y| := abs_add_le _ _
            _ = (a : ℝ) * |x| + (b : ℝ) * |y| := by
                rw [abs_mul, abs_mul, NNReal.abs_eq, NNReal.abs_eq]
            _ ≤ (a : ℝ) * 1 + (b : ℝ) * 1 := by gcongr
            _ = 1 := by linarith
        dsimp only [halfOnUnitBallCost]
        rw [ite_eq_left hxy, ite_eq_left hx, ite_eq_left hy]
        calc ENNReal.ofReal (|a • x + b • y| / 2)
            ≤ ENNReal.ofReal ((a : ℝ) * (|x| / 2) + (b : ℝ) * (|y| / 2)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              simp only [NNReal.smul_def, smul_eq_mul]
              have habs : |(a : ℝ) * x + (b : ℝ) * y| ≤ (a : ℝ) * |x| + (b : ℝ) * |y| := by
                calc |(a : ℝ) * x + (b : ℝ) * y|
                    ≤ |(a : ℝ) * x| + |(b : ℝ) * y| := abs_add_le _ _
                  _ = (a : ℝ) * |x| + (b : ℝ) * |y| := by
                      rw [abs_mul, abs_mul, NNReal.abs_eq, NNReal.abs_eq]
              linarith
          _ = ENNReal.ofReal ((a : ℝ) * (|x| / 2)) + ENNReal.ofReal ((b : ℝ) * (|y| / 2)) :=
              ENNReal.ofReal_add (by positivity) (by positivity)
          _ = (a : ℝ≥0∞) * ENNReal.ofReal (|x| / 2) + (b : ℝ≥0∞) * ENNReal.ofReal (|y| / 2) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
      · dsimp only [halfOnUnitBallCost]
        rw [ite_eq_right hy]
        rcases eq_or_lt_of_le b.2 with hb0 | hb_pos
        · have hb0' : b = 0 := Subtype.ext hb0.symm
          subst hb0'
          simp only [add_zero] at hab
          subst hab
          simp [hx]
        · have hb_ne : b ≠ 0 := NNReal.coe_ne_zero.mp hb_pos.ne'
          rw [ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb_ne), add_top]
          exact le_top
    · dsimp only [halfOnUnitBallCost]
      rw [ite_eq_right hx]
      rcases eq_or_lt_of_le a.2 with ha0 | ha_pos
      · have ha0' : a = 0 := Subtype.ext ha0.symm
        subst ha0'
        simp only [zero_add] at hab
        subst hab
        simp
      · have ha_ne : a ≠ 0 := NNReal.coe_ne_zero.mp ha_pos.ne'
        rw [ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha_ne), top_add]
        exact le_top
  · simp [halfOnUnitBallCost]
  · intro x hx
    dsimp only [halfOnUnitBallCost]
    split_ifs with h
    · exact ENNReal.ofReal_pos.mpr (by positivity [abs_pos.mpr hx])
    · exact ENNReal.zero_lt_top
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    dsimp only [halfOnUnitBallCost]
    rw [ite_eq_left hx.le]
    exact ENNReal.ofReal_lt_top

/-- **Counterexample to modular equality at $\|u\|_L$** (`Orlicz-norms6-Revision2.tex`, Section 8,
lines 1119–1124): for $L(x) = |x|/2$ on $|x| \le 1$ and $L(x) = \infty$ on $|x| > 1$ over
$(\mathbb{R}, \delta_0)$ with $u \equiv 1$, $L$ is an extended convex cost and $\|u\|_L = 1$, yet
$\int L(u / \|u\|_L)\,d\delta_0 = 1/2 < 1$. -/
theorem luxemburgPseudoNorm_lintegral_lt_one_counterexample :
    let L : ℝ → ℝ≥0∞ := fun x ↦ if |x| ≤ 1 then ENNReal.ofReal (|x| / 2) else ∞
    let μ : Measure ℝ := Measure.dirac 0
    let u : ℝ → ℝ := fun _ ↦ 1
    IsExtConvexCost L ∧ luxemburgPseudoNorm L μ u = 1 ∧
      ∫⁻ ω, L (((luxemburgPseudoNorm L μ u).toReal)⁻¹ • u ω) ∂μ < 1 := by
  change IsExtConvexCost halfOnUnitBallCost ∧
    luxemburgPseudoNorm halfOnUnitBallCost (Measure.dirac 0) (fun _ : ℝ ↦ (1 : ℝ)) = 1 ∧
    ∫⁻ ω, halfOnUnitBallCost
      (((luxemburgPseudoNorm halfOnUnitBallCost (Measure.dirac 0)
        (fun _ : ℝ ↦ (1 : ℝ))).toReal)⁻¹ • (1 : ℝ)) ∂(Measure.dirac 0) < 1
  have hnorm :
      luxemburgPseudoNorm halfOnUnitBallCost (Measure.dirac 0) (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
    rw [luxemburgPseudoNorm_def]
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le 1 zero_lt_one (iInf_le_of_le ?_ le_rfl)
      rw [lintegral_dirac]
      simp only [NNReal.coe_one, inv_one, one_smul, halfOnUnitBallCost, abs_one, le_rfl,
        ↓reduceIte]
      exact ENNReal.ofReal_le_one.mpr (by norm_num)
    · refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun hint ↦ ?_
      rw [lintegral_dirac] at hint
      dsimp only [halfOnUnitBallCost] at hint
      split_ifs at hint with hle
      · rw [smul_eq_mul, mul_one, abs_inv, NNReal.abs_eq] at hle
        have hc1 : (1 : ℝ) ≤ (c : ℝ) := (inv_le_one₀ (by exact_mod_cast hc)).mp hle
        exact_mod_cast hc1
      · exact (ENNReal.not_top_le_coe hint).elim
  refine ⟨isExtConvexCost_halfOnUnitBallCost, hnorm, ?_⟩
  rw [hnorm, lintegral_dirac]
  simp only [ENNReal.toReal_one, inv_one, one_smul, halfOnUnitBallCost, abs_one, le_rfl,
    ↓reduceIte]
  exact ENNReal.ofReal_lt_one.mpr (by norm_num)

/-- Characterization of sublevel sets of the Luxemburg pseudo-norm: for $c > 0$,
$\|u\|_L \le c \iff \int L(u / c)\,d\mu \le 1$. -/
theorem luxemburgPseudoNorm_le_coe_iff [MeasurableSpace E] [BorelSpace E]
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (μ : Measure Ω) {u : Ω → E} (hu : Measurable u)
    {c : ℝ≥0} (hc : 0 < c) :
    luxemburgPseudoNorm L μ u ≤ (c : ℝ≥0∞) ↔ ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hint ↦ ?_⟩
  · rcases eq_or_lt_of_le (zero_le : 0 ≤ luxemburgPseudoNorm L μ u) with h0 | hpos
    · have hlt : luxemburgPseudoNorm L μ u < (c : ℝ≥0∞) := by
        rw [← h0]
        exact_mod_cast hc
      rw [luxemburgPseudoNorm_def] at hlt
      simp only [iInf_lt_iff] at hlt
      obtain ⟨c', hc'_pos, hc'_int, hc'_lt⟩ := hlt
      have hc'_le : (c' : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc'_lt.le
      refine (lintegral_mono fun ω ↦ ?_).trans hc'_int
      exact radial_monotone hL (u ω) (inv_nonneg.mpr c.2) (inv_nonneg.mpr c'.2)
        (inv_anti₀ (by exact_mod_cast hc'_pos) hc'_le)
    · have htop : luxemburgPseudoNorm L μ u < ∞ :=
        hle.trans_lt ENNReal.coe_lt_top
      set r₀ : ℝ := (luxemburgPseudoNorm L μ u).toReal
      have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hpos.ne' htop.ne
      have hr₀_le : r₀ ≤ (c : ℝ) := by
        have h1 : ENNReal.ofReal r₀ ≤ ENNReal.ofReal (c : ℝ) := by
          simpa [r₀, ENNReal.ofReal_toReal htop.ne, ENNReal.ofReal_coe_nnreal] using hle
        exact (ENNReal.ofReal_le_ofReal_iff c.2).mp h1
      calc ∫⁻ ω, L ((c : ℝ)⁻¹ • u ω) ∂μ
          ≤ ∫⁻ ω, L (r₀⁻¹ • u ω) ∂μ := lintegral_mono fun ω ↦
            radial_monotone hL (u ω) (inv_nonneg.mpr c.2) (inv_nonneg.mpr hr₀_pos.le)
              (inv_anti₀ hr₀_pos hr₀_le)
        _ ≤ 1 := lintegral_div_luxemburgPseudoNorm_le_one hL hu hpos htop
  · rw [luxemburgPseudoNorm_def]
    exact iInf₂_le_of_le c hc (iInf_le_of_le hint le_rfl)

/-- Null-space characterization of the Luxemburg pseudo-norm (`Orlicz-norms6-Revision2.tex`,
lines 1126–1131): $\|u\|_L = 0 \iff u = 0$ $\mu$-a.e. -/
theorem luxemburgPseudoNorm_eq_zero_iff_ae_eq_zero [MeasurableSpace E] [BorelSpace E]
    {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) {μ : Measure Ω} {u : Ω → E} (hu : Measurable u) :
    luxemburgPseudoNorm L μ u = 0 ↔ u =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · have hint_n : ∀ n : ℕ, ∫⁻ ω, L (((n : ℝ) + 1) • u ω) ∂μ ≤ 1 := by
      intro n
      set εn : ℝ≥0 := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
      have hpos : (0 : ℝ≥0) < εn := by
        change (0 : ℝ) < ((n : ℝ) + 1)⁻¹
        positivity
      have hle := (luxemburgPseudoNorm_le_coe_iff hL μ hu hpos).mp (by simp [h0])
      have hinv : (εn : ℝ)⁻¹ = (n : ℝ) + 1 := inv_inv ((n : ℝ) + 1)
      rwa [hinv] at hle
    have hsup_le : ∫⁻ ω, (⨆ n : ℕ, L (((n : ℝ) + 1) • u ω)) ∂μ ≤ 1 := by
      rw [lintegral_iSup (f := fun n ω ↦ L (((n : ℝ) + 1) • u ω))
        (fun n ↦ hL.1.measurable.comp (measurable_const.smul hu))
        (fun m n hmn ω ↦ radial_monotone hL (u ω)
          (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
          (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
          (add_le_add_left (Nat.cast_le.mpr hmn) 1))]
      exact iSup_le hint_n
    have hae_fin : ∀ᵐ ω ∂μ, (⨆ n : ℕ, L (((n : ℝ) + 1) • u ω)) < ∞ :=
      ae_lt_top (Measurable.iSup fun n ↦ hL.1.measurable.comp (measurable_const.smul hu))
        (hsup_le.trans_lt ENNReal.one_lt_top).ne
    filter_upwards [hae_fin] with ω hω
    by_contra hx
    obtain ⟨b, hb_pos', hb_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hL.2.2.2.1 (u ω) hx)
    have hb_pos : 0 < b := ENNReal.coe_pos.mp hb_pos'
    have hgrowth : ∀ n : ℕ, ENNReal.ofReal ((n : ℝ) + 1) * (b : ℝ≥0∞) ≤
        L (((n : ℝ) + 1) • u ω) := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      set a : ℝ≥0 := ⟨((n : ℝ) + 1)⁻¹, inv_nonneg.mpr hn_pos.le⟩
      set c : ℝ≥0 := ⟨1 - ((n : ℝ) + 1)⁻¹,
        sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))⟩
      have hac : a + c = 1 :=
        NNReal.eq (by change ((n : ℝ) + 1)⁻¹ + (1 - ((n : ℝ) + 1)⁻¹) = 1; ring)
      have hdecomp : a • (((n : ℝ) + 1) • u ω) + c • (0 : E) = u ω := by
        simp only [NNReal.smul_def, smul_zero, add_zero, smul_smul]
        conv_rhs => rw [← one_smul ℝ (u ω)]
        congr 1
        dsimp [a]
        exact inv_mul_cancel₀ hn_pos.ne'
      have hconv := hL.2.1 (((n : ℝ) + 1) • u ω) 0 a c hac
      rw [hdecomp, hL.2.2.1, mul_zero, add_zero] at hconv
      have ha_coe : (a : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1)⁻¹ :=
        (ENNReal.ofReal_eq_coe_nnreal a.2).symm
      calc ENNReal.ofReal ((n : ℝ) + 1) * (b : ℝ≥0∞)
          ≤ ENNReal.ofReal ((n : ℝ) + 1) * ((a : ℝ≥0∞) * L (((n : ℝ) + 1) • u ω)) :=
            mul_le_mul_right (hb_lt.le.trans hconv) _
        _ = (ENNReal.ofReal ((n : ℝ) + 1) * (a : ℝ≥0∞)) * L (((n : ℝ) + 1) • u ω) := by ring
        _ = 1 * L (((n : ℝ) + 1) • u ω) := by
            rw [ha_coe, ← ENNReal.ofReal_mul hn_pos.le,
              mul_inv_cancel₀ hn_pos.ne', ENNReal.ofReal_one]
        _ = L (((n : ℝ) + 1) • u ω) := one_mul _
    have htop_eq : (⨆ n : ℕ, L (((n : ℝ) + 1) • u ω)) = ∞ := by
      refine eq_top_iff.mpr ?_
      have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1) * (b : ℝ≥0∞)) atTop
          (𝓝 (∞ * (b : ℝ≥0∞))) :=
        ENNReal.Tendsto.mul_const
          (ENNReal.tendsto_ofReal_atTop.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Or.inr ENNReal.coe_ne_top)
      rw [ENNReal.top_mul (ENNReal.coe_ne_zero.mpr hb_pos.ne')] at ht
      exact le_of_tendsto' ht fun n ↦
        (hgrowth n).trans (le_iSup (fun k : ℕ ↦ L (((k : ℝ) + 1) • u ω)) n)
    exact lt_irrefl ∞ (htop_eq ▸ hω)
  · rw [luxemburgPseudoNorm_def]
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hint : ∫⁻ ω, L ((ε : ℝ)⁻¹ • u ω) ∂μ ≤ 1 := by
      have hae0 : (fun ω ↦ L ((ε : ℝ)⁻¹ • u ω)) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hae] with ω hω
        simp [hω, hL.2.2.1]
      rw [lintegral_congr_ae hae0, lintegral_zero]
      exact zero_le_one
    exact iInf₂_le_of_le ε hε (iInf_le_of_le hint le_rfl)

/-- Equivalent formulation (8.3) of the Orlicz pseudo-norm restricting the supremum to functions
$v$ satisfying $\langle u, v \rangle \ge 0$ everywhere (`Orlicz-norms6-Revision2.tex`,
lines 1133–1154). -/
theorem orliczPseudoNorm_eq_iSup_nonneg [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (μ : Measure Ω) {u : Ω → E}
    (hu : Measurable u) :
    orliczPseudoNorm L μ u =
      ⨆ (v : Ω → E) (_ : Measurable v) (_ : ∀ ω, 0 ≤ ⟪u ω, v ω⟫)
        (_ : luxemburgPseudoNorm (extLegendre L) μ v ≤ 1),
        ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ := by
  rw [orliczPseudoNorm_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun v hv ↦ iSup_le fun hv_norm ↦ ?_
    let v' : Ω → E := fun ω ↦ if 0 ≤ ⟪u ω, v ω⟫ then v ω else 0
    have hv_ambient : Measurable v := by rwa [← BorelSpace.measurable_eq (α := E)] at hv
    have hinner_meas : Measurable (fun ω ↦ ⟪u ω, v ω⟫) :=
      (continuous_inner (𝕜 := ℝ)).measurable.comp (hu.prodMk hv_ambient)
    have hv'_meas : Measurable v' :=
      Measurable.ite (measurableSet_le measurable_const hinner_meas) hv_ambient measurable_const
    have hv'_nonneg : ∀ ω, 0 ≤ ⟪u ω, v' ω⟫ := by
      intro ω
      dsimp only [v']
      split_ifs with h
      · exact h
      · simp
    have hv'_norm : luxemburgPseudoNorm (extLegendre L) μ v' ≤ 1 := by
      refine le_trans ?_ hv_norm
      rw [luxemburgPseudoNorm_def, luxemburgPseudoNorm_def]
      refine iInf_mono fun c ↦ iInf_mono fun _ ↦ le_iInf fun hint ↦ ?_
      refine iInf_le_of_le ?_ le_rfl
      refine le_trans (lintegral_mono fun ω ↦ ?_) hint
      dsimp only [v']
      split_ifs with h
      · exact le_rfl
      · rw [smul_zero, extLegendre_zero hL.2.2.1]
        exact bot_le
    have hint_le : ∫⁻ ω, ENNReal.ofReal ⟪u ω, v ω⟫ ∂μ ≤
        ∫⁻ ω, ENNReal.ofReal ⟪u ω, v' ω⟫ ∂μ := by
      refine lintegral_mono fun ω ↦ ?_
      dsimp only [v']
      split_ifs with h
      · exact le_rfl
      · push Not at h
        rw [inner_zero_right, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h.le]
    exact hint_le.trans
      (le_iSup₂_of_le v' hv'_meas
        (le_iSup_of_le hv'_nonneg (le_iSup_of_le hv'_norm le_rfl)))
  · refine iSup₂_le fun v hv ↦ iSup₂_le fun _ hv_norm ↦ ?_
    have hv_borel : @Measurable Ω E _ (borel E) v := by
      rwa [← BorelSpace.measurable_eq (α := E)]
    exact le_iSup₂_of_le v hv_borel (le_iSup_of_le hv_norm le_rfl)

/-- Null-space characterization of the Orlicz pseudo-norm (`Orlicz-norms6-Revision2.tex`,
lines 1156–1159): $|u|_L = 0 \iff u = 0$ $\mu$-a.e. -/
theorem orliczPseudoNorm_eq_zero_iff_ae_eq_zero [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → E} (hu : Measurable u) :
    orliczPseudoNorm L μ u = 0 ↔ u =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · by_cases hsub : Subsingleton E
    · exact Eventually.of_forall fun ω ↦ Subsingleton.elim (u ω) 0
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨r₀, hr₀_pos, hr₀_bound⟩ := exists_pos_extLegendre_le_one hL
      let v : Ω → E := fun ω ↦ if ‖u ω‖ ≤ 1 then u ω else (‖u ω‖)⁻¹ • u ω
      have hv_meas : Measurable v :=
        Measurable.ite (measurableSet_le hu.norm measurable_const) hu
          ((hu.norm.inv).smul hu)
      have hv_norm_le : ∀ ω, ‖v ω‖ ≤ 1 := by
        intro ω
        dsimp only [v]
        split_ifs with h
        · exact h
        · push Not at h
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (zero_lt_one.trans h).ne']
      set c : ℝ≥0 := r₀⁻¹
      have hc_pos : 0 < c := inv_pos.mpr hr₀_pos
      let w : Ω → E := fun ω ↦ (c : ℝ)⁻¹ • v ω
      have hw_borel : @Measurable Ω E _ (borel E) w := by
        rw [← BorelSpace.measurable_eq (α := E)]
        exact measurable_const.smul hv_meas
      have hw_norm : luxemburgPseudoNorm (extLegendre L) μ w ≤ 1 := by
        rw [luxemburgPseudoNorm_def]
        refine iInf₂_le_of_le 1 zero_lt_one (iInf_le_of_le ?_ (by simp))
        have hpt : ∀ ω, extLegendre L ((1 : ℝ)⁻¹ • w ω) ≤ 1 := by
          intro ω
          rw [inv_one, one_smul]
          refine hr₀_bound (w ω) ?_
          dsimp only [w, c]
          rw [NNReal.coe_inv, inv_inv, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg r₀)]
          exact mul_le_of_le_one_right (NNReal.coe_nonneg r₀) (hv_norm_le ω)
        calc ∫⁻ ω, extLegendre L ((1 : ℝ)⁻¹ • w ω) ∂μ
            ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono hpt
          _ = 1 := by simp
      have hint_zero : ∫⁻ ω, ENNReal.ofReal ⟪u ω, w ω⟫ ∂μ = 0 := by
        rw [← nonpos_iff_eq_zero, ← h0, orliczPseudoNorm_def]
        exact le_iSup₂_of_le w hw_borel (le_iSup_of_le hw_norm le_rfl)
      have hae_zero : ∀ᵐ ω ∂μ, ENNReal.ofReal ⟪u ω, w ω⟫ = 0 :=
        (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
          ((continuous_inner (𝕜 := ℝ)).measurable.comp
            (hu.prodMk (measurable_const.smul hv_meas))))).mp hint_zero
      filter_upwards [hae_zero] with ω hω
      rw [ENNReal.ofReal_eq_zero] at hω
      dsimp only [w, v] at hω
      rw [real_inner_smul_right] at hω
      have hc_inv_pos : (0 : ℝ) < (c : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hc_pos)
      have hinner_le : ⟪u ω, if ‖u ω‖ ≤ 1 then u ω else (‖u ω‖)⁻¹ • u ω⟫ ≤ 0 :=
        nonpos_of_mul_nonpos_right hω hc_inv_pos
      split_ifs at hinner_le with h
      · rw [real_inner_self_eq_norm_sq] at hinner_le
        have h0' : ‖u ω‖ ≤ 0 := by nlinarith [sq_nonneg ‖u ω‖]
        exact norm_le_zero_iff.mp h0'
      · push Not at h
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner_le
        have hpos_val : 0 < (‖u ω‖)⁻¹ * ‖u ω‖ ^ 2 := by
          have : 0 < ‖u ω‖ := zero_lt_one.trans h
          positivity
        linarith
  · rw [orliczPseudoNorm_def]
    refine le_antisymm ?_ bot_le
    refine iSup₂_le fun v _ ↦ iSup_le fun _ ↦ ?_
    have hae0 : (fun ω ↦ ENNReal.ofReal ⟪u ω, v ω⟫) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [lintegral_congr_ae hae0, lintegral_zero]

end PseudoNormProperties

/-! ### 4. Proposition 8.2: Homogeneity, Convexity, and Subadditivity -/

section Proposition82

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

/-- **Proposition 8.2 (b) for the Luxemburg pseudo-norm**: $\|\alpha u\|_L = \alpha \|u\|_L$ for
all $\alpha \ge 0$. -/
theorem luxemburgPseudoNorm_smul_of_nonneg {L : E → ℝ≥0∞} (hL0 : L 0 = 0) (μ : Measure Ω)
    (u : Ω → E) {α : ℝ} (hα : 0 ≤ α) :
    luxemburgPseudoNorm L μ (α • u) = ENNReal.ofReal α * luxemburgPseudoNorm L μ u := by
  have hle_dir : ∀ {β : ℝ} (hβ : 0 < β) (w : Ω → E),
      luxemburgPseudoNorm L μ (β • w) ≤ ENNReal.ofReal β * luxemburgPseudoNorm L μ w := by
    intro β hβ w
    rcases eq_top_or_lt_top (luxemburgPseudoNorm L μ w) with htop | hlt
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hβ).ne']
      exact le_top
    · set b : ℝ≥0 := ⟨β, hβ.le⟩
      have hb_pos : 0 < b := hβ
      have hb_coe : (b : ℝ≥0∞) = ENNReal.ofReal β := (ENNReal.ofReal_eq_coe_nnreal hβ.le).symm
      rw [← hb_coe]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt' : luxemburgPseudoNorm L μ w < luxemburgPseudoNorm L μ w + ((ε / b : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.lt_add_right hlt.ne (ENNReal.coe_ne_zero.mpr (div_pos hε hb_pos).ne')
      rw [luxemburgPseudoNorm_def] at hlt'
      simp only [iInf_lt_iff] at hlt'
      obtain ⟨c, hc_pos, hc_int, hc_lt⟩ := hlt'
      have hadm : ∫⁻ ω, L (((b * c : ℝ≥0) : ℝ)⁻¹ • (β • w ω)) ∂μ ≤ 1 := by
        convert hc_int using 3 with ω
        simp only [NNReal.coe_mul, mul_inv, smul_smul]
        congr 1
        congr 1
        change (b : ℝ)⁻¹ * (c : ℝ)⁻¹ * β = (c : ℝ)⁻¹
        field_simp [hβ.ne']; rfl
      have hle_bc : luxemburgPseudoNorm L μ (β • w) ≤ ((b * c : ℝ≥0) : ℝ≥0∞) := by
        rw [luxemburgPseudoNorm_def]
        exact iInf₂_le_of_le (b * c) (mul_pos hb_pos hc_pos) (iInf_le_of_le hadm le_rfl)
      calc luxemburgPseudoNorm L μ (β • w)
          ≤ ((b * c : ℝ≥0) : ℝ≥0∞) := hle_bc
        _ = (b : ℝ≥0∞) * (c : ℝ≥0∞) := ENNReal.coe_mul b c
        _ ≤ (b : ℝ≥0∞) * (luxemburgPseudoNorm L μ w + ((ε / b : ℝ≥0) : ℝ≥0∞)) :=
            mul_le_mul_right hc_lt.le _
        _ = (b : ℝ≥0∞) * luxemburgPseudoNorm L μ w + (ε : ℝ≥0∞) := by
            rw [mul_add, ← ENNReal.coe_mul, mul_div_cancel₀ ε hb_pos.ne']
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp only [zero_smul, ENNReal.ofReal_zero, zero_mul]
    rw [luxemburgPseudoNorm_def]
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hint : ∫⁻ _ : Ω, L ((ε : ℝ)⁻¹ • (0 : E)) ∂μ ≤ 1 := by
      simp [hL0]
    exact iInf₂_le_of_le ε hε (iInf_le_of_le hint le_rfl)
  · refine le_antisymm (hle_dir hα_pos u) ?_
    have hinv_eq : α⁻¹ • (α • u) = u := by
      ext ω
      simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
    have hback := hle_dir (inv_pos.mpr hα_pos) (α • u)
    rw [hinv_eq] at hback
    have hmul := mul_le_mul_right hback (ENNReal.ofReal α)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hα_pos.le,
      mul_inv_cancel₀ hα_pos.ne', ENNReal.ofReal_one, one_mul] at hmul

/-- **Proposition 8.2 (c) for the Luxemburg pseudo-norm**:
$\|t_1 u_1 + t_2 u_2\|_L \le t_1 \|u_1\|_L + t_2 \|u_2\|_L$ for $t_1, t_2 \ge 0$ with
$t_1 + t_2 = 1$. -/
theorem luxemburgPseudoNorm_convex {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (μ : Measure Ω)
    {u₁ u₂ : Ω → E} (hu₁ : @Measurable Ω E _ (borel E) u₁)
    (_hu₂ : @Measurable Ω E _ (borel E) u₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    luxemburgPseudoNorm L μ (t₁ • u₁ + t₂ • u₂) ≤
      ENNReal.ofReal t₁ * luxemburgPseudoNorm L μ u₁ +
        ENNReal.ofReal t₂ * luxemburgPseudoNorm L μ u₂ := by
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · have ht₂1 : t₂ = 1 := by linarith
    simp [ht₂1]
  rcases ht₂.eq_or_lt with rfl | ht₂_pos
  · have ht₁1 : t₁ = 1 := by linarith
    simp [ht₁1]
  rcases eq_top_or_lt_top (luxemburgPseudoNorm L μ u₁) with htop₁ | hlt₁
  · simp [htop₁, (ENNReal.ofReal_pos.mpr ht₁_pos).ne']
  rcases eq_top_or_lt_top (luxemburgPseudoNorm L μ u₂) with htop₂ | hlt₂
  · simp [htop₂, (ENNReal.ofReal_pos.mpr ht₂_pos).ne']
  set τ₁ : ℝ≥0 := ⟨t₁, ht₁⟩
  set τ₂ : ℝ≥0 := ⟨t₂, ht₂⟩
  have hτ₁_pos : 0 < τ₁ := ht₁_pos
  have hτ₂_pos : 0 < τ₂ := ht₂_pos
  have hτ₁_coe : (τ₁ : ℝ≥0∞) = ENNReal.ofReal t₁ := (ENNReal.ofReal_eq_coe_nnreal ht₁).symm
  have hτ₂_coe : (τ₂ : ℝ≥0∞) = ENNReal.ofReal t₂ := (ENNReal.ofReal_eq_coe_nnreal ht₂).symm
  rw [← hτ₁_coe, ← hτ₂_coe]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ₁ : ℝ≥0 := ε / (2 * τ₁)
  set δ₂ : ℝ≥0 := ε / (2 * τ₂)
  have hδ₁_pos : 0 < δ₁ := div_pos hε (mul_pos two_pos hτ₁_pos)
  have hδ₂_pos : 0 < δ₂ := div_pos hε (mul_pos two_pos hτ₂_pos)
  have hlt₁' : luxemburgPseudoNorm L μ u₁ < luxemburgPseudoNorm L μ u₁ + (δ₁ : ℝ≥0∞) :=
    ENNReal.lt_add_right hlt₁.ne (ENNReal.coe_ne_zero.mpr hδ₁_pos.ne')
  have hlt₂' : luxemburgPseudoNorm L μ u₂ < luxemburgPseudoNorm L μ u₂ + (δ₂ : ℝ≥0∞) :=
    ENNReal.lt_add_right hlt₂.ne (ENNReal.coe_ne_zero.mpr hδ₂_pos.ne')
  rw [luxemburgPseudoNorm_def] at hlt₁' hlt₂'
  simp only [iInf_lt_iff] at hlt₁' hlt₂'
  obtain ⟨c₁, hc₁, hint₁, hc₁_lt⟩ := hlt₁'
  obtain ⟨c₂, hc₂, hint₂, hc₂_lt⟩ := hlt₂'
  set c : ℝ≥0 := τ₁ * c₁ + τ₂ * c₂
  have hc_pos : 0 < c := add_pos (mul_pos hτ₁_pos hc₁) (mul_pos hτ₂_pos hc₂)
  set a : ℝ≥0 := (τ₁ * c₁) / c
  set b : ℝ≥0 := (τ₂ * c₂) / c
  have hab : a + b = 1 := by
    rw [← add_div, div_self hc_pos.ne']
  have hint_c : ∫⁻ ω, L ((c : ℝ)⁻¹ • (t₁ • u₁ ω + t₂ • u₂ ω)) ∂μ ≤ 1 := by
    have hpt : ∀ ω, L ((c : ℝ)⁻¹ • (t₁ • u₁ ω + t₂ • u₂ ω)) ≤
        (a : ℝ≥0∞) * L ((c₁ : ℝ)⁻¹ • u₁ ω) + (b : ℝ≥0∞) * L ((c₂ : ℝ)⁻¹ • u₂ ω) := by
      intro ω
      have hx : a • ((c₁ : ℝ)⁻¹ • u₁ ω) + b • ((c₂ : ℝ)⁻¹ • u₂ ω) =
          (c : ℝ)⁻¹ • (t₁ • u₁ ω + t₂ • u₂ ω) := by
        simp only [NNReal.smul_def, smul_add, smul_smul]
        congr 2
        · change ((t₁ * (c₁ : ℝ)) / (c : ℝ)) * (c₁ : ℝ)⁻¹ = (c : ℝ)⁻¹ * t₁
          have hc₁_ne : (c₁ : ℝ) ≠ 0 := by exact_mod_cast hc₁.ne'
          field_simp [hc₁_ne]
        · change ((t₂ * (c₂ : ℝ)) / (c : ℝ)) * (c₂ : ℝ)⁻¹ = (c : ℝ)⁻¹ * t₂
          have hc₂_ne : (c₂ : ℝ) ≠ 0 := by exact_mod_cast hc₂.ne'
          field_simp [hc₂_ne]
      rw [← hx]
      exact hL.2.1 ((c₁ : ℝ)⁻¹ • u₁ ω) ((c₂ : ℝ)⁻¹ • u₂ ω) a b hab
    calc ∫⁻ ω, L ((c : ℝ)⁻¹ • (t₁ • u₁ ω + t₂ • u₂ ω)) ∂μ
        ≤ ∫⁻ ω, ((a : ℝ≥0∞) * L ((c₁ : ℝ)⁻¹ • u₁ ω) +
            (b : ℝ≥0∞) * L ((c₂ : ℝ)⁻¹ • u₂ ω)) ∂μ := lintegral_mono hpt
      _ = (a : ℝ≥0∞) * ∫⁻ ω, L ((c₁ : ℝ)⁻¹ • u₁ ω) ∂μ +
            (b : ℝ≥0∞) * ∫⁻ ω, L ((c₂ : ℝ)⁻¹ • u₂ ω) ∂μ := by
          have hae₁ : AEMeasurable (fun ω ↦ (a : ℝ≥0∞) * L ((c₁ : ℝ)⁻¹ • u₁ ω)) μ := by
            let _ : MeasurableSpace E := borel E
            have _ : BorelSpace E := ⟨rfl⟩
            exact (measurable_const.mul
              (hL.1.measurable.comp (hu₁.const_smul (c₁ : ℝ)⁻¹))).aemeasurable
          rw [lintegral_add_left' hae₁, lintegral_const_mul', lintegral_const_mul']
          · exact ENNReal.coe_ne_top
          · exact ENNReal.coe_ne_top
      _ ≤ (a : ℝ≥0∞) * 1 + (b : ℝ≥0∞) * 1 :=
          add_le_add (mul_le_mul_right hint₁ _) (mul_le_mul_right hint₂ _)
      _ = 1 := by
          rw [mul_one, mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]
  have hle_c : luxemburgPseudoNorm L μ (t₁ • u₁ + t₂ • u₂) ≤ (c : ℝ≥0∞) := by
    rw [luxemburgPseudoNorm_def]
    exact iInf₂_le_of_le c hc_pos (iInf_le_of_le hint_c le_rfl)
  have hδ_sum : τ₁ * δ₁ + τ₂ * δ₂ = ε := by
    dsimp only [δ₁, δ₂]
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
    have hτ₁_ne : (τ₁ : ℝ) ≠ 0 := by exact_mod_cast hτ₁_pos.ne'
    have hτ₂_ne : (τ₂ : ℝ) ≠ 0 := by exact_mod_cast hτ₂_pos.ne'
    field_simp [hτ₁_ne, hτ₂_ne]
    ring
  calc luxemburgPseudoNorm L μ (t₁ • u₁ + t₂ • u₂)
      ≤ (c : ℝ≥0∞) := hle_c
    _ = (τ₁ : ℝ≥0∞) * (c₁ : ℝ≥0∞) + (τ₂ : ℝ≥0∞) * (c₂ : ℝ≥0∞) := by
        simp [c, ENNReal.coe_add, ENNReal.coe_mul]
    _ ≤ (τ₁ : ℝ≥0∞) * (luxemburgPseudoNorm L μ u₁ + (δ₁ : ℝ≥0∞)) +
          (τ₂ : ℝ≥0∞) * (luxemburgPseudoNorm L μ u₂ + (δ₂ : ℝ≥0∞)) :=
        add_le_add (mul_le_mul_right hc₁_lt.le _) (mul_le_mul_right hc₂_lt.le _)
    _ = ((τ₁ : ℝ≥0∞) * luxemburgPseudoNorm L μ u₁ + (τ₂ : ℝ≥0∞) * luxemburgPseudoNorm L μ u₂) +
          ((τ₁ * δ₁ + τ₂ * δ₂ : ℝ≥0) : ℝ≥0∞) := by
        rw [mul_add, mul_add, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
        ring
    _ = (τ₁ : ℝ≥0∞) * luxemburgPseudoNorm L μ u₁ + (τ₂ : ℝ≥0∞) * luxemburgPseudoNorm L μ u₂ +
          (ε : ℝ≥0∞) := by
        rw [hδ_sum]

/-- **Proposition 8.2 (d) for the Luxemburg pseudo-norm**:
$\|u_1 + u_2\|_L \le \|u_1\|_L + \|u_2\|_L$. -/
theorem luxemburgPseudoNorm_add_le {L : E → ℝ≥0∞} (hL : IsExtConvexCost L) (μ : Measure Ω)
    {u₁ u₂ : Ω → E}
    (hu₁ : @Measurable Ω E _ (borel E) u₁) (hu₂ : @Measurable Ω E _ (borel E) u₂) :
    luxemburgPseudoNorm L μ (u₁ + u₂) ≤
      luxemburgPseudoNorm L μ u₁ + luxemburgPseudoNorm L μ u₂ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have heq : (1 / 2 : ℝ) • ((2 : ℝ) • u₁) + (1 / 2 : ℝ) • ((2 : ℝ) • u₂) = u₁ + u₂ := by
    ext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_smul]
    norm_num
  rw [← heq]
  calc luxemburgPseudoNorm L μ ((1 / 2 : ℝ) • ((2 : ℝ) • u₁) + (1 / 2 : ℝ) • ((2 : ℝ) • u₂))
      ≤ ENNReal.ofReal (1 / 2) * luxemburgPseudoNorm L μ ((2 : ℝ) • u₁) +
          ENNReal.ofReal (1 / 2) * luxemburgPseudoNorm L μ ((2 : ℝ) • u₂) :=
        luxemburgPseudoNorm_convex hL μ (hu₁.const_smul (2 : ℝ)) (hu₂.const_smul (2 : ℝ))
          (by norm_num) (by norm_num) (by norm_num)
    _ = luxemburgPseudoNorm L μ u₁ + luxemburgPseudoNorm L μ u₂ := by
        rw [luxemburgPseudoNorm_smul_of_nonneg hL.2.2.1 μ u₁ (by norm_num),
          luxemburgPseudoNorm_smul_of_nonneg hL.2.2.1 μ u₂ (by norm_num),
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- **Proposition 8.2 (b) for the Orlicz pseudo-norm**: $|\alpha u|_L = \alpha |u|_L$ for all
$\alpha \ge 0$. -/
theorem orliczPseudoNorm_smul_of_nonneg {L : E → ℝ≥0∞} (_hL0 : L 0 = 0) (μ : Measure Ω)
    (u : Ω → E) {α : ℝ} (hα : 0 ≤ α) :
    orliczPseudoNorm L μ (α • u) = ENNReal.ofReal α * orliczPseudoNorm L μ u := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp only [zero_smul, ENNReal.ofReal_zero, zero_mul]
    rw [orliczPseudoNorm_def]
    refine le_antisymm ?_ bot_le
    refine iSup₂_le fun v _ ↦ iSup_le fun _ ↦ ?_
    simp
  · rw [orliczPseudoNorm_def, orliczPseudoNorm_def,
      ENNReal.mul_iSup]
    congr 1 with v
    rw [ENNReal.mul_iSup]
    congr 1 with hv
    rw [ENNReal.mul_iSup]
    congr 1 with hv_norm
    have hpt : ∀ ω, ENNReal.ofReal ⟪(α • u) ω, v ω⟫ =
        ENNReal.ofReal α * ENNReal.ofReal ⟪u ω, v ω⟫ := by
      intro ω
      rw [Pi.smul_apply, real_inner_smul_left, ENNReal.ofReal_mul hα]
    simp_rw [hpt]
    exact lintegral_const_mul' (ENNReal.ofReal α) _ ENNReal.ofReal_ne_top

/-- **Proposition 8.2 (c) for the Orlicz pseudo-norm**:
$|t_1 u_1 + t_2 u_2|_L \le t_1 |u_1|_L + t_2 |u_2|_L$ for $t_1, t_2 \ge 0$ with $t_1 + t_2 = 1$. -/
theorem orliczPseudoNorm_convex [SecondCountableTopology E] (L : E → ℝ≥0∞) (μ : Measure Ω)
    {u₁ u₂ : Ω → E} (hu₁ : @Measurable Ω E _ (borel E) u₁)
    (_hu₂ : @Measurable Ω E _ (borel E) u₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (_ht : t₁ + t₂ = 1) :
    orliczPseudoNorm L μ (t₁ • u₁ + t₂ • u₂) ≤
      ENNReal.ofReal t₁ * orliczPseudoNorm L μ u₁ +
        ENNReal.ofReal t₂ * orliczPseudoNorm L μ u₂ := by
  rw [orliczPseudoNorm_def]
  refine iSup₂_le fun v hv ↦ iSup_le fun hv_norm ↦ ?_
  have hpt : ∀ ω, ENNReal.ofReal ⟪(t₁ • u₁ + t₂ • u₂) ω, v ω⟫ ≤
      ENNReal.ofReal t₁ * ENNReal.ofReal ⟪u₁ ω, v ω⟫ +
        ENNReal.ofReal t₂ * ENNReal.ofReal ⟪u₂ ω, v ω⟫ := by
    intro ω
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
    calc ENNReal.ofReal (t₁ * ⟪u₁ ω, v ω⟫ + t₂ * ⟪u₂ ω, v ω⟫)
        ≤ ENNReal.ofReal (t₁ * ⟪u₁ ω, v ω⟫) + ENNReal.ofReal (t₂ * ⟪u₂ ω, v ω⟫) :=
          ENNReal.ofReal_add_le
      _ = ENNReal.ofReal t₁ * ENNReal.ofReal ⟪u₁ ω, v ω⟫ +
            ENNReal.ofReal t₂ * ENNReal.ofReal ⟪u₂ ω, v ω⟫ := by
          rw [ENNReal.ofReal_mul ht₁, ENNReal.ofReal_mul ht₂]
  have hae₁ : AEMeasurable (fun ω ↦ ENNReal.ofReal t₁ * ENNReal.ofReal ⟪u₁ ω, v ω⟫) μ := by
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    exact (measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (hu₁.prodMk hv)))).aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal ⟪(t₁ • u₁ + t₂ • u₂) ω, v ω⟫ ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal t₁ * ENNReal.ofReal ⟪u₁ ω, v ω⟫ +
          ENNReal.ofReal t₂ * ENNReal.ofReal ⟪u₂ ω, v ω⟫) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal t₁ * ∫⁻ ω, ENNReal.ofReal ⟪u₁ ω, v ω⟫ ∂μ +
          ENNReal.ofReal t₂ * ∫⁻ ω, ENNReal.ofReal ⟪u₂ ω, v ω⟫ ∂μ := by
        rw [lintegral_add_left' hae₁,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal t₁ * orliczPseudoNorm L μ u₁ +
          ENNReal.ofReal t₂ * orliczPseudoNorm L μ u₂ := by
        rw [orliczPseudoNorm_def, orliczPseudoNorm_def]
        refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
        · exact le_iSup₂_of_le v hv (le_iSup_of_le hv_norm le_rfl)
        · exact le_iSup₂_of_le v hv (le_iSup_of_le hv_norm le_rfl)

/-- **Proposition 8.2 (d) for the Orlicz pseudo-norm**: $|u_1 + u_2|_L \le |u_1|_L + |u_2|_L$. -/
theorem orliczPseudoNorm_add_le [SecondCountableTopology E] {L : E → ℝ≥0∞} (hL0 : L 0 = 0)
    (μ : Measure Ω) {u₁ u₂ : Ω → E}
    (hu₁ : @Measurable Ω E _ (borel E) u₁) (hu₂ : @Measurable Ω E _ (borel E) u₂) :
    orliczPseudoNorm L μ (u₁ + u₂) ≤
      orliczPseudoNorm L μ u₁ + orliczPseudoNorm L μ u₂ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have heq : (1 / 2 : ℝ) • ((2 : ℝ) • u₁) + (1 / 2 : ℝ) • ((2 : ℝ) • u₂) = u₁ + u₂ := by
    ext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_smul]
    norm_num
  rw [← heq]
  calc orliczPseudoNorm L μ ((1 / 2 : ℝ) • ((2 : ℝ) • u₁) + (1 / 2 : ℝ) • ((2 : ℝ) • u₂))
      ≤ ENNReal.ofReal (1 / 2) * orliczPseudoNorm L μ ((2 : ℝ) • u₁) +
          ENNReal.ofReal (1 / 2) * orliczPseudoNorm L μ ((2 : ℝ) • u₂) :=
        orliczPseudoNorm_convex L μ (hu₁.const_smul (2 : ℝ)) (hu₂.const_smul (2 : ℝ))
          (by norm_num) (by norm_num) (by norm_num)
    _ = orliczPseudoNorm L μ u₁ + orliczPseudoNorm L μ u₂ := by
        rw [orliczPseudoNorm_smul_of_nonneg hL0 μ u₁ (by norm_num),
          orliczPseudoNorm_smul_of_nonneg hL0 μ u₂ (by norm_num),
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- Symmetry remark (`Orlicz-norms6-Revision2.tex`, lines 1217–1220): if $L$ is even
($L(-x) = L(x)$), then $\|-u\|_L = \|u\|_L$. -/
theorem luxemburgPseudoNorm_neg {L : E → ℝ≥0∞} (hL_even : ∀ x : E, L (-x) = L x)
    (μ : Measure Ω) (u : Ω → E) :
    luxemburgPseudoNorm L μ (-u) = luxemburgPseudoNorm L μ u := by
  simp only [luxemburgPseudoNorm_def, Pi.neg_apply, smul_neg, hL_even]

/-- Symmetry remark (`Orlicz-norms6-Revision2.tex`, lines 1217–1220): if $L$ is even
($L(-x) = L(x)$), then $|-u|_L = |u|_L$. -/
theorem orliczPseudoNorm_neg {L : E → ℝ≥0∞} (hL_even : ∀ x : E, L (-x) = L x)
    (μ : Measure Ω) (u : Ω → E) :
    orliczPseudoNorm L μ (-u) = orliczPseudoNorm L μ u := by
  have hle : ∀ w : Ω → E, orliczPseudoNorm L μ (-w) ≤ orliczPseudoNorm L μ w := by
    intro w
    rw [orliczPseudoNorm_def, orliczPseudoNorm_def]
    refine iSup₂_le fun v hv ↦ iSup_le fun hv_norm ↦ ?_
    have hneg_meas : @Measurable Ω E _ (borel E) (-v) := by
      let _ : MeasurableSpace E := borel E
      have _ : BorelSpace E := ⟨rfl⟩
      exact hv.neg
    have hneg_norm : luxemburgPseudoNorm (extLegendre L) μ (-v) ≤ 1 := by
      rwa [luxemburgPseudoNorm_neg (extLegendre_neg hL_even) μ v]
    have hint : ∫⁻ ω, ENNReal.ofReal ⟪(-w) ω, v ω⟫ ∂μ =
        ∫⁻ ω, ENNReal.ofReal ⟪w ω, (-v) ω⟫ ∂μ := by
      congr 1 with ω
      simp [inner_neg_left, inner_neg_right]
    rw [hint]
    exact le_iSup₂_of_le (-v) hneg_meas (le_iSup_of_le hneg_norm le_rfl)
  refine le_antisymm (hle u) ?_
  simpa [neg_neg] using hle (-u)

end Proposition82

end Papers.arxiv_2512_00184
