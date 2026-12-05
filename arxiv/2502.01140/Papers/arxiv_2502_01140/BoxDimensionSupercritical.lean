module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, "Assouad dimension of the Takagi
   function", arXiv:2502.01140, https://arxiv.org/abs/2502.01140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01140.CoveringDimensions
public import Papers.arxiv_2502_01140.TakagiPartialSums

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Order.IntermediateValue


/-!
# Box-Counting Dimension of the Supercritical Two-Parameter Takagi Function

This module proves the exact box-counting dimension formula for the unit graph of the
two-parameter Takagi function $T_{a,b}(x) = \sum_{n=0}^\infty a^n d_{\mathbb{Z}}(b^n x)$ in the
supercritical parameter regime $b^{-1} < a < 1$ ($b \ge 2$), under standard Lean axioms:
$$\underline{\dim}_{\mathrm{B}}(\mathcal{G} T_{a,b}) =
  \overline{\dim}_{\mathrm{B}}(\mathcal{G} T_{a,b}) = 2 + \frac{\log a}{\log b} > 1.$$

## Main declarations

* `summable_takagiTwoParam_of_abs_lt_one`, `continuous_takagiTwoParam_of_abs_lt_one`,
  `isBounded_unitGraph_takagiTwoParam`: convergence, continuity, and graph boundedness for
  $|a| < 1$.
* `holder_takagiTwoParam`: $\alpha$-Hölder continuity of $T_{a,b}$ with
  $\alpha = -\log a / \log b \in (0, 1)$ in the supercritical regime $b^{-1} < a < 1$.
* `upperBoxDim_unitGraph_takagiTwoParam_le`: covering upper bound
  $\overline{\dim}_{\mathrm{B}}(\mathcal{G} T_{a,b}) \le 2 + \log a / \log b$.
* `le_lowerBoxDim_unitGraph_takagiTwoParam`: second-difference / intermediate-value packing lower
  bound $2 + \log a / \log b \le \underline{\dim}_{\mathrm{B}}(\mathcal{G} T_{a,b})$.
* `lowerBoxDim_unitGraph_takagiTwoParam`, `upperBoxDim_unitGraph_takagiTwoParam`,
  `one_lt_boxDim_formula`, `one_lt_lowerBoxDim_unitGraph_takagiTwoParam`,
  `one_lt_upperBoxDim_unitGraph_takagiTwoParam`,
  `one_lt_assouadDim_unitGraph_takagiTwoParam`: exact supercritical box-counting dimension and
  strict inequality $\dim_{\mathrm{A}}(\mathcal{G} T_{a,b}) > 1$.

## Source correspondence

* `Takagi-Assouad-0314.tex`: Section 1.3 (supercritical
  box-dimension display, lines 288–292).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_01140

noncomputable section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

/-! ### Summability, Continuity, Boundedness, and Hölder Continuity -/

private lemma abs_takagiTwoParam_term_le {a : ℝ} (b n : ℕ) (x : ℝ) :
    |a ^ n * Real.distToInt ((b : ℝ) ^ n * x)| ≤ (1 / 2 : ℝ) * |a| ^ n := by
  rw [abs_mul, abs_pow, abs_of_nonneg (Real.distToInt_nonneg _), mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (Real.distToInt_le_half _) (pow_nonneg (abs_nonneg a) n)

/-- For `|a| < 1`, the defining series of `takagiTwoParam a b x` is summable at every `x : ℝ`. -/
theorem summable_takagiTwoParam_of_abs_lt_one {a : ℝ} {b : ℕ} (ha : |a| < 1) (x : ℝ) :
    Summable fun n : ℕ ↦ a ^ n * Real.distToInt ((b : ℝ) ^ n * x) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left (1 / 2 : ℝ)) fun n ↦ ?_
  simpa only [Real.norm_eq_abs] using abs_takagiTwoParam_term_le b n x

/-- For `|a| < 1`, `takagiTwoParam a b` is continuous on `ℝ` via the Weierstrass M-test. -/
theorem continuous_takagiTwoParam_of_abs_lt_one {a : ℝ} {b : ℕ} (ha : |a| < 1) :
    Continuous (takagiTwoParam a b) := by
  rw [show takagiTwoParam a b = fun x ↦ ∑' n : ℕ, a ^ n * Real.distToInt ((b : ℝ) ^ n * x) from
    funext fun x ↦ by rw [takagiTwoParam_def, takagiClass_def]]
  refine continuous_tsum (u := fun n : ℕ ↦ (1 / 2 : ℝ) * |a| ^ n) ?_
    ((summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left (1 / 2 : ℝ)) ?_
  · intro n
    exact continuous_const.mul (Real.continuous_distToInt.comp (continuous_const.mul continuous_id))
  · intro n x
    simpa only [Real.norm_eq_abs] using abs_takagiTwoParam_term_le b n x

private lemma abs_takagiTwoParam_le {a : ℝ} (b : ℕ) (ha : |a| < 1) (x : ℝ) :
    |takagiTwoParam a b x| ≤ 1 / (2 * (1 - |a|)) := by
  rw [takagiTwoParam_def, takagiClass_def]
  have hsum := summable_takagiTwoParam_of_abs_lt_one (b := b) ha x
  have hsum_abs : Summable fun n : ℕ ↦ |a ^ n * Real.distToInt ((b : ℝ) ^ n * x)| := hsum.abs
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) * |a| ^ n :=
    (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left (1 / 2 : ℝ)
  calc
    |∑' n : ℕ, a ^ n * Real.distToInt ((b : ℝ) ^ n * x)|
      ≤ ∑' n : ℕ, |a ^ n * Real.distToInt ((b : ℝ) ^ n * x)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (f := fun n : ℕ ↦ a ^ n * Real.distToInt ((b : ℝ) ^ n * x))
          (by simpa only [Real.norm_eq_abs] using hsum_abs)
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * |a| ^ n :=
        hsum_abs.tsum_le_tsum (fun n ↦ abs_takagiTwoParam_term_le b n x) hgeom
    _ = (1 / 2 : ℝ) * (1 - |a|)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg a) ha]
    _ = 1 / (2 * (1 - |a|)) := by
        field_simp [(sub_pos.mpr (abs_lt.mp ha).2).ne']

/-- For `|a| < 1`, the unit graph `unitGraph (takagiTwoParam a b)` is bounded in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_unitGraph_takagiTwoParam {a : ℝ} {b : ℕ} (ha : |a| < 1) :
    Bornology.IsBounded (unitGraph (takagiTwoParam a b)) := by
  let M : ℝ := 1 / (2 * (1 - |a|))
  have hsub : unitGraph (takagiTwoParam a b) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (-M) M} := by
    intro p hp
    rw [mem_unitGraph_iff] at hp
    refine ⟨hp.1, abs_le.mp ?_⟩
    rw [hp.2]
    exact abs_takagiTwoParam_le b ha (p 0)
  exact (isBounded_euclideanPair_prod (Metric.isBounded_Icc 0 1)
    (Metric.isBounded_Icc (-M) M)).subset hsub

private lemma takagiTwoParam_nonneg {a : ℝ} {b : ℕ} (ha : 0 ≤ a) (x : ℝ) :
    0 ≤ takagiTwoParam a b x := by
  rw [takagiTwoParam_def, takagiClass_def]
  exact tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg ha n) (Real.distToInt_nonneg _)

/-- In the supercritical regime `b ≥ 2` and `b⁻¹ < a`, the box-counting dimension formula
`2 + Real.log a / Real.log b` is strictly greater than `1`. -/
theorem one_lt_boxDim_formula {a : ℝ} {b : ℕ} (hb : 2 ≤ b) (ha_lo : (b : ℝ)⁻¹ < a) :
    1 < 2 + Real.log a / Real.log (b : ℝ) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hlog_inv_lt : -Real.log (b : ℝ) < Real.log a := by
    simpa [Real.log_inv] using Real.log_lt_log (inv_pos.mpr hb0) ha_lo
  have hdiv : -1 < Real.log a / Real.log (b : ℝ) := by
    rw [lt_div_iff₀ hlogb_pos]
    linarith
  linarith

private lemma supercritical_params {a : ℝ} {b : ℕ} (hb : 2 ≤ b) (ha_lo : (b : ℝ)⁻¹ < a)
    (ha_hi : a < 1) :
    (1 : ℝ) < (b : ℝ) ∧ (0 : ℝ) < a ∧ |a| < 1 ∧ 1 < a * (b : ℝ) ∧
      0 < Real.log (b : ℝ) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  have ha0 : 0 < a := (inv_pos.mpr hb0).trans ha_lo
  have habs : |a| < 1 := by rwa [abs_of_pos ha0]
  have hab : 1 < a * (b : ℝ) := by
    simpa [inv_mul_cancel₀ hb0.ne'] using mul_lt_mul_of_pos_right ha_lo hb0
  exact ⟨hb1, ha0, habs, hab, Real.log_pos hb1⟩

/-- In the supercritical regime `b ≥ 2` and `b⁻¹ < a < 1`, `takagiTwoParam a b` is globally
`α`-Hölder continuous with exponent `α = -Real.log a / Real.log b ∈ (0, 1)`. -/
theorem holder_takagiTwoParam {a : ℝ} {b : ℕ} (hb : 2 ≤ b) (ha_lo : (b : ℝ)⁻¹ < a)
    (ha_hi : a < 1) :
    0 < -Real.log a / Real.log (b : ℝ) ∧ -Real.log a / Real.log (b : ℝ) < 1 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
        |takagiTwoParam a b x - takagiTwoParam a b y| ≤
          C * |x - y| ^ (-Real.log a / Real.log (b : ℝ)) := by
  obtain ⟨hb1, ha0, habs, hab1, hlogb_pos⟩ := supercritical_params hb ha_lo ha_hi
  let α : ℝ := -Real.log a / Real.log (b : ℝ)
  have hloga_neg : Real.log a < 0 := Real.log_neg ha0 ha_hi
  have hα0 : 0 < α := div_pos (neg_pos.mpr hloga_neg) hlogb_pos
  have hα1 : α < 1 := by
    have hneg : α = -(Real.log a / Real.log (b : ℝ)) := by dsimp [α]; ring
    linarith [one_lt_boxDim_formula hb ha_lo, hneg]
  let C : ℝ := a⁻¹ / (a * (b : ℝ) - 1) + a⁻¹ / (2 * (1 - a))
  have hC0 : 0 < C := by
    have h1 : 0 < a⁻¹ / (a * (b : ℝ) - 1) := div_pos (inv_pos.mpr ha0) (sub_pos.mpr hab1)
    have h2 : 0 < a⁻¹ / (2 * (1 - a)) := div_pos (inv_pos.mpr ha0) (by linarith)
    linarith
  refine ⟨hα0, hα1, C, hC0, fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, abs_zero]
    positivity
  have hd0 : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases le_or_gt 1 |x - y| with hd1 | hd1
  · have hTx0 : 0 ≤ takagiTwoParam a b x := takagiTwoParam_nonneg ha0.le x
    have hTy0 : 0 ≤ takagiTwoParam a b y := takagiTwoParam_nonneg ha0.le y
    have hTxM : takagiTwoParam a b x ≤ 1 / (2 * (1 - a)) := by
      have h := abs_takagiTwoParam_le b habs x
      rwa [abs_of_nonneg hTx0, abs_of_pos ha0] at h
    have hTyM : takagiTwoParam a b y ≤ 1 / (2 * (1 - a)) := by
      have h := abs_takagiTwoParam_le b habs y
      rwa [abs_of_nonneg hTy0, abs_of_pos ha0] at h
    have hdiff : |takagiTwoParam a b x - takagiTwoParam a b y| ≤ 1 / (2 * (1 - a)) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h1a : 1 ≤ a⁻¹ := (one_le_inv₀ ha0).mpr ha_hi.le
    have hM_le_C : 1 / (2 * (1 - a)) ≤ C := by
      have h1 : 1 / (2 * (1 - a)) ≤ a⁻¹ / (2 * (1 - a)) :=
        div_le_div_of_nonneg_right h1a (by linarith)
      have hpos : 0 < a⁻¹ / (a * (b : ℝ) - 1) := div_pos (inv_pos.mpr ha0) (sub_pos.mpr hab1)
      linarith
    have h1_le_pow : 1 ≤ |x - y| ^ α := Real.one_le_rpow hd1 hα0.le
    calc
      |takagiTwoParam a b x - takagiTwoParam a b y|
        ≤ 1 / (2 * (1 - a)) := hdiff
      _ ≤ C := hM_le_C
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * |x - y| ^ α := mul_le_mul_of_nonneg_left h1_le_pow hC0.le
  · let d : ℝ := |x - y|
    let N : ℕ := ⌊-Real.log d / Real.log (b : ℝ)⌋₊
    have hlogd_neg : Real.log d < 0 := Real.log_neg hd0 hd1
    have hdiv_nonneg : 0 ≤ -Real.log d / Real.log (b : ℝ) :=
      div_nonneg (neg_pos.mpr hlogd_neg).le hlogb_pos.le
    have hbn_le : (b : ℝ) ^ N * d ≤ 1 := by
      have hN_le : (N : ℝ) ≤ -Real.log d / Real.log (b : ℝ) := Nat.floor_le hdiv_nonneg
      have hmul : (N : ℝ) * Real.log (b : ℝ) ≤ -Real.log d := (le_div_iff₀ hlogb_pos).mp hN_le
      have hexp : Real.exp ((N : ℝ) * Real.log (b : ℝ) + Real.log d) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
      have hpow_eq : (b : ℝ) ^ N * d = Real.exp ((N : ℝ) * Real.log (b : ℝ) + Real.log d) := by
        rw [Real.exp_add, Real.exp_log hd0, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos,
          mul_comm (N : ℝ) (Real.log (b : ℝ))]
      rwa [hpow_eq]
    have haN_le : a ^ N ≤ a⁻¹ * d ^ α := by
      have hlt_N1 : -Real.log d / Real.log (b : ℝ) < (N : ℝ) + 1 :=
        Nat.lt_floor_add_one (-Real.log d / Real.log (b : ℝ))
      have hdiv_lt : -Real.log d / Real.log (b : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hlt_N1
      have hmul_lt : ((N + 1 : ℕ) : ℝ) * Real.log a <
          (-Real.log d / Real.log (b : ℝ)) * Real.log a :=
        mul_lt_mul_of_neg_right hdiv_lt hloga_neg
      have hlog_eq : (-Real.log d / Real.log (b : ℝ)) * Real.log a = α * Real.log d := by
        dsimp [α]
        ring
      have hexp : Real.exp (((N + 1 : ℕ) : ℝ) * Real.log a) < Real.exp (α * Real.log d) :=
        Real.exp_lt_exp.mpr (hmul_lt.trans_eq hlog_eq)
      have haN1_lt : a ^ (N + 1) < d ^ α := by
        rw [mul_comm ((N + 1 : ℕ) : ℝ) (Real.log a), ← Real.rpow_def_of_pos ha0,
          Real.rpow_natCast] at hexp
        rw [mul_comm α (Real.log d), ← Real.rpow_def_of_pos hd0] at hexp
        exact hexp
      have hmul_inv := mul_lt_mul_of_pos_left haN1_lt (inv_pos.mpr ha0)
      have hcancel : a⁻¹ * a ^ (N + 1) = a ^ N := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul]
      exact (hcancel.symm ▸ hmul_inv).le
    have habN_le : (a * (b : ℝ)) ^ N * d ≤ a⁻¹ * d ^ α := by
      calc
        (a * (b : ℝ)) ^ N * d = a ^ N * ((b : ℝ) ^ N * d) := by rw [mul_pow, mul_assoc]
        _ ≤ a ^ N * 1 := mul_le_mul_of_nonneg_left hbn_le (pow_nonneg ha0.le N)
        _ = a ^ N := mul_one _
        _ ≤ a⁻¹ * d ^ α := haN_le
    let f : ℝ → ℕ → ℝ := fun z k ↦ a ^ k * Real.distToInt ((b : ℝ) ^ k * z)
    have hfx : Summable (f x) := summable_takagiTwoParam_of_abs_lt_one (b := b) habs x
    have hfy : Summable (f y) := summable_takagiTwoParam_of_abs_lt_one (b := b) habs y
    have hdiff_eq : takagiTwoParam a b x - takagiTwoParam a b y =
        (∑ k ∈ Finset.range N, (f x k - f y k)) + ∑' k : ℕ, (f x (k + N) - f y (k + N)) := by
      rw [takagiTwoParam_def, takagiClass_def, takagiTwoParam_def, takagiClass_def,
        ← hfx.tsum_sub hfy]
      exact ((hfx.sub hfy).sum_add_tsum_nat_add N).symm
    have hhead : |∑ k ∈ Finset.range N, (f x k - f y k)| ≤ (a⁻¹ / (a * (b : ℝ) - 1)) * d ^ α := by
      have hterm : ∀ k : ℕ, |f x k - f y k| ≤ (a * (b : ℝ)) ^ k * d := fun k ↦ by
        dsimp [f]
        rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ha0.le k)]
        have hlip : |Real.distToInt ((b : ℝ) ^ k * x) - Real.distToInt ((b : ℝ) ^ k * y)| ≤
            (b : ℝ) ^ k * d := by
          have h := Real.lipschitzWith_distToInt.dist_le_mul ((b : ℝ) ^ k * x) ((b : ℝ) ^ k * y)
          have hpow : |(b : ℝ) ^ k| = (b : ℝ) ^ k :=
            abs_of_nonneg (pow_nonneg (Nat.cast_nonneg b) k)
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, hpow] at h
          simpa only [NNReal.coe_one, one_mul] using h
        calc
          a ^ k * |Real.distToInt ((b : ℝ) ^ k * x) - Real.distToInt ((b : ℝ) ^ k * y)|
            ≤ a ^ k * ((b : ℝ) ^ k * d) := mul_le_mul_of_nonneg_left hlip (pow_nonneg ha0.le k)
          _ = (a * (b : ℝ)) ^ k * d := by rw [mul_pow, mul_assoc]
      have hsum_le : |∑ k ∈ Finset.range N, (f x k - f y k)| ≤
          d * ∑ k ∈ Finset.range N, (a * (b : ℝ)) ^ k := by
        calc
          |∑ k ∈ Finset.range N, (f x k - f y k)|
            ≤ ∑ k ∈ Finset.range N, |f x k - f y k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range N, (a * (b : ℝ)) ^ k * d :=
              Finset.sum_le_sum fun k _ ↦ hterm k
          _ = d * ∑ k ∈ Finset.range N, (a * (b : ℝ)) ^ k := by
              rw [← Finset.sum_mul, mul_comm]
      have hgeom : ∑ k ∈ Finset.range N, (a * (b : ℝ)) ^ k =
          ((a * (b : ℝ)) ^ N - 1) / (a * (b : ℝ) - 1) :=
        geom_sum_eq hab1.ne' N
      calc
        |∑ k ∈ Finset.range N, (f x k - f y k)|
          ≤ d * (((a * (b : ℝ)) ^ N - 1) / (a * (b : ℝ) - 1)) := hgeom ▸ hsum_le
        _ ≤ d * ((a * (b : ℝ)) ^ N / (a * (b : ℝ) - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ hd0.le
            exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr hab1).le
        _ = ((a * (b : ℝ)) ^ N * d) / (a * (b : ℝ) - 1) := by ring
        _ ≤ (a⁻¹ * d ^ α) / (a * (b : ℝ) - 1) :=
            div_le_div_of_nonneg_right habN_le (sub_pos.mpr hab1).le
        _ = (a⁻¹ / (a * (b : ℝ) - 1)) * d ^ α := by ring
    have htail : |∑' k : ℕ, (f x (k + N) - f y (k + N))| ≤
        (a⁻¹ / (2 * (1 - a))) * d ^ α := by
      have hterm : ∀ k : ℕ, |f x (k + N) - f y (k + N)| ≤ (a ^ N / 2) * a ^ k := fun k ↦ by
        dsimp [f]
        rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ha0.le (k + N))]
        have hhalf : |Real.distToInt ((b : ℝ) ^ (k + N) * x) -
            Real.distToInt ((b : ℝ) ^ (k + N) * y)| ≤ 1 / 2 := by
          have hx0 := Real.distToInt_nonneg ((b : ℝ) ^ (k + N) * x)
          have hx1 := Real.distToInt_le_half ((b : ℝ) ^ (k + N) * x)
          have hy0 := Real.distToInt_nonneg ((b : ℝ) ^ (k + N) * y)
          have hy1 := Real.distToInt_le_half ((b : ℝ) ^ (k + N) * y)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        calc
          a ^ (k + N) * |Real.distToInt ((b : ℝ) ^ (k + N) * x) -
              Real.distToInt ((b : ℝ) ^ (k + N) * y)|
            ≤ a ^ (k + N) * (1 / 2) := mul_le_mul_of_nonneg_left hhalf (pow_nonneg ha0.le _)
          _ = (a ^ N / 2) * a ^ k := by rw [pow_add]; ring
      have hgeom : Summable fun k : ℕ ↦ (a ^ N / 2) * a ^ k :=
        (summable_geometric_of_lt_one ha0.le ha_hi).mul_left (a ^ N / 2)
      have hsum_abs : Summable fun k : ℕ ↦ |f x (k + N) - f y (k + N)| :=
        Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) hterm hgeom
      calc
        |∑' k : ℕ, (f x (k + N) - f y (k + N))|
          ≤ ∑' k : ℕ, |f x (k + N) - f y (k + N)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
              (f := fun k : ℕ ↦ f x (k + N) - f y (k + N))
              (by simpa only [Real.norm_eq_abs] using hsum_abs)
        _ ≤ ∑' k : ℕ, (a ^ N / 2) * a ^ k := hsum_abs.tsum_le_tsum hterm hgeom
        _ = (a ^ N / 2) * (1 - a)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one ha0.le ha_hi]
        _ = a ^ N / (2 * (1 - a)) := by
            field_simp [(sub_pos.mpr ha_hi).ne']
        _ ≤ (a⁻¹ * d ^ α) / (2 * (1 - a)) :=
            div_le_div_of_nonneg_right haN_le (by linarith)
        _ = (a⁻¹ / (2 * (1 - a))) * d ^ α := by ring
    calc
      |takagiTwoParam a b x - takagiTwoParam a b y|
        = |(∑ k ∈ Finset.range N, (f x k - f y k)) + ∑' k : ℕ, (f x (k + N) - f y (k + N))| := by
            rw [hdiff_eq]
      _ ≤ |∑ k ∈ Finset.range N, (f x k - f y k)| +
            |∑' k : ℕ, (f x (k + N) - f y (k + N))| := abs_add_le _ _
      _ ≤ (a⁻¹ / (a * (b : ℝ) - 1)) * d ^ α + (a⁻¹ / (2 * (1 - a))) * d ^ α :=
            add_le_add hhead htail
      _ = C * d ^ α := by dsimp [C]; ring

/-! ### Upper Box Dimension Upper Bound -/

/-- Upper box-counting dimension upper bound in the supercritical regime `b ≥ 2`, `b⁻¹ < a < 1`:
`upperBoxDim (unitGraph (takagiTwoParam a b)) ≤ ENNReal.ofReal (2 + Real.log a / Real.log b)`. -/
theorem upperBoxDim_unitGraph_takagiTwoParam_le {a : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (ha_lo : (b : ℝ)⁻¹ < a) (ha_hi : a < 1) :
    Metric.upperBoxDim (unitGraph (takagiTwoParam a b)) ≤
      ENNReal.ofReal (2 + Real.log a / Real.log (b : ℝ)) := by
  obtain ⟨_, ha0, habs, _, _⟩ := supercritical_params hb ha_lo ha_hi
  obtain ⟨hα0, hα1, C, hC0, hholder⟩ := holder_takagiTwoParam hb ha_lo ha_hi
  let α : ℝ := -Real.log a / Real.log (b : ℝ)
  let s : ℝ≥0 := Real.toNNReal (2 + Real.log a / Real.log (b : ℝ))
  have hs_real : (s : ℝ) = 2 - α := by
    have hnonneg : 0 ≤ 2 + Real.log a / Real.log (b : ℝ) := by
      linarith [one_lt_boxDim_formula hb ha_lo]
    rw [Real.coe_toNNReal _ hnonneg]
    dsimp [α]
    ring
  have hs_enn : (s : ℝ≥0∞) = ENNReal.ofReal (2 + Real.log a / Real.log (b : ℝ)) :=
    ENNReal.ofReal_coe_nnreal.symm.trans (by simp [s])
  let K : ℝ≥0 := Real.toNNReal (3 * (C * (2 : ℝ) ^ (1 - α) + 1))
  have hK_nonneg : 0 ≤ 3 * (C * (2 : ℝ) ^ (1 - α) + 1) := by positivity
  have hbdd_prod : Bornology.IsBounded (unitGraphProd (takagiTwoParam a b)) := by
    rw [unitGraphProd_def, ← image_euclideanFin2ToProd_funcGraph]
    exact biLipschitzWith_euclideanFin2ToProd.lipschitzWith.isBounded_image
      (by simpa only [unitGraph_def] using isBounded_unitGraph_takagiTwoParam habs)
  have hbox : Metric.HasBoxScaling K s (unitGraphProd (takagiTwoParam a b)) := by
    refine ⟨hbdd_prod, fun ε hε0 hε1 ↦ ?_⟩
    let δ : ℝ≥0 := ε / 2
    have hδ0 : 0 < δ := half_pos hε0
    have hδ_real_pos : (0 : ℝ) < (δ : ℝ) := hδ0
    have h2δ : 2 * δ = ε := by
      dsimp [δ]
      ext
      rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_ofNat]
      ring
    let δr : ℝ := (δ : ℝ)
    let R : ℝ := C * δr ^ α
    have hR0 : 0 < R := mul_pos hC0 (Real.rpow_pos_of_pos hδ_real_pos α)
    let nx : ℕ := ⌊1 / δr⌋₊
    let ny : ℕ := ⌊R / δr⌋₊
    let pts : ℕ × ℕ → ℝ × ℝ := fun p ↦
      ((p.1 : ℝ) * δr,
        takagiTwoParam a b ((p.1 : ℝ) * δr) - R + (2 * (p.2 : ℝ) + 1) * δr)
    let Dfin : Finset (ℝ × ℝ) := ((Finset.range (nx + 1)) ×ˢ (Finset.range (ny + 1))).image pts
    have hcov : Metric.IsCover δ (unitGraphProd (takagiTwoParam a b)) (Dfin : Set (ℝ × ℝ)) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro q hq
      rw [mem_unitGraphProd_iff] at hq
      let i : ℕ := ⌊q.1 / δr⌋₊
      have hi_le : i ≤ nx := Nat.floor_mono (div_le_div_of_nonneg_right hq.1.2 hδ_real_pos.le)
      have hi_mem : i ∈ Finset.range (nx + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)
      have hi_lo : (i : ℝ) * δr ≤ q.1 :=
        (le_div_iff₀ hδ_real_pos).mp (Nat.floor_le (div_nonneg hq.1.1 hδ_real_pos.le))
      have hi_hi : q.1 < ((i : ℝ) + 1) * δr :=
        (div_lt_iff₀ hδ_real_pos).mp (Nat.lt_floor_add_one (q.1 / δr))
      have hx_dist : |q.1 - (i : ℝ) * δr| ≤ δr :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hhold : |takagiTwoParam a b q.1 - takagiTwoParam a b ((i : ℝ) * δr)| ≤ R := by
        calc
          |takagiTwoParam a b q.1 - takagiTwoParam a b ((i : ℝ) * δr)|
            ≤ C * |q.1 - (i : ℝ) * δr| ^ α := hholder q.1 ((i : ℝ) * δr)
          _ ≤ C * δr ^ α := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hx_dist hα0.le) hC0.le
          _ = R := rfl
      have hq2_lo : 0 ≤ q.2 - (takagiTwoParam a b ((i : ℝ) * δr) - R) := by
        rw [hq.2]
        linarith [(abs_le.mp hhold).1]
      have hq2_hi : q.2 - (takagiTwoParam a b ((i : ℝ) * δr) - R) ≤ 2 * R := by
        rw [hq.2]
        linarith [(abs_le.mp hhold).2]
      have h2δ_pos : 0 < 2 * δr := by linarith
      let j : ℕ := ⌊(q.2 - (takagiTwoParam a b ((i : ℝ) * δr) - R)) / (2 * δr)⌋₊
      have hj_le : j ≤ ny := by
        refine Nat.floor_mono ?_
        have hdiv : (q.2 - (takagiTwoParam a b ((i : ℝ) * δr) - R)) / (2 * δr) ≤
            (2 * R) / (2 * δr) := div_le_div_of_nonneg_right hq2_hi h2δ_pos.le
        simpa [show (2 * R) / (2 * δr) = R / δr by field_simp [hδ_real_pos.ne']] using hdiv
      have hj_mem : j ∈ Finset.range (ny + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
      have hj_lo : (2 * (j : ℝ)) * δr ≤ q.2 - (takagiTwoParam a b ((i : ℝ) * δr) - R) := by
        have h1 := (le_div_iff₀ h2δ_pos).mp (Nat.floor_le (div_nonneg hq2_lo h2δ_pos.le))
        linarith
      have hj_hi : q.2 - (takagiTwoParam a b ((i : ℝ) * δr) - R) < (2 * (j : ℝ) + 2) * δr := by
        have h1 := (div_lt_iff₀ h2δ_pos).mp
          (Nat.lt_floor_add_one ((q.2 - (takagiTwoParam a b ((i : ℝ) * δr) - R)) / (2 * δr)))
        linarith
      have hy_dist : |q.2 - (pts (i, j)).2| ≤ δr := by
        dsimp [pts]
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      refine mem_iUnion₂.mpr ⟨pts (i, j), Finset.mem_coe.mpr
        (Finset.mem_image_of_mem pts (Finset.mem_product.mpr ⟨hi_mem, hj_mem⟩)), ?_⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le hx_dist hy_dist
    have hcov_num : Metric.coveringNumber ε (unitGraphProd (takagiTwoParam a b)) ≤
        (((nx + 1) * (ny + 1) : ℕ) : ℕ∞) := by
      have hcard : (Dfin : Set (ℝ × ℝ)).encard ≤ (((nx + 1) * (ny + 1) : ℕ) : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        refine Nat.cast_le.mpr (Finset.card_image_le.trans_eq ?_)
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
      calc
        Metric.coveringNumber ε (unitGraphProd (takagiTwoParam a b))
          = Metric.coveringNumber (2 * δ) (unitGraphProd (takagiTwoParam a b)) := by rw [h2δ]
        _ ≤ Metric.externalCoveringNumber δ (unitGraphProd (takagiTwoParam a b)) :=
            Metric.coveringNumber_two_mul_le_externalCoveringNumber δ _
        _ ≤ (Dfin : Set (ℝ × ℝ)).encard := hcov.externalCoveringNumber_le_encard
        _ ≤ (((nx + 1) * (ny + 1) : ℕ) : ℕ∞) := hcard
    have hε_real_pos : (0 : ℝ) < (ε : ℝ) := hε0
    have hε_inv_ge : (1 : ℝ) ≤ (ε : ℝ)⁻¹ :=
      (one_le_inv₀ hε_real_pos).mpr (by exact_mod_cast hε1)
    have hδr_eq : δr = (ε : ℝ) / 2 := rfl
    have hnx_le : (nx : ℝ) + 1 ≤ 3 * (ε : ℝ)⁻¹ := by
      have hfl : (nx : ℝ) ≤ 1 / δr := Nat.floor_le (by positivity)
      have h1_div : 1 / δr = 2 * (ε : ℝ)⁻¹ := by
        rw [hδr_eq]
        field_simp [hε_real_pos.ne']
      linarith
    have hny_le : (ny : ℝ) + 1 ≤ (C * (2 : ℝ) ^ (1 - α) + 1) * (ε : ℝ)⁻¹ ^ (1 - α) := by
      have hfl : (ny : ℝ) ≤ R / δr := Nat.floor_le (by positivity)
      have hpow_eq : δr ^ α / δr = (2 : ℝ) ^ (1 - α) * (ε : ℝ)⁻¹ ^ (1 - α) := by
        have h1 : δr ^ α / δr = δr ^ (α - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one δr]
          exact (Real.rpow_sub hδ_real_pos α 1).symm
        have h2 : δr ^ (α - 1) = (δr⁻¹) ^ (1 - α) := by
          rw [Real.inv_rpow hδ_real_pos.le, ← Real.rpow_neg hδ_real_pos.le]
          congr 1
          ring
        have h3 : δr⁻¹ = 2 * (ε : ℝ)⁻¹ := by
          rw [hδr_eq]
          field_simp [hε_real_pos.ne']
        rw [h1, h2, h3, Real.mul_rpow zero_le_two (inv_nonneg.mpr hε_real_pos.le)]
      have hR_div : R / δr = C * (2 : ℝ) ^ (1 - α) * (ε : ℝ)⁻¹ ^ (1 - α) := by
        dsimp [R]
        rw [mul_div_assoc, hpow_eq, mul_assoc]
      have h1_le_pow : 1 ≤ (ε : ℝ)⁻¹ ^ (1 - α) := Real.one_le_rpow hε_inv_ge (by linarith)
      linarith
    have hprod_le : (((nx + 1) * (ny + 1) : ℕ) : ℝ≥0) ≤ K * ε⁻¹ ^ (s : ℝ) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ hK_nonneg, hs_real]
      have hmul : ((nx : ℝ) + 1) * ((ny : ℝ) + 1) ≤
          (3 * (ε : ℝ)⁻¹) * ((C * (2 : ℝ) ^ (1 - α) + 1) * (ε : ℝ)⁻¹ ^ (1 - α)) :=
        mul_le_mul hnx_le hny_le (by positivity) (by positivity)
      have hcombine : (3 * (ε : ℝ)⁻¹) * ((C * (2 : ℝ) ^ (1 - α) + 1) * (ε : ℝ)⁻¹ ^ (1 - α)) =
          3 * (C * (2 : ℝ) ^ (1 - α) + 1) * (ε : ℝ)⁻¹ ^ (2 - α) := by
        have hpow : (ε : ℝ)⁻¹ * (ε : ℝ)⁻¹ ^ (1 - α) = (ε : ℝ)⁻¹ ^ (2 - α) := by
          conv_lhs => lhs; rw [← Real.rpow_one ((ε : ℝ)⁻¹)]
          rw [← Real.rpow_add (inv_pos.mpr hε_real_pos)]
          congr 1
          ring
        calc
          (3 * (ε : ℝ)⁻¹) * ((C * (2 : ℝ) ^ (1 - α) + 1) * (ε : ℝ)⁻¹ ^ (1 - α))
            = 3 * (C * (2 : ℝ) ^ (1 - α) + 1) * ((ε : ℝ)⁻¹ * (ε : ℝ)⁻¹ ^ (1 - α)) := by ring
          _ = 3 * (C * (2 : ℝ) ^ (1 - α) + 1) * (ε : ℝ)⁻¹ ^ (2 - α) := by rw [hpow]
      exact hmul.trans_eq hcombine
    calc
      (Metric.coveringNumber ε (unitGraphProd (takagiTwoParam a b)) : ℝ≥0∞)
        ≤ (((nx + 1) * (ny + 1) : ℕ) : ℝ≥0∞) := by simpa using ENat.toENNReal_mono hcov_num
      _ = ↑(((nx + 1) * (ny + 1) : ℕ) : ℝ≥0) := by simp
      _ ≤ ↑(K * ε⁻¹ ^ (s : ℝ)) := ENNReal.coe_le_coe.mpr hprod_le
  calc
    Metric.upperBoxDim (unitGraph (takagiTwoParam a b))
      = Metric.upperBoxDim (unitGraphProd (takagiTwoParam a b)) := by
          rw [unitGraph_def, upperBoxDim_funcGraph_eq_prod, unitGraphProd_def]
    _ ≤ (s : ℝ≥0∞) := Metric.upperBoxDim_le_of_hasBoxScaling hbox
    _ = ENNReal.ofReal (2 + Real.log a / Real.log (b : ℝ)) := hs_enn

/-! ### Lower Box Dimension Lower Bound -/

private lemma second_diff_takagiTwoParam_le {a : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (ha_lo : (b : ℝ)⁻¹ < a) (ha_hi : a < 1) (n j : ℕ) :
    let u : ℝ := (j : ℝ) / (b : ℝ) ^ n
    let v : ℝ := ((j : ℝ) + 1 / (2 * (b : ℝ))) / (b : ℝ) ^ n
    let w : ℝ := ((j : ℝ) + 1 / (b : ℝ)) / (b : ℝ) ^ n
    takagiTwoParam a b u - 2 * takagiTwoParam a b v + takagiTwoParam a b w ≤ -a ^ (n + 1) := by
  intro u v w
  obtain ⟨hb1, ha0, habs, _, _⟩ := supercritical_params hb ha_lo ha_hi
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
  let g : ℕ → ℝ := fun k ↦
    a ^ k * (Real.distToInt ((b : ℝ) ^ k * u) - 2 * Real.distToInt ((b : ℝ) ^ k * v) +
      Real.distToInt ((b : ℝ) ^ k * w))
  have hsu := summable_takagiTwoParam_of_abs_lt_one (b := b) habs u
  have hsv := summable_takagiTwoParam_of_abs_lt_one (b := b) habs v
  have hsw := summable_takagiTwoParam_of_abs_lt_one (b := b) habs w
  have hg_sum : Summable g := by
    have h1 := ((hsu.sub (hsv.mul_left 2)).add hsw)
    refine h1.congr fun k ↦ ?_
    dsimp [g]
    ring
  have htsum_eq : takagiTwoParam a b u - 2 * takagiTwoParam a b v + takagiTwoParam a b w =
      ∑' k : ℕ, g k := by
    rw [takagiTwoParam_def, takagiClass_def, takagiTwoParam_def, takagiClass_def,
      takagiTwoParam_def, takagiClass_def, ← tsum_mul_left, ← hsu.tsum_sub (hsv.mul_left 2),
      ← (hsu.sub (hsv.mul_left 2)).tsum_add hsw]
    refine tsum_congr fun k ↦ ?_
    dsimp [g]
    ring
  have hsplit : ∑' k : ℕ, g k =
      ((∑ k ∈ Finset.range n, g k) + g n + g (n + 1)) + ∑' m : ℕ, g (m + (n + 2)) := by
    rw [← hg_sum.sum_add_tsum_nat_add (n + 2), Finset.sum_range_succ, Finset.sum_range_succ]
  have hhead_zero : ∑ k ∈ Finset.range n, g k = 0 := by
    have hsum_eq : ∑ k ∈ Finset.range n, g k =
        partialSum (fun k ↦ a ^ k) b n u - 2 * partialSum (fun k ↦ a ^ k) b n v +
          partialSum (fun k ↦ a ^ k) b n w := by
      simp only [partialSum_def, g, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum_eq]
    obtain ⟨α, β, haff⟩ := partialSum_affine_on_halfGrid (fun k ↦ a ^ k) hb n (2 * (j : ℤ) + 1)
    have hlo_eq : (((2 * (j : ℤ) + 1 : ℤ) : ℝ) - 1) / (2 * (b : ℝ) ^ n) = u := by
      dsimp [u]
      push_cast
      field_simp [hbn_pos.ne']
      ring
    have hhi_eq : ((2 * (j : ℤ) + 1 : ℤ) : ℝ) / (2 * (b : ℝ) ^ n) =
        ((j : ℝ) + 1 / 2) / (b : ℝ) ^ n := by
      push_cast
      field_simp [hbn_pos.ne']
    have hu_mem : u ∈ Icc ((((2 * (j : ℤ) + 1 : ℤ) : ℝ) - 1) / (2 * (b : ℝ) ^ n))
        (((2 * (j : ℤ) + 1 : ℤ) : ℝ) / (2 * (b : ℝ) ^ n)) := by
      rw [hlo_eq, hhi_eq]
      exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hbn_pos.le⟩
    have hv_mem : v ∈ Icc ((((2 * (j : ℤ) + 1 : ℤ) : ℝ) - 1) / (2 * (b : ℝ) ^ n))
        (((2 * (j : ℤ) + 1 : ℤ) : ℝ) / (2 * (b : ℝ) ^ n)) := by
      rw [hlo_eq, hhi_eq]
      have hle1 : (j : ℝ) ≤ (j : ℝ) + 1 / (2 * (b : ℝ)) := le_add_of_nonneg_right (by positivity)
      have hle2 : (j : ℝ) + 1 / (2 * (b : ℝ)) ≤ (j : ℝ) + 1 / 2 := by
        have : 1 / (2 * (b : ℝ)) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        linarith
      exact ⟨div_le_div_of_nonneg_right hle1 hbn_pos.le,
        div_le_div_of_nonneg_right hle2 hbn_pos.le⟩
    have hw_mem : w ∈ Icc ((((2 * (j : ℤ) + 1 : ℤ) : ℝ) - 1) / (2 * (b : ℝ) ^ n))
        (((2 * (j : ℤ) + 1 : ℤ) : ℝ) / (2 * (b : ℝ) ^ n)) := by
      rw [hlo_eq, hhi_eq]
      have hle1 : (j : ℝ) ≤ (j : ℝ) + 1 / (b : ℝ) := le_add_of_nonneg_right (by positivity)
      have hle2 : (j : ℝ) + 1 / (b : ℝ) ≤ (j : ℝ) + 1 / 2 := by
        have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have : 1 / (b : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb2
        linarith
      exact ⟨div_le_div_of_nonneg_right hle1 hbn_pos.le,
        div_le_div_of_nonneg_right hle2 hbn_pos.le⟩
    rw [haff u hu_mem, haff v hv_mem, haff w hw_mem]
    have huvw : u - 2 * v + w = 0 := by
      dsimp [u, v, w]
      field_simp [hbn_pos.ne', hb_pos.ne']
      ring
    calc
      (α * u + β) - 2 * (α * v + β) + (α * w + β) = α * (u - 2 * v + w) := by ring
      _ = 0 := by rw [huvw, mul_zero]
  have hn_zero : g n = 0 := by
    have hbu : (b : ℝ) ^ n * u = ((j : ℤ) : ℝ) := by
      dsimp [u]; push_cast; field_simp [hbn_pos.ne']
    have hbv : (b : ℝ) ^ n * v = 1 / (2 * (b : ℝ)) + ((j : ℤ) : ℝ) := by
      dsimp [v]; push_cast; field_simp [hbn_pos.ne', hb_pos.ne']; ring
    have hbw : (b : ℝ) ^ n * w = 1 / (b : ℝ) + ((j : ℤ) : ℝ) := by
      dsimp [w]; push_cast; field_simp [hbn_pos.ne', hb_pos.ne']; ring
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hdu : Real.distToInt ((b : ℝ) ^ n * u) = 0 := by
      rw [hbu, Real.distToInt_intCast]
    have hdv : Real.distToInt ((b : ℝ) ^ n * v) = 1 / (2 * (b : ℝ)) := by
      rw [hbv, Real.distToInt_add_intCast, Real.distToInt_eq_of_mem_Icc_zero_half]
      exact ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)⟩
    have hdw : Real.distToInt ((b : ℝ) ^ n * w) = 1 / (b : ℝ) := by
      rw [hbw, Real.distToInt_add_intCast, Real.distToInt_eq_of_mem_Icc_zero_half]
      exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hb2⟩
    dsimp [g]
    rw [hdu, hdv, hdw]
    have hcalc : (0 : ℝ) - 2 * (1 / (2 * (b : ℝ))) + 1 / (b : ℝ) = 0 := by
      field_simp [hb_pos.ne']; ring
    rw [hcalc, mul_zero]
  have hn1_eq : g (n + 1) = -a ^ (n + 1) := by
    have hbu : (b : ℝ) ^ (n + 1) * u = (((b * j : ℕ) : ℤ) : ℝ) := by
      dsimp [u]; push_cast; rw [pow_succ]; field_simp [hbn_pos.ne']
    have hbv : (b : ℝ) ^ (n + 1) * v = 1 / 2 + (((b * j : ℕ) : ℤ) : ℝ) := by
      dsimp [v]; push_cast; rw [pow_succ]; field_simp [hbn_pos.ne', hb_pos.ne']; ring
    have hbw : (b : ℝ) ^ (n + 1) * w = (((b * j + 1 : ℕ) : ℤ) : ℝ) := by
      dsimp [w]; push_cast; rw [pow_succ]; field_simp [hbn_pos.ne', hb_pos.ne']
    dsimp [g]
    rw [hbu, Real.distToInt_intCast, hbv, Real.distToInt_add_intCast, Real.distToInt_half, hbw,
      Real.distToInt_intCast]
    ring
  have htail_nonpos : ∑' m : ℕ, g (m + (n + 2)) ≤ 0 := by
    have hterm_nonpos : ∀ m : ℕ, g (m + (n + 2)) ≤ 0 := fun m ↦ by
      have hpow_split : (b : ℝ) ^ (m + (n + 2)) = (b : ℝ) ^ (m + 2) * (b : ℝ) ^ n := by
        rw [← pow_add]; congr 1; omega
      have hbu : (b : ℝ) ^ (m + (n + 2)) * u = (((b ^ (m + 2) * j : ℕ) : ℤ) : ℝ) := by
        dsimp [u]; push_cast; rw [hpow_split]; field_simp [hbn_pos.ne']
      have hbw : (b : ℝ) ^ (m + (n + 2)) * w =
          (((b ^ (m + 2) * j + b ^ (m + 1) : ℕ) : ℤ) : ℝ) := by
        dsimp [w]; push_cast; rw [hpow_split]; field_simp [hbn_pos.ne', hb_pos.ne']
        rw [pow_succ (b : ℝ) (m + 1)]; ring
      dsimp [g]
      rw [hbu, Real.distToInt_intCast, hbw, Real.distToInt_intCast]
      have hprod : 0 ≤ a ^ (m + (n + 2)) * Real.distToInt ((b : ℝ) ^ (m + (n + 2)) * v) :=
        mul_nonneg (pow_nonneg ha0.le _) (Real.distToInt_nonneg _)
      linarith
    have hneg : 0 ≤ ∑' m : ℕ, -g (m + (n + 2)) :=
      tsum_nonneg fun m ↦ neg_nonneg.mpr (hterm_nonpos m)
    rw [tsum_neg] at hneg
    linarith
  rw [htsum_eq, hsplit, hhead_zero, hn_zero, hn1_eq]
  linarith

private def supercritK (a : ℝ) (b n : ℕ) : ℕ :=
  ⌊(1 / 2 : ℝ) * a * (a * (b : ℝ)) ^ n⌋₊

private lemma exists_separated_points_unitGraphProd {a : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (ha_lo : (b : ℝ)⁻¹ < a) (ha_hi : a < 1) (n : ℕ) :
    ((b ^ n * supercritK a b n : ℕ) : ℕ∞) ≤
      Metric.packingNumber (Real.toNNReal ((1 / 3 : ℝ) * (b : ℝ) ^ (-(n : ℤ))))
        (unitGraphProd (takagiTwoParam a b)) := by
  obtain ⟨hb1, ha0, habs, _, _⟩ := supercritical_params hb ha_lo ha_hi
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
  have hT_cont : Continuous (takagiTwoParam a b) := continuous_takagiTwoParam_of_abs_lt_one habs
  have hinterval_jump : ∀ j : ℕ,
      ∃ y₁ ∈ Icc ((j : ℝ) / (b : ℝ) ^ n) (((j : ℝ) + 1 / 2) / (b : ℝ) ^ n),
      ∃ y₂ ∈ Icc ((j : ℝ) / (b : ℝ) ^ n) (((j : ℝ) + 1 / 2) / (b : ℝ) ^ n),
        a ^ (n + 1) / 2 ≤ takagiTwoParam a b y₂ - takagiTwoParam a b y₁ := by
    intro j
    let u : ℝ := (j : ℝ) / (b : ℝ) ^ n
    let v : ℝ := ((j : ℝ) + 1 / (2 * (b : ℝ))) / (b : ℝ) ^ n
    let w : ℝ := ((j : ℝ) + 1 / (b : ℝ)) / (b : ℝ) ^ n
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hu_mem : u ∈ Icc ((j : ℝ) / (b : ℝ) ^ n) (((j : ℝ) + 1 / 2) / (b : ℝ) ^ n) :=
      ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hbn_pos.le⟩
    have hv_mem : v ∈ Icc ((j : ℝ) / (b : ℝ) ^ n) (((j : ℝ) + 1 / 2) / (b : ℝ) ^ n) := by
      have h1 : (j : ℝ) ≤ (j : ℝ) + 1 / (2 * (b : ℝ)) := le_add_of_nonneg_right (by positivity)
      have h2 : (j : ℝ) + 1 / (2 * (b : ℝ)) ≤ (j : ℝ) + 1 / 2 := by
        have : 1 / (2 * (b : ℝ)) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        linarith
      exact ⟨div_le_div_of_nonneg_right h1 hbn_pos.le, div_le_div_of_nonneg_right h2 hbn_pos.le⟩
    have hw_mem : w ∈ Icc ((j : ℝ) / (b : ℝ) ^ n) (((j : ℝ) + 1 / 2) / (b : ℝ) ^ n) := by
      have h1 : (j : ℝ) ≤ (j : ℝ) + 1 / (b : ℝ) := le_add_of_nonneg_right (by positivity)
      have h2 : (j : ℝ) + 1 / (b : ℝ) ≤ (j : ℝ) + 1 / 2 := by
        have : 1 / (b : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb2
        linarith
      exact ⟨div_le_div_of_nonneg_right h1 hbn_pos.le, div_le_div_of_nonneg_right h2 hbn_pos.le⟩
    have h2diff := second_diff_takagiTwoParam_le hb ha_lo ha_hi n j
    dsimp only at h2diff
    have hsum_ge : a ^ (n + 1) ≤
        (takagiTwoParam a b v - takagiTwoParam a b u) +
          (takagiTwoParam a b v - takagiTwoParam a b w) := by linarith
    rcases le_or_gt (a ^ (n + 1) / 2) (takagiTwoParam a b v - takagiTwoParam a b u) with h1 | h1
    · exact ⟨u, hu_mem, v, hv_mem, h1⟩
    · exact ⟨w, hw_mem, v, hv_mem, by linarith⟩
  have hpoint_exists : ∀ (j : Fin (b ^ n)) (m : Fin (supercritK a b n)),
      ∃ x ∈ Icc ((j.1 : ℝ) / (b : ℝ) ^ n) (((j.1 : ℝ) + 1 / 2) / (b : ℝ) ^ n),
        takagiTwoParam a b x =
          takagiTwoParam a b (hinterval_jump j.1).choose +
            (m.1 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) := by
    intro j m
    let y₁' := (hinterval_jump j.1).choose
    let y₂' := (hinterval_jump j.1).choose_spec.2.choose
    have hy₁'_mem : y₁' ∈ Icc ((j.1 : ℝ) / (b : ℝ) ^ n) (((j.1 : ℝ) + 1 / 2) / (b : ℝ) ^ n) :=
      (hinterval_jump j.1).choose_spec.1
    have hy₂'_mem : y₂' ∈ Icc ((j.1 : ℝ) / (b : ℝ) ^ n) (((j.1 : ℝ) + 1 / 2) / (b : ℝ) ^ n) :=
      (hinterval_jump j.1).choose_spec.2.choose_spec.1
    have hj_jump' : a ^ (n + 1) / 2 ≤ takagiTwoParam a b y₂' - takagiTwoParam a b y₁' :=
      (hinterval_jump j.1).choose_spec.2.choose_spec.2
    let z : ℝ := takagiTwoParam a b y₁' + (m.1 : ℝ) * (b : ℝ) ^ (-(n : ℤ))
    have hm_le : (m.1 : ℝ) ≤ (supercritK a b n : ℝ) := by exact_mod_cast m.isLt.le
    have hK_le : (supercritK a b n : ℝ) ≤ (1 / 2 : ℝ) * a * (a * (b : ℝ)) ^ n :=
      Nat.floor_le (by positivity)
    have hzm_le : (m.1 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) ≤ a ^ (n + 1) / 2 := by
      calc
        (m.1 : ℝ) * (b : ℝ) ^ (-(n : ℤ))
          ≤ (supercritK a b n : ℝ) * (b : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_right hm_le (zpow_nonneg hb_pos.le _)
        _ ≤ ((1 / 2 : ℝ) * a * (a * (b : ℝ)) ^ n) * (b : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_right hK_le (zpow_nonneg hb_pos.le _)
        _ = a ^ (n + 1) / 2 := by
            rw [zpow_neg, zpow_natCast, mul_pow, pow_succ']
            field_simp [hbn_pos.ne']
    have hz_mem : z ∈ Icc (takagiTwoParam a b y₁') (takagiTwoParam a b y₂') :=
      ⟨by linarith [show 0 ≤ (m.1 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) by positivity], by linarith⟩
    rcases le_total y₁' y₂' with hy12 | hy21
    · obtain ⟨x, hx_mem, hTx⟩ := intermediate_value_Icc hy12 hT_cont.continuousOn hz_mem
      exact ⟨x, ⟨hy₁'_mem.1.trans hx_mem.1, hx_mem.2.trans hy₂'_mem.2⟩, hTx⟩
    · obtain ⟨x, hx_mem, hTx⟩ := intermediate_value_Icc' hy21 hT_cont.continuousOn hz_mem
      exact ⟨x, ⟨hy₂'_mem.1.trans hx_mem.1, hx_mem.2.trans hy₁'_mem.2⟩, hTx⟩
  classical
  let xpt : Fin (b ^ n) → Fin (supercritK a b n) → ℝ :=
    fun j m ↦ (hpoint_exists j m).choose
  let pts : Fin (b ^ n) × Fin (supercritK a b n) → ℝ × ℝ :=
    fun p ↦ (xpt p.1 p.2, takagiTwoParam a b (xpt p.1 p.2))
  let S : Set (ℝ × ℝ) := Set.range pts
  have hS_sub : S ⊆ unitGraphProd (takagiTwoParam a b) := by
    rintro _ ⟨⟨j, m⟩, rfl⟩
    have hx_mem := (hpoint_exists j m).choose_spec.1
    rw [mem_unitGraphProd_iff]
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · exact le_trans (div_nonneg (Nat.cast_nonneg _) hbn_pos.le) hx_mem.1
    · have hj_le : (j.1 : ℝ) + 1 / 2 ≤ (b : ℝ) ^ n := by
        have hj1 : (j.1 : ℝ) + 1 ≤ (b : ℝ) ^ n := by exact_mod_cast j.isLt
        linarith
      exact hx_mem.2.trans ((div_le_one hbn_pos).mpr hj_le)
  have hpts_sep : ∀ p₁ p₂ : Fin (b ^ n) × Fin (supercritK a b n), p₁ ≠ p₂ →
      (1 / 3 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) < dist (pts p₁) (pts p₂) := by
    rintro ⟨j₁, m₁⟩ ⟨j₂, m₂⟩ hpne
    have hbn_inv_pos : 0 < (b : ℝ) ^ (-(n : ℤ)) := zpow_pos hb_pos _
    by_cases hj : j₁ = j₂
    · subst hj
      have hm : m₁ ≠ m₂ := fun h ↦ hpne (by simp [h])
      have hTx₁ := (hpoint_exists j₁ m₁).choose_spec.2
      have hTx₂ := (hpoint_exists j₁ m₂).choose_spec.2
      have hm_diff : (1 : ℝ) ≤ |(m₁.1 : ℝ) - (m₂.1 : ℝ)| := by
        have hne : m₁.1 ≠ m₂.1 := Fin.val_ne_of_ne hm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (m₁.1 : ℝ) + 1 ≤ (m₂.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have hle : (m₂.1 : ℝ) + 1 ≤ (m₁.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hy_dist : (b : ℝ) ^ (-(n : ℤ)) ≤
          dist (takagiTwoParam a b (xpt j₁ m₁)) (takagiTwoParam a b (xpt j₁ m₂)) := by
        rw [Real.dist_eq, hTx₁, hTx₂]
        have hsub : takagiTwoParam a b (hinterval_jump j₁.1).choose +
              (m₁.1 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) -
            (takagiTwoParam a b (hinterval_jump j₁.1).choose +
              (m₂.1 : ℝ) * (b : ℝ) ^ (-(n : ℤ))) =
            ((m₁.1 : ℝ) - (m₂.1 : ℝ)) * (b : ℝ) ^ (-(n : ℤ)) := by ring
        rw [hsub, abs_mul, abs_of_pos hbn_inv_pos]
        simpa using mul_le_mul_of_nonneg_right hm_diff hbn_inv_pos.le
      have hlt : (1 / 3 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) < (b : ℝ) ^ (-(n : ℤ)) := by linarith
      exact hlt.trans_le (hy_dist.trans (by rw [Prod.dist_eq]; exact le_max_right _ _))
    · have hj_val : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hj
      have hx₁ := (hpoint_exists j₁ m₁).choose_spec.1
      have hx₂ := (hpoint_exists j₂ m₂).choose_spec.1
      have hx_dist : (1 / 2 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) ≤ dist (xpt j₁ m₁) (xpt j₂ m₂) := by
        rcases lt_or_gt_of_ne hj_val with hlt | hgt
        · have hle : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
          have hgap : (1 / 2 : ℝ) / (b : ℝ) ^ n ≤ xpt j₂ m₂ - xpt j₁ m₁ := by
            have h1 : xpt j₁ m₁ ≤ ((j₁.1 : ℝ) + 1 / 2) / (b : ℝ) ^ n := hx₁.2
            have h2 : ((j₁.1 : ℝ) + 1) / (b : ℝ) ^ n ≤ xpt j₂ m₂ :=
              le_trans (div_le_div_of_nonneg_right hle hbn_pos.le) hx₂.1
            have h3 : ((j₁.1 : ℝ) + 1) / (b : ℝ) ^ n - ((j₁.1 : ℝ) + 1 / 2) / (b : ℝ) ^ n =
                (1 / 2 : ℝ) / (b : ℝ) ^ n := by ring
            linarith
          have hgap' : (1 / 2 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) ≤ xpt j₂ m₂ - xpt j₁ m₁ := by
            simpa [zpow_neg, zpow_natCast, div_eq_mul_inv] using hgap
          rw [Real.dist_eq, abs_sub_comm]
          exact hgap'.trans (le_abs_self _)
        · have hle : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
          have hgap : (1 / 2 : ℝ) / (b : ℝ) ^ n ≤ xpt j₁ m₁ - xpt j₂ m₂ := by
            have h1 : xpt j₂ m₂ ≤ ((j₂.1 : ℝ) + 1 / 2) / (b : ℝ) ^ n := hx₂.2
            have h2 : ((j₂.1 : ℝ) + 1) / (b : ℝ) ^ n ≤ xpt j₁ m₁ :=
              le_trans (div_le_div_of_nonneg_right hle hbn_pos.le) hx₁.1
            have h3 : ((j₂.1 : ℝ) + 1) / (b : ℝ) ^ n - ((j₂.1 : ℝ) + 1 / 2) / (b : ℝ) ^ n =
                (1 / 2 : ℝ) / (b : ℝ) ^ n := by ring
            linarith
          have hgap' : (1 / 2 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) ≤ xpt j₁ m₁ - xpt j₂ m₂ := by
            simpa [zpow_neg, zpow_natCast, div_eq_mul_inv] using hgap
          rw [Real.dist_eq]
          exact hgap'.trans (le_abs_self _)
      have hlt : (1 / 3 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) < (1 / 2 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) := by
        linarith
      exact hlt.trans_le (hx_dist.trans (by rw [Prod.dist_eq]; exact le_max_left _ _))
  have hpts_inj : Function.Injective pts := fun p₁ p₂ h ↦ by
    by_contra hpne
    have hlt := hpts_sep p₁ p₂ hpne
    rw [h, dist_self] at hlt
    linarith [show (0 : ℝ) < (1 / 3 : ℝ) * (b : ℝ) ^ (-(n : ℤ)) by positivity]
  have hS_sep : Metric.IsSeparated (Real.toNNReal ((1 / 3 : ℝ) * (b : ℝ) ^ (-(n : ℤ)))) S := by
    rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg pts h)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (hpts_sep p₁ p₂ hpne)
  have hS_card : S.encard = ((b ^ n * supercritK a b n : ℕ) : ℕ∞) := by
    have h1 : S = pts '' (Finset.univ : Finset (Fin (b ^ n) × Fin (supercritK a b n))) := by
      rw [Finset.coe_univ, image_univ]
    rw [h1, hpts_inj.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact hS_card ▸ hS_sep.encard_le_packingNumber hS_sub

private lemma packingNumber_anti {X : Type*} [PseudoEMetricSpace X] {A : Set X} {ε δ : ℝ≥0}
    (h : ε ≤ δ) : Metric.packingNumber δ A ≤ Metric.packingNumber ε A :=
  iSup₂_le fun C hCA ↦ iSup_le fun hC_sep ↦
    Metric.IsSeparated.encard_le_packingNumber (C := C) hCA
      (hC_sep.anti (ENNReal.coe_le_coe.mpr h))

/-- Lower box-counting dimension lower bound in the supercritical regime `b ≥ 2`, `b⁻¹ < a < 1`:
`ENNReal.ofReal (2 + Real.log a / Real.log b) ≤ lowerBoxDim (unitGraph (takagiTwoParam a b))`. -/
theorem le_lowerBoxDim_unitGraph_takagiTwoParam {a : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (ha_lo : (b : ℝ)⁻¹ < a) (ha_hi : a < 1) :
    ENNReal.ofReal (2 + Real.log a / Real.log (b : ℝ)) ≤
      Metric.lowerBoxDim (unitGraph (takagiTwoParam a b)) := by
  obtain ⟨hb1, ha0, _, hab1, hlogb_pos⟩ := supercritical_params hb ha_lo ha_hi
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  let N : ℝ → ℕ := fun ρ ↦
    b ^ ⌊-Real.log ρ / Real.log (b : ℝ)⌋₊ * supercritK a b ⌊-Real.log ρ / Real.log (b : ℝ)⌋₊
  have hK_mono : Monotone (supercritK a b) := fun m n hmn ↦ by
    refine Nat.floor_mono ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hab1.le hmn) (by positivity)
  have hN_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → N ρ₂ ≤ N ρ₁ := by
    intro ρ₁ ρ₂ hρ₁ hρ₁₂ _
    have hlog_le : -Real.log ρ₂ / Real.log (b : ℝ) ≤ -Real.log ρ₁ / Real.log (b : ℝ) :=
      div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hρ₁ hρ₁₂)) hlogb_pos.le
    have hn_le : ⌊-Real.log ρ₂ / Real.log (b : ℝ)⌋₊ ≤ ⌊-Real.log ρ₁ / Real.log (b : ℝ)⌋₊ :=
      Nat.floor_mono hlog_le
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hn_le) (hK_mono hn_le)
  have hN_hi : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (N ρ : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal ((1 / 3 : ℝ) * ρ))
        (unitGraphProd (takagiTwoParam a b)) := by
    intro ρ hρ
    let n : ℕ := ⌊-Real.log ρ / Real.log (b : ℝ)⌋₊
    have hlog_ρ_neg : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
    have hdiv_nn : 0 ≤ -Real.log ρ / Real.log (b : ℝ) :=
      div_nonneg (neg_pos.mpr hlog_ρ_neg).le hlogb_pos.le
    have hρ_le_bn : ρ ≤ (b : ℝ) ^ (-(n : ℤ)) := by
      have hfl : (n : ℝ) ≤ -Real.log ρ / Real.log (b : ℝ) := Nat.floor_le hdiv_nn
      have hmul : Real.log ρ ≤ -(n : ℝ) * Real.log (b : ℝ) := by
        have := (le_div_iff₀ hlogb_pos).mp hfl
        linarith
      have hlog_zpow : Real.log ((b : ℝ) ^ (-(n : ℤ))) = -(n : ℝ) * Real.log (b : ℝ) := by
        rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul]
      rw [← Real.exp_log hρ.1, ← Real.exp_log (zpow_pos hb_pos _), hlog_zpow]
      exact Real.exp_le_exp.mpr hmul
    have hrad_le : Real.toNNReal ((1 / 3 : ℝ) * ρ) ≤
        Real.toNNReal ((1 / 3 : ℝ) * (b : ℝ) ^ (-(n : ℤ))) :=
      Real.toNNReal_mono (mul_le_mul_of_nonneg_left hρ_le_bn (by norm_num))
    have hsep := exists_separated_points_unitGraphProd hb ha_lo ha_hi n
    exact hsep.trans (packingNumber_anti hrad_le)
  have hlim_le :
      liminf (fun n : ℕ ↦ ENNReal.ofReal (Real.log (N ((b : ℝ)⁻¹ ^ n) : ℝ) /
          ((n : ℝ) * (-Real.log (b : ℝ)⁻¹)))) atTop ≤
        Metric.lowerBoxDim (unitGraphProd (takagiTwoParam a b)) := by
    rw [← Metric.liminf_log_div_neg_log_eq_liminf_pow (inv_pos.mpr hb_pos)
      (inv_lt_one_of_one_lt₀ hb1) hN_anti]
    exact Metric.liminf_log_div_neg_log_le_lowerBoxDim (by norm_num : (0 : ℝ) < 1 / 3) zero_lt_one
      hN_hi
  have hterm_tendsto :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log ((1 / 4 : ℝ) * a) /
          ((n : ℝ) * Real.log (b : ℝ)) + (2 + Real.log a / Real.log (b : ℝ))))
        atTop (𝓝 (ENNReal.ofReal (2 + Real.log a / Real.log (b : ℝ)))) := by
    have hdiv_tendsto :
        Tendsto (fun n : ℕ ↦ Real.log ((1 / 4 : ℝ) * a) / ((n : ℝ) * Real.log (b : ℝ)))
          atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_mul_const hlogb_pos tendsto_natCast_atTop_atTop)
    have hadd_tendsto :
        Tendsto (fun n : ℕ ↦ Real.log ((1 / 4 : ℝ) * a) / ((n : ℝ) * Real.log (b : ℝ)) +
            (2 + Real.log a / Real.log (b : ℝ)))
          atTop (𝓝 (2 + Real.log a / Real.log (b : ℝ))) := by
      simpa only [zero_add] using hdiv_tendsto.add tendsto_const_nhds
    exact (ENNReal.continuous_ofReal.tendsto _).comp hadd_tendsto
  have hev_le : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.log ((1 / 4 : ℝ) * a) / ((n : ℝ) * Real.log (b : ℝ)) +
        (2 + Real.log a / Real.log (b : ℝ))) ≤
      ENNReal.ofReal (Real.log (N ((b : ℝ)⁻¹ ^ n) : ℝ) / ((n : ℝ) * (-Real.log (b : ℝ)⁻¹))) := by
    have hpow_top : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * a * (a * (b : ℝ)) ^ n) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop_atTop_of_one_lt hab1)
    have hev_ge2 := (tendsto_atTop.mp hpow_top 2).and (eventually_ge_atTop 1)
    filter_upwards [hev_ge2] with n ⟨hn2, hn1⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_log : ⌊-Real.log ((b : ℝ)⁻¹ ^ n) / Real.log (b : ℝ)⌋₊ = n := by
      rw [Real.log_pow, Real.log_inv]
      have heq : -((n : ℝ) * -Real.log (b : ℝ)) / Real.log (b : ℝ) = (n : ℝ) := by
        field_simp [hlogb_pos.ne']
      rw [heq, Nat.floor_natCast]
    have hN_eq : (N ((b : ℝ)⁻¹ ^ n) : ℝ) = (b : ℝ) ^ n * (supercritK a b n : ℝ) := by
      dsimp [N]
      rw [hn_log]
      push_cast
      rfl
    have hK_ge : (1 / 4 : ℝ) * a * (a * (b : ℝ)) ^ n ≤ (supercritK a b n : ℝ) := by
      have hlt : (1 / 2 : ℝ) * a * (a * (b : ℝ)) ^ n - 1 < (supercritK a b n : ℝ) := by
        have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * a * (a * (b : ℝ)) ^ n)
        dsimp [supercritK]
        linarith
      linarith
    have hN_ge : ((1 / 4 : ℝ) * a) * (a * (b : ℝ) ^ 2) ^ n ≤ (N ((b : ℝ)⁻¹ ^ n) : ℝ) := by
      rw [hN_eq]
      calc
        ((1 / 4 : ℝ) * a) * (a * (b : ℝ) ^ 2) ^ n
          = (b : ℝ) ^ n * ((1 / 4 : ℝ) * a * (a * (b : ℝ)) ^ n) := by
              rw [mul_pow, mul_pow]
              ring
        _ ≤ (b : ℝ) ^ n * (supercritK a b n : ℝ) :=
            mul_le_mul_of_nonneg_left hK_ge (pow_nonneg hb_pos.le n)
    have hab2_pos : 0 < a * (b : ℝ) ^ 2 := by positivity
    have hlhs_pos : 0 < ((1 / 4 : ℝ) * a) * (a * (b : ℝ) ^ 2) ^ n := by positivity
    have hlog_ge : Real.log ((1 / 4 : ℝ) * a) + (n : ℝ) * (Real.log a + 2 * Real.log (b : ℝ)) ≤
        Real.log (N ((b : ℝ)⁻¹ ^ n) : ℝ) := by
      have h1 := Real.log_le_log hlhs_pos hN_ge
      have h2 : Real.log (((1 / 4 : ℝ) * a) * (a * (b : ℝ) ^ 2) ^ n) =
          Real.log ((1 / 4 : ℝ) * a) + (n : ℝ) * (Real.log a + 2 * Real.log (b : ℝ)) := by
        rw [Real.log_mul (by positivity) (pow_pos hab2_pos n).ne', Real.log_pow,
          Real.log_mul ha0.ne' (pow_pos hb_pos 2).ne', Real.log_pow]
        push_cast
        ring
      rwa [← h2]
    have hneg_log_inv : -Real.log (b : ℝ)⁻¹ = Real.log (b : ℝ) := by rw [Real.log_inv, neg_neg]
    rw [hneg_log_inv]
    have hdiv_ge := div_le_div_of_nonneg_right hlog_ge (mul_pos hn_pos hlogb_pos).le
    have hrhs_eq : (Real.log ((1 / 4 : ℝ) * a) + (n : ℝ) * (Real.log a + 2 * Real.log (b : ℝ))) /
        ((n : ℝ) * Real.log (b : ℝ)) =
        Real.log ((1 / 4 : ℝ) * a) / ((n : ℝ) * Real.log (b : ℝ)) +
          (2 + Real.log a / Real.log (b : ℝ)) := by
      field_simp [hn_pos.ne', hlogb_pos.ne']
      ring
    rwa [hrhs_eq] at hdiv_ge
  have hbox_prod : ENNReal.ofReal (2 + Real.log a / Real.log (b : ℝ)) ≤
      Metric.lowerBoxDim (unitGraphProd (takagiTwoParam a b)) := by
    calc
      ENNReal.ofReal (2 + Real.log a / Real.log (b : ℝ))
        = liminf (fun n : ℕ ↦ ENNReal.ofReal (Real.log ((1 / 4 : ℝ) * a) /
            ((n : ℝ) * Real.log (b : ℝ)) + (2 + Real.log a / Real.log (b : ℝ)))) atTop :=
          hterm_tendsto.liminf_eq.symm
      _ ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (Real.log (N ((b : ℝ)⁻¹ ^ n) : ℝ) /
            ((n : ℝ) * (-Real.log (b : ℝ)⁻¹)))) atTop :=
          liminf_le_liminf hev_le
      _ ≤ Metric.lowerBoxDim (unitGraphProd (takagiTwoParam a b)) := hlim_le
  rwa [unitGraphProd_def, ← lowerBoxDim_funcGraph_eq_prod, ← unitGraph_def] at hbox_prod

/-! ### Exact Box-Counting Dimensions and Strict Inequality `> 1` -/

/-- Exact lower box-counting dimension of the unit graph of `takagiTwoParam a b` for `b ≥ 2` and
`b⁻¹ < a < 1`. -/
theorem lowerBoxDim_unitGraph_takagiTwoParam {a : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (ha_lo : (b : ℝ)⁻¹ < a) (ha_hi : a < 1) :
    Metric.lowerBoxDim (unitGraph (takagiTwoParam a b)) =
      ENNReal.ofReal (2 + Real.log a / Real.log (b : ℝ)) :=
  le_antisymm
    ((Metric.lowerBoxDim_le_upperBoxDim _).trans
      (upperBoxDim_unitGraph_takagiTwoParam_le hb ha_lo ha_hi))
    (le_lowerBoxDim_unitGraph_takagiTwoParam hb ha_lo ha_hi)

/-- Exact upper box-counting dimension of the unit graph of `takagiTwoParam a b` for `b ≥ 2` and
`b⁻¹ < a < 1`. -/
theorem upperBoxDim_unitGraph_takagiTwoParam {a : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (ha_lo : (b : ℝ)⁻¹ < a) (ha_hi : a < 1) :
    Metric.upperBoxDim (unitGraph (takagiTwoParam a b)) =
      ENNReal.ofReal (2 + Real.log a / Real.log (b : ℝ)) :=
  le_antisymm
    (upperBoxDim_unitGraph_takagiTwoParam_le hb ha_lo ha_hi)
    ((le_lowerBoxDim_unitGraph_takagiTwoParam hb ha_lo ha_hi).trans
      (Metric.lowerBoxDim_le_upperBoxDim _))

/-- In the supercritical regime `b ≥ 2` and `b⁻¹ < a < 1`, the lower box-counting dimension of
`unitGraph (takagiTwoParam a b)` is strictly greater than `1`. -/
theorem one_lt_lowerBoxDim_unitGraph_takagiTwoParam {a : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (ha_lo : (b : ℝ)⁻¹ < a) (ha_hi : a < 1) :
    1 < Metric.lowerBoxDim (unitGraph (takagiTwoParam a b)) := by
  rw [lowerBoxDim_unitGraph_takagiTwoParam hb ha_lo ha_hi, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (zero_lt_one.trans (one_lt_boxDim_formula hb ha_lo))).mpr
    (one_lt_boxDim_formula hb ha_lo)

/-- In the supercritical regime `b ≥ 2` and `b⁻¹ < a < 1`, the upper box-counting dimension of
`unitGraph (takagiTwoParam a b)` is strictly greater than `1`. -/
theorem one_lt_upperBoxDim_unitGraph_takagiTwoParam {a : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (ha_lo : (b : ℝ)⁻¹ < a) (ha_hi : a < 1) :
    1 < Metric.upperBoxDim (unitGraph (takagiTwoParam a b)) :=
  (one_lt_lowerBoxDim_unitGraph_takagiTwoParam hb ha_lo ha_hi).trans_le
    (Metric.lowerBoxDim_le_upperBoxDim _)

/-- In the supercritical regime `b ≥ 2` and `b⁻¹ < a < 1`, the Assouad dimension of
`unitGraph (takagiTwoParam a b)` is strictly greater than `1`. -/
theorem one_lt_assouadDim_unitGraph_takagiTwoParam {a : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (ha_lo : (b : ℝ)⁻¹ < a) (ha_hi : a < 1) :
    1 < Metric.assouadDim (unitGraph (takagiTwoParam a b)) := by
  obtain ⟨_, _, habs, _, _⟩ := supercritical_params hb ha_lo ha_hi
  exact (one_lt_upperBoxDim_unitGraph_takagiTwoParam hb ha_lo ha_hi).trans_le
    (dim_hierarchy_of_isBounded (isBounded_unitGraph_takagiTwoParam habs)).2.2

end

end Papers.arxiv_2502_01140

end
