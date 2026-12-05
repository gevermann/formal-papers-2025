module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.HermitePolynomials
public import TauCeti.Analysis.Convex.LogConcave
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# One-Dimensional Log-Concave Carbery–Wright Inequality

Establishes the one-dimensional Carbery–Wright anticoncentration inequality for univariate
polynomials against arbitrary measurable log-concave probability densities on `ℝ`:

* `logConcave_comp_affine`: affine changes of variable preserve `TauCeti.LogConcave`.
* `carbery_wright_1d`: for any measurable log-concave probability density `ρ : ℝ → ℝ≥0∞`,
  univariate polynomial `q : ℝ[X]` of degree `≤ d` (`d ≥ 1`), and `ε > 0`,
  `μ_ρ({|q| ≤ ε}) ≤ 56160 · d · (ε / ‖q‖_{L²(ρ)})^{1/d}`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Polynomial Finset Real Set Filter Topology
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2504_10904

/-! ### 1. Elementary Real & Log-Concave Density Lemmas -/

private theorem exp_two_thirds_lt_two : Real.exp (2 / 3 : ℝ) < 2 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp (2 / 3 : ℝ) ^ 3 < 2 ^ 3 := by
    rw [← Real.exp_nat_mul]
    have hmul : (3 : ℕ) * (2 / 3 : ℝ) = 2 := by norm_num
    rw [hmul, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  by_contra h
  push Not at h
  have : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
  linarith

private theorem exp_two_lt_nine : Real.exp 2 < 9 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos 1]

/-- Affine change of variables preserves log-concavity on `ℝ`. -/
theorem logConcave_comp_affine {ρ : ℝ → ℝ≥0∞} (hρ : TauCeti.LogConcave ρ) (s c : ℝ) :
    TauCeti.LogConcave (fun u : ℝ ↦ ρ (s * u + c)) := by
  refine TauCeti.logConcave_def.mpr fun x y a b ha hb hab ↦ ?_
  have hlin : s * (a * x + b * y) + c = a * (s * x + c) + b * (s * y + c) := by
    calc s * (a * x + b * y) + c = s * (a * x + b * y) + (a + b) * c := by rw [hab, one_mul]
      _ = a * (s * x + c) + b * (s * y + c) := by ring
  simpa only [smul_eq_mul, hlin] using
    hρ.rpow_mul_rpow_le (x := s * x + c) (y := s * y + c) ha hb hab

/-- Any measurable log-concave probability density on `ℝ` is uniformly bounded above and nonzero. -/
private theorem logConcave_prob_iSup_bounds {ρ : ℝ → ℝ≥0∞} (hρm : Measurable ρ)
    (hρ : TauCeti.LogConcave ρ) (hprob : ∫⁻ t : ℝ, ρ t = 1) :
    0 < ⨆ t : ℝ, ρ t ∧ ⨆ t : ℝ, ρ t < ∞ := by
  -- First show `Function.support ρ` has at least two distinct points.
  have hpos_iSup : 0 < ⨆ t : ℝ, ρ t := by
    by_contra h0
    have hall : ∀ t : ℝ, ρ t = 0 := fun t ↦
      le_antisymm (le_trans (le_iSup ρ t) (not_lt.mp h0)) bot_le
    have : ∫⁻ t : ℝ, ρ t = 0 := by simp [hall]
    rw [hprob] at this; exact one_ne_zero this
  have htwo : ∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧ 0 < ρ y₁ ∧ 0 < ρ y₂ := by
    obtain ⟨y₁, hy₁⟩ : ∃ y₁ : ℝ, 0 < ρ y₁ := by
      by_contra hall; push Not at hall
      have h0 : ∀ t, ρ t = 0 := fun t ↦ nonpos_iff_eq_zero.mp (hall t)
      have : ∫⁻ t : ℝ, ρ t = 0 := by simp [h0]
      rw [hprob] at this; exact one_ne_zero this
    by_contra hno; push Not at hno
    have hae : ρ =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr (volume_singleton (a := y₁))] with x hx
      have hne : y₁ ≠ x := fun h ↦ hx (Set.mem_singleton_iff.mpr h.symm)
      exact nonpos_iff_eq_zero.mp (hno y₁ x hne hy₁)
    have : ∫⁻ t : ℝ, ρ t = 0 := by rw [lintegral_congr_ae hae]; simp
    rw [hprob] at this; exact one_ne_zero this
  rcases htwo with ⟨y₁, y₂, hne, hy₁, hy₂⟩
  set δ : ℝ := |y₁ - y₂| / 2
  have hδ : 0 < δ := by positivity [sub_ne_zero.mpr hne]
  set c₀ : ℝ≥0∞ := min (1 : ℝ≥0∞) (min (ρ y₁) (ρ y₂))
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (lt_min hy₁ hy₂)
  have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀_pos
  have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _
  have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  set B : ℝ≥0∞ := max 1 ((ENNReal.ofReal (δ / 2) * c₀)⁻¹ ^ 2)
  have hB_lt : B < ∞ := by
    refine max_lt ENNReal.one_lt_top ?_
    have hmul_ne : ENNReal.ofReal (δ / 2) * c₀ ≠ 0 := mul_ne_zero (ne_of_gt hhalf_pos) hc₀_ne
    exact ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hmul_ne))
  refine ⟨hpos_iSup, lt_of_le_of_lt (iSup_le fun x ↦ ?_) hB_lt⟩
  by_cases hx1 : ρ x ≤ 1
  · exact hx1.trans (le_max_left _ _)
  · have hx_gt1 : 1 < ρ x := not_le.mp hx1
    -- Pick `y ∈ {y₁, y₂}` with `|x - y| ≥ δ`.
    have hex_y : ∃ y : ℝ, c₀ ≤ ρ y ∧ δ ≤ |x - y| := by
      by_cases h1 : δ ≤ |x - y₁|
      · exact ⟨y₁, hc₀_le1.trans_eq rfl |> fun _ ↦ (min_le_right _ _).trans (min_le_left _ _), h1⟩
      · refine ⟨y₂, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
        have htri : |y₁ - y₂| ≤ |x - y₁| + |x - y₂| := by
          have : y₁ - y₂ = (x - y₂) - (x - y₁) := by ring
          rw [this]; exact (abs_sub _ _).trans (by linarith)
        dsimp only [δ] at h1 ⊢; linarith
    rcases hex_y with ⟨y, hcy, hxy⟩
    -- On the half-segment between `x` and `(x+y)/2`, `ρ ≥ (ρ x)^(1/2) * c₀^(1/2) ≥ (ρ x)^(1/2) *
    -- c₀`.
    set m : ℝ := (x + y) / 2
    set I : Set ℝ := Set.Icc (min x m) (max x m)
    have hvolI : ENNReal.ofReal (δ / 2) ≤ volume I := by
      rw [Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmaxmin : max x m - min x m = |x - m| := by
        rcases le_total x m with h | h
        · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
        · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
      rw [hmaxmin]
      have : x - m = (x - y) / 2 := by dsimp only [m]; ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hlow : ∀ z ∈ I, (ρ x) ^ (1 / 2 : ℝ) * c₀ ≤ ρ z := by
      intro z hz
      have hxm_ne : x ≠ m := by
        intro h; have : x = y := by dsimp only [m] at h; linarith
        rw [this, sub_self, abs_zero] at hxy; linarith
      set θ : ℝ := (z - x) / (y - x)
      have hθ_nn : 0 ≤ θ := by
        dsimp only [I] at hz
        rcases le_total x y with hle | hle
        · have hm : x ≤ m := by dsimp only [m]; linarith
          rw [min_eq_left hm, max_eq_right hm] at hz
          exact div_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hle)
        · have hm : m ≤ x := by dsimp only [m]; linarith
          rw [min_eq_right hm, max_eq_left hm] at hz
          exact div_nonneg_of_nonpos (sub_nonpos.mpr hz.2) (sub_nonpos.mpr hle)
      have hθ_le : θ ≤ 1 / 2 := by
        dsimp only [I] at hz
        rcases le_total x y with hle | hle
        · have hlt : x < y := lt_of_le_of_ne hle (fun h ↦ hxm_ne (by dsimp only [m]; linarith))
          have hm : x ≤ m := by dsimp only [m]; linarith
          rw [min_eq_left hm, max_eq_right hm] at hz
          rw [div_le_iff₀ (sub_pos.mpr hlt)]
          dsimp only [m] at hz; linarith [hz.2]
        · have hlt : y < x := lt_of_le_of_ne hle (fun h ↦ hxm_ne (by dsimp only [m]; linarith))
          have hm : m ≤ x := by dsimp only [m]; linarith
          rw [min_eq_right hm, max_eq_left hm] at hz
          rw [div_le_iff_of_neg (sub_neg.mpr hlt)]
          dsimp only [m] at hz; linarith [hz.1]
      have hz_eq : (1 - θ) • x + θ • y = z := by
        have hne_yx : y - x ≠ 0 := by
          intro h; have : x = y := by linarith
          rw [this, sub_self, abs_zero] at hxy; linarith
        simp only [smul_eq_mul, θ]; field_simp [hne_yx]; ring
      have hlc := hρ.rpow_mul_rpow_le (x := x) (y := y) (a := 1 - θ) (b := θ) (by linarith)
        hθ_nn (by ring)
      rw [hz_eq] at hlc
      calc (ρ x) ^ (1 / 2 : ℝ) * c₀
          ≤ (ρ x) ^ (1 - θ) * c₀ ^ θ := by
            refine mul_le_mul' ?_ ?_
            · exact ENNReal.rpow_le_rpow_of_exponent_le hx_gt1.le (by linarith)
            · calc c₀ = c₀ ^ (1 : ℝ) := (ENNReal.rpow_one c₀).symm
                _ ≤ c₀ ^ θ := ENNReal.rpow_le_rpow_of_exponent_ge hc₀_le1 (by linarith)
        _ ≤ (ρ x) ^ (1 - θ) * (ρ y) ^ θ := by gcongr
        _ ≤ ρ z := hlc
    have hint_le : ENNReal.ofReal (δ / 2) * ((ρ x) ^ (1 / 2 : ℝ) * c₀) ≤ 1 := by
      calc ENNReal.ofReal (δ / 2) * ((ρ x) ^ (1 / 2 : ℝ) * c₀)
          ≤ volume I * ((ρ x) ^ (1 / 2 : ℝ) * c₀) := by gcongr
        _ = ∫⁻ _z in I, ((ρ x) ^ (1 / 2 : ℝ) * c₀) := by rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ z in I, ρ z := setLIntegral_mono_ae hρm.aemeasurable (Eventually.of_forall hlow)
        _ ≤ ∫⁻ z, ρ z := setLIntegral_le_lintegral I ρ
        _ = 1 := hprob
    have hsqrt_le : (ρ x) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal (δ / 2) * c₀)⁻¹ := by
      have hre : (ρ x) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (δ / 2) * c₀) ≤ 1 := by
        calc (ρ x) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (δ / 2) * c₀)
            = ENNReal.ofReal (δ / 2) * ((ρ x) ^ (1 / 2 : ℝ) * c₀) := by ring
          _ ≤ 1 := hint_le
      rw [ENNReal.le_inv_iff_mul_le]
      exact hre
    have hsq := pow_le_pow_left' hsqrt_le 2
    rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one] at hsq
    exact hsq.trans (le_max_right _ _)

/-- Normalized log-concave probability density with `ψ₀ ≤ 1` and `ψ₀ 0 ≥ 1/2` satisfies the
explicit exponential tail bound `ψ₀(u) ≤ 2 exp(-|u| / 6)` everywhere. -/
private theorem logConcave_normalized_exp_bound {ψ₀ : ℝ → ℝ≥0∞} (hψm : Measurable ψ₀)
    (hψ : TauCeti.LogConcave ψ₀) (hprob : ∫⁻ u : ℝ, ψ₀ u = 1)
    (hle1 : ∀ u : ℝ, ψ₀ u ≤ 1) (hzero : (1 : ℝ≥0∞) / 2 ≤ ψ₀ 0) (u : ℝ) :
    ψ₀ u ≤ ENNReal.ofReal (2 * Real.exp (-|u| / 6)) := by
  have hat4 : ∀ v : ℝ, |v| = 4 → ψ₀ v ≤ (1 : ℝ≥0∞) / 4 := by
    intro v hv
    by_contra hgt
    have hmin : (1 : ℝ≥0∞) / 4 < min (ψ₀ 0) (ψ₀ v) := by
      refine lt_min (lt_of_lt_of_le ?_ hzero) (not_le.mp hgt)
      rw [one_div, one_div, ENNReal.inv_lt_inv]
      norm_num
    set I : Set ℝ := Set.Icc (min 0 v) (max 0 v)
    have hvol : volume I = 4 := by
      rw [Real.volume_Icc]
      have hsub : max 0 v - min 0 v = |v| := by
        rcases le_total 0 v with h | h
        · rw [max_eq_right h, min_eq_left h, sub_zero, abs_of_nonneg h]
        · rw [max_eq_left h, min_eq_right h, zero_sub, abs_of_nonpos h]
      rw [hsub, hv]; norm_num
    have hlow : ∀ z ∈ I, min (ψ₀ 0) (ψ₀ v) ≤ ψ₀ z := by
      intro z hz
      have hv_ne : v ≠ 0 := fun h ↦ by rw [h, abs_zero] at hv; norm_num at hv
      set θ : ℝ := z / v
      have hθ0 : 0 ≤ θ := by
        dsimp only [I] at hz
        rcases le_total 0 v with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hz; exact div_nonneg hz.1 hle
        · rw [min_eq_right hle, max_eq_left hle] at hz; exact div_nonneg_of_nonpos hz.2 hle
      have hθ1 : θ ≤ 1 := by
        dsimp only [I] at hz
        rcases le_total 0 v with hle | hle
        · have hpos : 0 < v := lt_of_le_of_ne hle hv_ne.symm
          rw [min_eq_left hle, max_eq_right hle] at hz; exact (div_le_one hpos).mpr hz.2
        · have hneg : v < 0 := lt_of_le_of_ne hle hv_ne
          rw [min_eq_right hle, max_eq_left hle] at hz
          rw [div_le_one_of_neg hneg]; exact hz.1
      have hz_eq : (1 - θ) • (0 : ℝ) + θ • v = z := by
        simp only [smul_eq_mul, mul_zero, zero_add, θ, div_mul_cancel₀ _ hv_ne]
      simpa only [hz_eq] using hψ.ge_on_segment' (x := 0) (y := v) (a := 1 - θ) (b := θ)
        (by linarith) hθ0 (by ring)
    have h1 : 1 < ∫⁻ z, ψ₀ z := by
      calc (1 : ℝ≥0∞) = ((1 : ℝ≥0∞) / 4) * 4 := by
            rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
        _ < min (ψ₀ 0) (ψ₀ v) * volume I := by
            rw [hvol]
            exact ENNReal.mul_lt_mul_left (by norm_num : (4 : ℝ≥0∞) ≠ 0)
              (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hmin
        _ = ∫⁻ _z in I, min (ψ₀ 0) (ψ₀ v) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ z in I, ψ₀ z := setLIntegral_mono_ae hψm.aemeasurable (Eventually.of_forall hlow)
        _ ≤ ∫⁻ z, ψ₀ z := setLIntegral_le_lintegral I ψ₀
    rw [hprob] at h1; exact lt_irrefl 1 h1
  by_cases hu4 : |u| ≤ 4
  · refine (hle1 u).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-(2 / 3 : ℝ)) ≤ Real.exp (-|u| / 6) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : 1 ≤ 2 * Real.exp (-(2 / 3 : ℝ)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
      exact exp_two_thirds_lt_two.le
    linarith
  · have hu_gt : 4 < |u| := not_le.mp hu4
    set θ : ℝ := 4 / |u|
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt1 : θ < 1 := (div_lt_one (by linarith)).mpr hu_gt
    set v : ℝ := θ * u
    have hv4 : |v| = 4 := by
      dsimp only [v, θ]
      rw [abs_mul, abs_of_pos hθ_pos, div_mul_cancel₀ _ (by linarith)]
    have hlc := hψ.rpow_mul_rpow_le (x := 0) (y := u) (a := 1 - θ) (b := θ) (by linarith)
      hθ_pos.le (by ring)
    have hv_eq : (1 - θ) • (0 : ℝ) + θ • u = v := by simp [v]
    rw [hv_eq] at hlc
    have hprod : ((1 : ℝ≥0∞) / 2) ^ (1 - θ) * (ψ₀ u) ^ θ ≤ (1 : ℝ≥0∞) / 4 := by
      calc ((1 : ℝ≥0∞) / 2) ^ (1 - θ) * (ψ₀ u) ^ θ
          ≤ (ψ₀ 0) ^ (1 - θ) * (ψ₀ u) ^ θ := by gcongr
        _ ≤ ψ₀ v := hlc
        _ ≤ (1 : ℝ≥0∞) / 4 := hat4 v hv4
    have h4eq : ((1 : ℝ≥0∞) / 4) = ((1 : ℝ≥0∞) / 2) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, one_div, one_div,
        ← ENNReal.inv_pow]
      norm_num
    rw [h4eq, show (2 : ℝ) = (1 - θ) + (1 + θ) by ring,
      ENNReal.rpow_add _ _ (by norm_num) (by norm_num)] at hprod
    have hhalf_ne0 : ((1 : ℝ≥0∞) / 2) ^ (1 - θ) ≠ 0 := by
      refine ne_of_gt (ENNReal.rpow_pos ?_ ?_) <;> norm_num
    have hhalf_top : ((1 : ℝ≥0∞) / 2) ^ (1 - θ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
    have hcancel : (ψ₀ u) ^ θ ≤ ((1 : ℝ≥0∞) / 2) ^ (1 + θ) := by
      calc (ψ₀ u) ^ θ
          = (((1 : ℝ≥0∞) / 2) ^ (1 - θ))⁻¹ * (((1 : ℝ≥0∞) / 2) ^ (1 - θ) * (ψ₀ u) ^ θ) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hhalf_ne0 hhalf_top, one_mul]
        _ ≤ (((1 : ℝ≥0∞) / 2) ^ (1 - θ))⁻¹ *
              (((1 : ℝ≥0∞) / 2) ^ (1 - θ) * ((1 : ℝ≥0∞) / 2) ^ (1 + θ)) := by gcongr
        _ = ((1 : ℝ≥0∞) / 2) ^ (1 + θ) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hhalf_ne0 hhalf_top, one_mul]
    have hpow := ENNReal.rpow_le_rpow hcancel (inv_nonneg.mpr hθ_pos.le)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hθ_pos.ne',
      ENNReal.rpow_one] at hpow
    refine hpow.trans ?_
    have hexp_eq : (1 + θ) * θ⁻¹ = 1 + |u| / 4 := by
      dsimp only [θ]; field_simp [ne_of_gt (show 0 < |u| by linarith)]; ring
    have hhalf_eq : (1 : ℝ≥0∞) / 2 = ENNReal.ofReal (1 / 2) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [hexp_eq, hhalf_eq, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]; exact exp_two_thirds_lt_two.le
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hlog_half]
    calc Real.exp (-Real.log 2 * (1 + |u| / 4))
        ≤ Real.exp (-(|u| / 6)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      _ ≤ 2 * Real.exp (-|u| / 6) := by
          rw [neg_div]; linarith [Real.exp_pos (-(|u| / 6))]

/-! ### 2. One-Dimensional Log-Concave Carbery–Wright Inequality -/

/-- **One-dimensional log-concave Carbery–Wright inequality**: for any measurable log-concave
probability density `ρ` on `ℝ`, any univariate polynomial `q : ℝ[X]` of degree `≤ d` (`d ≥ 1`),
and any `ε > 0`, letting `μ = volume.withDensity ρ`,
`μ.real {|q| ≤ ε} * ‖q‖_{L²(μ)}^{1/d} ≤ 56160 · d · ε^{1/d}` (stated equivalently in `L²` form
`‖q‖_{L²(μ)} ≤ ε · (56160 · d / α)^d` whenever `α = μ.real {|q| ≤ ε} > 0`). -/
private theorem carbery_wright_1d_L2 {ρ : ℝ → ℝ≥0∞} (hρm : Measurable ρ)
    (hρ : TauCeti.LogConcave ρ) (hprob : ∫⁻ t : ℝ, ρ t = 1)
    {d : ℕ} (hd : 1 ≤ d) (q : ℝ[X]) (hq : q.natDegree ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hα : 0 < (volume.withDensity ρ).real {t : ℝ | |q.eval t| ≤ ε}) :
    Real.sqrt (∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity ρ)) ≤
      ε * (56160 * (d : ℝ) / (volume.withDensity ρ).real {t : ℝ | |q.eval t| ≤ ε}) ^ d := by
  have hprob_meas : IsProbabilityMeasure (volume.withDensity ρ) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hprob]⟩
  -- Step 1: Rescale & translate `ρ` to `ψ₀` with `ψ₀ ≤ 1` and `ψ₀ 0 ≥ 1/2`.
  obtain ⟨hM_pos, hM_lt⟩ := logConcave_prob_iSup_bounds hρm hρ hprob
  set M₀ : ℝ := (⨆ t : ℝ, ρ t).toReal
  have hM₀_pos : 0 < M₀ := ENNReal.toReal_pos (ne_of_gt hM_pos) (ne_of_lt hM_lt)
  have hM_eq : (⨆ t : ℝ, ρ t) = ENNReal.ofReal M₀ :=
    (ENNReal.ofReal_toReal (ne_of_lt hM_lt)).symm
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ENNReal.ofReal (M₀ / 2) ≤ ρ x₀ := by
    have hlt : ENNReal.ofReal (M₀ / 2) < ⨆ t : ℝ, ρ t := by
      rw [hM_eq]; exact ENNReal.ofReal_lt_ofReal_iff hM₀_pos |>.mpr (by linarith)
    rcases lt_iSup_iff.mp hlt with ⟨x₀, hx₀⟩
    exact ⟨x₀, hx₀.le⟩
  let ψ₀ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal M₀⁻¹ * ρ (M₀⁻¹ * u + x₀)
  have hψm : Measurable ψ₀ :=
    measurable_const.mul (hρm.comp ((measurable_const.mul measurable_id).add measurable_const))
  have hψ_lc : TauCeti.LogConcave ψ₀ :=
    (TauCeti.logConcave_const _).mul (logConcave_comp_affine hρ M₀⁻¹ x₀)
  have hψ_le1 : ∀ u : ℝ, ψ₀ u ≤ 1 := fun u ↦ by
    dsimp only [ψ₀]
    calc ENNReal.ofReal M₀⁻¹ * ρ (M₀⁻¹ * u + x₀)
        ≤ ENNReal.ofReal M₀⁻¹ * (⨆ t : ℝ, ρ t) := by
          have := le_iSup ρ (M₀⁻¹ * u + x₀); gcongr
      _ = ENNReal.ofReal M₀⁻¹ * ENNReal.ofReal M₀ := by rw [hM_eq]
      _ = 1 := by rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hM₀_pos.ne',
          ENNReal.ofReal_one]
  have hψ_zero : (1 : ℝ≥0∞) / 2 ≤ ψ₀ 0 := by
    dsimp only [ψ₀]; rw [mul_zero, zero_add]
    calc (1 : ℝ≥0∞) / 2 = ENNReal.ofReal (M₀⁻¹ * (M₀ / 2)) := by
          rw [show M₀⁻¹ * (M₀ / 2) = 1 / 2 by field_simp [hM₀_pos.ne'],
            one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      _ = ENNReal.ofReal M₀⁻¹ * ENNReal.ofReal (M₀ / 2) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal M₀⁻¹ * ρ x₀ := by gcongr
  -- Measure change of variables: `volume.withDensity ψ₀` pushes via `u ↦ M₀⁻¹ * u + x₀` to `μ_ρ`.
  let T : ℝ → ℝ := fun u ↦ M₀⁻¹ * u + x₀
  have hT_meas : Measurable T := (measurable_const.mul measurable_id).add measurable_const
  have hT_map : (volume.withDensity ψ₀).map T = volume.withDensity ρ := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hT_meas hs, withDensity_apply _ (hT_meas hs), withDensity_apply _ hs]
    rw [← lintegral_indicator (hT_meas hs), ← lintegral_indicator hs]
    have hcomp : ∀ u : ℝ, (T ⁻¹' s).indicator ψ₀ u =
        ENNReal.ofReal M₀⁻¹ * (s.indicator ρ (M₀⁻¹ * u + x₀)) := fun u ↦ by
      by_cases hu : T u ∈ s <;> simp [Set.indicator, hu, ψ₀, T]
    simp_rw [hcomp]
    change ∫⁻ a, ENNReal.ofReal M₀⁻¹ * ((s.indicator ρ ∘ T) a) = _
    rw [lintegral_const_mul _ ((hρm.indicator hs).comp hT_meas)]
    dsimp only [Function.comp_apply, T]
    have hmul_scale : ∫⁻ u, s.indicator ρ (M₀⁻¹ * u + x₀) =
        ENNReal.ofReal M₀ * ∫⁻ y, s.indicator ρ (y + x₀) := by
      have hm1 : Measurable (fun y : ℝ ↦ s.indicator ρ (y + x₀)) :=
        (hρm.indicator hs).comp (measurable_id.add measurable_const)
      have hm2 : Measurable (fun u : ℝ ↦ M₀⁻¹ * u) := measurable_const.mul measurable_id
      have h1 := lintegral_map hm1 hm2 (μ := volume)
      rw [Real.map_volume_mul_left (ne_of_gt (inv_pos.mpr hM₀_pos)), lintegral_smul_measure,
        smul_eq_mul, inv_inv, abs_of_pos hM₀_pos] at h1
      exact h1.symm
    rw [hmul_scale, lintegral_add_right_eq_self (s.indicator ρ) x₀, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hM₀_pos.ne', ENNReal.ofReal_one,
      one_mul]
  have hψ_prob : ∫⁻ u : ℝ, ψ₀ u = 1 := by
    have h1 := congrArg (fun m : Measure ℝ ↦ m Set.univ) hT_map
    simp only [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    rw [h1, hprob]
  have hψ_prob_meas : IsProbabilityMeasure (volume.withDensity ψ₀) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hψ_prob]⟩
  have hψ_exp : ∀ u : ℝ, ψ₀ u ≤ ENNReal.ofReal (2 * Real.exp (-|u| / 6)) :=
    logConcave_normalized_exp_bound hψm hψ_lc hψ_prob hψ_le1 hψ_zero
  -- Define shifted polynomial `q₁(u) = q(M₀⁻¹ u + x₀)`.
  let q₁ : ℝ[X] := q.comp (Polynomial.C M₀⁻¹ * Polynomial.X + Polynomial.C x₀)
  have hq₁_eval : ∀ u : ℝ, q₁.eval u = q.eval (T u) := fun u ↦ by
    simp [q₁, T, Polynomial.eval_comp]
  have hq₁_deg : q₁.natDegree ≤ d := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hlin : (Polynomial.C M₀⁻¹ * Polynomial.X + Polynomial.C x₀).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hq)
  set α : ℝ := (volume.withDensity ρ).real {t : ℝ | |q.eval t| ≤ ε}
  have hS_meas : MeasurableSet {u : ℝ | |q₁.eval u| ≤ ε} :=
    (isClosed_le q₁.continuous.abs continuous_const).measurableSet
  have hα_eq : (volume.withDensity ψ₀).real {u : ℝ | |q₁.eval u| ≤ ε} = α := by
    have hpre : T ⁻¹' {t : ℝ | |q.eval t| ≤ ε} = {u : ℝ | |q₁.eval u| ≤ ε} := by
      ext u; simp [hq₁_eval]
    have hSm : MeasurableSet {t : ℝ | |q.eval t| ≤ ε} :=
      (isClosed_le q.continuous.abs continuous_const).measurableSet
    dsimp only [α]
    rw [measureReal_def, measureReal_def, ← hT_map, Measure.map_apply hT_meas hSm, hpre]
  -- Step 2: Dyadic-shell pigeonhole on `I_k = {u | k ≤ |u| < k + 1}`.
  let S : Set ℝ := {u : ℝ | |q₁.eval u| ≤ ε}
  let shell : ℕ → Set ℝ := fun k ↦ {u : ℝ | (k : ℝ) ≤ |u| ∧ |u| < (k : ℝ) + 1}
  have hshell_meas : ∀ k, MeasurableSet (shell k) := fun k ↦
    (isClosed_le continuous_const continuous_abs).measurableSet.inter
      (isOpen_lt continuous_abs continuous_const).measurableSet
  have hshell_cover : S ⊆ ⋃ k : ℕ, S ∩ shell k := fun u hu ↦ by
    refine Set.mem_iUnion.mpr ⟨Nat.floor |u|, hu, Nat.floor_le (abs_nonneg u),
      Nat.lt_floor_add_one _⟩
  set w : ℝ := 1 - Real.exp (-(1 : ℝ) / 12)
  have hw_pos : 0 < w := by
    dsimp only [w]
    have : Real.exp (-(1 : ℝ) / 12) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hw_ge : (1 : ℝ) / 13 ≤ w := by
    dsimp only [w]
    have h1 : (13 : ℝ) / 12 ≤ Real.exp (1 / 12 : ℝ) := by
      have := Real.add_one_le_exp (1 / 12 : ℝ); linarith
    have h2 : Real.exp (-(1 : ℝ) / 12) ≤ 12 / 13 := by
      rw [neg_div, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    linarith
  have hex_k : ∃ k : ℕ, w * Real.exp (-(k : ℝ) / 12) * α ≤
      (volume.withDensity ψ₀).real (S ∩ shell k) := by
    by_contra hall; push Not at hall
    have hsum_eq : ∑' k : ℕ, w * Real.exp (-(k : ℝ) / 12) * α = α := by
      have hgeom : HasSum (fun k : ℕ ↦ (Real.exp (-(1 : ℝ) / 12)) ^ k) w⁻¹ := by
        simpa [w] using hasSum_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by norm_num))
      have hsc := (hgeom.mul_left w).mul_right α
      have hfn : (fun k : ℕ ↦ w * (Real.exp (-(1 : ℝ) / 12)) ^ k * α) =
          fun k : ℕ ↦ w * Real.exp (-(k : ℝ) / 12) * α := by
        ext k; rw [← Real.exp_nat_mul, show (k : ℝ) * (-(1 : ℝ) / 12) = -(k : ℝ) / 12 by ring]
      rw [hfn, mul_inv_cancel₀ hw_pos.ne', one_mul] at hsc
      exact hsc.tsum_eq
    have htsum_lt : ∑' k : ℕ, (volume.withDensity ψ₀) (S ∩ shell k) <
        ENNReal.ofReal α := by
      have hlt_k : ∀ k : ℕ, (volume.withDensity ψ₀) (S ∩ shell k) <
          ENNReal.ofReal (w * Real.exp (-(k : ℝ) / 12) * α) := fun k ↦ by
        have hlt := hall k
        rw [measureReal_def] at hlt
        rw [← ENNReal.ofReal_toReal (measure_ne_top (volume.withDensity ψ₀) (S ∩ shell k))]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt
      have h0_lt : (volume.withDensity ψ₀) (S ∩ shell 0) <
          ENNReal.ofReal (w * Real.exp (-(0 : ℝ) / 12) * α) := by simpa using hlt_k 0
      have hsum_eq' : ∑' k : ℕ, ENNReal.ofReal (w * Real.exp (-(k : ℝ) / 12) * α) =
          ENNReal.ofReal α := by
        have hsum_r : Summable (fun k : ℕ ↦ w * Real.exp (-(k : ℝ) / 12) * α) := by
          have hg := summable_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by norm_num : -(1 : ℝ) / 12 < 0))
          have hfn : (fun k : ℕ ↦ w * (Real.exp (-(1 : ℝ) / 12)) ^ k * α) =
              fun k : ℕ ↦ w * Real.exp (-(k : ℝ) / 12) * α := by
            ext k; rw [← Real.exp_nat_mul, show (k : ℝ) * (-(1 : ℝ) / 12) = -(k : ℝ) / 12 by ring]
          rw [← hfn]; exact (hg.mul_left w).mul_right α
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_r, hsum_eq]
      let f : ℕ → ℝ≥0∞ := fun k ↦ (volume.withDensity ψ₀) (S ∩ shell k)
      let g : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (w * Real.exp (-(k : ℝ) / 12) * α)
      have h0_lt' : f 0 < g 0 := hlt_k 0
      have hsub_lt : ENNReal.ofReal α - (g 0 - f 0) < ENNReal.ofReal α :=
        ENNReal.sub_lt_self ENNReal.ofReal_ne_top (ne_of_gt (ENNReal.ofReal_pos.mpr hα))
          (ne_of_gt (tsub_pos_of_lt h0_lt'))
      have hfin_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, f k ≤ ENNReal.ofReal α - (g 0 - f 0) := by
        intro N
        cases N with
        | zero => simp
        | succ M =>
          refine ENNReal.le_sub_of_add_le_right
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top tsub_le_self) ?_
          have h0_mem : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
          calc (∑ k ∈ Finset.range (M + 1), f k) + (g 0 - f 0)
              = (f 0 + ∑ k ∈ (Finset.range (M + 1)).erase 0, f k) + (g 0 - f 0) := by
                rw [Finset.add_sum_erase _ _ h0_mem]
            _ = (f 0 + (g 0 - f 0)) + ∑ k ∈ (Finset.range (M + 1)).erase 0, f k := by ring
            _ = g 0 + ∑ k ∈ (Finset.range (M + 1)).erase 0, f k := by
                rw [add_tsub_cancel_of_le h0_lt'.le]
            _ ≤ g 0 + ∑ k ∈ (Finset.range (M + 1)).erase 0, g k := by
                gcongr with k _; exact (hlt_k k).le
            _ = ∑ k ∈ Finset.range (M + 1), g k := Finset.add_sum_erase _ _ h0_mem
            _ ≤ ∑' k : ℕ, g k := by
                rw [ENNReal.tsum_eq_iSup_nat]
                exact le_iSup (fun N ↦ ∑ k ∈ Finset.range N, g k) (M + 1)
            _ = ENNReal.ofReal α := hsum_eq'
      have htsum_le : ∑' k : ℕ, f k ≤ ENNReal.ofReal α - (g 0 - f 0) := by
        rw [ENNReal.tsum_eq_iSup_nat]
        exact iSup_le hfin_le
      exact htsum_le.trans_lt hsub_lt
    have hge_union : ENNReal.ofReal α ≤ ∑' k : ℕ, (volume.withDensity ψ₀) (S ∩ shell k) := by
      have h1 : ENNReal.ofReal α = (volume.withDensity ψ₀) S := by
        rw [← hα_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [h1]
      exact (measure_mono hshell_cover).trans (measure_iUnion_le _)
    exact not_lt_of_ge hge_union htsum_lt
  rcases hex_k with ⟨k, hk⟩
  -- Step 3: Lower bound `volume.real (S ∩ shell k) ≥ (1/26) exp(k/12) α`.
  set B : Set ℝ := S ∩ shell k
  have hB_meas : MeasurableSet B := hS_meas.inter (hshell_meas k)
  have hB_sub : B ⊆ Set.Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) := fun u hu ↦ by
    have := abs_lt.mp hu.2.2; exact ⟨by linarith, by linarith⟩
  have hB_fin : volume B ≠ ∞ := ne_top_of_le_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hB_sub)
  set V : ℝ := volume.real B
  have hV_ge : (1 / 26 : ℝ) * Real.exp ((k : ℝ) / 12) * α ≤ V := by
    have hup : (volume.withDensity ψ₀) B ≤
      ENNReal.ofReal (2 * Real.exp (-(k : ℝ) / 6)) * volume B := by
      rw [withDensity_apply _ hB_meas]
      calc ∫⁻ u in B, ψ₀ u
          ≤ ∫⁻ _u in B, ENNReal.ofReal (2 * Real.exp (-(k : ℝ) / 6)) := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable
              (Eventually.of_forall fun u hu ↦ ?_)
            exact (hψ_exp u).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [hu.2.1])) (by norm_num)))
        _ = ENNReal.ofReal (2 * Real.exp (-(k : ℝ) / 6)) * volume B := setLIntegral_const _ _
    have hup_r : (volume.withDensity ψ₀).real B ≤ 2 * Real.exp (-(k : ℝ) / 6) * V := by
      dsimp only [V]
      rw [measureReal_def, measureReal_def]
      calc ((volume.withDensity ψ₀) B).toReal
          ≤ (ENNReal.ofReal (2 * Real.exp (-(k : ℝ) / 6)) * volume B).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin) hup
        _ = 2 * Real.exp (-(k : ℝ) / 6) * (volume B).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have h1 : w * Real.exp (-(k : ℝ) / 12) * α ≤ 2 * Real.exp (-(k : ℝ) / 6) * V :=
      hk.trans hup_r
    have h2 : (1 / 13 : ℝ) * Real.exp (-(k : ℝ) / 12) * α ≤ 2 * Real.exp (-(k : ℝ) / 6) * V := by
      have : (1 / 13 : ℝ) * Real.exp (-(k : ℝ) / 12) * α ≤ w * Real.exp (-(k : ℝ) / 12) * α := by
        gcongr
      exact this.trans h1
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤
      (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 6))
    have hL : (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 6) *
        ((1 / 13 : ℝ) * Real.exp (-(k : ℝ) / 12) * α) =
        (1 / 26 : ℝ) * Real.exp ((k : ℝ) / 12) * α := by
      rw [show (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 6) *
          ((1 / 13 : ℝ) * Real.exp (-(k : ℝ) / 12) * α) =
        (1 / 26 : ℝ) * (Real.exp ((k : ℝ) / 6) * Real.exp (-(k : ℝ) / 12)) * α by ring,
        ← Real.exp_add, show (k : ℝ) / 6 + -(k : ℝ) / 12 = (k : ℝ) / 12 by ring]
    have hR : (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 6) * (2 * Real.exp (-(k : ℝ) / 6) * V) = V := by
      rw [show (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 6) * (2 * Real.exp (-(k : ℝ) / 6) * V) =
        (Real.exp ((k : ℝ) / 6) * Real.exp (-(k : ℝ) / 6)) * V by ring, ← Real.exp_add,
        show (k : ℝ) / 6 + -(k : ℝ) / 6 = 0 by ring, Real.exp_zero, one_mul]
    linarith
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_ge
  -- Step 4: Equal-measure slabs via IVT on `F(x) = volume.real (B ∩ Iic x)`.
  set Rk : ℝ := (k : ℝ) + 1
  let F : ℝ → ℝ := fun x ↦ volume.real (B ∩ Set.Iic x)
  have hF_diff : ∀ x y : ℝ, x ≤ y → F y - F x = volume.real (B ∩ Set.Ioc x y) := by
    intro x y hxy
    have hdisj : Disjoint (B ∩ Set.Iic x) (B ∩ Set.Ioc x y) :=
      Set.disjoint_left.mpr fun z h1 h2 ↦ not_lt_of_ge h1.2 h2.2.1
    have hunion : (B ∩ Set.Iic x) ∪ (B ∩ Set.Ioc x y) = B ∩ Set.Iic y := by
      ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro (⟨hB, hz⟩ | ⟨hB, _, hz⟩) <;> exact ⟨hB, by linarith⟩
      · rintro ⟨hB, hz⟩
        rcases le_or_gt z x with hzx | hzx
        · exact Or.inl ⟨hB, hzx⟩
        · exact Or.inr ⟨hB, hzx, hz⟩
    have hm2 : MeasurableSet (B ∩ Set.Ioc x y) := hB_meas.inter measurableSet_Ioc
    have hf1 : volume (B ∩ Set.Iic x) ≠ ∞ :=
      ne_top_of_le_ne_top hB_fin (measure_mono Set.inter_subset_left)
    have hf2 : volume (B ∩ Set.Ioc x y) ≠ ∞ :=
      ne_top_of_le_ne_top hB_fin (measure_mono Set.inter_subset_left)
    have hadd : F y = F x + volume.real (B ∩ Set.Ioc x y) := by
      dsimp only [F]; rw [← hunion, measureReal_union hdisj hm2 hf1 hf2]
    linarith
  have hF_lip : ∀ x y : ℝ, x ≤ y → 0 ≤ F y - F x ∧ F y - F x ≤ y - x := fun x y hxy ↦ by
    rw [hF_diff x y hxy]
    refine ⟨measureReal_nonneg, ?_⟩
    calc volume.real (B ∩ Set.Ioc x y) ≤ volume.real (Set.Ioc x y) :=
          measureReal_mono Set.inter_subset_right
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      _ = y - x := by rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro x η hη
    refine ⟨η, hη, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hle | hle
    · have ⟨h1, h2⟩ := hF_lip x y hle
      have hxy : |y - x| = y - x := abs_of_nonneg (by linarith)
      rw [abs_of_nonneg h1]; linarith
    · have ⟨h1, h2⟩ := hF_lip y x hle
      have hxy : |y - x| = x - y := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [abs_sub_comm, abs_of_nonneg h1]; linarith
  have hF_lo : F (-Rk) = 0 := by
    dsimp only [F]
    have hsub : B ∩ Set.Iic (-Rk) ⊆ {-Rk} := fun z ⟨hzB, hzle⟩ ↦
      le_antisymm hzle (hB_sub hzB).1
    have h0 : volume (B ∩ Set.Iic (-Rk)) = 0 :=
      measure_mono_null hsub (volume_singleton (a := -Rk))
    simp [measureReal_def, h0]
  have hF_hi : F Rk = V := by
    dsimp only [F]
    have heq : B ∩ Set.Iic Rk = B := Set.inter_eq_left.mpr fun z hz ↦ (hB_sub hz).2
    rw [heq]
  set Δ : ℝ := V / (2 * (d : ℝ) + 1)
  have hΔ_pos : 0 < Δ := by positivity
  -- Pick `a : Fin (2 * d + 2) → ℝ` with `a m ∈ [-Rk, Rk]` and `F (a m) = m * Δ`.
  have ha_ex : ∀ m : ℕ, m ≤ 2 * d + 1 → ∃ x ∈ Set.Icc (-Rk) Rk, F x = (m : ℝ) * Δ := by
    intro m hm
    have hmem : (m : ℝ) * Δ ∈ Set.Icc (F (-Rk)) (F Rk) := by
      rw [hF_lo, hF_hi]
      refine ⟨by positivity, ?_⟩
      dsimp only [Δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hm_le : (m : ℝ) ≤ 2 * (d : ℝ) + 1 := by exact_mod_cast hm
      nlinarith
    exact intermediate_value_Icc
      (by linarith [show (0 : ℝ) < Rk by positivity]) hF_cont.continuousOn hmem
  choose a ha_mem ha_eq using ha_ex
  -- Pick `t_i ∈ B ∩ Ioc (a (2i)) (a (2i+1))` for `i : Fin (d + 1)`.
  have ht_ex : ∀ i : Fin (d + 1), ∃ t ∈ B,
      a (2 * i.1) (by omega) < t ∧ t ≤ a (2 * i.1 + 1) (by omega) := by
    intro i
    have hlt_a : a (2 * i.1) (by omega) ≤ a (2 * i.1 + 1) (by omega) := by
      by_contra hgt
      have h1 := (hF_lip _ _ (le_of_lt (not_le.mp hgt))).1
      rw [ha_eq, ha_eq] at h1
      push_cast at h1; linarith
    have hvol_pos : 0 < volume.real (B ∩ Set.Ioc (a (2 * i.1) (by omega))
        (a (2 * i.1 + 1) (by omega))) := by
      rw [← hF_diff _ _ hlt_a, ha_eq, ha_eq]; push_cast; linarith
    have hne : (B ∩ Set.Ioc (a (2 * i.1) (by omega)) (a (2 * i.1 + 1) (by omega))).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hvol_pos
      exact lt_irrefl 0 hvol_pos
    rcases hne with ⟨t, htB, ht1, ht2⟩
    exact ⟨t, htB, ht1, ht2⟩
  choose t htB ht_lo ht_hi using ht_ex
  -- Step 5: Node separation `|t i - t j| ≥ |(i : ℝ) - (j : ℝ)| * Δ` and Lagrange bound on
  -- `|q₁(u)|`.
  have ht_sep : ∀ i j : Fin (d + 1), i.1 < j.1 →
      ((j.1 - i.1 : ℕ) : ℝ) * Δ ≤ t j - t i := by
    intro i j hij
    have h1 : a (2 * i.1 + 1) (by omega) ≤ a (2 * j.1) (by omega) := by
      by_contra hgt
      have hlip := (hF_lip _ _ (le_of_lt (not_le.mp hgt))).1
      rw [ha_eq, ha_eq] at hlip
      have hle : ((2 * i.1 + 1 : ℕ) : ℝ) < ((2 * j.1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * i.1 + 1 < 2 * j.1)
      nlinarith
    have h2 := (hF_lip _ _ h1).2
    rw [ha_eq, ha_eq] at h2
    have hdiff_nat : (j.1 - i.1 : ℕ) ≤ 2 * j.1 - (2 * i.1 + 1) := by omega
    have hdiff_r : ((j.1 - i.1 : ℕ) : ℝ) ≤ ((2 * j.1 : ℕ) : ℝ) - ((2 * i.1 + 1 : ℕ) : ℝ) := by
      have : ((2 * j.1 - (2 * i.1 + 1) : ℕ) : ℝ) = ((2 * j.1 : ℕ) : ℝ) - ((2 * i.1 + 1 : ℕ) : ℝ) :=
        Nat.cast_sub (by omega)
      rw [← this]; exact_mod_cast hdiff_nat
    have hlo := ht_lo j
    have hhi := ht_hi i
    nlinarith
  have ht_inj : Set.InjOn t (Finset.univ : Finset (Fin (d + 1))) := by
    intro i _ j _ hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := ht_sep i j hlt
      have hpos : (0 : ℝ) < ((j.1 - i.1 : ℕ) : ℝ) * Δ :=
        mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hlt) hΔ_pos
      rw [hij, sub_self] at this; linarith
    · have := ht_sep j i hlt
      have hpos : (0 : ℝ) < ((i.1 - j.1 : ℕ) : ℝ) * Δ :=
        mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hlt) hΔ_pos
      rw [hij, sub_self] at this; linarith
  have hprod_lb : ∀ i : Fin (d + 1),
      Δ ^ d * ((d ! : ℝ) / (2 : ℝ) ^ d) ≤ ∏ j ∈ Finset.univ.erase i, |t i - t j| := by
    intro i
    have hcard : (Finset.univ.erase i : Finset (Fin (d + 1))).card = d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hsep_each : ∀ j ∈ Finset.univ.erase i,
        Δ * (if j.1 < i.1 then ((i.1 - j.1 : ℕ) : ℝ) else ((j.1 - i.1 : ℕ) : ℝ)) ≤ |t i - t j| := by
      intro j hj
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · simp only [hlt, ↓reduceIte]
        have := ht_sep j i hlt
        exact (by linarith : Δ * ((i.1 - j.1 : ℕ) : ℝ) ≤ t i - t j).trans (le_abs_self _)
      · simp only [not_lt.mpr hlt.le, ↓reduceIte]
        have := ht_sep i j hlt
        rw [abs_sub_comm]
        exact (by linarith : Δ * ((j.1 - i.1 : ℕ) : ℝ) ≤ t j - t i).trans (le_abs_self _)
    have hprod_ge : Δ ^ d * ∏ j ∈ Finset.univ.erase i,
        (if j.1 < i.1 then ((i.1 - j.1 : ℕ) : ℝ) else ((j.1 - i.1 : ℕ) : ℝ)) ≤
        ∏ j ∈ Finset.univ.erase i, |t i - t j| := by
      calc Δ ^ d * ∏ j ∈ Finset.univ.erase i,
              (if j.1 < i.1 then ((i.1 - j.1 : ℕ) : ℝ) else ((j.1 - i.1 : ℕ) : ℝ))
          = ∏ j ∈ Finset.univ.erase i,
              (Δ * if j.1 < i.1 then ((i.1 - j.1 : ℕ) : ℝ) else ((j.1 - i.1 : ℕ) : ℝ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
        _ ≤ ∏ j ∈ Finset.univ.erase i, |t i - t j| :=
            Finset.prod_le_prod₀ (fun j _ ↦ by split_ifs <;> positivity) hsep_each
    have hfac_prod : (i.1 ! : ℝ) * ((d - i.1)! : ℝ) = ∏ j ∈ Finset.univ.erase i,
        (if j.1 < i.1 then ((i.1 - j.1 : ℕ) : ℝ) else ((j.1 - i.1 : ℕ) : ℝ)) := by
      let L : Finset (Fin (d + 1)) := (Finset.univ.erase i).filter fun j ↦ j.1 < i.1
      let R : Finset (Fin (d + 1)) := (Finset.univ.erase i).filter fun j ↦ ¬ j.1 < i.1
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun j ↦ j.1 < i.1)]
      congr 1
      · have hL : ∏ j ∈ L, (if j.1 < i.1 then ((i.1 - j.1 : ℕ) : ℝ) else ((j.1 - i.1 : ℕ) : ℝ)) =
            ∏ m ∈ Finset.range i.1, ((m + 1 : ℕ) : ℝ) := by
          refine Finset.prod_bij (fun j _ ↦ i.1 - j.1 - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range]
            have := (Finset.mem_filter.mp hj).2; omega
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega)
          · intro m hm; rw [Finset.mem_range] at hm
            refine ⟨⟨i.1 - (m + 1), by omega⟩, ?_, by dsimp; omega⟩
            rw [Finset.mem_filter, Finset.mem_erase]
            exact ⟨⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
              by dsimp; omega⟩
          · intro j hj
            have hlt := (Finset.mem_filter.mp hj).2
            simp only [hlt, ↓reduceIte]; congr 1; omega
        rw [hL, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
      · have hR : ∏ j ∈ R, (if j.1 < i.1 then ((i.1 - j.1 : ℕ) : ℝ) else ((j.1 - i.1 : ℕ) : ℝ)) =
            ∏ m ∈ Finset.range (d - i.1), ((m + 1 : ℕ) : ℝ) := by
          refine Finset.prod_bij (fun j _ ↦ j.1 - i.1 - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range]
            have h1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
            have h2 := (Finset.mem_filter.mp hj).2
            have : j.1 ≠ i.1 := Fin.val_ne_of_ne h1
            omega
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hn1 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp hj₁).1).1
            have hn2 := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂).1).1
            exact Fin.ext (by omega)
          · intro m hm; rw [Finset.mem_range] at hm
            refine ⟨⟨i.1 + m + 1, by omega⟩, ?_, by dsimp; omega⟩
            rw [Finset.mem_filter, Finset.mem_erase]
            exact ⟨⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
              by dsimp; omega⟩
          · intro j hj
            have hge := (Finset.mem_filter.mp hj).2
            have hne := Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
            simp only [hge, ↓reduceIte]; congr 1; omega
        rw [hR, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    have hchoose : (d ! : ℝ) / (2 : ℝ) ^ d ≤ (i.1 ! : ℝ) * ((d - i.1)! : ℝ) := by
      have hc : d.choose i.1 ≤ 2 ^ d := by
        calc d.choose i.1 ≤ ∑ r ∈ Finset.range (d + 1), d.choose r :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr i.2)
          _ = 2 ^ d := Nat.sum_range_choose d
      have hid := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.2)
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by calc d ! = d.choose i.1 * (i.1 ! * (d - i.1)!) := by linarith
        _ ≤ 2 ^ d * (i.1 ! * (d - i.1)!) := Nat.mul_le_mul_right _ hc
        _ = i.1 ! * (d - i.1)! * 2 ^ d := by ring)
    calc Δ ^ d * ((d ! : ℝ) / (2 : ℝ) ^ d)
        ≤ Δ ^ d * ((i.1 ! : ℝ) * ((d - i.1)! : ℝ)) :=
          mul_le_mul_of_nonneg_left hchoose (by positivity)
      _ = Δ ^ d * ∏ j ∈ Finset.univ.erase i,
            (if j.1 < i.1 then ((i.1 - j.1 : ℕ) : ℝ) else ((j.1 - i.1 : ℕ) : ℝ)) := by
              rw [hfac_prod]
      _ ≤ ∏ j ∈ Finset.univ.erase i, |t i - t j| := hprod_ge
  have hq₁_bound : ∀ u : ℝ,
      |q₁.eval u| ≤ ε * (312 * (d : ℝ) / α) ^ d / (d ! : ℝ) * (|u| + 12) ^ d := by
    intro u
    have hdeg_lt : q₁.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq₁_deg)).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
    have hinterp := Lagrange.eq_interpolate (f := q₁) ht_inj hdeg_lt
    rw [Lagrange.interpolate_eq_sum] at hinterp
    have hev : q₁.eval u = ∑ i : Fin (d + 1),
        (q₁.eval (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j)) *
          ∏ j ∈ Finset.univ.erase i, (u - t j) := by
      have := congrArg (Polynomial.evalRingHom u) hinterp
      simpa only [map_sum, map_mul, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X] using this
    rw [hev]
    have hterm : ∀ i : Fin (d + 1),
        |(q₁.eval (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j)) *
          ∏ j ∈ Finset.univ.erase i, (u - t j)| ≤
        ε * (2 : ℝ) ^ d / (d ! : ℝ) * (78 * (d : ℝ) / α) ^ d * (|u| + 12) ^ d := by
      intro i
      rw [abs_mul, abs_div, Finset.abs_prod, Finset.abs_prod]
      have hqi : |q₁.eval (t i)| ≤ ε := (htB i).1
      have hden_pos : 0 < Δ ^ d * ((d ! : ℝ) / (2 : ℝ) ^ d) := by positivity
      have hden := hprod_lb i
      have hnum : ∏ j ∈ Finset.univ.erase i, |u - t j| ≤
          (Real.exp ((k : ℝ) / 12) * (|u| + 12)) ^ d := by
        have hcard : (Finset.univ.erase i : Finset (Fin (d + 1))).card = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        calc ∏ j ∈ Finset.univ.erase i, |u - t j|
            ≤ ∏ _j ∈ Finset.univ.erase i, (Real.exp ((k : ℝ) / 12) * (|u| + 12)) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
              have htj : |t j| < (k : ℝ) + 1 := (htB j).2.2
              have hexp1 : 1 + (k : ℝ) / 12 ≤ Real.exp ((k : ℝ) / 12) := by
                linarith [Real.add_one_le_exp ((k : ℝ) / 12)]
              have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((k : ℝ) / 12) := by
                linarith [show (0 : ℝ) ≤ (k : ℝ) / 12 by positivity]
              calc |u - t j| ≤ |u| + |t j| := abs_sub _ _
                _ ≤ |u| + ((k : ℝ) + 1) := by linarith
                _ ≤ Real.exp ((k : ℝ) / 12) * |u| + 12 * Real.exp ((k : ℝ) / 12) := by
                    nlinarith [abs_nonneg u]
                _ = Real.exp ((k : ℝ) / 12) * (|u| + 12) := by ring
          _ = (Real.exp ((k : ℝ) / 12) * (|u| + 12)) ^ d := by rw [Finset.prod_const, hcard]
      have hΔ_inv : Real.exp ((k : ℝ) / 12) / Δ ≤ 78 * (d : ℝ) / α := by
        dsimp only [Δ]
        rw [div_div_eq_mul_div, div_le_div_iff₀ hV_pos hα]
        have h2d1 : 2 * (d : ℝ) + 1 ≤ 3 * (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        calc Real.exp ((k : ℝ) / 12) * (2 * (d : ℝ) + 1) * α
            ≤ Real.exp ((k : ℝ) / 12) * (3 * (d : ℝ)) * α := by gcongr
          _ = 78 * (d : ℝ) * ((1 / 26 : ℝ) * Real.exp ((k : ℝ) / 12) * α) := by ring
          _ ≤ 78 * (d : ℝ) * V := mul_le_mul_of_nonneg_left hV_ge (by positivity)
      calc |q₁.eval (t i)| / (∏ j ∈ Finset.univ.erase i, |t i - t j|) *
              (∏ j ∈ Finset.univ.erase i, |u - t j|)
          ≤ (ε / (Δ ^ d * ((d ! : ℝ) / (2 : ℝ) ^ d))) *
              (Real.exp ((k : ℝ) / 12) * (|u| + 12)) ^ d := by
            refine mul_le_mul (div_le_div₀ hε.le hqi hden_pos hden) hnum
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        _ = ε * (2 : ℝ) ^ d / (d ! : ℝ) * (Real.exp ((k : ℝ) / 12) / Δ) ^ d * (|u| + 12) ^ d := by
            have hΔne : Δ ≠ 0 := hΔ_pos.ne'
            clear_value Δ
            rw [mul_pow, div_pow]; field_simp [hΔne]
        _ ≤ ε * (2 : ℝ) ^ d / (d ! : ℝ) * (78 * (d : ℝ) / α) ^ d * (|u| + 12) ^ d := by
            gcongr
    calc |∑ i : Fin (d + 1), (q₁.eval (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j)) *
            ∏ j ∈ Finset.univ.erase i, (u - t j)|
        ≤ ∑ i : Fin (d + 1), |(q₁.eval (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j)) *
            ∏ j ∈ Finset.univ.erase i, (u - t j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (d + 1),
            (ε * (2 : ℝ) ^ d / (d ! : ℝ) * (78 * (d : ℝ) / α) ^ d * (|u| + 12) ^ d) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((d + 1 : ℕ) : ℝ) *
            (ε * (2 : ℝ) ^ d / (d ! : ℝ) * (78 * (d : ℝ) / α) ^ d * (|u| + 12) ^ d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ d *
            (ε * (2 : ℝ) ^ d / (d ! : ℝ) * (78 * (d : ℝ) / α) ^ d * (|u| + 12) ^ d) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by
            have : d < 2 ^ d := Nat.lt_two_pow_self
            omega : d + 1 ≤ 2 ^ d)
      _ = ε * (312 * (d : ℝ) / α) ^ d / (d ! : ℝ) * (|u| + 12) ^ d := by
          rw [show (312 : ℝ) * (d : ℝ) / α = 2 * 2 * (78 * (d : ℝ) / α) by ring,
            mul_pow, mul_pow]
          ring
  -- Step 6: Integrate `q₁(u)²` against `ψ₀(u) ≤ 2 exp(-|u| / 6)` via
  -- `TauCeti.integral_pow_mul_exp_neg_mul_Ioi`.
  set C₀ : ℝ := ε * (312 * (d : ℝ) / α) ^ d / (d ! : ℝ)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hint_exp : Integrable (fun u : ℝ ↦ (|u| +
    12) ^ (2 * d) * (2 * Real.exp (-|u| / 6))) volume := by
    have hIoi : IntegrableOn (fun u : ℝ ↦ (u + 12) ^ (2 * d) * (2 * Real.exp (-u / 6)))
        (Set.Ioi (0 : ℝ)) volume := by
      let f : ℝ → ℝ := fun v ↦ v ^ (2 * d) * Real.exp (-((1 / 6 : ℝ) * v))
      have hshift : IntegrableOn f (Set.Ioi (0 : ℝ)) volume :=
        TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (2 * d) (by norm_num)
      have h12 : IntegrableOn f (Set.Ioi (12 : ℝ)) volume :=
        hshift.mono_set (Set.Ioi_subset_Ioi (by norm_num))
      have h12_ind : Integrable ((Set.Ioi (12 : ℝ)).indicator f) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr h12
      have hcomp_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ f (u +
        12))) volume := by
        refine (h12_ind.comp_add_right (12 : ℝ)).congr (Eventually.of_forall fun u ↦ ?_)
        by_cases hu : 0 < u
        · have h12u : 12 < u + 12 := by linarith
          simp [Set.indicator, hu, h12u]
        · have h12u : ¬ (12 < u + 12) := by linarith
          simp [Set.indicator, hu, h12u]
      have hcomp : IntegrableOn (fun u : ℝ ↦ f (u + 12)) (Set.Ioi (0 : ℝ)) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mp hcomp_ind
      refine IntegrableOn.congr_fun (hcomp.const_mul (2 * Real.exp 2)) (fun u _ ↦ ?_)
        measurableSet_Ioi
      dsimp only [f]
      rw [show (2 : ℝ) * Real.exp 2 * ((u + 12) ^ (2 * d) * Real.exp (-((1 / 6 : ℝ) * (u + 12)))) =
        (u + 12) ^ (2 * d) * (2 * (Real.exp 2 * Real.exp (-((1 / 6 : ℝ) * (u + 12))))) by ring,
        ← Real.exp_add]
      congr 3; ring
    have hIic : IntegrableOn (fun u : ℝ ↦ (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6)))
        (Set.Iic (0 : ℝ)) volume := by
      let g0 : ℝ → ℝ := fun u ↦ (u + 12) ^ (2 * d) * (2 * Real.exp (-u / 6))
      have hici : IntegrableOn g0 (Set.Ici (0 : ℝ)) volume :=
        (integrableOn_Ici_iff_integrableOn_Ioi (f := g0)).mpr hIoi
      have hind : Integrable ((Set.Ici (0 : ℝ)).indicator g0) volume :=
        (integrable_indicator_iff measurableSet_Ici).mpr hici
      have hneg_ind : Integrable ((Set.Iic (0 : ℝ)).indicator
          (fun u : ℝ ↦ (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6)))) volume := by
        refine (hind.comp_neg).congr (Eventually.of_forall fun u ↦ ?_)
        by_cases hu : u ≤ 0
        · have hneg_ge : 0 ≤ -u := by linarith
          simp [Set.indicator, hu, hneg_ge, g0, abs_of_nonpos hu]
        · have hneg_not : ¬ (0 ≤ -u) := by linarith
          simp [Set.indicator, hu, hneg_not]
      exact (integrable_indicator_iff measurableSet_Iic).mp hneg_ind
    have hIoi' : IntegrableOn (fun u : ℝ ↦ (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6)))
        (Set.Ioi (0 : ℝ)) volume := by
      refine hIoi.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      simp only [Set.mem_Ioi] at hu
      rw [abs_of_pos hu]
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by
      ext x; simp]
    exact hIic.union hIoi'
  have hint_exp_val : ∫ u : ℝ, (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6)) ≤
      24 * Real.exp 2 * (6 : ℝ) ^ (2 * d) * ((2 * d)! : ℝ) := by
    have hsplit : ∫ u : ℝ, (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6)) =
        (∫ u in Set.Iic (0 : ℝ), (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6))) +
        (∫ u in Set.Ioi (0 : ℝ), (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6))) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_exp.integrableOn hint_exp.integrableOn,
        show Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ by ext x; simp,
        setIntegral_univ]
    have hsymm : (∫ u in Set.Iic (0 : ℝ), (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6))) =
        ∫ u in Set.Ioi (0 : ℝ), (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6)) := by
      have h1 := integral_comp_neg_Iic (f :=
        fun u : ℝ ↦ (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6))) 0
      simp only [neg_zero, abs_neg] at h1
      exact h1
    rw [hsplit, hsymm, ← two_mul]
    have hpos_eq : ∫ u in Set.Ioi (0 : ℝ), (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6)) =
        2 * Real.exp 2 * ∫ v in Set.Ioi (12 : ℝ), v ^ (2 * d) * Real.exp (-((1 / 6 : ℝ) * v)) := by
      let g : ℝ → ℝ := fun v ↦ 2 * Real.exp 2 * (v ^ (2 * d) * Real.exp (-((1 / 6 : ℝ) * v)))
      rw [← integral_const_mul]
      have hshift : ∫ u in Set.Ioi (0 : ℝ), g (u + 12) = ∫ v in Set.Ioi (12 : ℝ), g v := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_add_right_eq_self ((Set.Ioi (12 : ℝ)).indicator g) (12 : ℝ)]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        by_cases hu : 0 < u
        · have h12u : 12 < u + 12 := by linarith
          simp [Set.indicator, hu, h12u]
        · have h12u : ¬ (12 < u + 12) := by linarith
          simp [Set.indicator, hu, h12u]
      rw [← hshift]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      dsimp only [g]
      rw [abs_of_pos hu]
      rw [show 2 * Real.exp 2 * ((u + 12) ^ (2 * d) * Real.exp (-((1 / 6 : ℝ) * (u + 12)))) =
        (u + 12) ^ (2 * d) * (2 * (Real.exp 2 * Real.exp (-((1 / 6 : ℝ) * (u + 12))))) by ring,
        ← Real.exp_add]
      congr 3; ring
    rw [hpos_eq]
    have hmono : ∫ v in Set.Ioi (12 : ℝ), v ^ (2 * d) * Real.exp (-((1 / 6 : ℝ) * v)) ≤
        ∫ v in Set.Ioi (0 : ℝ), v ^ (2 * d) * Real.exp (-((1 / 6 : ℝ) * v)) :=
      setIntegral_mono_set (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (2 * d) (by norm_num))
        (ae_of_all _ fun v ↦ mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg v) d)
          (Real.exp_pos _).le)
        (Eventually.of_forall (Set.Ioi_subset_Ioi (by norm_num)))
    calc 2 * (2 * Real.exp 2 * ∫ v in Set.Ioi (12 : ℝ), v ^ (2 * d) * Real.exp (-((1 / 6 : ℝ) * v)))
        ≤ 2 * (2 * Real.exp 2 * ∫ v in Set.Ioi (0 : ℝ),
          v ^ (2 * d) * Real.exp (-((1 / 6 : ℝ) * v))) := by
          gcongr
      _ = 4 * Real.exp 2 * (((2 * d)! : ℝ) / ((1 / 6 : ℝ) ^ (2 * d + 1))) := by
          rw [TauCeti.integral_pow_mul_exp_neg_mul_Ioi (2 * d) (by norm_num)]; ring
      _ = 24 * Real.exp 2 * (6 : ℝ) ^ (2 * d) * ((2 * d)! : ℝ) := by
          rw [one_div, inv_pow, div_inv_eq_mul, pow_succ]; ring
  have hint_q₁_le : ∫ u : ℝ, (q₁.eval u) ^ 2 ∂(volume.withDensity ψ₀) ≤
      C₀ ^ 2 * (24 * Real.exp 2 * (6 : ℝ) ^ (2 * d) * ((2 * d)! : ℝ)) := by
    have hpt : ∀ u : ℝ, (ψ₀ u).toReal * (q₁.eval u) ^ 2 ≤
        C₀ ^ 2 * ((|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6))) := fun u ↦ by
      have hq2 : (q₁.eval u) ^ 2 ≤ C₀ ^ 2 * (|u| + 12) ^ (2 * d) := by
        calc (q₁.eval u) ^ 2 = |q₁.eval u| ^ 2 := (sq_abs _).symm
          _ ≤ (C₀ * (|u| + 12) ^ d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hq₁_bound u) 2
          _ = C₀ ^ 2 * (|u| + 12) ^ (2 * d) := by rw [mul_pow, ← pow_mul, mul_comm d 2]
      have hψr : (ψ₀ u).toReal ≤ 2 * Real.exp (-|u| / 6) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hψ_exp u)
      calc (ψ₀ u).toReal * (q₁.eval u) ^ 2
          ≤ (2 * Real.exp (-|u| / 6)) * (C₀ ^ 2 * (|u| + 12) ^ (2 * d)) :=
            mul_le_mul hψr hq2 (sq_nonneg _) (by positivity)
        _ = C₀ ^ 2 * ((|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6))) := by ring
    have hψ_ae_lt : ∀ᵐ u ∂volume, ψ₀ u < ∞ :=
      Eventually.of_forall fun u ↦ lt_of_le_of_lt (hψ_le1 u) ENNReal.one_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hψm hψ_ae_lt]
    simp_rw [smul_eq_mul]
    have hint_lhs : Integrable (fun u : ℝ ↦ (ψ₀ u).toReal * (q₁.eval u) ^ 2) volume := by
      refine (hint_exp.const_mul (C₀ ^ 2)).mono' ?_ (Eventually.of_forall fun u ↦ ?_)
      · exact ((hψm.ennreal_toReal).aestronglyMeasurable).mul
          (q₁.continuous.pow 2).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
        exact hpt u
    calc ∫ u : ℝ, (ψ₀ u).toReal * (q₁.eval u) ^ 2
        ≤ ∫ u : ℝ, C₀ ^ 2 * ((|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6))) :=
          integral_mono hint_lhs (hint_exp.const_mul (C₀ ^ 2)) hpt
      _ = C₀ ^ 2 * ∫ u : ℝ, (|u| + 12) ^ (2 * d) * (2 * Real.exp (-|u| / 6)) :=
          integral_const_mul _ _
      _ ≤ C₀ ^ 2 * (24 * Real.exp 2 * (6 : ℝ) ^ (2 * d) * ((2 * d)! : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_exp_val (sq_nonneg C₀)
  -- Transport integral back from `volume.withDensity ψ₀` to `volume.withDensity ρ` via `hT_map`.
  have hint_eq : ∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity ρ) =
      ∫ u : ℝ, (q₁.eval u) ^ 2 ∂(volume.withDensity ψ₀) := by
    have hcont_q2 : Continuous (fun t : ℝ ↦ (q.eval t) ^ 2) := (continuous_pow 2).comp q.continuous
    rw [← hT_map, integral_map hT_meas.aemeasurable hcont_q2.aestronglyMeasurable]
    simp_rw [← hq₁_eval]
  rw [hint_eq]
  refine (Real.sqrt_le_sqrt hint_q₁_le).trans ?_
  have hcomb : C₀ ^ 2 * (24 * Real.exp 2 * (6 : ℝ) ^ (2 * d) * ((2 * d)! : ℝ)) ≤
      (ε * (56160 * (d : ℝ) / α) ^ d) ^ 2 := by
    have h24e : 24 * Real.exp 2 ≤ (15 : ℝ) ^ (2 * d) := by
      have h1 : 24 * Real.exp 2 ≤ 225 := by linarith [exp_two_lt_nine]
      have h2 : (225 : ℝ) ≤ (15 : ℝ) ^ (2 * d) := by
        calc (225 : ℝ) = (15 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (15 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact h1.trans h2
    have hbinom : ((2 * d)! : ℝ) / ((d ! : ℝ) ^ 2) ≤ (2 : ℝ) ^ (2 * d) := by
      have hc : (2 * d).choose d ≤ 2 ^ (2 * d) := by
        calc (2 * d).choose d ≤ ∑ r ∈ Finset.range (2 * d + 1), (2 * d).choose r :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ (2 * d) := Nat.sum_range_choose (2 * d)
      have hid := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2 * d by omega)
      rw [show 2 * d - d = d by omega] at hid
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by calc (2 * d)! = (2 * d).choose d * (d ! * d !) := by linarith
        _ ≤ 2 ^ (2 * d) * (d ! * d !) := Nat.mul_le_mul_right _ hc
        _ = 2 ^ (2 * d) * d ! ^ 2 := by ring)
    dsimp only [C₀]
    calc (ε * (312 * (d : ℝ) / α) ^ d / (d ! : ℝ)) ^ 2 *
            (24 * Real.exp 2 * (6 : ℝ) ^ (2 * d) * ((2 * d)! : ℝ))
        = ε ^ 2 * ((312 * (d : ℝ) / α) ^ d) ^ 2 *
            (24 * Real.exp 2) * (6 : ℝ) ^ (2 * d) * (((2 * d)! : ℝ) / ((d ! : ℝ) ^ 2)) := by
          rw [div_pow, mul_pow]; ring
      _ ≤ ε ^ 2 * ((312 * (d : ℝ) / α) ^ d) ^ 2 *
            ((15 : ℝ) ^ (2 * d)) * (6 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (2 * d) := by
          gcongr
      _ = (ε * (56160 * (d : ℝ) / α) ^ d) ^ 2 := by
          rw [mul_pow, show (56160 : ℝ) * (d : ℝ) / α = (312 * (d : ℝ) / α) * (15 * 6 * 2) by ring,
            mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
          simp only [← pow_mul, mul_comm 2 d]; ring
  exact (Real.sqrt_le_sqrt hcomb).trans (by rw [Real.sqrt_sq (by positivity)])

/-- Corollary of `carbery_wright_1d_L2` in direct probability form. -/
theorem carbery_wright_1d {ρ : ℝ → ℝ≥0∞} (hρm : Measurable ρ)
    (hρ : TauCeti.LogConcave ρ) (hprob : ∫⁻ t : ℝ, ρ t = 1)
    {d : ℕ} (hd : 1 ≤ d) (q : ℝ[X]) (hq : q.natDegree ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hnorm : 0 < Real.sqrt (∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity ρ))) :
    (volume.withDensity ρ).real {t : ℝ | |q.eval t| ≤ ε} ≤
      56160 * (d : ℝ) *
        (ε / Real.sqrt (∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity ρ))) ^ (1 / (d : ℝ)) := by
  set α := (volume.withDensity ρ).real {t : ℝ | |q.eval t| ≤ ε}
  by_cases hα0 : α = 0
  · rw [hα0]; positivity
  have hα : 0 < α := lt_of_le_of_ne measureReal_nonneg (Ne.symm hα0)
  have hL2 := carbery_wright_1d_L2 hρm hρ hprob hd q hq hε hα
  set N := Real.sqrt (∫ t : ℝ, (q.eval t) ^ 2 ∂(volume.withDensity ρ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpow : α ^ d ≤ (56160 * (d : ℝ)) ^ d * (ε / N) := by
    change N ≤ ε * (56160 * (d : ℝ) / α) ^ d at hL2
    rw [div_pow] at hL2
    have h2 : N * α ^ d ≤ ε * (56160 * (d : ℝ)) ^ d := by
      have := mul_le_mul_of_nonneg_right hL2 (pow_nonneg hα.le d)
      rwa [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero d hα.ne')] at this
    rw [mul_div_assoc', le_div_iff₀ hnorm]; linarith
  have hrpow := Real.rpow_le_rpow (pow_nonneg hα.le d) hpow (by positivity : 0 ≤ 1 / (d : ℝ))
  rw [← Real.rpow_natCast α d, ← Real.rpow_mul hα.le,
    mul_one_div_cancel hd_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hrpow
  exact hrpow


end Papers.arxiv_2504_10904
