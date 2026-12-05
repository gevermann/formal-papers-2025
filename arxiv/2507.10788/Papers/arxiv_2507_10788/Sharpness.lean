module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "A note on the Muckenhoupt class $A_1(\mathbb{R})$", arXiv:2507.10788,
   https://arxiv.org/abs/2507.10788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10788.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Extremal Power Weight and Sharpness of the $A_1$ Reverse Hölder Inequality

This module formalizes the sharpness analysis in Section 2 of Nikolidakis and Tolias
(`arXiv:2507.10788`), showing that for every $c > 1$, the power weight
$\varphi_c(t) = t^{-1 + 1/c}$ on $(0, 1)$ has exact $A_1$-constant $[\varphi_c]_{A_1} = c$,
achieves exact equality in the reverse Hölder inequality for every $p \in [1, \frac{c}{c - 1})$,
and fails to be $L^p$-integrable on $(0, 1)$ for every $p \ge \frac{c}{c - 1}$.

## Main declarations

* `Papers.arxiv_2507_10788.extremalWeight`: the extremal weight
  $\varphi_c(t) = t^{-1 + 1/c}$ supported on $(0, 1)$.
* `Papers.arxiv_2507_10788.extremalWeight_pos_on_Ioo`,
  `Papers.arxiv_2507_10788.strictAntiOn_extremalWeight`: positivity on $(0, 1)$ and strict
  monotonicity on $(0, 1)$ for $c > 1$.
* `Papers.arxiv_2507_10788.integrableOn_extremalWeight`,
  `Papers.arxiv_2507_10788.integral_extremalWeight`,
  `Papers.arxiv_2507_10788.setIntegral_Ioo_zero_extremalWeight`: integrability and exact
  averages $\int_0^1 \varphi_c = c$ and $\frac{1}{t}\int_0^t \varphi_c = c\,\varphi_c(t)$.
* `Papers.arxiv_2507_10788.isEssInfA1On_extremalWeight`,
  `Papers.arxiv_2507_10788.isMuckenhouptOneWith_extremalWeight`,
  `Papers.arxiv_2507_10788.muckenhouptOneConst_extremalWeight`,
  `Papers.arxiv_2507_10788.essInfA1Const_extremalWeight`: membership in $A_1((0, 1), c)$ and
  exact characteristic $[\varphi_c]_{A_1} = c$.
* `Papers.arxiv_2507_10788.integrableOn_extremalWeight_rpow`,
  `Papers.arxiv_2507_10788.integral_extremalWeight_rpow`,
  `Papers.arxiv_2507_10788.sharpness_reverseHolder`,
  `Papers.arxiv_2507_10788.best_constant_reverseHolder`: exact $L^p$-moments, equality in the
  reverse Hölder inequality, and optimality of the constant for $c > 1$ and $p < \frac{c}{c - 1}$.
* `Papers.arxiv_2507_10788.not_integrableOn_extremalWeight_rpow_of_ge`: failure of
  $L^p$-integrability on $(0, 1)$ for $p \ge \frac{c}{c - 1}$.

## Source correspondence

* `weights.tex` (`arXiv:2507.10788`): `\label{eq:1p5}` sharpness
  (Theorem 1.1, second part, and Section 2, final paragraph).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_10788

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

/-! ### 1. Definition, Positivity, and Strict Monotonicity of $\varphi_c$ -/

section Definition

/-- The extremal power weight $\varphi_c(t) = t^{-1 + 1/c}$ on $(0, 1)$, extended by $0$ outside
$(0, 1)$. -/
@[expose] noncomputable def extremalWeight (c : ℝ) (t : ℝ) : ℝ :=
  if t ∈ Ioo (0 : ℝ) 1 then t ^ (-1 + 1 / c) else 0

/-- Definitional unfolding of `extremalWeight`. -/
theorem extremalWeight_def (c : ℝ) (t : ℝ) :
    extremalWeight c t = if t ∈ Ioo (0 : ℝ) 1 then t ^ (-1 + 1 / c) else 0 := rfl

/-- Evaluation of `extremalWeight c` on $(0, 1)$. -/
@[simp]
theorem extremalWeight_apply_of_mem {c t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    extremalWeight c t = t ^ (-1 + 1 / c) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `extremalWeight c` outside $(0, 1)$. -/
@[simp]
theorem extremalWeight_apply_of_notMem {c t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    extremalWeight c t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Nonnegativity of `extremalWeight c` everywhere on $\mathbb{R}$. -/
theorem extremalWeight_nonneg (c t : ℝ) : 0 ≤ extremalWeight c t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [extremalWeight_apply_of_mem ht]
    exact Real.rpow_nonneg ht.1.le _
  · rw [extremalWeight_apply_of_notMem ht]

/-- Strict positivity of `extremalWeight c` on $(0, 1)$. -/
theorem extremalWeight_pos_on_Ioo (c : ℝ) :
    ∀ t ∈ Ioo (0 : ℝ) 1, 0 < extremalWeight c t := by
  intro t ht
  rw [extremalWeight_apply_of_mem ht]
  exact Real.rpow_pos_of_pos ht.1 _

/-- For $c > 1$, the exponent $-1 + 1/c$ is strictly negative. -/
private lemma neg_one_add_one_div_neg {c : ℝ} (hc : 1 < c) : -1 + 1 / c < 0 := by
  have hc_pos : 0 < c := by linarith
  have h1 : 1 / c < 1 := (div_lt_one hc_pos).mpr hc
  linarith

/-- For $c > 1$, the exponent $-1 + 1/c$ satisfies $-1 < -1 + 1/c$. -/
private lemma neg_one_lt_neg_one_add_one_div {c : ℝ} (hc : 1 < c) : -1 < -1 + 1 / c := by
  have hpos : 0 < 1 / c := one_div_pos.mpr (by linarith)
  linarith

/-- For $c > 1$, `extremalWeight c` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_extremalWeight {c : ℝ} (hc : 1 < c) :
    StrictAntiOn (extremalWeight c) (Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  rw [extremalWeight_apply_of_mem hs, extremalWeight_apply_of_mem ht]
  exact Real.rpow_lt_rpow_of_neg hs.1 hst (neg_one_add_one_div_neg hc)

end Definition

/-! ### 2. Integrability and Exact Averages on $(0, t)$ and $(0, 1)$ -/

section Integrals

/-- Integrability of `extremalWeight c` on $(0, t)$ for $c > 1$ and $0 < t \le 1$. -/
private lemma integrableOn_Ioo_zero_extremalWeight {c t : ℝ} (hc : 1 < c)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IntegrableOn (extremalWeight c) (Ioo (0 : ℝ) t) := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-1 + 1 / c)) (Ioo (0 : ℝ) t) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff ht0).mpr (neg_one_lt_neg_one_add_one_div hc)
  refine hint.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  exact (extremalWeight_apply_of_mem (Ioo_subset_Ioo le_rfl ht1 hu)).symm

/-- Exact integral $\int_0^t \varphi_c(u)\,du = c\,t^{1/c}$ for $c > 1$ and $0 < t \le 1$. -/
private lemma integral_Ioo_zero_extremalWeight {c t : ℝ} (hc : 1 < c)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ u in Ioo (0 : ℝ) t, extremalWeight c u) = c * t ^ (1 / c) := by
  have hc_pos : 0 < c := by linarith
  have h1c_pos : 0 < 1 / c := one_div_pos.mpr hc_pos
  have hexp : (-1 + 1 / c) + 1 = 1 / c := by ring
  have hcongr : (∫ u in Ioo (0 : ℝ) t, extremalWeight c u) =
      ∫ u in Ioo (0 : ℝ) t, u ^ (-1 + 1 / c) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      extremalWeight_apply_of_mem (Ioo_subset_Ioo le_rfl ht1 hu)
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le,
    integral_rpow (Or.inl (neg_one_lt_neg_one_add_one_div hc)), hexp,
    Real.zero_rpow h1c_pos.ne', sub_zero, div_eq_mul_inv, one_div, inv_inv, mul_comm]

/-- For $c > 1$, `extremalWeight c` is integrable on $(0, 1)$. -/
theorem integrableOn_extremalWeight {c : ℝ} (hc : 1 < c) :
    IntegrableOn (extremalWeight c) (Ioo (0 : ℝ) 1) :=
  integrableOn_Ioo_zero_extremalWeight hc zero_lt_one le_rfl

/-- For $c > 1$, $\int_0^1 \varphi_c(t)\,dt = c$. -/
theorem integral_extremalWeight {c : ℝ} (hc : 1 < c) :
    (∫ t in Ioo (0 : ℝ) 1, extremalWeight c t) = c := by
  rw [integral_Ioo_zero_extremalWeight hc zero_lt_one le_rfl, Real.one_rpow, mul_one]

/-- For $c > 1$ and every $t \in (0, 1)$, $\frac{1}{t}\int_0^t \varphi_c(u)\,du = c\,\varphi_c(t)$.
-/
theorem setIntegral_Ioo_zero_extremalWeight {c t : ℝ} (hc : 1 < c) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (⨍ u in Ioo (0 : ℝ) t, extremalWeight c u) = c * extremalWeight c t := by
  have hvol : volume.real (Ioo (0 : ℝ) t) = t := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.1.le]
  rw [setAverage_eq, smul_eq_mul, hvol,
    integral_Ioo_zero_extremalWeight hc ht.1 ht.2.le, extremalWeight_apply_of_mem ht]
  have hpow : t⁻¹ * t ^ (1 / c) = t ^ (-1 + 1 / c) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht.1]
  calc t⁻¹ * (c * t ^ (1 / c)) = c * (t⁻¹ * t ^ (1 / c)) := by ring
    _ = c * t ^ (-1 + 1 / c) := by rw [hpow]

end Integrals

/-! ### 3. $A_1$-Condition and Exact $A_1$-Constant $[\varphi_c]_{A_1} = c$ -/

section A1Constant

/-- On any subinterval $(a, b) \subseteq (0, 1)$, the average of $\varphi_c$ is bounded by
$c \cdot b^{-1 + 1/c}$. -/
private lemma setAverage_Ioo_le_mul_rpow_right {c a b : ℝ} (hc : 1 < c)
    (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    (⨍ x in Ioo a b, extremalWeight c x) ≤ c * b ^ (-1 + 1 / c) := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hvol_ab : volume.real (Ioo a b) = b - a := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le]
  have hvol_0b : volume.real (Ioo (0 : ℝ) b) = b := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hb_pos.le]
  have havg_0b : (⨍ x in Ioo (0 : ℝ) b, extremalWeight c x) = c * b ^ (-1 + 1 / c) := by
    rw [setAverage_eq, smul_eq_mul, hvol_0b, integral_Ioo_zero_extremalWeight hc hb_pos hb]
    have hpow : b⁻¹ * b ^ (1 / c) = b ^ (-1 + 1 / c) := by
      rw [← Real.rpow_neg_one b, ← Real.rpow_add hb_pos]
    calc b⁻¹ * (c * b ^ (1 / c)) = c * (b⁻¹ * b ^ (1 / c)) := by ring
      _ = c * b ^ (-1 + 1 / c) := by rw [hpow]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact havg_0b.le
  · have ha_mem : a ∈ Ioo (0 : ℝ) 1 := ⟨ha_pos, lt_of_lt_of_le hab hb⟩
    have hint_0b : IntegrableOn (extremalWeight c) (Ioo (0 : ℝ) b) :=
      integrableOn_Ioo_zero_extremalWeight hc hb_pos hb
    have hint_0a : IntegrableOn (extremalWeight c) (Ioo (0 : ℝ) a) :=
      hint_0b.mono_set (Ioo_subset_Ioo le_rfl hab.le)
    have hint_ab : IntegrableOn (extremalWeight c) (Ioo a b) :=
      hint_0b.mono_set (Ioo_subset_Ioo ha le_rfl)
    have hsplit : (∫ x in Ioo (0 : ℝ) a, extremalWeight c x) +
        (∫ x in Ioo a b, extremalWeight c x) = ∫ x in Ioo (0 : ℝ) b, extremalWeight c x := by
      have hi0a : IntervalIntegrable (extremalWeight c) volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr hint_0a
      have hiab : IntervalIntegrable (extremalWeight c) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hint_ab
      have h_adj := intervalIntegral.integral_add_adjacent_intervals hi0a hiab
      rwa [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hb_pos.le, integral_Ioc_eq_integral_Ioo] at h_adj
    have hle_0a : a * extremalWeight c a ≤ ∫ x in Ioo (0 : ℝ) a, extremalWeight c x := by
      have hconst : (∫ _ in Ioo (0 : ℝ) a, extremalWeight c a) = a * extremalWeight c a := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal ha, smul_eq_mul]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hint_0a
        measurableSet_Ioo fun x hx ↦ ?_
      exact (strictAntiOn_extremalWeight hc (Ioo_subset_Ioo le_rfl (lt_of_lt_of_le hab hb).le hx)
        ha_mem hx.2).le
    have hle_ab : (∫ x in Ioo a b, extremalWeight c x) ≤ (b - a) * extremalWeight c a := by
      have hconst : (∫ _ in Ioo a b, extremalWeight c a) = (b - a) * extremalWeight c a := by
        rw [setIntegral_const, hvol_ab, smul_eq_mul]
      rw [← hconst]
      refine setIntegral_mono_on hint_ab (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        measurableSet_Ioo fun x hx ↦ ?_
      exact (strictAntiOn_extremalWeight hc ha_mem (Ioo_subset_Ioo ha hb hx) hx.1).le
    have hcross : b * (∫ x in Ioo a b, extremalWeight c x) ≤
        (b - a) * (∫ x in Ioo (0 : ℝ) b, extremalWeight c x) := by
      nlinarith
    have havg_le : (⨍ x in Ioo a b, extremalWeight c x) ≤
        ⨍ x in Ioo (0 : ℝ) b, extremalWeight c x := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol_ab, hvol_0b,
        inv_mul_le_iff₀ hba_pos, ← mul_assoc, mul_comm (b - a) b⁻¹, mul_assoc,
        le_inv_mul_iff₀ hb_pos]
      linarith
    exact havg_le.trans havg_0b.le

/-- Boundedness and coboundedness of `extremalWeight c` on any open subinterval `(a, b)`. -/
private lemma extremalWeight_isBounded_cobounded {c a b : ℝ} (hab : a < b)
    (hint : IntegrableOn (extremalWeight c) (Ioo a b)) :
    IsBoundedUnder (· ≥ ·) (ae (volume.restrict (Ioo a b))) (extremalWeight c) ∧
      IsCoboundedUnder (· ≥ ·) (ae (volume.restrict (Ioo a b))) (extremalWeight c) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hbdd : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (Ioo a b))) (extremalWeight c) :=
    ⟨0, by
      rw [eventually_map, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun x _ ↦ extremalWeight_nonneg c x⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) (ae (volume.restrict (Ioo a b))) (extremalWeight c) := by
    refine ⟨(⨍ x in Ioo a b, extremalWeight c x) + 1, fun m hm ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hae : ∀ᵐ x ∂volume.restrict (Ioo a b),
        (⨍ y in Ioo a b, extremalWeight c y) + 1 ≤ extremalWeight c x := by
      filter_upwards [hm] with x hx
      exact le_trans hlt.le hx
    have hint_le : (∫ x in Ioo a b, ((⨍ y in Ioo a b, extremalWeight c y) + 1)) ≤
        ∫ x in Ioo a b, extremalWeight c x :=
      integral_mono_ae (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hint hae
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba_pos.le,
      smul_eq_mul] at hint_le
    have havg_mul : (b - a) * (⨍ y in Ioo a b, extremalWeight c y) =
        ∫ y in Ioo a b, extremalWeight c y := by
      rw [setAverage_eq, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal hba_pos.le, mul_inv_cancel_left₀ hba_pos.ne']
    nlinarith
  exact ⟨hbdd, hcobdd⟩

/-- For $c > 1$, `extremalWeight c` satisfies the essential-infimum $A_1((0, 1), c)$ condition. -/
theorem isEssInfA1On_extremalWeight {c : ℝ} (hc : 1 < c) :
    IsEssInfA1On (Ioo (0 : ℝ) 1) c (extremalWeight c) := by
  intro a b hab hsub
  have hc_pos : 0 < c := by linarith
  have hcl : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    rw [← closure_Ioo hab.ne, ← closure_Ioo zero_ne_one]
    exact closure_mono hsub
  have ha : 0 ≤ a := (hcl (left_mem_Icc.mpr hab.le)).1
  have hb : b ≤ 1 := (hcl (right_mem_Icc.mpr hab.le)).2
  obtain ⟨_, hcobdd⟩ := extremalWeight_isBounded_cobounded hab
    ((integrableOn_extremalWeight hc).mono_set hsub)
  have hae_lb : ∀ᵐ x ∂volume.restrict (Ioo a b),
      b ^ (-1 + 1 / c) ≤ extremalWeight c x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [extremalWeight_apply_of_mem (hsub hx)]
    exact (Real.rpow_lt_rpow_of_neg (lt_of_le_of_lt ha hx.1) hx.2
      (neg_one_add_one_div_neg hc)).le
  have hess_ge : b ^ (-1 + 1 / c) ≤ essInf (extremalWeight c) (volume.restrict (Ioo a b)) :=
    le_essInf_of_ae_le _ hae_lb
  exact (setAverage_Ioo_le_mul_rpow_right hc hab ha hb).trans
    (mul_le_mul_of_nonneg_left hess_ge hc_pos.le)

/-- For $c > 1$, `fun t ↦ ENNReal.ofReal (extremalWeight c t)` satisfies `IsMuckenhouptOneWith`
with constant `c` on $(0, 1)$. -/
theorem isMuckenhouptOneWith_extremalWeight {c : ℝ} (hc : 1 < c) :
    MeasureTheory.IsMuckenhouptOneWith ⟨c, by linarith⟩ (volume.restrict (Ioo (0 : ℝ) 1))
      (fun t ↦ ENNReal.ofReal (extremalWeight c t)) :=
  (isEssInfA1On_iff_isMuckenhouptOneWith
    (fun t _ ↦ extremalWeight_nonneg c t) (integrableOn_extremalWeight hc)).mp
    (isEssInfA1On_extremalWeight hc)

/-- Exact Muckenhoupt $A_1$-constant $[\varphi_c]_{A_1} = c$ for $c > 1$. -/
theorem muckenhouptOneConst_extremalWeight {c : ℝ} (hc : 1 < c) :
    MeasureTheory.muckenhouptOneConst (volume.restrict (Ioo (0 : ℝ) 1))
      (fun t ↦ ENNReal.ofReal (extremalWeight c t)) = ENNReal.ofReal c := by
  have hc_pos : 0 < c := by linarith
  refine le_antisymm ?_ ?_
  · rw [ENNReal.ofReal_eq_coe_nnreal hc_pos.le]
    exact sInf_le (isMuckenhouptOneWith_extremalWeight hc)
  · rw [MeasureTheory.muckenhouptOneConst_def]
    refine le_sInf fun K hK ↦ ?_
    rcases eq_top_or_lt_top K with rfl | hK_lt
    · exact le_top
    · lift K to ℝ≥0 using hK_lt.ne
      have hEss : IsEssInfA1On (Ioo (0 : ℝ) 1) (K : ℝ) (extremalWeight c) :=
        (isEssInfA1On_iff_isMuckenhouptOneWith
          (fun t _ ↦ extremalWeight_nonneg c t) (integrableOn_extremalWeight hc)).mpr hK
      have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hsub_half : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 :=
        Ioo_subset_Ioo le_rfl (by norm_num)
      have havg := hEss 0 (1 / 2) (by norm_num) hsub_half
      rw [setIntegral_Ioo_zero_extremalWeight hc hhalf] at havg
      obtain ⟨hbdd, _⟩ := extremalWeight_isBounded_cobounded (a := (0 : ℝ)) (b := 1 / 2)
        (by norm_num) ((integrableOn_extremalWeight hc).mono_set hsub_half)
      have hess_le : essInf (extremalWeight c) (volume.restrict (Ioo (0 : ℝ) (1 / 2))) ≤
          extremalWeight c (1 / 2) := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (-1 + 1 / c)) (1 / 2) :=
          Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
        let δ' : ℝ := min δ (1 / 4)
        have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
        have hsub' : Ioo ((1 / 2 : ℝ) - δ') (1 / 2) ⊆ Ioo (0 : ℝ) (1 / 2) :=
          Ioo_subset_Ioo (by linarith [min_le_right δ (1 / 4 : ℝ)]) le_rfl
        have hvol_ne0 : volume (Ioo ((1 / 2 : ℝ) - δ') (1 / 2)) ≠ 0 := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_eq_zero.not.mpr (not_le.mpr (by linarith))
        have hne : NeZero (volume.restrict (Ioo ((1 / 2 : ℝ) - δ') (1 / 2))) :=
          ⟨fun h ↦ hvol_ne0 (by
            have h1 := Measure.restrict_apply_self volume (Ioo ((1 / 2 : ℝ) - δ') (1 / 2))
            rw [h] at h1
            exact h1.symm)⟩
        have hae : ∀ᵐ x ∂volume.restrict (Ioo ((1 / 2 : ℝ) - δ') (1 / 2)),
            essInf (extremalWeight c) (volume.restrict (Ioo (0 : ℝ) (1 / 2))) ≤
              extremalWeight c x ∧ x ∈ Ioo ((1 / 2 : ℝ) - δ') (1 / 2) :=
          (ae_restrict_of_ae_restrict_of_subset hsub' ae_essInf_le).and
            (ae_restrict_mem measurableSet_Ioo)
        obtain ⟨x, hx_ess, hx_mem⟩ := hae.exists
        have hdist : dist x (1 / 2 : ℝ) < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hx_mem.1, hx_mem.2, min_le_left δ (1 / 4 : ℝ)]
        have hclose := hδ hdist
        rw [Real.dist_eq, abs_lt] at hclose
        have hx_half : extremalWeight c x ≤ extremalWeight c (1 / 2) + ε := by
          rw [extremalWeight_apply_of_mem (hsub_half (hsub' hx_mem)),
            extremalWeight_apply_of_mem hhalf]
          linarith [hclose.2]
        exact hx_ess.trans hx_half
      have hφ_pos : 0 < extremalWeight c (1 / 2) := extremalWeight_pos_on_Ioo c (1 / 2) hhalf
      have hmul : c * extremalWeight c (1 / 2) ≤ (K : ℝ) * extremalWeight c (1 / 2) :=
        havg.trans (mul_le_mul_of_nonneg_left hess_le K.coe_nonneg)
      have hcK : c ≤ (K : ℝ) := (mul_le_mul_iff_of_pos_right hφ_pos).mp hmul
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hcK

/-- Exact essential-infimum $A_1$-constant $[\varphi_c]_{A_1} = c$ for $c > 1$. -/
theorem essInfA1Const_extremalWeight {c : ℝ} (hc : 1 < c) :
    essInfA1Const (Ioo (0 : ℝ) 1) (extremalWeight c) = ENNReal.ofReal c := by
  rw [essInfA1Const_eq_muckenhouptOneConst
    (fun t _ ↦ extremalWeight_nonneg c t) (integrableOn_extremalWeight hc)]
  exact muckenhouptOneConst_extremalWeight hc

end A1Constant

/-! ### 4. $L^p$-Moments, Sharpness of Reverse Hölder, and Integrability Threshold -/

section Sharpness

/-- Exponent identity $(-1 + 1/c)p + 1 = (c + p - cp)/c$ for $c \ne 0$. -/
private lemma rpow_exponent_add_one {c p : ℝ} (hc0 : c ≠ 0) :
    (-1 + 1 / c) * p + 1 = (c + p - c * p) / c := by
  field_simp
  ring

/-- For $c > 1$, $-1 < (-1 + 1/c)p$ holds if and only if $p < c / (c - 1)$. -/
private lemma neg_one_lt_rpow_exponent_iff {c p : ℝ} (hc : 1 < c) :
    -1 < (-1 + 1 / c) * p ↔ p < c / (c - 1) := by
  have hc_pos : 0 < c := by linarith
  have hc1_pos : 0 < c - 1 := by linarith
  rw [← sub_pos, sub_neg_eq_add, rpow_exponent_add_one hc_pos.ne', div_pos_iff_of_pos_right hc_pos,
    lt_div_iff₀ hc1_pos]
  constructor <;> intro h <;> linarith

/-- For $c > 1$ and $p < \frac{c}{c - 1}$, $\varphi_c^p$ is integrable on $(0, 1)$. -/
theorem integrableOn_extremalWeight_rpow {c p : ℝ} (hc : 1 < c)
    (hpc : p < c / (c - 1)) :
    IntegrableOn (fun t ↦ (extremalWeight c t) ^ p) (Ioo (0 : ℝ) 1) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((-1 + 1 / c) * p)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      ((neg_one_lt_rpow_exponent_iff hc).mpr hpc)
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [extremalWeight_apply_of_mem ht, ← Real.rpow_mul ht.1.le]

/-- For $c > 1$ and $p < \frac{c}{c - 1}$,
$\int_0^1 \varphi_c(t)^p\,dt = \frac{c}{c + p - cp}$. -/
theorem integral_extremalWeight_rpow {c p : ℝ} (hc : 1 < c)
    (hpc : p < c / (c - 1)) :
    (∫ t in Ioo (0 : ℝ) 1, (extremalWeight c t) ^ p) = c / (c + p - c * p) := by
  have hc_pos : 0 < c := by linarith
  have hexp_gt : -1 < (-1 + 1 / c) * p := (neg_one_lt_rpow_exponent_iff hc).mpr hpc
  have hexp1_pos : 0 < (-1 + 1 / c) * p + 1 := by linarith
  have hcongr : (∫ t in Ioo (0 : ℝ) 1, (extremalWeight c t) ^ p) =
      ∫ t in Ioo (0 : ℝ) 1, t ^ ((-1 + 1 / c) * p) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [extremalWeight_apply_of_mem ht, ← Real.rpow_mul ht.1.le]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hexp_gt), Real.one_rpow, Real.zero_rpow hexp1_pos.ne', sub_zero,
    rpow_exponent_add_one hc_pos.ne', one_div_div]

/-- Sharpness of the reverse Hölder inequality: for every $c > 1$ and every
$p < \frac{c}{c - 1}$, the extremal weight $\varphi_c$ has $A_1$-constant
$[\varphi_c]_{A_1} = c$ and achieves exact equality on $(0, 1)$. -/
theorem sharpness_reverseHolder {c p : ℝ} (hc : 1 < c)
    (hpc : p < c / (c - 1)) :
    essInfA1Const (Ioo (0 : ℝ) 1) (extremalWeight c) = ENNReal.ofReal c ∧
      (⨍ t in Ioo (0 : ℝ) 1, (extremalWeight c t) ^ p) =
        (1 / (c ^ (p - 1) * (c + p - c * p))) *
          (⨍ t in Ioo (0 : ℝ) 1, extremalWeight c t) ^ p := by
  refine ⟨essInfA1Const_extremalWeight hc, ?_⟩
  have hc_pos : 0 < c := by linarith
  have hden_pos : 0 < c + p - c * p := by
    have h := (neg_one_lt_rpow_exponent_iff hc).mpr hpc
    rw [← sub_pos, sub_neg_eq_add, rpow_exponent_add_one hc_pos.ne',
      div_pos_iff_of_pos_right hc_pos] at h
    exact h
  have hvol : volume.real (Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol, inv_one, one_mul, one_mul,
    integral_extremalWeight_rpow hc hpc, integral_extremalWeight hc]
  have hcp : c ^ p = c * c ^ (p - 1) := by
    have h := Real.rpow_add hc_pos 1 (p - 1)
    rw [Real.rpow_one, add_sub_cancel] at h
    exact h
  have hcp1_ne : c ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
  rw [hcp]
  field_simp

/-- Optimality of the reverse Hölder constant: for $c > 1$ and $p < \frac{c}{c - 1}$, any
constant $K$ valid for all positive integrable $A_1$-weights on $(0, 1)$ with exact
$A_1$-constant $c$ satisfies $K \ge \frac{1}{c^{p - 1}(c + p - cp)}$. -/
theorem best_constant_reverseHolder {c p K : ℝ} (hc : 1 < c) (hpc : p < c / (c - 1))
    (hK : ∀ φ : ℝ → ℝ, (∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ x) → IntegrableOn φ (Ioo (0 : ℝ) 1) →
      IsEssInfA1On (Ioo (0 : ℝ) 1) c φ →
      essInfA1Const (Ioo (0 : ℝ) 1) φ = ENNReal.ofReal c →
      (⨍ x in Ioo (0 : ℝ) 1, φ x ^ p) ≤ K * (⨍ x in Ioo (0 : ℝ) 1, φ x) ^ p) :
    1 / (c ^ (p - 1) * (c + p - c * p)) ≤ K := by
  have hbound := hK (extremalWeight c) (extremalWeight_pos_on_Ioo c)
    (integrableOn_extremalWeight hc) (isEssInfA1On_extremalWeight hc)
    (essInfA1Const_extremalWeight hc)
  rw [(sharpness_reverseHolder hc hpc).2] at hbound
  have hvol : volume.real (Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have havg : (⨍ x in Ioo (0 : ℝ) 1, extremalWeight c x) = c := by
    rw [setAverage_eq, smul_eq_mul, hvol, inv_one, one_mul, integral_extremalWeight hc]
  have hpos : 0 < (⨍ x in Ioo (0 : ℝ) 1, extremalWeight c x) ^ p := by
    rw [havg]
    exact Real.rpow_pos_of_pos (by linarith) p
  exact (mul_le_mul_iff_of_pos_right hpos).mp hbound

/-- Sharpness of the $L^p$-integrability range $[1, \frac{c}{c - 1})$: for every $c > 1$ and every
$p \ge \frac{c}{c - 1}$, $\varphi_c^p$ is not integrable on $(0, 1)$. -/
theorem not_integrableOn_extremalWeight_rpow_of_ge {c p : ℝ} (hc : 1 < c)
    (hpc : c / (c - 1) ≤ p) :
    ¬ IntegrableOn (fun t ↦ (extremalWeight c t) ^ p) (Ioo (0 : ℝ) 1) := by
  intro hint
  have hint' : IntegrableOn (fun t : ℝ ↦ t ^ ((-1 + 1 / c) * p)) (Ioo (0 : ℝ) 1) := by
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [extremalWeight_apply_of_mem ht, ← Real.rpow_mul ht.1.le]
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint'
  have hpc' := (neg_one_lt_rpow_exponent_iff hc).mp hlt
  linarith

end Sharpness

end

end Papers.arxiv_2507_10788
