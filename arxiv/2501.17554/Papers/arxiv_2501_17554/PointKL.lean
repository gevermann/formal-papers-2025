module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Information Theory for
   Expectation Measures", arXiv:2501.17554 (v1), https://arxiv.org/abs/2501.17554. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Pointwise KL Kernel and Discrete Information Divergence

Formalizes Definition 1 of Section 2 ("Information divergence") in Peter Harremoës,
*Information Theory for Expectation Measures* (`arXiv:2501.17554v1`), together with the algebraic
properties (nonnegativity, exact vanishing iff equality, subadditivity over finite and countable
sums, and lower bounds on the endpoints) needed for general measure divergence.

## Main declarations

* `pointKL`: extended pointwise KL summand $f(u/v) \cdot v$ on `ℝ≥0∞` implementing the
  conventions $f(0/0)\cdot 0 = f(\infty/\infty)\cdot \infty = 0$ and $f(\infty)\cdot 0 = \infty$.
* `pointKL_sum_le`, `pointKL_tsum_le`: subadditivity over finite and arbitrary `tsum` families.
* `discreteInfoDiv`, `discreteInfoDiv_eq_zero_iff`: Definition 1 discrete information divergence
  and discrete Gibbs' inequality.
-/

public section

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17554

section PointKL

/-- Extended pointwise KL summand `f(u / v) * v` for `u, v : ℝ≥0∞`, where
`f(x) = x log x - (x - 1)` is `InformationTheory.klFun x`, with
`pointKL 0 0 = pointKL ⊤ ⊤ = 0` and `⊤` in mismatched `0`/`⊤` boundary cases. -/
noncomputable def pointKL (u v : ℝ≥0∞) : ℝ≥0∞ :=
  if v = 0 then (if u = 0 then 0 else ⊤)
  else if v = ⊤ then (if u = ⊤ then 0 else ⊤)
  else if u = ⊤ then ⊤
  else ENNReal.ofReal (v.toReal * klFun (u.toReal / v.toReal))

theorem pointKL_def (u v : ℝ≥0∞) :
    pointKL u v =
      if v = 0 then (if u = 0 then 0 else ⊤)
      else if v = ⊤ then (if u = ⊤ then 0 else ⊤)
      else if u = ⊤ then ⊤
      else ENNReal.ofReal (v.toReal * klFun (u.toReal / v.toReal)) := by
  rw [pointKL]

@[simp]
theorem pointKL_zero_left (v : ℝ≥0∞) : pointKL 0 v = v := by
  rw [pointKL_def]
  by_cases hv0 : v = 0
  · simp [hv0]
  · by_cases hvtop : v = ⊤
    · simp [hvtop]
    · simp [hv0, hvtop, klFun_zero, ENNReal.ofReal_toReal hvtop]

@[simp]
theorem pointKL_zero_right {u : ℝ≥0∞} (hu : u ≠ 0) : pointKL u 0 = ⊤ := by
  simp [pointKL_def, hu]

theorem pointKL_top_top : pointKL ⊤ ⊤ = 0 := by simp [pointKL_def]

@[simp]
theorem pointKL_top_left {v : ℝ≥0∞} (hv : v ≠ ⊤) : pointKL ⊤ v = ⊤ := by
  rw [pointKL_def]
  split_ifs <;> simp_all

@[simp]
theorem pointKL_top_right {u : ℝ≥0∞} (hu : u ≠ ⊤) : pointKL u ⊤ = ⊤ := by
  rw [pointKL_def]
  split_ifs <;> simp_all

theorem pointKL_of_finite {u v : ℝ≥0∞} (hv0 : v ≠ 0) (hvtop : v ≠ ⊤) (hutop : u ≠ ⊤) :
    pointKL u v = ENNReal.ofReal (v.toReal * klFun (u.toReal / v.toReal)) := by
  simp [pointKL_def, hv0, hvtop, hutop]

@[simp]
theorem pointKL_self (u : ℝ≥0∞) : pointKL u u = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · by_cases hutop : u = ⊤
    · simp [hutop, pointKL_top_top]
    · rw [pointKL_of_finite hu0 hutop hutop,
        div_self (ENNReal.toReal_pos hu0 hutop).ne', klFun_one, mul_zero, ENNReal.ofReal_zero]

theorem pointKL_eq_zero_iff {u v : ℝ≥0∞} : pointKL u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ pointKL_self v⟩
  by_cases hv0 : v = 0
  · subst hv0
    by_contra hu0
    simp [hu0] at h
  · by_cases hvtop : v = ⊤
    · subst hvtop
      by_contra hutop
      simp [hutop] at h
    · by_cases hutop : u = ⊤
      · subst hutop
        simp [hvtop] at h
      · rw [pointKL_of_finite hv0 hvtop hutop, ENNReal.ofReal_eq_zero] at h
        have hvpos : 0 < v.toReal := ENNReal.toReal_pos hv0 hvtop
        have hkl_nn : 0 ≤ klFun (u.toReal / v.toReal) :=
          klFun_nonneg (div_nonneg ENNReal.toReal_nonneg hvpos.le)
        have hmul0 : v.toReal * klFun (u.toReal / v.toReal) = 0 :=
          le_antisymm h (mul_nonneg hvpos.le hkl_nn)
        rcases mul_eq_zero.mp hmul0 with hvz | hkl0
        · exact absurd hvz hvpos.ne'
        · rw [klFun_eq_zero_iff (div_nonneg ENNReal.toReal_nonneg hvpos.le),
            div_eq_one_iff_eq hvpos.ne'] at hkl0
          exact (ENNReal.toReal_eq_toReal_iff' hutop hvtop).mp hkl0

theorem pointKL_eq_top_iff {u v : ℝ≥0∞} :
    pointKL u v = ⊤ ↔ (v = 0 ∧ u ≠ 0) ∨ (v = ⊤ ∧ u ≠ ⊤) ∨ (v ≠ ⊤ ∧ u = ⊤) := by
  by_cases hv0 : v = 0
  · subst hv0; by_cases hu0 : u = 0 <;> simp [hu0]
  · by_cases hvtop : v = ⊤
    · subst hvtop; by_cases hutop : u = ⊤ <;> simp [hutop]
    · by_cases hutop : u = ⊤
      · subst hutop; simp [hvtop]
      · rw [pointKL_of_finite hv0 hvtop hutop]
        simp only [ENNReal.ofReal_ne_top, hv0, hvtop, hutop, false_and, and_false, or_self]

private lemma real_le_nine_add_klFun {x : ℝ} (hx : 0 ≤ x) :
    x ≤ 9 + klFun x := by
  by_cases hx9 : x ≤ 9
  · exact hx9.trans (le_add_of_nonneg_right (klFun_nonneg hx))
  · push Not at hx9
    have hexp_1_6 : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
      have hneg := Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)
      have hpos : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by linarith
      have hinv : Real.exp (1 / 6 : ℝ) = (Real.exp (-1 / 6))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [hinv, ← one_div]
      exact (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 5 / 6) hpos).trans_eq (by norm_num)
    have hexp1 : Real.exp 1 < 3 := by
      have h6 : Real.exp (6 * (1 / 6 : ℝ)) = Real.exp (1 / 6) ^ 6 := Real.exp_nat_mul (1 / 6) 6
      rw [show (6 : ℝ) * (1 / 6) = 1 by norm_num] at h6
      have hpow : Real.exp (1 / 6 : ℝ) ^ 6 < (6 / 5 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ hexp_1_6 (Real.exp_pos _).le (by norm_num)
      linarith [h6, hpow, (by norm_num : (6 / 5 : ℝ) ^ 6 < 3)]
    have hx_e : Real.exp 2 < x := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have h9 : Real.exp 2 < 9 := by nlinarith [Real.exp_pos 1]
      linarith
    have hlog : 2 ≤ Real.log x := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) hx_e.le
    rw [klFun_apply]
    nlinarith

theorem le_nine_mul_add_pointKL (u v : ℝ≥0∞) : u ≤ 9 * v + pointKL u v := by
  by_cases htop : pointKL u v = ⊤
  · simp [htop]
  · have hne := htop
    rw [pointKL_eq_top_iff] at hne
    push Not at hne
    by_cases hvtop : v = ⊤
    · subst hvtop; simp
    · have hutop : u ≠ ⊤ := hne.2.2 hvtop
      by_cases hv0 : v = 0
      · subst hv0
        have hu0 : u = 0 := by_contra fun h ↦ h (hne.1 rfl)
        simp [hu0]
      · rw [pointKL_of_finite hv0 hvtop hutop]
        have hvpos : 0 < v.toReal := ENNReal.toReal_pos hv0 hvtop
        have hdiv_nn : 0 ≤ u.toReal / v.toReal := div_nonneg ENNReal.toReal_nonneg hvpos.le
        have hle := mul_le_mul_of_nonneg_left (real_le_nine_add_klFun hdiv_nn) hvpos.le
        have hmul : v.toReal * (u.toReal / v.toReal) = u.toReal :=
          mul_div_cancel₀ _ hvpos.ne'
        rw [hmul, mul_add] at hle
        calc u = ENNReal.ofReal u.toReal := (ENNReal.ofReal_toReal hutop).symm
          _ ≤ ENNReal.ofReal (v.toReal * 9 + v.toReal * klFun (u.toReal / v.toReal)) :=
              ENNReal.ofReal_le_ofReal hle
          _ = ENNReal.ofReal (v.toReal * 9) +
                ENNReal.ofReal (v.toReal * klFun (u.toReal / v.toReal)) :=
              ENNReal.ofReal_add (by positivity)
                (mul_nonneg hvpos.le (klFun_nonneg (by positivity)))
          _ = 9 * v + ENNReal.ofReal (v.toReal * klFun (u.toReal / v.toReal)) := by
              rw [mul_comm v.toReal 9, ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_toReal hvtop]
              norm_num

private lemma one_le_four_mul_add_three_mul_klFun {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ 4 * x + 3 * klFun x := by
  by_cases hx4 : (1 / 4 : ℝ) ≤ x
  · linarith [klFun_nonneg hx]
  · push Not at hx4
    by_cases hx0 : x = 0
    · subst hx0; simp [klFun_zero]
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxp
      have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsx)
      have hlog' : Real.log (1 / Real.sqrt x) = -(1 / 2 : ℝ) * Real.log x := by
        rw [one_div, Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow hxp]; ring
      rw [hlog'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * x)
      have hsq : 2 * x * (1 / Real.sqrt x - 1) = 2 * Real.sqrt x - 2 * x := by
        have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
        field_simp [hsx.ne']
        nlinarith
      rw [hsq] at hmul
      have ham : Real.sqrt x ≤ x + 1 / 4 := by
        have : 0 ≤ (Real.sqrt x - 1 / 2) ^ 2 := sq_nonneg _
        nlinarith [Real.mul_self_sqrt hx]
      have hxlog : -(1 / 2 : ℝ) ≤ x * Real.log x := by linarith
      rw [klFun_apply]
      linarith

theorem right_le_four_mul_add_three_mul_pointKL (u v : ℝ≥0∞) :
    v ≤ 4 * u + 3 * pointKL u v := by
  by_cases htop : pointKL u v = ⊤
  · simp [htop]
  · have hne := htop
    rw [pointKL_eq_top_iff] at hne
    push Not at hne
    by_cases hvtop : v = ⊤
    · subst hvtop
      have hutop : u = ⊤ := by_contra fun h ↦ h (hne.2.1 rfl)
      simp [hutop]
    · have hutop : u ≠ ⊤ := hne.2.2 hvtop
      by_cases hv0 : v = 0
      · simp [hv0]
      · rw [pointKL_of_finite hv0 hvtop hutop]
        have hvpos : 0 < v.toReal := ENNReal.toReal_pos hv0 hvtop
        have hdiv_nn : 0 ≤ u.toReal / v.toReal := div_nonneg ENNReal.toReal_nonneg hvpos.le
        have hle := mul_le_mul_of_nonneg_left
          (one_le_four_mul_add_three_mul_klFun hdiv_nn) hvpos.le
        have hmul : v.toReal * (4 * (u.toReal / v.toReal) + 3 * klFun (u.toReal / v.toReal)) =
            4 * u.toReal + 3 * (v.toReal * klFun (u.toReal / v.toReal)) := by
          field_simp [hvpos.ne']
        rw [mul_one, hmul] at hle
        calc v = ENNReal.ofReal v.toReal := (ENNReal.ofReal_toReal hvtop).symm
          _ ≤ ENNReal.ofReal (4 * u.toReal + 3 * (v.toReal * klFun (u.toReal / v.toReal))) :=
              ENNReal.ofReal_le_ofReal hle
          _ = ENNReal.ofReal (4 * u.toReal) +
                ENNReal.ofReal (3 * (v.toReal * klFun (u.toReal / v.toReal))) :=
              ENNReal.ofReal_add (by positivity)
                (mul_nonneg (by norm_num) (mul_nonneg hvpos.le (klFun_nonneg (by positivity))))
          _ = 4 * u + 3 * ENNReal.ofReal (v.toReal * klFun (u.toReal / v.toReal)) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_toReal hutop]
              norm_num

theorem pointKL_add_le (u₁ u₂ v₁ v₂ : ℝ≥0∞) :
    pointKL (u₁ + u₂) (v₁ + v₂) ≤ pointKL u₁ v₁ + pointKL u₂ v₂ := by
  by_cases h1 : pointKL u₁ v₁ = ⊤
  · simp [h1]
  by_cases h2 : pointKL u₂ v₂ = ⊤
  · simp [h2]
  have h1' := h1; rw [pointKL_eq_top_iff] at h1'; push Not at h1'
  have h2' := h2; rw [pointKL_eq_top_iff] at h2'; push Not at h2'
  by_cases hv1_top : v₁ = ⊤
  · have hu1_top : u₁ = ⊤ := by_contra fun h ↦ h (h1'.2.1 hv1_top)
    simp [hv1_top, hu1_top]
  by_cases hv2_top : v₂ = ⊤
  · have hu2_top : u₂ = ⊤ := by_contra fun h ↦ h (h2'.2.1 hv2_top)
    simp [hv2_top, hu2_top]
  have hu1_top : u₁ ≠ ⊤ := h1'.2.2 hv1_top
  have hu2_top : u₂ ≠ ⊤ := h2'.2.2 hv2_top
  by_cases hv1_0 : v₁ = 0
  · have hu1_0 : u₁ = 0 := by_contra fun h ↦ h (h1'.1 hv1_0)
    simp [hv1_0, hu1_0]
  by_cases hv2_0 : v₂ = 0
  · have hu2_0 : u₂ = 0 := by_contra fun h ↦ h (h2'.1 hv2_0)
    simp [hv2_0, hu2_0]
  have hv1_pos : 0 < v₁.toReal := ENNReal.toReal_pos hv1_0 hv1_top
  have hv2_pos : 0 < v₂.toReal := ENNReal.toReal_pos hv2_0 hv2_top
  have hvsum0 : v₁ + v₂ ≠ 0 := by positivity
  have hvsum_top : v₁ + v₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hv1_top, hv2_top⟩
  have husum_top : u₁ + u₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hu1_top, hu2_top⟩
  rw [pointKL_of_finite hvsum0 hvsum_top husum_top, pointKL_of_finite hv1_0 hv1_top hu1_top,
    pointKL_of_finite hv2_0 hv2_top hu2_top]
  rw [← ENNReal.ofReal_add (mul_nonneg hv1_pos.le (klFun_nonneg (by positivity)))
    (mul_nonneg hv2_pos.le (klFun_nonneg (by positivity)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hvt : (v₁ + v₂).toReal = v₁.toReal + v₂.toReal := ENNReal.toReal_add hv1_top hv2_top
  have hut : (u₁ + u₂).toReal = u₁.toReal + u₂.toReal := ENNReal.toReal_add hu1_top hu2_top
  have htot : 0 < v₁.toReal + v₂.toReal := add_pos hv1_pos hv2_pos
  have ha : 0 ≤ v₁.toReal / (v₁.toReal + v₂.toReal) := by positivity
  have hb : 0 ≤ v₂.toReal / (v₁.toReal + v₂.toReal) := by positivity
  have hab : v₁.toReal / (v₁.toReal + v₂.toReal) + v₂.toReal / (v₁.toReal + v₂.toReal) = 1 := by
    field_simp [htot.ne']
  have hconv := convexOn_klFun.2 (Set.mem_Ici.mpr (by positivity : 0 ≤ u₁.toReal / v₁.toReal))
    (Set.mem_Ici.mpr (by positivity : 0 ≤ u₂.toReal / v₂.toReal)) ha hb hab
  have hcomb :
      (v₁.toReal / (v₁.toReal + v₂.toReal)) • (u₁.toReal / v₁.toReal) +
        (v₂.toReal / (v₁.toReal + v₂.toReal)) • (u₂.toReal / v₂.toReal) =
      (u₁.toReal + u₂.toReal) / (v₁.toReal + v₂.toReal) := by
    simp only [smul_eq_mul]; field_simp [hv1_pos.ne', hv2_pos.ne', htot.ne']
  rw [hcomb] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv htot.le
  rw [hvt, hut]
  calc (v₁.toReal + v₂.toReal) * klFun ((u₁.toReal + u₂.toReal) / (v₁.toReal + v₂.toReal))
      ≤ (v₁.toReal + v₂.toReal) *
          ((v₁.toReal / (v₁.toReal + v₂.toReal)) • klFun (u₁.toReal / v₁.toReal) +
            (v₂.toReal / (v₁.toReal + v₂.toReal)) • klFun (u₂.toReal / v₂.toReal)) := hmul
    _ = v₁.toReal * klFun (u₁.toReal / v₁.toReal) +
          v₂.toReal * klFun (u₂.toReal / v₂.toReal) := by
        simp only [smul_eq_mul]; field_simp [htot.ne']

theorem pointKL_sum_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ≥0∞) :
    pointKL (∑ i ∈ s, u i) (∑ i ∈ s, v i) ≤ ∑ i ∈ s, pointKL (u i) (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (pointKL_add_le _ _ _ _).trans (add_le_add le_rfl ih)

private lemma continuous_klFun_mul_right_tendsto {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun p : ℝ × ℝ ↦ p.2 * klFun (p.1 / p.2)) (𝓝 (a, b)) (𝓝 (b * klFun (a / b))) := by
  have hdiv : Tendsto (fun p : ℝ × ℝ ↦ p.1 / p.2) (𝓝 (a, b)) (𝓝 (a / b)) :=
    continuousAt_fst.div continuousAt_snd hb.ne'
  exact continuousAt_snd.mul (continuous_klFun.continuousAt.comp hdiv)

theorem pointKL_tsum_le {ι : Type*} (u v : ι → ℝ≥0∞) :
    pointKL (∑' i, u i) (∑' i, v i) ≤ ∑' i, pointKL (u i) (v i) := by
  by_cases htop : ∑' i, pointKL (u i) (v i) = ⊤
  · simp [htop]
  have hterm_ne_top : ∀ i, pointKL (u i) (v i) ≠ ⊤ := fun i hi ↦
    htop (top_le_iff.mp (hi ▸ le_tsum (fun j ↦ pointKL (u j) (v j)) i))
  by_cases hvtop : ∑' i, v i = ⊤
  · have hutop : ∑' i, u i = ⊤ := by
      by_contra hufin
      have hle : ∑' i, v i ≤ ∑' i, (4 * u i + 3 * pointKL (u i) (v i)) :=
        tsum_le_tsum fun i ↦ right_le_four_mul_add_three_mul_pointKL (u i) (v i)
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hvtop] at hle
      have hrhs : 4 * (∑' i, u i) + 3 * (∑' i, pointKL (u i) (v i)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hufin,
          ENNReal.mul_ne_top (by norm_num) htop⟩
      exact hrhs (top_le_iff.mp hle)
    simp [hvtop, hutop]
  have hutop : ∑' i, u i ≠ ⊤ := by
    intro hutop
    have hle : ∑' i, u i ≤ ∑' i, (9 * v i + pointKL (u i) (v i)) :=
      tsum_le_tsum fun i ↦ le_nine_mul_add_pointKL (u i) (v i)
    rw [tsum_add, ENNReal.tsum_mul_left, hutop] at hle
    have hrhs : 9 * (∑' i, v i) + (∑' i, pointKL (u i) (v i)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hvtop, htop⟩
    exact hrhs (top_le_iff.mp hle)
  by_cases hv0 : ∑' i, v i = 0
  · have hvi0 : ∀ i, v i = 0 := tsum_eq_zero_iff.mp hv0
    have hui0 : ∀ i, u i = 0 := fun i ↦ by
      by_contra h
      exact hterm_ne_top i (by rw [hvi0 i, pointKL_zero_right h])
    have hu0 : ∑' i, u i = 0 := tsum_eq_zero_iff.mpr hui0
    simp [hv0, hu0]
  have hvpos : 0 < (∑' i, v i).toReal := ENNReal.toReal_pos hv0 hvtop
  have hu_summ : Summable fun i ↦ (u i).toReal := ENNReal.summable_toReal hutop
  have hv_summ : Summable fun i ↦ (v i).toReal := ENNReal.summable_toReal hvtop
  have hu_tend : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, (u i).toReal) atTop
      (𝓝 ((∑' i, u i).toReal)) := by
    rw [ENNReal.tsum_toReal_eq (fun i ↦ ne_top_of_tsum_ne_top hutop i)]
    exact hu_summ.hasSum
  have hv_tend : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, (v i).toReal) atTop
      (𝓝 ((∑' i, v i).toReal)) := by
    rw [ENNReal.tsum_toReal_eq (fun i ↦ ne_top_of_tsum_ne_top hvtop i)]
    exact hv_summ.hasSum
  have hp_tend : Tendsto (fun s : Finset ι ↦
      pointKL (∑ i ∈ s, u i) (∑ i ∈ s, v i)) atTop (𝓝 (pointKL (∑' i, u i) (∑' i, v i))) := by
    have hne_s : ∀ s : Finset ι, ∑ i ∈ s, u i ≠ ⊤ ∧ ∑ i ∈ s, v i ≠ ⊤ := fun s ↦
      ⟨ENNReal.sum_ne_top.mpr fun i _ ↦ ne_top_of_tsum_ne_top hutop i,
       ENNReal.sum_ne_top.mpr fun i _ ↦ ne_top_of_tsum_ne_top hvtop i⟩
    have hev_v0 : ∀ᶠ s : Finset ι in atTop, ∑ i ∈ s, v i ≠ 0 := by
      filter_upwards [hv_tend.eventually (Ioi_mem_nhds (half_lt_self hvpos))] with s hs
      intro hs0
      have hzero : ∑ i ∈ s, (v i).toReal = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [Finset.sum_eq_zero_iff.mp hs0 i hi]
      linarith
    have hreal_tend : Tendsto (fun s : Finset ι ↦
        ENNReal.ofReal ((∑ i ∈ s, (v i).toReal) *
          klFun ((∑ i ∈ s, (u i).toReal) / (∑ i ∈ s, (v i).toReal))))
        atTop (𝓝 (ENNReal.ofReal ((∑' i, v i).toReal *
          klFun ((∑' i, u i).toReal / (∑' i, v i).toReal)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_klFun_mul_right_tendsto hvpos).comp (hu_tend.prodMk_nhds hv_tend))
    rw [pointKL_of_finite hv0 hvtop hutop]
    refine hreal_tend.congr' ?_
    filter_upwards [hev_v0] with s hs_v0
    rw [pointKL_of_finite hs_v0 (hne_s s).2 (hne_s s).1,
      ENNReal.toReal_sum (fun i _ ↦ ne_top_of_tsum_ne_top hvtop i),
      ENNReal.toReal_sum (fun i _ ↦ ne_top_of_tsum_ne_top hutop i)]
  have hsum_tend : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, pointKL (u i) (v i)) atTop
      (𝓝 (∑' i, pointKL (u i) (v i))) :=
    CompleteLattice.summable.hasSum
  exact le_of_tendsto_of_tendsto hp_tend hsum_tend
    (Eventually.of_forall fun s ↦ pointKL_sum_le s u v)

/-- Discrete information divergence on singletons (Definition 1). -/
noncomputable def discreteInfoDiv {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ≥0∞ :=
  ∑' a : α, pointKL (μ {a}) (ν {a})

theorem discreteInfoDiv_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    discreteInfoDiv μ ν = ∑' a : α, pointKL (μ {a}) (ν {a}) := by
  rw [discreteInfoDiv]

@[simp]
theorem discreteInfoDiv_self {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    discreteInfoDiv μ μ = 0 := by
  simp [discreteInfoDiv_def]

theorem discreteInfoDiv_eq_zero_iff {α : Type*} [MeasurableSpace α] [Countable α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} :
    discreteInfoDiv μ ν = 0 ↔ μ = ν := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ discreteInfoDiv_self ν⟩
  rw [discreteInfoDiv_def, tsum_eq_zero_iff] at h
  ext s _
  have hμ : μ s = ∑' a : s, μ {a.1} := by
    have hEq : s = ⋃ a ∈ s, ({a} : Set α) := by simp
    conv_lhs => rw [hEq]
    exact measure_biUnion (Set.to_countable s)
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ .of_discrete)
  have hν : ν s = ∑' a : s, ν {a.1} := by
    have hEq : s = ⋃ a ∈ s, ({a} : Set α) := by simp
    conv_lhs => rw [hEq]
    exact measure_biUnion (Set.to_countable s)
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ .of_discrete)
  rw [hμ, hν]
  exact tsum_congr fun a ↦ pointKL_eq_zero_iff.mp (h a.1)

end PointKL

end Papers.arxiv_2501_17554
