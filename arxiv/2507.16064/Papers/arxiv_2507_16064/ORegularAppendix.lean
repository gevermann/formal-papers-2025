module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl D. Offner, "A Best Possible General
   Form of the Master Theorem for Divide-and-Conquer Recurrences", arXiv:2507.16064,
   https://arxiv.org/abs/2507.16064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.ORegular.Basic
public import PaperLib.Analysis.Asymptotics.ORegular.Equivalences
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O-Regular Variation Window Properties and Appendix A Equivalences

Formalizes the O-regular variation window lemmas from Section 3
(`sec:functions_of_O_regular_variation`) and the characterization theory and statement-discrepancy
counterexamples from Appendix A (`sec:OR`) of Carl D. Offner, *A Best Possible General Form of
the "Master Theorem" for Divide-and-Conquer Recurrences*, `arXiv:2507.16064`:

- **Section 3 correspondence**: `trivial_inclusion_for_S`, `stretching_interval`,
  `stretching_window_ratio`, `stretching_interval_ratio`, `oregularOn_pos_or_zero`,
  `oregularOn_pos_or_zero_of_pos`, `oregularOn_zero_boundary_vanishing`,
  `oregularOn_compact_bounds`, `oregularOn_compact_bounds_of_ne_zero`,
  `oregularOn_compact_bounds_of_pos`, and `bounded_pos_implies_interval_oregular`.
- **Appendix A statement-discrepancy disproofs and repairs**: `appendix_item3_literal_false`
  (swapped
  exponents `α < β` in polynomial bounds), `appendix_item3_repair_nonvacuous`,
  `appendix_item3_repair_of_isORegular`, `appendix_positive_measure_unrestricted_counterexample`
  (`Real.exp` on `(0, 1) ⊆ (0, ∞)`), and `appendix_neg_exp_lower_index_erratum`
  (`x ↦ exp (-x)` refuting the `-∞ < f_*` carryover).
- **Appendix A repaired equivalences**: `appendix_steinhaus_tail`, `appendix_bgt_propagation`,
  pairwise implications (`appendix_polyBounds_implies_allRatios`,
  `appendix_allRatios_implies_someRatios`, `appendix_someRatios_implies_bgt`,
  `appendix_someRatios_implies_allRatios`, `appendix_bgt_implies_finiteIndices`,
  `appendix_finiteIndices_implies_polyBounds`), `appendix_oregular_tfae`,
  `appendix_oregular_measurable_free_tfae`, pairwise `iff` characterizations, and
  `appendix_trivial_ratios_remark` (`c₀ = c₁ = 1`).

All declarations rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_16064

open Asymptotics Filter MeasureTheory Set
open scoped Topology ENNReal

/-! ### 1. Section 3 Correspondence (`sec:functions_of_O_regular_variation`) -/

/-- Window-set inclusion under shrinking of the dilation ratio: for $1 < c < d$, every function
in $S(A, B, d)$ belongs to $S(A, B, c)$. -/
theorem trivial_inclusion_for_S {A B c d : ℝ} (hc : 1 < c) (hcd : c < d) :
    oRegularWindowSet A B d ⊆ oRegularWindowSet A B c :=
  oRegularWindowSet_mono_c hc hcd.le

/-- Window-squaring inclusion: $S(A, B, c) \subseteq S(A^2, B^2, c^2)$. -/
theorem stretching_interval (A B c : ℝ) :
    oRegularWindowSet A B c ⊆ oRegularWindowSet (A ^ 2) (B ^ 2) (c ^ 2) :=
  oRegularWindowSet_square A B c

/-- Stretching a global window class $S(A, B, c)$ to any target ratio $d > 1$. -/
theorem stretching_window_ratio {f : ℝ → ℝ} {A B c d : ℝ}
    (hf : IsORegularWindow f A B c) (hd : 1 < d) :
    ∃ A' B' : ℝ, IsORegularWindow f A' B' d :=
  hf.exists_bounds_for_c hd

/-- Stretching `IsORegularOn f x₀` to an arbitrary dilation ratio $d > 1$. -/
theorem stretching_interval_ratio {f : ℝ → ℝ} {x₀ d : ℝ} (hf : IsORegularOn f x₀)
    (hd : 1 < d) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧
      ∀ x > x₀, ∀ t ≥ x₀, x / d ≤ t → t ≤ x → A * f x ≤ f t ∧ f t ≤ B * f x :=
  hf.exists_bounds_for_c hd

/-- Positivity-or-zero dichotomy on $(x_0, \infty)$ for functions in `IsORegularOn f x₀`. -/
theorem oregularOn_pos_or_zero {f : ℝ → ℝ} {x₀ : ℝ} (hf : IsORegularOn f x₀) :
    (∀ x > x₀, 0 < f x) ∨ (∀ x > x₀, f x = 0) :=
  hf.pos_or_eq_zero_of_gt

/-- Positivity-or-zero dichotomy on $[x_0, \infty)$ when $x_0 > 0$. -/
theorem oregularOn_pos_or_zero_of_pos {f : ℝ → ℝ} {x₀ : ℝ} (hf : IsORegularOn f x₀)
    (hx₀ : 0 < x₀) : (∀ x ≥ x₀, 0 < f x) ∨ (∀ x ≥ x₀, f x = 0) :=
  hf.pos_or_eq_zero_of_ge hx₀

/-- Boundary witness at $x_0 = 0$: `id` is O-regularly varying on $[0, \infty)$ yet vanishes at
$0$ while taking value $1$ at $1$. -/
theorem oregularOn_zero_boundary_vanishing :
    ∃ f : ℝ → ℝ, IsORegularOn f 0 ∧ f 0 = 0 ∧ f 1 = 1 :=
  exists_isORegularOn_zero_vanishing

/-- Compact interval bounds on $[a, b] \subset (x_0, \infty)$ for positive O-regular functions. -/
theorem oregularOn_compact_bounds {f : ℝ → ℝ} {x₀ a b : ℝ} (hf : IsORegularOn f x₀)
    (hpos : ∀ x > x₀, 0 < f x) (ha : x₀ < a) (hab : a ≤ b) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M :=
  hf.exists_bounds_Icc_of_gt hpos ha hab

/-- Compact interval bounds on $[a, b] \subset (x_0, \infty)$ assuming $f$ is nonvanishing at
some point greater than $x_0$. -/
theorem oregularOn_compact_bounds_of_ne_zero {f : ℝ → ℝ} {x₀ a b : ℝ}
    (hf : IsORegularOn f x₀) (hne : ∃ y > x₀, f y ≠ 0) (ha : x₀ < a) (hab : a ≤ b) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M := by
  have hpos : ∀ x > x₀, 0 < f x := by
    rcases hf.pos_or_eq_zero_of_gt with hpos | hzero
    · exact hpos
    · rcases hne with ⟨y, hy, hfy⟩; exact absurd (hzero y hy) hfy
  exact hf.exists_bounds_Icc_of_gt hpos ha hab

/-- Compact interval bounds on $[a, b] \subseteq [x_0, \infty)$ when $x_0 > 0$ and $f > 0$ on
$[x_0, \infty)$. -/
theorem oregularOn_compact_bounds_of_pos {f : ℝ → ℝ} {x₀ a b : ℝ}
    (hf : IsORegularOn f x₀) (hpos : ∀ x ≥ x₀, 0 < f x) (hx₀ : 0 < x₀)
    (ha : x₀ ≤ a) (hab : a ≤ b) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M :=
  hf.exists_bounds_Icc_of_pos hpos hx₀ ha hab

/-- Any function bounded away from $0$ and $\infty$ on $[a, b]$ satisfies the O-regular ratio
inequality across pairs in $[a, b]$ with constants $A = m / M$ and $B = M / m$. -/
theorem bounded_pos_implies_interval_oregular {f : ℝ → ℝ} {a b m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hbd : ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ 1 ∧ 1 ≤ B ∧
      ∀ x ∈ Icc a b, ∀ t ∈ Icc a b, A * f x ≤ f t ∧ f t ≤ B * f x := by
  have hM : 0 < M := hm.trans_le hmM
  refine ⟨m / M, M / m, div_pos hm hM, (div_le_one hM).mpr hmM, (one_le_div hm).mpr hmM, ?_⟩
  intro x hx t ht
  have hlow : (m / M) * f x ≤ f t :=
    ((mul_le_mul_of_nonneg_left (hbd x hx).2 (div_nonneg hm.le hM.le)).trans_eq
      (div_mul_cancel₀ m hM.ne')).trans (hbd t ht).1
  have hup : f t ≤ (M / m) * f x := (hbd t ht).2.trans
    ((div_mul_cancel₀ M hm.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (hbd x hx).1 (div_nonneg hM.le hm.le)))
  exact ⟨hlow, hup⟩

/-! ### 2. Statement-Discrepancy Disproofs and Sharpness Counterexamples -/

/-- Disproof of the literal polynomial-growth inequality with swapped exponents ($\alpha < \beta$
and $B (y / x)^\beta \le f(y) / f(x) \le A (y / x)^\alpha$ for $X \le x \le y$): no positive
function can satisfy these bounds because $(y / X)^{\beta - \alpha} \to \infty$ as $y \to \infty$.
-/
theorem appendix_item3_literal_false :
    ¬ ∃ f : ℝ → ℝ, ∃ α β A B X : ℝ, α < β ∧ 0 < A ∧ 0 < B ∧ 0 < X ∧
      (∀ x ≥ X, 0 < f x) ∧
      ∀ x ≥ X, ∀ y, x ≤ y →
        B * (y / x) ^ β ≤ f y / f x ∧ f y / f x ≤ A * (y / x) ^ α := by
  rintro ⟨f, α, β, A, B, X, hαβ, hA, hB, hX, _, hbd⟩
  have hβα : 0 < β - α := sub_pos.mpr hαβ
  let M : ℝ := A / B + 1
  have hM_gt_one : 1 < M := lt_add_of_pos_left 1 (div_pos hA hB)
  let t : ℝ := M ^ (β - α)⁻¹
  have ht_gt_one : 1 < t := Real.one_lt_rpow hM_gt_one (inv_pos.mpr hβα)
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt_one
  have hstep := hbd X le_rfl (t * X) (le_mul_of_one_le_left hX.le ht_gt_one.le)
  rw [mul_div_cancel_right₀ t hX.ne'] at hstep
  have hBA : B * t ^ β ≤ A * t ^ α := hstep.1.trans hstep.2
  have hdiv : t ^ β / t ^ α ≤ A / B := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos ht_pos α) hB]; nlinarith [hBA]
  have hpow_eq : t ^ β / t ^ α = M := by
    rw [← Real.rpow_sub ht_pos]; dsimp only [t]
    rw [← Real.rpow_mul (zero_lt_one.trans hM_gt_one).le, inv_mul_cancel₀ hβα.ne',
      Real.rpow_one]
  rw [hpow_eq] at hdiv; linarith

/-- Non-vacuity and concrete benchmarks for the repaired polynomial-growth condition
`HasORegularPolyBounds` (`B * (y / x) ^ α ≤ f y / f x ≤ A * (y / x) ^ β` with `α < β`). -/
theorem appendix_item3_repair_nonvacuous :
    HasORegularPolyBounds Real.log ∧ ∀ ρ : ℝ, HasORegularPolyBounds (fun x : ℝ ↦ x ^ ρ) :=
  ⟨isORegular_log.hasORegularPolyBounds, hasORegularPolyBounds_rpow⟩

/-- Any O-regularly varying function satisfies the repaired polynomial-growth bounds. -/
theorem appendix_item3_repair_of_isORegular {f : ℝ → ℝ} (hf : IsORegular f) :
    HasORegularPolyBounds f :=
  hf.hasORegularPolyBounds

private lemma exp_ratio_eq (r x : ℝ) :
    Real.exp (r * x) / Real.exp x = Real.exp ((r - 1) * x) := by rw [← Real.exp_sub]; congr 1; ring

private lemma neg_exp_ratio_eq (r x : ℝ) :
    Real.exp (-(r * x)) / Real.exp (-x) = Real.exp (-(r - 1) * x) := by
  rw [← Real.exp_sub]; congr 1; ring

private lemma eq_zero_of_forall_pos_le_ofReal {u : ℝ≥0∞}
    (hu : ∀ ε : ℝ, 0 < ε → u ≤ ENNReal.ofReal ε) : u = 0 := by
  by_contra hne
  let a : ℝ≥0∞ := min u 1
  have ha_pos : 0 < a := lt_min (pos_iff_ne_zero.mpr hne) zero_lt_one
  have ha_ne_top : a ≠ ⊤ := ((min_le_right u 1).trans_lt ENNReal.one_lt_top).ne
  have ha_toReal_pos : 0 < a.toReal := ENNReal.toReal_pos ha_pos.ne' ha_ne_top
  have hlt : ENNReal.ofReal (a.toReal / 2) < a := by
    have hlt' := (ENNReal.ofReal_lt_ofReal_iff ha_toReal_pos).mpr (half_lt_self ha_toReal_pos)
    simpa [ENNReal.ofReal_toReal ha_ne_top] using hlt'
  exact ((hu _ (half_pos ha_toReal_pos)).trans_lt (hlt.trans_le (min_le_left u 1))).false

private lemma oRegularUpperIndex_exp_eq_zero_of_lt_one {lam : ℝ} (hlam : lam < 1) :
    oRegularUpperIndex Real.exp lam = 0 := by
  refine eq_zero_of_forall_pos_le_ofReal fun ε hε ↦ ?_
  rw [oRegularUpperIndex_def]
  refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ?_)
  have hlam_neg : lam - 1 < 0 := sub_neg.mpr hlam
  refine ⟨Real.log ε / (lam - 1), fun x hx ↦ ENNReal.ofReal_le_ofReal ?_⟩
  rw [exp_ratio_eq]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx hlam_neg.le)).trans_eq
    (by rw [mul_div_cancel₀ _ hlam_neg.ne, Real.exp_log hε])

private lemma oRegularLowerIndex_exp_eq_top_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    oRegularLowerIndex Real.exp lam = ⊤ := by
  by_contra hne
  let c : ℝ := (oRegularLowerIndex Real.exp lam).toReal + 1
  have hc_pos : 0 < c := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hlam_pos : 0 < lam - 1 := sub_pos.mpr hlam
  have h_ev :
      ∀ᶠ x in atTop, ENNReal.ofReal c ≤ ENNReal.ofReal (Real.exp (lam * x) / Real.exp x) := by
    refine eventually_atTop.mpr ⟨Real.log c / (lam - 1), fun x hx ↦ ENNReal.ofReal_le_ofReal ?_⟩
    rw [exp_ratio_eq]
    exact (Real.exp_log hc_pos).symm.trans_le
      ((by rw [mul_div_cancel₀ _ hlam_pos.ne'] :
        Real.exp (Real.log c) = Real.exp ((lam - 1) * (Real.log c / (lam - 1)))).trans_le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam_pos.le)))
  have hle : ENNReal.ofReal c ≤ oRegularLowerIndex Real.exp lam := by
    rw [oRegularLowerIndex_def]; exact le_liminf_of_le (by isBoundedDefault) h_ev
  have hlt_ofReal : oRegularLowerIndex Real.exp lam < ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (lt_add_one _)
  exact (hlt_ofReal.trans_le hle).false

/-- Counterexample showing why restricting the positive-measure set $E$ to $(1, \infty)$ (rather
than allowing $E \subseteq (0, \infty)$) is essential: `Real.exp` satisfies $f^*(\lambda) = 0 <
\infty$ on $E = (0, 1) \subseteq (0, \infty)$, and for every $a_0 \ge 1$ there exists $\lambda_0 >
2 a_0$ with $f_*(\lambda_0) = \top > 0$, yet no $a_0 \ge 1$ has $f^*(\lambda) < \infty$ for all
$\lambda \ge a_0$ and `Real.exp` is not O-regularly varying. -/
theorem appendix_positive_measure_unrestricted_counterexample :
    Measurable Real.exp ∧
      (∀ x : ℝ, 0 < Real.exp x) ∧
      Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 ∧
      MeasurableSet (Set.Ioo (0 : ℝ) 1) ∧
      0 < MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) ∧
      (∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        oRegularUpperIndex Real.exp lam = 0 ∧
          oRegularUpperIndex Real.exp lam < ⊤) ∧
      (¬ ∃ a₀ ≥ (1 : ℝ), ∀ lam ≥ a₀, oRegularUpperIndex Real.exp lam < ⊤) ∧
      (∀ a₀ ≥ (1 : ℝ), ∃ lam₀ > 2 * a₀,
        0 < oRegularLowerIndex Real.exp lam₀ ∧
          oRegularLowerIndex Real.exp lam₀ = ⊤) ∧
      ¬ IsORegular Real.exp := by
  refine ⟨Real.measurable_exp, Real.exp_pos, Ioo_subset_Ioi_self, measurableSet_Ioo,
    by simp [Real.volume_Ioo], fun lam hlam ↦ ?_, ?_, fun a₀ ha₀ ↦ ?_, not_isORegular_exp⟩
  · have hzero := oRegularUpperIndex_exp_eq_zero_of_lt_one hlam.2
    exact ⟨hzero, hzero ▸ ENNReal.zero_lt_top⟩
  · rintro ⟨a₀, ha₀, htail⟩
    have hlow := oRegularLowerIndex_exp_eq_top_of_one_lt (by linarith : (1 : ℝ) < a₀ + 1)
    have htop : oRegularUpperIndex Real.exp (a₀ + 1) = ⊤ :=
      top_le_iff.mp (hlow ▸ oRegularLowerIndex_le_upper Real.exp (a₀ + 1))
    exact (htop ▸ htail (a₀ + 1) (by linarith)).false
  · refine ⟨2 * a₀ + 1, by linarith, ?_⟩
    have htop := oRegularLowerIndex_exp_eq_top_of_one_lt (by linarith : (1 : ℝ) < 2 * a₀ + 1)
    exact ⟨htop ▸ ENNReal.zero_lt_top, htop⟩

/-- Counterexample showing why the strict positivity hypothesis $0 < f_*(\lambda_0)$ (rather than
the additive carryover $f_*(\lambda_0) > -\infty$) is essential: for $f(x) = \exp(-x)$,
$f^*(\lambda) < \infty$ for all $\lambda \ge 1$ and the extended-real `liminf` of ratios is
$\ge 0 > -\infty$ (`⊥ : EReal`) for every $\lambda \in \mathbb{R}$, yet $f_*(2) = 0$ so $f$ has
neither finite positive indices nor O-regular variation. -/
theorem appendix_neg_exp_lower_index_erratum :
    Measurable (fun x : ℝ ↦ Real.exp (-x)) ∧
      (∀ x : ℝ, 0 < Real.exp (-x)) ∧
      (∀ lam ≥ (1 : ℝ), oRegularUpperIndex (fun x : ℝ ↦ Real.exp (-x)) lam < ⊤) ∧
      (∀ lam : ℝ,
        (0 : EReal) ≤
          Filter.liminf
            (fun x : ℝ ↦ ((Real.exp (-(lam * x)) / Real.exp (-x) : ℝ) : EReal))
            Filter.atTop ∧
        (⊥ : EReal) <
          Filter.liminf
            (fun x : ℝ ↦ ((Real.exp (-(lam * x)) / Real.exp (-x) : ℝ) : EReal))
            Filter.atTop) ∧
      oRegularLowerIndex (fun x : ℝ ↦ Real.exp (-x)) 2 = 0 ∧
      ¬ HasFiniteORegularIndices (fun x : ℝ ↦ Real.exp (-x)) ∧
      ¬ IsORegular (fun x : ℝ ↦ Real.exp (-x)) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hf_meas : Measurable f := Real.measurable_exp.comp measurable_neg
  have hf_pos : ∀ x : ℝ, 0 < f x := fun x ↦ Real.exp_pos (-x)
  have hf_upper : ∀ lam ≥ (1 : ℝ), oRegularUpperIndex f lam < ⊤ := fun lam hlam ↦ by
    refine oRegularUpperIndex_lt_top_iff.mpr
      ⟨1, zero_lt_one, eventually_atTop.mpr ⟨0, fun x hx ↦ ?_⟩⟩
    dsimp only [f]; rw [neg_exp_ratio_eq]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
  have hf_ereal : ∀ lam : ℝ,
      (0 : EReal) ≤
        Filter.liminf (fun x : ℝ ↦ ((Real.exp (-(lam * x)) / Real.exp (-x) : ℝ) : EReal))
          Filter.atTop ∧
      (⊥ : EReal) <
        Filter.liminf (fun x : ℝ ↦ ((Real.exp (-(lam * x)) / Real.exp (-x) : ℝ) : EReal))
          Filter.atTop := fun lam ↦ by
    have h0 : (0 : EReal) ≤
        Filter.liminf (fun x : ℝ ↦ ((Real.exp (-(lam * x)) / Real.exp (-x) : ℝ) : EReal))
          Filter.atTop :=
      le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun x ↦
        EReal.coe_nonneg.mpr (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    exact ⟨h0, lt_of_lt_of_le (by norm_num : (⊥ : EReal) < 0) h0⟩
  have hf_low2 : oRegularLowerIndex f 2 = 0 := by
    refine eq_zero_of_forall_pos_le_ofReal fun ε hε ↦ (oRegularLowerIndex_le_upper f 2).trans ?_
    rw [oRegularUpperIndex_def]
    refine limsup_le_of_le (by isBoundedDefault)
      (eventually_atTop.mpr ⟨-Real.log ε, fun x hx ↦ ENNReal.ofReal_le_ofReal ?_⟩)
    dsimp only [f]; rw [neg_exp_ratio_eq]
    exact (Real.exp_le_exp.mpr (by linarith : -(2 - 1) * x ≤ Real.log ε)).trans_eq
      (Real.exp_log hε)
  have hnot_fin : ¬ HasFiniteORegularIndices f := fun hfin ↦ by
    rw [hasFiniteORegularIndices_iff] at hfin
    exact (lt_irrefl (0 : ℝ≥0∞)) (hf_low2 ▸ (hfin.2 2 one_le_two).1)
  exact ⟨hf_meas, hf_pos, hf_upper, hf_ereal, hf_low2, hnot_fin,
    fun hor ↦ hnot_fin hor.hasFiniteORegularIndices⟩

/-! ### 3. Repaired Equivalences (`sec:OR`) -/

/-- Repaired Steinhaus tail finiteness: if $f(x) > 0$ eventually as $x \to +\infty$ and
$f^*(\lambda) < \infty$ on a Lebesgue measurable subset $E \subseteq (1, \infty)$ of positive
measure, then there exists $a_0 \ge 1$ such that $f^*(\lambda) < \infty$ for all
$\lambda \ge a_0$. -/
theorem appendix_steinhaus_tail {f : ℝ → ℝ} (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    {E : Set ℝ} (hE_sub : E ⊆ Set.Ioi 1) (hE_meas : MeasurableSet E)
    (hE_pos : 0 < volume E) (hE_bd : ∀ lam ∈ E, oRegularUpperIndex f lam < ⊤) :
    ∃ a₀ ≥ (1 : ℝ), ∀ lam ≥ a₀, oRegularUpperIndex f lam < ⊤ :=
  HasORegularPositiveMeasureUpperBound.exists_tail_oRegularUpperIndex_lt_top
    (hasORegularPositiveMeasureUpperBound_iff.mpr ⟨hf_pos, E, hE_sub, hE_meas, hE_pos, hE_bd⟩)

/-- Repaired Bingham–Goldie–Teugels scaling-index propagation: if $f(x) > 0$ eventually,
$f^*(\lambda) < \infty$ for all $\lambda \ge a_0 \ge 1$, and $f_*(\lambda_0) > 0$ for some
$\lambda_0 \ge 2 a_0$, then $0 < f_*(\lambda) \le f^*(\lambda) < \infty$ for every
$\lambda > 0$. -/
theorem appendix_bgt_propagation {f : ℝ → ℝ} (hf_pos : ∀ᶠ x in atTop, 0 < f x)
    {a₀ : ℝ} (ha₀ : 1 ≤ a₀)
    (hupper : ∀ lam ≥ a₀, oRegularUpperIndex f lam < ⊤)
    (hlower : ∃ lam₀ ≥ 2 * a₀, 0 < oRegularLowerIndex f lam₀) :
    ∀ lam > 0,
      0 < oRegularLowerIndex f lam ∧
        oRegularLowerIndex f lam ≤ oRegularUpperIndex f lam ∧
        oRegularUpperIndex f lam < ⊤ := fun lam hlam ↦
  let h := forall_pos_oRegularIndex_bounds hf_pos ha₀ hupper hlower lam hlam
  ⟨h.1, oRegularLowerIndex_le_upper f lam, h.2⟩

/-- Repaired six-way equivalence of O-regular variation characterizations for Borel measurable
functions: `IsORegular`, `HasORegularBgtCriterion`, `HasFiniteORegularIndices`,
`HasORegularPolyBounds`, `IsORegularAllRatios`, and `IsORegularSomeRatios`. -/
theorem appendix_oregular_tfae {f : ℝ → ℝ} (hf : Measurable f) :
    [IsORegular f, HasORegularBgtCriterion f, HasFiniteORegularIndices f,
      HasORegularPolyBounds f, IsORegularAllRatios f, IsORegularSomeRatios f].TFAE :=
  isORegular_measurable_tfae hf

/-- Measurable-free four-way equivalence of O-regular variation characterizations: `IsORegular`,
`HasORegularPolyBounds`, `IsORegularAllRatios`, and `IsORegularSomeRatios`. -/
theorem appendix_oregular_measurable_free_tfae (f : ℝ → ℝ) :
    [IsORegular f, HasORegularPolyBounds f, IsORegularAllRatios f,
      IsORegularSomeRatios f].TFAE :=
  isORegular_tfae f

/-- Implication from `HasORegularPolyBounds` to `IsORegularAllRatios`. -/
theorem appendix_polyBounds_implies_allRatios {f : ℝ → ℝ} (hf : HasORegularPolyBounds f) :
    IsORegularAllRatios f :=
  hf.isORegularAllRatios

/-- Implication from `IsORegularAllRatios` to `IsORegularSomeRatios`. -/
theorem appendix_allRatios_implies_someRatios {f : ℝ → ℝ} (hf : IsORegularAllRatios f) :
    IsORegularSomeRatios f :=
  hf.isORegularSomeRatios

/-- Implication from `IsORegularSomeRatios` to `HasORegularBgtCriterion`. -/
theorem appendix_someRatios_implies_bgt {f : ℝ → ℝ} (hf : IsORegularSomeRatios f) :
    HasORegularBgtCriterion f :=
  hf.isORegular.hasORegularBgtCriterion

/-- Implication from `HasORegularBgtCriterion` to `HasFiniteORegularIndices`. -/
theorem appendix_bgt_implies_finiteIndices {f : ℝ → ℝ} (hf : HasORegularBgtCriterion f) :
    HasFiniteORegularIndices f :=
  hf.hasFiniteORegularIndices

/-- Implication from `HasFiniteORegularIndices` to `HasORegularPolyBounds` for Borel measurable
functions. -/
theorem appendix_finiteIndices_implies_polyBounds {f : ℝ → ℝ} (hf : Measurable f)
    (hfin : HasFiniteORegularIndices f) : HasORegularPolyBounds f :=
  (hfin.isORegular hf).hasORegularPolyBounds

/-- Elementary direct implication from `IsORegularSomeRatios` to `IsORegularAllRatios` by
stretching the dilation window via `stretching_interval_ratio`. -/
theorem appendix_someRatios_implies_allRatios {f : ℝ → ℝ} (hf : IsORegularSomeRatios f) :
    IsORegularAllRatios f := by
  rcases hf.isORegular with ⟨hf_pos, x₀, hx₀, hf_on⟩
  have hpos_on : ∀ x > x₀, 0 < f x := by
    rcases hf_on.pos_or_eq_zero_of_gt with hpos | hzero
    · exact hpos
    · obtain ⟨X, hX⟩ := eventually_atTop.mp hf_pos
      have hfx := hX (max (x₀ + 1) X) (le_max_right _ _)
      have hz := hzero (max (x₀ + 1) X) (lt_of_lt_of_le (lt_add_one x₀) (le_max_left _ _))
      linarith
  rw [isORegularAllRatios_iff]
  intro c₀ c₁ hc₀ hc₁ _
  let d : ℝ := max 2 (max c₀ c₁)
  have hd : 1 < d := one_lt_two.trans_le (le_max_left _ _)
  have hd_pos : 0 < d := zero_lt_one.trans hd
  obtain ⟨A, B, hA, hA1, h1B, hbd⟩ := stretching_interval_ratio hf_on hd
  have hB_pos : 0 < B := zero_lt_one.trans_le h1B
  have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀
  have hc₀_le_d : c₀ ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hc₁_le_d : c₁ ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  let C₀ : ℝ := min A B⁻¹
  let C₁ : ℝ := max B A⁻¹
  have hC₀_pos : 0 < C₀ := lt_min hA (inv_pos.mpr hB_pos)
  have hC₀_le_C₁ : C₀ ≤ C₁ :=
    (min_le_left A B⁻¹).trans ((hA1.trans h1B).trans (le_max_left B A⁻¹))
  refine ⟨C₀, C₁, d * x₀, hC₀_pos, hC₀_le_C₁, mul_pos hd_pos hx₀, ?_, ?_⟩
  · intro x hx; exact hpos_on x ((lt_mul_of_one_lt_left hx₀ hd).trans hx)
  · intro x hx y hlow hup
    have hx_gt : x₀ < x := (lt_mul_of_one_lt_left hx₀ hd).trans hx
    have hx_nn : 0 ≤ x := (hx₀.trans hx_gt).le
    have hxd_gt : x₀ < x / d := (lt_div_iff₀ hd_pos).mpr (by linarith)
    have hxd_le_y : x / d ≤ y := (div_le_div_of_nonneg_left hx_nn hc₀_pos hc₀_le_d).trans hlow
    have hy_gt : x₀ < y := hxd_gt.trans_le hxd_le_y
    have hfx_pos : 0 < f x := hpos_on x hx_gt
    rcases le_total y x with hyx | hxy
    · have hstep := hbd x hx_gt y hy_gt.le hxd_le_y hyx
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ hfx_pos).mpr hstep.1),
        ((div_le_iff₀ hfx_pos).mpr hstep.2).trans (le_max_left _ _)⟩
    · have hyd_le_x : y / d ≤ x := (div_le_iff₀ hd_pos).mpr
        (hup.trans ((mul_le_mul_of_nonneg_right hc₁_le_d hx_nn).trans_eq (mul_comm d x)))
      have hstep := hbd y hy_gt x hx_gt.le hyd_le_x hxy
      have hlow' : B⁻¹ ≤ f y / f x :=
        (le_div_iff₀ hfx_pos).mpr ((inv_mul_le_iff₀ hB_pos).mpr (by linarith [hstep.2]))
      have hup' : f y / f x ≤ A⁻¹ :=
        (div_le_iff₀ hfx_pos).mpr ((le_inv_mul_iff₀ hA).mpr (by linarith [hstep.1]))
      exact ⟨(min_le_right _ _).trans hlow', hup'.trans (le_max_right _ _)⟩

/-- Equivalence between `IsORegular f` and `HasORegularBgtCriterion f` for Borel measurable
functions. -/
theorem appendix_oregular_iff_bgt {f : ℝ → ℝ} (hf : Measurable f) :
    IsORegular f ↔ HasORegularBgtCriterion f :=
  isORegular_iff_hasORegularBgtCriterion hf

/-- Equivalence between `IsORegular f` and `HasFiniteORegularIndices f` for Borel measurable
functions. -/
theorem appendix_oregular_iff_finiteIndices {f : ℝ → ℝ} (hf : Measurable f) :
    IsORegular f ↔ HasFiniteORegularIndices f :=
  isORegular_iff_hasFiniteORegularIndices hf

/-- Equivalence between `IsORegular f` and repaired `HasORegularPolyBounds f`. -/
theorem appendix_oregular_iff_polyBounds {f : ℝ → ℝ} :
    IsORegular f ↔ HasORegularPolyBounds f :=
  isORegular_iff_hasORegularPolyBounds

/-- Equivalence between `IsORegular f` and `IsORegularAllRatios f`. -/
theorem appendix_oregular_iff_allRatios {f : ℝ → ℝ} :
    IsORegular f ↔ IsORegularAllRatios f :=
  isORegular_iff_isORegularAllRatios

/-- Equivalence between `IsORegular f` and `IsORegularSomeRatios f`. -/
theorem appendix_oregular_iff_someRatios {f : ℝ → ℝ} :
    IsORegular f ↔ IsORegularSomeRatios f :=
  isORegular_iff_isORegularSomeRatios

/-- Any function strictly positive on $(X, \infty)$ ($X > 0$) trivially satisfies the degenerate
ratio inequality with $c_0 = c_1 = 1$. -/
theorem appendix_trivial_ratios_of_pos {f : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hf_pos : ∀ x > X, 0 < f x) :
    ∃ C₀ C₁ X' : ℝ, 0 < C₀ ∧ C₀ ≤ C₁ ∧ 0 < X' ∧ (∀ x > X', 0 < f x) ∧
      ∀ x > X', ∀ y, x / 1 ≤ y → y ≤ 1 * x → C₀ ≤ f y / f x ∧ f y / f x ≤ C₁ := by
  refine ⟨1, 1, X, zero_lt_one, le_rfl, hX, hf_pos, fun x hx y hlow hup ↦ ?_⟩
  have hyx : y = x := le_antisymm (by linarith) (by linarith)
  simp [hyx, (hf_pos x hx).ne']

/-- Sharpness witness for the non-degeneracy condition $c_0 > 1 \vee c_1 > 1$: `Real.exp`
satisfies the ratio inequality for $c_0 = c_1 = 1$ yet is not O-regularly varying. -/
theorem appendix_trivial_ratios_remark :
    ∃ f : ℝ → ℝ, ¬ IsORegular f ∧
      ∃ C₀ C₁ X : ℝ, 0 < C₀ ∧ C₀ ≤ C₁ ∧ 0 < X ∧ (∀ x > X, 0 < f x) ∧
        ∀ x > X, ∀ y, x / 1 ≤ y → y ≤ 1 * x → C₀ ≤ f y / f x ∧ f y / f x ≤ C₁ :=
  exists_not_isORegular_ratio_one_one

/-- Sharpness witness showing directly that the degenerate ratio condition $c_0 = c_1 = 1$ does
not imply the Bingham–Goldie–Teugels criterion. -/
theorem appendix_trivial_ratios_not_bgt :
    ∃ f : ℝ → ℝ, ¬ HasORegularBgtCriterion f ∧
      ∃ C₀ C₁ X : ℝ, 0 < C₀ ∧ C₀ ≤ C₁ ∧ 0 < X ∧ (∀ x > X, 0 < f x) ∧
        ∀ x > X, ∀ y, x / 1 ≤ y → y ≤ 1 * x → C₀ ≤ f y / f x ∧ f y / f x ≤ C₁ := by
  refine ⟨Real.exp, fun h ↦ not_isORegular_exp
      ((isORegular_iff_hasORegularBgtCriterion Real.measurable_exp).mpr h),
    1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, fun x _ ↦ Real.exp_pos x, fun x _ y hlow hup ↦ ?_⟩
  have hyx : y = x := le_antisymm (by linarith) (by linarith)
  simp [hyx]

end Papers.arxiv_2507_16064
