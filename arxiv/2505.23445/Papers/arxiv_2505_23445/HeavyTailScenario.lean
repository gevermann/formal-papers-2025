module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23445.HeavyTailIntegrals
public import Papers.arxiv_2505_23445.HeavyTailModel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Heavy-Tailed Goodhart Scenario and Tail-Lightness Rate Comparison

Asymptotic probability, normalization, conditional goal and discrepancy expectations, Strong/Weak
Goodhart classification, and shape-parameter comparison for the coupled exponential-goal and
heavy-tailed-discrepancy model from Section 4.4 (`results.tex:22-26`, `results.tex:220-277`,
`tab:summary`) and Appendix 6.5–6.7 (`appendix.tex:670-788`, ,
, ) of Majka and El-Mhamdi
(`arXiv:2505.23445v2`).

## Main declarations

* `Papers.arxiv_2505_23445.lemma_EHT_10`, `lemma_EHT_10_equiv`: sharp four-term expansion
  of $\mathbb{P}(G + \xi > m)$ up to $o(m^{-(4b-1)})$ and leading equivalence
  (`appendix.tex:670-676`, Lemma 6.15).
* `Papers.arxiv_2505_23445.inv_heavyProxy_prob_asymptotic`: four-term reciprocal probability
  expansion $\Delta = \mathbb{P}(G + \xi > m)^{-1}$ up to $o(m^{-(2b+1)})$ (`appendix.tex:734-743`).
* `Papers.arxiv_2505_23445.lemma_esp_goal_heavy_four_term`,
  `not_lemma_esp_goal_heavy_paper`, `not_lemma_esp_goal_heavy_fourth_coeff`,
  `lemma_esp_goal_heavy`: repaired four-term expansion of $\mathbb{E}[G \mid M > m]$ (fixing the
  $m^{1-2b}$ denominator and the omitted $N = 4$ contribution from `lma:EHT:5` in the fourth
  term), two counterexamples refuting the printed appendix formula, and
  $\mathbb{E}[G \mid M > m] \sim \eta^{b-1}/m^{b-1} \to 0$ (`results.tex:255-261`, Lemma 4.3).
* `Papers.arxiv_2505_23445.strongGoodhart_heavyTailMeasure`,
  `weakGoodhart_heavyTailMeasure`, `not_benignGoodhart_heavyTailMeasure`,
  `not_noGoodhart_heavyTailMeasure`: Goodhart regime classification (`results.tex:24, 225, 271`).
* `Papers.arxiv_2505_23445.condExpAbove_heavyGoal_div_tendsto_zero_of_lt`,
  `condExpAbove_heavyGoal_eventually_lt_of_lt`: faster decay of $\mathbb{E}[G \mid M > m]$ for
  larger shape parameter $b$ (`results.tex:25, 271-275`).
* `Papers.arxiv_2505_23445.lemma_esp_noise_heavy_four_term`,
  `not_unnormalized_heavyNoise_paper`, `lemma_esp_noise_heavy`: four-term expansion and
  leading linear growth $\mathbb{E}[\xi \mid M > m] \sim m (b - 1)/(b - 2) \to +\infty$ for
  $b > 2$ (`results.tex:227-232`, Lemma 4.2; `appendix.tex:751-788`), plus refutation of the
  unnormalized intermediate display `appendix.tex:785`.

## Formalization notes

* `appendix.tex:674, 736` (, Lemma 6.15): writes $o(1/m^{1-4b})$ in place of
  $o(1/m^{4b-1})$ (which is weak rather than false since $1/m^{1-4b} = m^{4b-1} \to \infty$,
  whereas line 738 uses $o(1/m^{4b-1})$ to factor out $\eta^{b-1}/m^{b-1}$ with $o(1/m^{3b})$);
  `lemma_EHT_10` proves the sharp $o(1/m^{4b-1})$ remainder.
* `appendix.tex:713-714` (, Lemma 4.3): writes $m^{1-2b}$ in the second
  term (inherited from `lma:EHT:4`) and $-2(b-1)(3b-2)(27b-23)\eta^{4b-4}/m^{4b-1}$ in the fourth
  term (from truncating `lma:EHT:5` at $N = 3$ and omitting $20(b-1)(5b-4)(5b-3)$); the repaired
  fourth coefficient is $2(b-1)(169b^2 - 227b + 74)$ (`lemma_esp_goal_heavy_four_term`), with
  both defects refuted for all $\eta > 0, b > 1$ in `not_lemma_esp_goal_heavy_paper` and
  `not_lemma_esp_goal_heavy_fourth_coeff`.
* `appendix.tex:785` omits the dominant term $(b-1)\eta^{b-1}/((b-2)m^{b-2})$, the $(b-1)$
  factor, and the $A_6$ integral in the unnormalized intermediate display for
  $\alpha\mathbb{E}[\xi \mid G + \xi > m]$ (`not_unnormalized_heavyNoise_paper`), though the
  final normalized four-term formula in `appendix.tex:753` is exact for $b > 2$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory

namespace Papers.arxiv_2505_23445

section Helpers

private noncomputable def heavyU (η b m : ℝ) : ℝ := η ^ (b - 1) / m ^ b

private lemma heavyU_pow_eq {η b m : ℝ} (hη : 0 < η) (hm : 0 < m) (k : ℕ) :
    heavyU η b m ^ k = η ^ ((k : ℝ) * (b - 1)) / m ^ ((k : ℝ) * b) := by
  dsimp [heavyU]
  rw [div_pow, ← Real.rpow_natCast (η ^ (b - 1)), ← Real.rpow_mul hη.le,
    ← Real.rpow_natCast (m ^ b), ← Real.rpow_mul hm.le]
  congr 1 <;> congr 1 <;> ring

private lemma rpow_linear_split {x : ℝ} (hx : 0 < x) {p a c : ℝ} {k : ℕ}
    (hp : p = a + (k : ℝ) * c) :
    x ^ p = x ^ a * (x ^ c) ^ k := by
  subst hp
  rw [Real.rpow_add hx, ← Real.rpow_natCast (x ^ c), ← Real.rpow_mul hx.le]
  congr 2; ring

private lemma heavyU_tendsto_zero {η b : ℝ} (hb : 1 < b) :
    Tendsto (heavyU η b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℝ ↦ η ^ (b - 1) * m ^ (-b)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < b)).const_mul
      (η ^ (b - 1))
  refine h1.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ ?_)
  dsimp only [heavyU]; rw [Real.rpow_neg hm.le, div_eq_mul_inv]

private lemma tendsto_one_div_rpow_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun m : ℝ ↦ 1 / m ^ p) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop hp).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  rw [Real.rpow_neg hm.le, one_div]

private lemma tendsto_const_div_rpow_atTop {p : ℝ} (hp : 0 < p) (c : ℝ) :
    Tendsto (fun m : ℝ ↦ c / m ^ p) atTop (𝓝 0) := by
  simpa only [mul_one_div, mul_zero] using (tendsto_one_div_rpow_atTop hp).const_mul c

private lemma isLittleO_one_div_rpow_of_lt {p q : ℝ} (hpq : p < q) :
    (fun m : ℝ ↦ 1 / m ^ q) =o[atTop] fun m : ℝ ↦ 1 / m ^ p := by
  refine (isLittleO_iff_tendsto' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm h0 ↦
    absurd h0 (one_div_ne_zero (Real.rpow_pos_of_pos hm p).ne'))).mpr ?_
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hp0 : m ^ p ≠ 0 := (Real.rpow_pos_of_pos hm p).ne'
  have hq0 : m ^ q ≠ 0 := (Real.rpow_pos_of_pos hm q).ne'
  rw [show (1 / m ^ q) / (1 / m ^ p) = m ^ p / m ^ q by field_simp [hp0, hq0],
    ← Real.rpow_sub hm, show -(q - p) = p - q by ring]

private lemma isLittleO_const_div_rpow_of_lt {p q : ℝ} (hpq : p < q) (c : ℝ) :
    (fun m : ℝ ↦ c / m ^ q) =o[atTop] fun m : ℝ ↦ 1 / m ^ p := by
  simpa only [mul_one_div] using (isLittleO_one_div_rpow_of_lt hpq).const_mul_left c

private lemma isLittleO_exp_neg_sub_one_div_rpow (η p : ℝ) :
    (fun m : ℝ ↦ Real.exp (-(m - η))) =o[atTop] fun m : ℝ ↦ 1 / m ^ p := by
  have h1 : (fun m : ℝ ↦ Real.exp η * Real.exp (-1 * m)) =o[atTop] fun m : ℝ ↦ m ^ (-p) :=
    (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-p)).const_mul_left (Real.exp η)
  refine h1.congr' (Eventually.of_forall fun m ↦ ?_) ?_
  · dsimp only; rw [← Real.exp_add]; congr 1; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [Real.rpow_neg hm.le, one_div]

private lemma isLittleO_mul_exp_neg_sub_one_div_rpow (η p : ℝ) :
    (fun m : ℝ ↦ (m - η + 1) * Real.exp (-(m - η))) =o[atTop] fun m : ℝ ↦ 1 / m ^ p := by
  have hO : (fun m : ℝ ↦ m - η + 1) =O[atTop] fun m : ℝ ↦ m := by
    refine isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop (max 1 (|η - 1|))] with m hm
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
    have hηm : |η - 1| ≤ m := le_trans (le_max_right _ _) hm
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_lt_one.trans_le hm1).le]
    have hsub : |m - η + 1| ≤ m + |η - 1| := by
      have : m - η + 1 = m - (η - 1) := by ring
      rw [this]
      calc
        |m - (η - 1)| ≤ |m| + |η - 1| := abs_sub _ _
        _ = m + |η - 1| := by rw [abs_of_nonneg (zero_lt_one.trans_le hm1).le]
    linarith
  have ho : (fun m : ℝ ↦ Real.exp (-(m - η))) =o[atTop] fun m : ℝ ↦ 1 / m ^ (p + 1) :=
    isLittleO_exp_neg_sub_one_div_rpow η (p + 1)
  refine (hO.mul_isLittleO ho).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  rw [mul_one_div, show m / m ^ (p + 1) = m ^ (1 : ℝ) / m ^ (p + 1) by rw [Real.rpow_one],
    ← Real.rpow_sub hm, show 1 - (p + 1) = -p by ring, Real.rpow_neg hm.le, one_div]

private lemma heavyU_pow_isLittleO_three {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (k : ℕ)
    (hk : 4 ≤ k) :
    (fun m : ℝ ↦ heavyU η b m ^ k) =o[atTop] fun m : ℝ ↦ heavyU η b m ^ 3 := by
  have ht0 := (heavyU_tendsto_zero (η := η) hb).pow (k - 3)
  rw [zero_pow (by omega : (k - 3 : ℕ) ≠ 0)] at ht0
  have hev : ∀ᶠ m : ℝ in atTop, 0 < heavyU η b m := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    dsimp [heavyU]; positivity
  refine (isLittleO_iff_tendsto' (hev.mono fun m hm h0 ↦
    absurd h0 (pow_ne_zero 3 hm.ne'))).mpr (ht0.congr' (hev.mono fun m hm ↦ ?_))
  dsimp only; rw [pow_sub₀ _ hm.ne' (by omega : 3 ≤ k), div_eq_mul_inv]

private lemma rpow_mul_isLittleO_heavyU_three {η b r c : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : f =o[atTop] fun m : ℝ ↦ 1 / m ^ (r + 3 * b)) :
    (fun m : ℝ ↦ c * m ^ r * f m) =o[atTop] fun m : ℝ ↦ heavyU η b m ^ 3 := by
  have hO : (fun m : ℝ ↦ c * m ^ r * (1 / m ^ (r + 3 * b))) =O[atTop]
      fun m : ℝ ↦ heavyU η b m ^ 3 := by
    refine isBigO_iff.mpr ⟨|c| * η ^ (3 - 3 * b), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hm1 : m ^ r * (1 / m ^ (r + 3 * b)) = 1 / m ^ (3 * b) := by
      rw [mul_one_div, ← Real.rpow_sub hm, show r - (r + 3 * b) = -(3 * b) by ring,
        Real.rpow_neg hm.le, one_div]
    have hη3 : η ^ (3 - 3 * b) * η ^ (3 * b - 3) = 1 := by
      rw [← Real.rpow_add hη, show (3 - 3 * b) + (3 * b - 3) = 0 by ring, Real.rpow_zero]
    have hu3 : heavyU η b m ^ 3 = η ^ (3 * b - 3) / m ^ (3 * b) := by
      have h := heavyU_pow_eq (b := b) hη hm 3; push_cast at h; rw [h]; ring_nf
    rw [mul_assoc, hm1, hu3, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hm.le _)),
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg hm.le _))]
    have h_eq : |c| * (1 / m ^ (3 * b)) =
        |c| * η ^ (3 - 3 * b) * (η ^ (3 * b - 3) / m ^ (3 * b)) := by
      calc
        |c| * (1 / m ^ (3 * b)) = |c| * (η ^ (3 - 3 * b) * η ^ (3 * b - 3)) / m ^ (3 * b) := by
          rw [hη3, mul_one, mul_one_div]
        _ = |c| * η ^ (3 - 3 * b) * (η ^ (3 * b - 3) / m ^ (3 * b)) := by ring
    exact h_eq.le
  exact ((isBigO_refl (fun m : ℝ ↦ c * m ^ r) atTop).mul_isLittleO hf).trans_isBigO hO

private lemma rpow_mul_heavyU_three_isLittleO {η b r c : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : f =o[atTop] fun m : ℝ ↦ heavyU η b m ^ 3) :
    (fun m : ℝ ↦ c * m ^ r * f m) =o[atTop] fun m : ℝ ↦ 1 / m ^ (3 * b - r) := by
  have hO : (fun m : ℝ ↦ c * m ^ r * heavyU η b m ^ 3) =O[atTop]
      fun m : ℝ ↦ 1 / m ^ (3 * b - r) := by
    refine isBigO_iff.mpr ⟨|c| * η ^ (3 * b - 3), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hu3 : heavyU η b m ^ 3 = η ^ (3 * b - 3) / m ^ (3 * b) := by
      have h := heavyU_pow_eq (b := b) hη hm 3; push_cast at h; rw [h]; ring_nf
    have hpow : m ^ r * heavyU η b m ^ 3 = η ^ (3 * b - 3) * (1 / m ^ (3 * b - r)) := by
      have hm_sub : m ^ r / m ^ (3 * b) = 1 / m ^ (3 * b - r) := by
        rw [← Real.rpow_sub hm, show r - 3 * b = -(3 * b - r) by ring, Real.rpow_neg hm.le, one_div]
      calc
        m ^ r * heavyU η b m ^ 3 = η ^ (3 * b - 3) * (m ^ r / m ^ (3 * b)) := by rw [hu3]; ring
        _ = η ^ (3 * b - 3) * (1 / m ^ (3 * b - r)) := by rw [hm_sub]
    rw [mul_assoc, hpow, norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg hη.le _),
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hm.le _))]
    ring_nf; exact le_rfl
  exact ((isBigO_refl (fun m : ℝ ↦ c * m ^ r) atTop).mul_isLittleO hf).trans_isBigO hO

private lemma poly3_tail_isLittleO {η b : ℝ} (hη : 0 < η) (hb : 1 < b)
    (e₄ e₅ e₆ : ℝ) :
    (fun m : ℝ ↦ e₄ * heavyU η b m ^ 4 + e₅ * heavyU η b m ^ 5 + e₆ * heavyU η b m ^ 6)
      =o[atTop] fun m : ℝ ↦ heavyU η b m ^ 3 :=
  (((heavyU_pow_isLittleO_three hη hb 4 (by omega)).const_mul_left e₄).add
    ((heavyU_pow_isLittleO_three hη hb 5 (by omega)).const_mul_left e₅)).add
    ((heavyU_pow_isLittleO_three hη hb 6 (by omega)).const_mul_left e₆)

private lemma prod_poly3_isLittleO {η b : ℝ} (hη : 0 < η) (hb : 1 < b)
    {X Y : ℝ → ℝ} (a₀ a₁ a₂ a₃ d₀ d₁ d₂ d₃ : ℝ)
    (hX : (fun m ↦ X m - (a₀ + a₁ * heavyU η b m + a₂ * heavyU η b m ^ 2 +
        a₃ * heavyU η b m ^ 3)) =o[atTop] fun m ↦ heavyU η b m ^ 3)
    (hY : (fun m ↦ Y m - (d₀ + d₁ * heavyU η b m + d₂ * heavyU η b m ^ 2 +
        d₃ * heavyU η b m ^ 3)) =o[atTop] fun m ↦ heavyU η b m ^ 3) :
    (fun m ↦ X m * Y m -
        (a₀ * d₀ + (a₀ * d₁ + a₁ * d₀) * heavyU η b m +
          (a₀ * d₂ + a₁ * d₁ + a₂ * d₀) * heavyU η b m ^ 2 +
          (a₀ * d₃ + a₁ * d₂ + a₂ * d₁ + a₃ * d₀) * heavyU η b m ^ 3))
      =o[atTop] fun m ↦ heavyU η b m ^ 3 := by
  let P : ℝ → ℝ := fun m ↦ a₀ + a₁ * heavyU η b m + a₂ * heavyU η b m ^ 2 +
    a₃ * heavyU η b m ^ 3
  let Q : ℝ → ℝ := fun m ↦ d₀ + d₁ * heavyU η b m + d₂ * heavyU η b m ^ 2 +
    d₃ * heavyU η b m ^ 3
  have hu := heavyU_tendsto_zero (η := η) hb
  have hP_lim : Tendsto P atTop (𝓝 a₀) := by
    dsimp only [P]
    simpa only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      add_zero] using (((tendsto_const_nhds (x := a₀)).add (hu.const_mul a₁)).add
      ((hu.pow 2).const_mul a₂)).add ((hu.pow 3).const_mul a₃)
  have hQ_lim : Tendsto Q atTop (𝓝 d₀) := by
    dsimp only [Q]
    simpa only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      add_zero] using (((tendsto_const_nhds (x := d₀)).add (hu.const_mul d₁)).add
      ((hu.pow 2).const_mul d₂)).add ((hu.pow 3).const_mul d₃)
  have hu3_lim : Tendsto (fun m ↦ heavyU η b m ^ 3) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 3 ≠ 0)] using hu.pow 3
  have hY_lim : Tendsto Y atTop (𝓝 d₀) := by
    have h0 := (hY.trans_tendsto hu3_lim).add hQ_lim
    rw [zero_add] at h0
    exact h0.congr (fun m ↦ by dsimp only [Q]; ring)
  have hY_O : Y =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := hY_lim.isBigO_one ℝ
  have hP_O : P =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := hP_lim.isBigO_one ℝ
  have hXY_PQ : (fun m ↦ X m * Y m - P m * Q m) =o[atTop] fun m ↦ heavyU η b m ^ 3 := by
    have h1 : (fun m ↦ (X m - P m) * Y m) =o[atTop] fun m ↦ heavyU η b m ^ 3 :=
      (hX.mul_isBigO hY_O).congr_right fun _ ↦ mul_one _
    have h2 : (fun m ↦ P m * (Y m - Q m)) =o[atTop] fun m ↦ heavyU η b m ^ 3 :=
      (hP_O.mul_isLittleO hY).congr_right fun _ ↦ one_mul _
    exact (h1.add h2).congr_left fun m ↦ by dsimp only [P, Q]; ring
  have hPQ_tail : (fun m ↦ P m * Q m -
      (a₀ * d₀ + (a₀ * d₁ + a₁ * d₀) * heavyU η b m +
        (a₀ * d₂ + a₁ * d₁ + a₂ * d₀) * heavyU η b m ^ 2 +
        (a₀ * d₃ + a₁ * d₂ + a₂ * d₁ + a₃ * d₀) * heavyU η b m ^ 3))
      =o[atTop] fun m ↦ heavyU η b m ^ 3 := by
    refine (poly3_tail_isLittleO hη hb (a₁ * d₃ + a₂ * d₂ + a₃ * d₁) (a₂ * d₃ + a₃ * d₂)
      (a₃ * d₃)).congr' (Eventually.of_forall fun m ↦ ?_) EventuallyEq.rfl
    dsimp only [P, Q]; ring
  exact (hXY_PQ.add hPQ_tail).congr_left fun m ↦ by ring

private lemma inv_one_add_poly3_isLittleO {η b : ℝ} (hη : 0 < η) (hb : 1 < b)
    {A : ℝ → ℝ} (c₁ c₂ c₃ : ℝ)
    (hA : (fun m ↦ A m - (1 + c₁ * heavyU η b m + c₂ * heavyU η b m ^ 2 +
        c₃ * heavyU η b m ^ 3)) =o[atTop] fun m ↦ heavyU η b m ^ 3) :
    (fun m ↦ (A m)⁻¹ - (1 + (-c₁) * heavyU η b m + (c₁ ^ 2 - c₂) * heavyU η b m ^ 2 +
        (-c₁ ^ 3 + 2 * c₁ * c₂ - c₃) * heavyU η b m ^ 3))
      =o[atTop] fun m ↦ heavyU η b m ^ 3 := by
  let S : ℝ → ℝ := fun m ↦ c₁ * heavyU η b m + c₂ * heavyU η b m ^ 2 +
    c₃ * heavyU η b m ^ 3
  let T : ℝ → ℝ := fun m ↦ 1 - S m + S m ^ 2 - S m ^ 3
  have hu := heavyU_tendsto_zero (η := η) hb
  have hS_lim : Tendsto S atTop (𝓝 0) := by
    dsimp only [S]
    simpa only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      add_zero] using ((hu.const_mul c₁).add ((hu.pow 2).const_mul c₂)).add
      ((hu.pow 3).const_mul c₃)
  have hu3_lim : Tendsto (fun m ↦ heavyU η b m ^ 3) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 3 ≠ 0)] using hu.pow 3
  have hA_lim : Tendsto A atTop (𝓝 1) := by
    have h0 := (hA.trans_tendsto hu3_lim).add (by simpa only [add_zero] using hS_lim.const_add 1)
    rw [zero_add] at h0
    exact h0.congr (fun m ↦ by dsimp only [S]; ring)
  have hAinv_lim : Tendsto (fun m ↦ (A m)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hA_lim.inv₀ one_ne_zero
  have hAinv_O : (fun m ↦ (A m)⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := hAinv_lim.isBigO_one ℝ
  have hT_lim : Tendsto T atTop (𝓝 1) := by
    dsimp only [T]
    simpa only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      add_zero] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hS_lim).add
      (hS_lim.pow 2)).sub (hS_lim.pow 3)
  have hT_O : T =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := hT_lim.isBigO_one ℝ
  have hS_O : S =O[atTop] heavyU η b := by
    have h1 : (fun m ↦ c₁ * heavyU η b m) =O[atTop] heavyU η b :=
      (isBigO_refl (heavyU η b) atTop).const_mul_left c₁
    have h2 : (fun m ↦ c₂ * heavyU η b m ^ 2) =O[atTop] heavyU η b :=
      (((hu.isBigO_one ℝ).mul (isBigO_refl (heavyU η b) atTop)).congr
        (fun m ↦ by ring) (fun _ ↦ one_mul _)).const_mul_left c₂
    have h3 : (fun m ↦ c₃ * heavyU η b m ^ 3) =O[atTop] heavyU η b :=
      ((((hu.pow 2).isBigO_one ℝ).mul (isBigO_refl (heavyU η b) atTop)).congr
        (fun m ↦ by ring) (fun _ ↦ one_mul _)).const_mul_left c₃
    exact (h1.add h2).add h3
  have hS4_o : (fun m ↦ S m ^ 4) =o[atTop] fun m ↦ heavyU η b m ^ 3 :=
    (hS_O.pow 4).trans_isLittleO (heavyU_pow_isLittleO_three hη hb 4 (by omega))
  have hrem_o : (fun m ↦ (A m)⁻¹ - T m) =o[atTop] fun m ↦ heavyU η b m ^ 3 := by
    have hAT : (fun m ↦ (A m - (1 + S m)) * T m) =o[atTop] fun m ↦ heavyU η b m ^ 3 :=
      ((hA.congr_left fun m ↦ by dsimp only [S]; ring).mul_isBigO hT_O).congr_right
        fun _ ↦ mul_one _
    have hnum : (fun m ↦ S m ^ 4 - (A m - (1 + S m)) * T m) =o[atTop]
        fun m ↦ heavyU η b m ^ 3 := hS4_o.sub hAT
    refine (hAinv_O.mul_isLittleO hnum).congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [hA_lim.eventually_ne one_ne_zero] with m hm
    dsimp only [T]; field_simp [hm]; ring
  have hT_poly : (fun m ↦ T m - (1 + (-c₁) * heavyU η b m +
      (c₁ ^ 2 - c₂) * heavyU η b m ^ 2 + (-c₁ ^ 3 + 2 * c₁ * c₂ - c₃) * heavyU η b m ^ 3))
      =o[atTop] fun m ↦ heavyU η b m ^ 3 := by
    have htail : (fun m ↦
        (c₂ ^ 2 + 2 * c₁ * c₃ - 3 * c₁ ^ 2 * c₂) * heavyU η b m ^ 4 +
        (2 * c₂ * c₃ - 3 * c₁ ^ 2 * c₃ - 3 * c₁ * c₂ ^ 2) * heavyU η b m ^ 5 +
        (c₃ ^ 2 - 6 * c₁ * c₂ * c₃ - c₂ ^ 3) * heavyU η b m ^ 6 +
        (-3 * c₁ * c₃ ^ 2 - 3 * c₂ ^ 2 * c₃) * heavyU η b m ^ 7 +
        (-3 * c₂ * c₃ ^ 2) * heavyU η b m ^ 8 +
        (-c₃ ^ 3) * heavyU η b m ^ 9) =o[atTop] fun m ↦ heavyU η b m ^ 3 :=
      (((poly3_tail_isLittleO hη hb (c₂ ^ 2 + 2 * c₁ * c₃ - 3 * c₁ ^ 2 * c₂)
        (2 * c₂ * c₃ - 3 * c₁ ^ 2 * c₃ - 3 * c₁ * c₂ ^ 2)
        (c₃ ^ 2 - 6 * c₁ * c₂ * c₃ - c₂ ^ 3)).add
        ((heavyU_pow_isLittleO_three hη hb 7 (by omega)).const_mul_left
          (-3 * c₁ * c₃ ^ 2 - 3 * c₂ ^ 2 * c₃))).add
        ((heavyU_pow_isLittleO_three hη hb 8 (by omega)).const_mul_left
          (-3 * c₂ * c₃ ^ 2))).add
        ((heavyU_pow_isLittleO_three hη hb 9 (by omega)).const_mul_left (-c₃ ^ 3))
    exact htail.congr_left fun m ↦ by dsimp only [T, S]; ring
  exact (hrem_o.add hT_poly).congr_left fun m ↦ by ring

end Helpers

section TailProbability

/-- Lemma 6.15 (, `appendix.tex:670-676`): sharp four-term asymptotic
expansion of $\mathbb{P}(G + \xi > m)$ up to $o(1 / m^{4b - 1})$, repairing the printed
$o(1 / m^{1 - 4b})$ exponent on `appendix.tex:674`. -/
theorem lemma_EHT_10 {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦
      (heavyTailMeasure η b).real {p | m < heavyProxy p} -
        (η ^ (b - 1) / m ^ (b - 1) +
          2 * η ^ (2 * b - 2) * (b - 1) / m ^ (2 * b - 1) +
          3 * η ^ (3 * b - 3) * (b - 1) * (3 * b - 2) / m ^ (3 * b - 1) +
          8 * η ^ (4 * b - 4) * (b - 1) * (2 * b - 1) * (4 * b - 3) / m ^ (4 * b - 1)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 1) := by
  refine ((lemma_EHT_4 hη hb).add
    (isLittleO_exp_neg_sub_one_div_rpow η (4 * b - 1))).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop η] with m hm
  rw [measureReal_heavyProxy_gt hη hb hm]; ring

/-- Leading asymptotic equivalence $\mathbb{P}(G + \xi > m) \sim (\eta / m)^{b - 1}$. -/
theorem lemma_EHT_10_equiv {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦ (heavyTailMeasure η b).real {p | m < heavyProxy p}) ~[atTop]
      fun m : ℝ ↦ η ^ (b - 1) / m ^ (b - 1) := by
  let g : ℝ → ℝ := fun m ↦ η ^ (b - 1) / m ^ (b - 1)
  have h1 : (fun m : ℝ ↦ (heavyTailMeasure η b).real {p | m < heavyProxy p} - g m) =o[atTop]
      fun m : ℝ ↦ 1 / m ^ (b - 1) := by
    have h4 := (lemma_EHT_10 hη hb).trans (isLittleO_one_div_rpow_of_lt (by linarith :
      b - 1 < 4 * b - 1))
    have h2 := isLittleO_const_div_rpow_of_lt (by linarith : b - 1 < 2 * b - 1)
      (2 * η ^ (2 * b - 2) * (b - 1))
    have h3 := isLittleO_const_div_rpow_of_lt (by linarith : b - 1 < 3 * b - 1)
      (3 * η ^ (3 * b - 3) * (b - 1) * (3 * b - 2))
    have h4' := isLittleO_const_div_rpow_of_lt (by linarith : b - 1 < 4 * b - 1)
      (8 * η ^ (4 * b - 4) * (b - 1) * (2 * b - 1) * (4 * b - 3))
    exact (((h4.add h2).add h3).add h4').congr_left fun m ↦ by dsimp only [g]; ring
  have hg_O : (fun m : ℝ ↦ 1 / m ^ (b - 1)) =O[atTop] g := by
    refine isBigO_iff.mpr ⟨η ^ (-(b - 1)), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hg0 : 0 < g m := by dsimp [g]; positivity
    have h1m : 0 < 1 / m ^ (b - 1) := one_div_pos.mpr (Real.rpow_pos_of_pos hm _)
    rw [Real.norm_of_nonneg h1m.le, Real.norm_of_nonneg hg0.le, Real.rpow_neg hη.le]
    dsimp [g]; rw [← mul_div_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hη _).ne', one_div]
  exact IsLittleO.isEquivalent (h1.trans_isBigO hg_O)

private lemma scaled_heavyProxy_prob_isLittleO {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦ (heavyTailMeasure η b).real {p | m < heavyProxy p} * (m / η) ^ (b - 1) -
        (1 + 2 * (b - 1) * heavyU η b m +
          3 * (b - 1) * (3 * b - 2) * heavyU η b m ^ 2 +
          8 * (b - 1) * (2 * b - 1) * (4 * b - 3) * heavyU η b m ^ 3))
      =o[atTop] fun m : ℝ ↦ heavyU η b m ^ 3 := by
  have hbase := rpow_mul_isLittleO_heavyU_three (r := b - 1) (c := η ^ (-(b - 1))) hη
    ((lemma_EHT_10 hη hb).congr_right fun m ↦ by rw [show b - 1 + 3 * b = 4 * b - 1 by ring])
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  dsimp [heavyU]
  rw [Real.rpow_neg hη.le, Real.div_rpow hm.le hη.le,
    rpow_linear_split hη (p := 2 * b - 2) (a := 0) (c := b - 1) (k := 2) (by ring),
    rpow_linear_split hη (p := 3 * b - 3) (a := 0) (c := b - 1) (k := 3) (by ring),
    rpow_linear_split hη (p := 4 * b - 4) (a := 0) (c := b - 1) (k := 4) (by ring),
    rpow_linear_split hm (p := 2 * b - 1) (a := b - 1) (c := b) (k := 1) (by ring),
    rpow_linear_split hm (p := 3 * b - 1) (a := b - 1) (c := b) (k := 2) (by ring),
    rpow_linear_split hm (p := 4 * b - 1) (a := b - 1) (c := b) (k := 3) (by ring),
    Real.rpow_zero, pow_one]
  field_simp [(Real.rpow_pos_of_pos hη _).ne', (Real.rpow_pos_of_pos hm _).ne']

private lemma scaled_inv_heavyProxy_prob_isLittleO {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦ ((heavyTailMeasure η b).real {p | m < heavyProxy p})⁻¹ * (η / m) ^ (b - 1) -
        (1 + (-2 * (b - 1)) * heavyU η b m +
          (-(b - 1) * (5 * b - 2)) * heavyU η b m ^ 2 +
          (-4 * (b - 1) * (3 * b - 2) * (3 * b - 1)) * heavyU η b m ^ 3))
      =o[atTop] fun m : ℝ ↦ heavyU η b m ^ 3 := by
  have hinv := inv_one_add_poly3_isLittleO hη hb
    (2 * (b - 1)) (3 * (b - 1) * (3 * b - 2)) (8 * (b - 1) * (2 * b - 1) * (4 * b - 3))
    (scaled_heavyProxy_prob_isLittleO hη hb)
  refine hinv.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hpow : ((m / η) ^ (b - 1))⁻¹ = (η / m) ^ (b - 1) := by
    rw [← Real.inv_rpow (div_nonneg hm.le hη.le), inv_div]
  rw [mul_inv, hpow]
  have hc1 : -(2 * (b - 1)) = -2 * (b - 1) := by ring
  have hc2 : (2 * (b - 1)) ^ 2 - 3 * (b - 1) * (3 * b - 2) = -(b - 1) * (5 * b - 2) := by ring
  have hc3 : -(2 * (b - 1)) ^ 3 + 2 * (2 * (b - 1)) * (3 * (b - 1) * (3 * b - 2)) -
      8 * (b - 1) * (2 * b - 1) * (4 * b - 3) = -4 * (b - 1) * (3 * b - 2) * (3 * b - 1) := by
    ring
  rw [hc1, hc2, hc3]

/-- Reciprocal survival probability expansion $\Delta = \mathbb{P}(G + \xi > m)^{-1}$ up to
$o(1 / m^{2b + 1})$ (`appendix.tex:734-743`). -/
theorem inv_heavyProxy_prob_asymptotic {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦
      ((heavyTailMeasure η b).real {p | m < heavyProxy p})⁻¹ -
        (m ^ (b - 1) / η ^ (b - 1) - 2 * (b - 1) / m -
          η ^ (b - 1) * (b - 1) * (5 * b - 2) / m ^ (b + 1) -
          4 * η ^ (2 * b - 2) * (b - 1) * (3 * b - 2) * (3 * b - 1) / m ^ (2 * b + 1)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (2 * b + 1) := by
  have hbase := rpow_mul_heavyU_three_isLittleO (r := b - 1) (c := η ^ (-(b - 1))) hη
    (scaled_inv_heavyProxy_prob_isLittleO hη hb)
  refine hbase.congr' ?_ (Eventually.of_forall fun m ↦ by
    rw [show 3 * b - (b - 1) = 2 * b + 1 by ring])
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hm_add (p q : ℝ) : m ^ (p + q) = m ^ p * m ^ q := Real.rpow_add hm p q
  have hη2 : η ^ (2 * b - 2) = (η ^ (b - 1)) ^ 2 := by
    rw [pow_two]
    simpa only [show (b - 1) + (b - 1) = 2 * b - 2 by ring] using Real.rpow_add hη (b - 1) (b - 1)
  have hη3 : η ^ (3 * b - 3) = (η ^ (b - 1)) ^ 3 := by
    rw [pow_succ, ← hη2]
    simpa only [show (2 * b - 2) + (b - 1) = 3 * b - 3 by ring] using
      Real.rpow_add hη (2 * b - 2) (b - 1)
  have hmb : m ^ b = m * m ^ (b - 1) := by
    calc
      m ^ b = m ^ (1 + (b - 1)) := by congr 1; ring
      _ = m ^ (1 : ℝ) * m ^ (b - 1) := hm_add 1 (b - 1)
      _ = m * m ^ (b - 1) := by rw [Real.rpow_one]
  have hm_b1 : m ^ (b + 1) = m ^ 2 * m ^ (b - 1) := by
    calc
      m ^ (b + 1) = m ^ ((1 : ℝ) + b) := by congr 1; ring
      _ = m ^ (1 : ℝ) * m ^ b := hm_add 1 b
      _ = m ^ 2 * m ^ (b - 1) := by rw [Real.rpow_one, hmb]; ring
  have hm_2b1 : m ^ (2 * b + 1) = m ^ 3 * (m ^ (b - 1)) ^ 2 := by
    calc
      m ^ (2 * b + 1) = m ^ ((1 : ℝ) + (b + b)) := by congr 1; ring
      _ = m ^ (1 : ℝ) * (m ^ b * m ^ b) := by rw [hm_add 1 (b + b), hm_add b b]
      _ = m ^ 3 * (m ^ (b - 1)) ^ 2 := by rw [Real.rpow_one, hmb]; ring
  dsimp [heavyU]
  rw [Real.rpow_neg hη.le, Real.div_rpow hη.le hm.le, hη2, hmb, hm_b1, hm_2b1]
  field_simp [(Real.rpow_pos_of_pos hη _).ne', (Real.rpow_pos_of_pos hm _).ne', hm.ne']
  ring

end TailProbability

section GoalExpectationAndGoodhart

private lemma scaled_heavyGoal_num_isLittleO {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦
      (∫ p in {p | m < heavyProxy p}, heavyGoal p ∂heavyTailMeasure η b) * (m / η) ^ (2 * b - 2) -
        (1 + 6 * (b - 1) * heavyU η b m +
          12 * (b - 1) * (4 * b - 3) * heavyU η b m ^ 2 +
          20 * (b - 1) * (5 * b - 4) * (5 * b - 3) * heavyU η b m ^ 3))
      =o[atTop] fun m : ℝ ↦ heavyU η b m ^ 3 := by
  have hsum : (fun m : ℝ ↦
      (∫ p in {p | m < heavyProxy p}, heavyGoal p ∂heavyTailMeasure η b) -
        (η ^ (2 * b - 2) / m ^ (2 * b - 2) + 6 * (b - 1) * η ^ (3 * b - 3) / m ^ (3 * b - 2) +
          12 * η ^ (4 * b - 4) * (b - 1) * (4 * b - 3) / m ^ (4 * b - 2) +
          20 * η ^ (5 * b - 5) * (b - 1) * (5 * b - 4) * (5 * b - 3) / m ^ (5 * b - 2)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (5 * b - 2) := by
    refine ((lemma_EHT_5_four hη hb).add
      (isLittleO_mul_exp_neg_sub_one_div_rpow η (5 * b - 2))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop η] with m hm
    rw [setIntegral_heavyGoal_heavyProxy_gt hη hb hm]; ring
  have hbase := rpow_mul_isLittleO_heavyU_three (r := 2 * b - 2) (c := η ^ (-(2 * b - 2))) hη
    (hsum.congr_right fun m ↦ by rw [show 2 * b - 2 + 3 * b = 5 * b - 2 by ring])
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  dsimp [heavyU]
  rw [Real.rpow_neg hη.le, Real.div_rpow hm.le hη.le,
    rpow_linear_split hη (p := 2 * b - 2) (a := 0) (c := b - 1) (k := 2) (by ring),
    rpow_linear_split hη (p := 3 * b - 3) (a := 0) (c := b - 1) (k := 3) (by ring),
    rpow_linear_split hη (p := 4 * b - 4) (a := 0) (c := b - 1) (k := 4) (by ring),
    rpow_linear_split hη (p := 5 * b - 5) (a := 0) (c := b - 1) (k := 5) (by ring),
    rpow_linear_split hm (p := 3 * b - 2) (a := 2 * b - 2) (c := b) (k := 1) (by ring),
    rpow_linear_split hm (p := 4 * b - 2) (a := 2 * b - 2) (c := b) (k := 2) (by ring),
    rpow_linear_split hm (p := 5 * b - 2) (a := 2 * b - 2) (c := b) (k := 3) (by ring),
    Real.rpow_zero, pow_one]
  field_simp [(Real.rpow_pos_of_pos hη _).ne', (Real.rpow_pos_of_pos hm _).ne']

/-- Sharp four-term asymptotic expansion of $\mathbb{E}[G \mid M > m]$ up to $o(1 / m^{4b - 1})$
(`appendix.tex:711-716`), repairing both the second-term denominator $m^{2b-1}$ and the fourth
coefficient $2(b-1)(169b^2 - 227b + 74)$ obtained from the $N = 4$ expansion of `lma:EHT:5`. -/
theorem lemma_esp_goal_heavy_four_term {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦
      condExpAbove (heavyTailMeasure η b) heavyGoal heavyProxy m -
        (η ^ (b - 1) / m ^ (b - 1) +
          4 * η ^ (2 * b - 2) * (b - 1) / m ^ (2 * b - 1) +
          η ^ (3 * b - 3) * (b - 1) * (31 * b - 22) / m ^ (3 * b - 1) +
          2 * η ^ (4 * b - 4) * (b - 1) * (169 * b ^ 2 - 227 * b + 74) / m ^ (4 * b - 1)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 1) := by
  have hprod := prod_poly3_isLittleO hη hb
    1 (6 * (b - 1)) (12 * (b - 1) * (4 * b - 3)) (20 * (b - 1) * (5 * b - 4) * (5 * b - 3))
    1 (-2 * (b - 1)) (-(b - 1) * (5 * b - 2)) (-4 * (b - 1) * (3 * b - 2) * (3 * b - 1))
    (scaled_heavyGoal_num_isLittleO hη hb) (scaled_inv_heavyProxy_prob_isLittleO hη hb)
  have hc0 : (1 : ℝ) * 1 = 1 := by ring
  have hc1 : (1 : ℝ) * (-2 * (b - 1)) + 6 * (b - 1) * 1 = 4 * (b - 1) := by ring
  have hc2 : (1 : ℝ) * (-(b - 1) * (5 * b - 2)) + 6 * (b - 1) * (-2 * (b - 1)) +
      12 * (b - 1) * (4 * b - 3) * 1 = (b - 1) * (31 * b - 22) := by ring
  have hc3 : (1 : ℝ) * (-4 * (b - 1) * (3 * b - 2) * (3 * b - 1)) +
      6 * (b - 1) * (-(b - 1) * (5 * b - 2)) + 12 * (b - 1) * (4 * b - 3) * (-2 * (b - 1)) +
      20 * (b - 1) * (5 * b - 4) * (5 * b - 3) * 1 =
      2 * (b - 1) * (169 * b ^ 2 - 227 * b + 74) := by ring
  rw [hc0, hc1, hc2, hc3] at hprod
  have hbase := rpow_mul_heavyU_three_isLittleO (r := -(b - 1)) (c := η ^ (b - 1)) hη hprod
  refine hbase.congr' ?_ (Eventually.of_forall fun m ↦ by
    rw [show 3 * b - -(b - 1) = 4 * b - 1 by ring])
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  dsimp [heavyU]
  rw [condExpAbove_heavyTailMeasure_eq_div hη hb, Real.rpow_neg hm.le,
    Real.div_rpow hm.le hη.le, Real.div_rpow hη.le hm.le,
    rpow_linear_split hη (p := 2 * b - 2) (a := 0) (c := b - 1) (k := 2) (by ring),
    rpow_linear_split hη (p := 3 * b - 3) (a := 0) (c := b - 1) (k := 3) (by ring),
    rpow_linear_split hη (p := 4 * b - 4) (a := 0) (c := b - 1) (k := 4) (by ring),
    rpow_linear_split hm (p := 2 * b - 2) (a := 0) (c := b - 1) (k := 2) (by ring),
    rpow_linear_split hm (p := 2 * b - 1) (a := b - 1) (c := b) (k := 1) (by ring),
    rpow_linear_split hm (p := 3 * b - 1) (a := b - 1) (c := b) (k := 2) (by ring),
    rpow_linear_split hm (p := 4 * b - 1) (a := b - 1) (c := b) (k := 3) (by ring),
    Real.rpow_zero, Real.rpow_zero, pow_one]
  field_simp [(Real.rpow_pos_of_pos hη _).ne', (Real.rpow_pos_of_pos hm _).ne']

/-- Counterexample refuting the printed expansion of $\mathbb{E}[G \mid M > m]$ in
`appendix.tex:713-714` (both the $m^{1-2b}$ exponent and the fourth-term coefficient) for all
$\eta > 0$ and $b > 1$. -/
theorem not_lemma_esp_goal_heavy_paper {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    ¬ ((fun m : ℝ ↦
        condExpAbove (heavyTailMeasure η b) heavyGoal heavyProxy m -
          (η ^ (b - 1) / m ^ (b - 1) +
            4 * η ^ (2 * b - 2) * (b - 1) / m ^ (1 - 2 * b) +
            η ^ (3 * b - 3) * (b - 1) * (31 * b - 22) / m ^ (3 * b - 1) -
            2 * (b - 1) * (3 * b - 2) * (27 * b - 23) * η ^ (4 * b - 4) / m ^ (4 * b - 1)))
        =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 1)) := by
  intro hpaper
  let c : ℝ := 4 * η ^ (2 * b - 2) * (b - 1)
  have hc : 0 < c := by positivity
  have hdiff := (hpaper.sub (lemma_esp_goal_heavy_four_term hη hb)).trans_tendsto
    (tendsto_one_div_rpow_atTop (by linarith : 0 < 4 * b - 1))
  have hdiff' : Tendsto (fun m : ℝ ↦
      c / m ^ (2 * b - 1) - c / m ^ (1 - 2 * b) +
        (20 * η ^ (4 * b - 4) * (b - 1) * (5 * b - 4) * (5 * b - 3)) / m ^ (4 * b - 1))
      atTop (𝓝 0) :=
    hdiff.congr (fun m ↦ by dsimp only [c]; ring)
  have ht1 : Tendsto (fun m : ℝ ↦ c / m ^ (2 * b - 1)) atTop (𝓝 0) :=
    tendsto_const_div_rpow_atTop (by linarith : 0 < 2 * b - 1) c
  have ht4 : Tendsto (fun m : ℝ ↦
      (20 * η ^ (4 * b - 4) * (b - 1) * (5 * b - 4) * (5 * b - 3)) / m ^ (4 * b - 1))
      atTop (𝓝 0) :=
    tendsto_const_div_rpow_atTop (by linarith : 0 < 4 * b - 1)
      (20 * η ^ (4 * b - 4) * (b - 1) * (5 * b - 4) * (5 * b - 3))
  have hpow0 : Tendsto (fun m : ℝ ↦ m ^ (2 * b - 1)) atTop (𝓝 0) := by
    have h0 := ((ht1.add ht4).sub hdiff').div_const c
    simp only [add_zero, sub_zero, zero_div] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [show m ^ (1 - 2 * b) = (m ^ (2 * b - 1))⁻¹ by
      rw [show 1 - 2 * b = -(2 * b - 1) by ring, Real.rpow_neg hm.le]]
    field_simp [hc.ne']; ring
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_atTop (by linarith : 0 < 2 * b - 1)) 0 hpow0

/-- Counterexample showing that even after correcting $m^{1-2b}$ to $m^{2b-1}$ in
`appendix.tex:713-714`, the printed fourth-term coefficient $-2(b-1)(3b-2)(27b-23)$ still fails
for all $\eta > 0$ and $b > 1$ because $2(b-1)(169b^2 - 227b + 74)$ differs from it by
$20(b-1)(5b-4)(5b-3) > 0$. -/
theorem not_lemma_esp_goal_heavy_fourth_coeff {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    ¬ ((fun m : ℝ ↦
        condExpAbove (heavyTailMeasure η b) heavyGoal heavyProxy m -
          (η ^ (b - 1) / m ^ (b - 1) +
            4 * η ^ (2 * b - 2) * (b - 1) / m ^ (2 * b - 1) +
            η ^ (3 * b - 3) * (b - 1) * (31 * b - 22) / m ^ (3 * b - 1) -
            2 * (b - 1) * (3 * b - 2) * (27 * b - 23) * η ^ (4 * b - 4) / m ^ (4 * b - 1)))
        =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 1)) := by
  intro hpaper
  let d : ℝ := 20 * η ^ (4 * b - 4) * (b - 1) * (5 * b - 4) * (5 * b - 3)
  have hd : 0 < d := by
    have h54 : 0 < 5 * b - 4 := by linarith
    have h53 : 0 < 5 * b - 3 := by linarith
    positivity
  have hdiff : (fun m : ℝ ↦ d / m ^ (4 * b - 1)) =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 1) :=
    (hpaper.sub (lemma_esp_goal_heavy_four_term hη hb)).congr_left fun m ↦ by dsimp [d]; ring
  obtain ⟨R, hR⟩ := ((Asymptotics.isLittleO_iff.mp hdiff) (half_pos hd)).exists_forall_of_atTop
  have hm0 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp0 : 0 < (max R 1) ^ (4 * b - 1) := Real.rpow_pos_of_pos hm0 _
  have hle := hR (max R 1) (le_max_left _ _)
  rw [Real.norm_of_nonneg (div_nonneg hd.le hp0.le),
    Real.norm_of_nonneg (one_div_nonneg.mpr hp0.le),
    show d / 2 * (1 / (max R 1) ^ (4 * b - 1)) = (d / 2) / (max R 1) ^ (4 * b - 1) by ring] at hle
  linarith [(div_le_div_iff_of_pos_right hp0).mp hle]

/-- Lemma 4.3 (, `results.tex:255-261`): for $\eta > 0$ and $b > 1$,
$\mathbb{E}[G \mid M > m] \sim \eta^{b-1}/m^{b-1}$ and $\mathbb{E}[G \mid M > m] \to 0$ as
$m \to \infty$. -/
theorem lemma_esp_goal_heavy {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (condExpAbove (heavyTailMeasure η b) heavyGoal heavyProxy ~[atTop]
        fun m : ℝ ↦ η ^ (b - 1) / m ^ (b - 1)) ∧
      Tendsto (condExpAbove (heavyTailMeasure η b) heavyGoal heavyProxy) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun m ↦ η ^ (b - 1) / m ^ (b - 1)
  have hsub : (fun m : ℝ ↦ condExpAbove (heavyTailMeasure η b) heavyGoal heavyProxy m - g m)
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (b - 1) := by
    have h4 := (lemma_esp_goal_heavy_four_term hη hb).trans
      (isLittleO_one_div_rpow_of_lt (by linarith : b - 1 < 4 * b - 1))
    have h2 := isLittleO_const_div_rpow_of_lt (by linarith : b - 1 < 2 * b - 1)
      (4 * η ^ (2 * b - 2) * (b - 1))
    have h3 := isLittleO_const_div_rpow_of_lt (by linarith : b - 1 < 3 * b - 1)
      (η ^ (3 * b - 3) * (b - 1) * (31 * b - 22))
    have h4' := isLittleO_const_div_rpow_of_lt (by linarith : b - 1 < 4 * b - 1)
      (2 * η ^ (4 * b - 4) * (b - 1) * (169 * b ^ 2 - 227 * b + 74))
    exact (((h4.add h2).add h3).add h4').congr_left fun m ↦ by dsimp only [g]; ring
  have hg_O : (fun m : ℝ ↦ 1 / m ^ (b - 1)) =O[atTop] g := by
    refine isBigO_iff.mpr ⟨η ^ (-(b - 1)), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hg0 : 0 < g m := by dsimp [g]; positivity
    have h1m : 0 < 1 / m ^ (b - 1) := one_div_pos.mpr (Real.rpow_pos_of_pos hm _)
    rw [Real.norm_of_nonneg h1m.le, Real.norm_of_nonneg hg0.le, Real.rpow_neg hη.le]
    dsimp [g]; rw [← mul_div_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hη _).ne', one_div]
  have heq : condExpAbove (heavyTailMeasure η b) heavyGoal heavyProxy ~[atTop] g :=
    IsLittleO.isEquivalent (hsub.trans_isBigO hg_O)
  have hg_lim : Tendsto g atTop (𝓝 0) :=
    tendsto_const_div_rpow_atTop (by linarith : 0 < b - 1) (η ^ (b - 1))
  exact ⟨heq, heq.symm.tendsto_nhds hg_lim⟩

/-- Strong Goodhart's law (`results.tex:24, 225, 271`): for all $\eta > 0$ and $b > 1$,
`StrongGoodhart (heavyTailMeasure η b) heavyGoal heavyProxy` holds. -/
theorem strongGoodhart_heavyTailMeasure {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    StrongGoodhart (heavyTailMeasure η b) heavyGoal heavyProxy := by
  rw [strongGoodhart_iff, rightEndpointLeftFilter_of_eq_top (rightEndpoint_map_heavyProxy hη hb),
    leftEndpoint_map_heavyGoal hη hb]
  exact EReal.tendsto_coe.mpr (lemma_esp_goal_heavy hη hb).2

/-- Weak Goodhart's law (`results.tex:24, 225, 271`): `StrongGoodhart` implies `WeakGoodhart`
for `heavyTailMeasure η b` (`\eta > 0`, $b > 1$). -/
theorem weakGoodhart_heavyTailMeasure {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    WeakGoodhart (heavyTailMeasure η b) heavyGoal heavyProxy := by
  have _ := isProbabilityMeasure_map_heavyProxy hη hb
  refine (strongGoodhart_heavyTailMeasure hη hb).weakGoodhart_of_rightEndpoint_eq_top
    (rightEndpoint_map_heavyProxy hη hb) (l := 1) ?_ ?_ ?_
  · rw [support_map_heavyGoal hη hb]; exact zero_le_one
  · rw [leftEndpoint_map_heavyGoal hη hb]; exact EReal.coe_lt_coe_iff.mpr zero_lt_one
  · rw [rightEndpoint_map_heavyGoal hη hb]; exact EReal.coe_lt_top 1

/-- Under `heavyTailMeasure η b`, `BenignGoodhart` fails (`\eta > 0`, $b > 1$). -/
theorem not_benignGoodhart_heavyTailMeasure {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    ¬ BenignGoodhart (heavyTailMeasure η b) heavyGoal heavyProxy := by
  intro hben
  have _ := isProbabilityMeasure_map_heavyProxy hη hb
  exact hben.not_weakGoodhart_of_rightEndpoint_eq_top (rightEndpoint_map_heavyGoal hη hb)
    (weakGoodhart_heavyTailMeasure hη hb)

/-- Under `heavyTailMeasure η b`, `NoGoodhart` fails (`\eta > 0`, $b > 1$). -/
theorem not_noGoodhart_heavyTailMeasure {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    ¬ NoGoodhart (heavyTailMeasure η b) heavyGoal heavyProxy := by
  intro hno
  rw [noGoodhart_iff, rightEndpointLeftFilter_of_eq_top (rightEndpoint_map_heavyProxy hη hb),
    rightEndpoint_map_heavyGoal hη hb] at hno
  have hs := strongGoodhart_heavyTailMeasure hη hb
  rw [strongGoodhart_iff, rightEndpointLeftFilter_of_eq_top (rightEndpoint_map_heavyProxy hη hb),
    leftEndpoint_map_heavyGoal hη hb] at hs
  exact EReal.zero_ne_top (tendsto_nhds_unique hs hno.2)

/-- Lighter-tail speed comparison (`results.tex:25, 271-275`): when $1 < b_1 < b_2$, the ratio of
$\mathbb{E}_{b_2}[G \mid M > m]$ to $\mathbb{E}_{b_1}[G \mid M > m]$ tends to $0$ as
$m \to \infty$. -/
theorem condExpAbove_heavyGoal_div_tendsto_zero_of_lt {η b₁ b₂ : ℝ} (hη : 0 < η) (hb₁ : 1 < b₁)
    (hb : b₁ < b₂) :
    Tendsto (fun m : ℝ ↦
        condExpAbove (heavyTailMeasure η b₂) heavyGoal heavyProxy m /
          condExpAbove (heavyTailMeasure η b₁) heavyGoal heavyProxy m)
      atTop (𝓝 0) := by
  have hb₂ : 1 < b₂ := hb₁.trans hb
  obtain ⟨u₁, hu₁, he₁⟩ := isEquivalent_iff_exists_eq_mul.mp (lemma_esp_goal_heavy hη hb₁).1
  obtain ⟨u₂, hu₂, he₂⟩ := isEquivalent_iff_exists_eq_mul.mp (lemma_esp_goal_heavy hη hb₂).1
  have hpow0 : Tendsto (fun m : ℝ ↦ η ^ (b₂ - b₁) * m ^ (-(b₂ - b₁))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).const_mul
      (η ^ (b₂ - b₁))
  have hquot : Tendsto (fun m : ℝ ↦ (u₂ m / u₁ m) * (η ^ (b₂ - b₁) * m ^ (-(b₂ - b₁))))
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun m : ℝ ↦ u₂ m / u₁ m) atTop (𝓝 1) :=
      (by simpa only [div_one] using hu₂.div hu₁ one_ne_zero : Tendsto (u₂ / u₁) atTop (𝓝 1))
    simpa only [one_mul] using hdiv.mul hpow0
  refine hquot.congr' ?_
  filter_upwards [he₁, he₂, hu₁.eventually_ne one_ne_zero, eventually_gt_atTop (0 : ℝ)] with
    m hm₁ hm₂ hu₁_ne hm
  have hm₁_ne : m ^ (b₁ - 1) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  have hm₂_ne : m ^ (b₂ - 1) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  have hη₁_ne : η ^ (b₁ - 1) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  have hη₂_ne : η ^ (b₂ - 1) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  have hη_sub : η ^ (b₂ - 1) / η ^ (b₁ - 1) = η ^ (b₂ - b₁) := by
    rw [← Real.rpow_sub hη]; congr 1; ring
  have hm_sub : m ^ (b₁ - 1) / m ^ (b₂ - 1) = m ^ (-(b₂ - b₁)) := by
    rw [← Real.rpow_sub hm]; congr 1; ring
  have hm₁' : condExpAbove (heavyTailMeasure η b₁) heavyGoal heavyProxy m =
      u₁ m * (η ^ (b₁ - 1) / m ^ (b₁ - 1)) := hm₁
  have hm₂' : condExpAbove (heavyTailMeasure η b₂) heavyGoal heavyProxy m =
      u₂ m * (η ^ (b₂ - 1) / m ^ (b₂ - 1)) := hm₂
  rw [hm₁', hm₂', ← hη_sub, ← hm_sub]
  field_simp [hu₁_ne, hm₁_ne, hm₂_ne, hη₁_ne, hη₂_ne]

/-- Lighter-tail goal penalty (`results.tex:25, 271-275`): whenever $1 < b_1 < b_2$,
$\mathbb{E}_{b_2}[G \mid M > m] < \mathbb{E}_{b_1}[G \mid M > m]$ for all sufficiently large
thresholds $m$. -/
theorem condExpAbove_heavyGoal_eventually_lt_of_lt {η b₁ b₂ : ℝ} (hη : 0 < η) (hb₁ : 1 < b₁)
    (hb : b₁ < b₂) :
    ∀ᶠ m : ℝ in atTop,
      condExpAbove (heavyTailMeasure η b₂) heavyGoal heavyProxy m <
        condExpAbove (heavyTailMeasure η b₁) heavyGoal heavyProxy m := by
  obtain ⟨u₁, hu₁, he₁⟩ := isEquivalent_iff_exists_eq_mul.mp (lemma_esp_goal_heavy hη hb₁).1
  have hdiv := (condExpAbove_heavyGoal_div_tendsto_zero_of_lt hη hb₁ hb).eventually
    (Iio_mem_nhds zero_lt_one)
  have hu₁_pos : ∀ᶠ m : ℝ in atTop, 0 < u₁ m := hu₁.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [he₁, hu₁_pos, hdiv, eventually_gt_atTop (0 : ℝ)] with m hm₁ hup hlt hm
  have hm₁' : condExpAbove (heavyTailMeasure η b₁) heavyGoal heavyProxy m =
      u₁ m * (η ^ (b₁ - 1) / m ^ (b₁ - 1)) := hm₁
  have hpos : 0 < condExpAbove (heavyTailMeasure η b₁) heavyGoal heavyProxy m := by
    rw [hm₁']
    exact mul_pos hup (div_pos (Real.rpow_pos_of_pos hη _) (Real.rpow_pos_of_pos hm _))
  exact (div_lt_one hpos).mp hlt

end GoalExpectationAndGoodhart

section NoiseExpectation

private lemma scaled_heavyNoise_num_isLittleO {η b : ℝ} (hη : 0 < η) (hb : 2 < b) :
    (fun m : ℝ ↦
      (∫ p in {p | m < heavyProxy p}, heavyNoise p ∂heavyTailMeasure η b) *
          (m / η) ^ (b - 1) / (m * (b - 1)) -
        (1 / (b - 2) + 2 * heavyU η b m + 9 * (b - 1) * heavyU η b m ^ 2 +
          16 * (b - 1) * (4 * b - 3) * heavyU η b m ^ 3))
      =o[atTop] fun m : ℝ ↦ heavyU η b m ^ 3 := by
  have hb1 : 1 < b := by linarith
  have hb1_ne : b - 1 ≠ 0 := by linarith
  have hb2_ne : b - 2 ≠ 0 := by linarith
  have hA5 := (lemma_EHT_5 hη hb1).const_mul_left (b - 1)
  have hA6 := (lemma_EHT_7 hη hb1).const_mul_left (b - 1)
  have hsum : (fun m : ℝ ↦
      (∫ p in {p | m < heavyProxy p}, heavyNoise p ∂heavyTailMeasure η b) -
        ((b - 1) * η ^ (b - 1) / ((b - 2) * m ^ (b - 2)) +
          2 * (b - 1) * η ^ (2 * b - 2) / m ^ (2 * b - 2) +
          9 * (b - 1) ^ 2 * η ^ (3 * b - 3) / m ^ (3 * b - 2) +
          16 * (b - 1) ^ 2 * (4 * b - 3) * η ^ (4 * b - 4) / m ^ (4 * b - 2)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 2) := by
    refine (hA5.add hA6).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop η] with m hm
    rw [setIntegral_heavyNoise_heavyProxy_gt hη hb hm]; ring
  have hbase := rpow_mul_isLittleO_heavyU_three (r := b - 2)
    (c := ((b - 1) * η ^ (b - 1))⁻¹) hη
    (hsum.congr_right fun m ↦ by rw [show b - 2 + 3 * b = 4 * b - 2 by ring])
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hη1_ne : η ^ (b - 1) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  have hm2_ne : m ^ (b - 2) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  have hmb_ne : m ^ b ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  have hη_add (p q : ℝ) : η ^ (p + q) = η ^ p * η ^ q := Real.rpow_add hη p q
  have hm_add (p q : ℝ) : m ^ (p + q) = m ^ p * m ^ q := Real.rpow_add hm p q
  have hm_sub : m ^ (b - 1) = m ^ (b - 2) * m := by
    calc
      m ^ (b - 1) = m ^ ((b - 2) + 1) := by congr 1; ring
      _ = m ^ (b - 2) * m ^ (1 : ℝ) := hm_add (b - 2) 1
      _ = m ^ (b - 2) * m := by rw [Real.rpow_one]
  have hη2 : η ^ (2 * b - 2) = η ^ (b - 1) * η ^ (b - 1) := by
    simpa only [show (b - 1) + (b - 1) = 2 * b - 2 by ring] using hη_add (b - 1) (b - 1)
  have hη3 : η ^ (3 * b - 3) = η ^ (b - 1) * (η ^ (b - 1)) ^ 2 := by
    rw [pow_two, ← hη2]
    simpa only [show (b - 1) + (2 * b - 2) = 3 * b - 3 by ring] using hη_add (b - 1) (2 * b - 2)
  have hη4 : η ^ (4 * b - 4) = η ^ (b - 1) * (η ^ (b - 1)) ^ 3 := by
    rw [pow_succ, pow_two, ← hη_add, ← hη_add, ← hη_add]; congr 1; ring
  have hm2 : m ^ (2 * b - 2) = m ^ (b - 2) * m ^ b := by
    simpa only [show (b - 2) + b = 2 * b - 2 by ring] using hm_add (b - 2) b
  have hm3 : m ^ (3 * b - 2) = m ^ (b - 2) * (m ^ b) ^ 2 := by
    rw [pow_two, ← hm_add b b]
    simpa only [show (b - 2) + (b + b) = 3 * b - 2 by ring] using hm_add (b - 2) (b + b)
  have hm4 : m ^ (4 * b - 2) = m ^ (b - 2) * (m ^ b) ^ 3 := by
    rw [pow_succ, pow_two, ← hm_add, ← hm_add, ← hm_add]; congr 1; ring
  dsimp [heavyU]
  rw [Real.div_rpow hm.le hη.le, hm_sub, hη2, hη3, hη4, hm2, hm3, hm4]
  field_simp [hb1_ne, hb2_ne, hη1_ne, hm2_ne, hmb_ne, hm.ne']

/-- Four-term asymptotic expansion of $\mathbb{E}[\xi \mid M > m]$ up to $o(1 / m^{3b - 1})$
(`results.tex:227-232`, `appendix.tex:751-756`) for $\eta > 0$ and $b > 2$. -/
theorem lemma_esp_noise_heavy_four_term {η b : ℝ} (hη : 0 < η) (hb : 2 < b) :
    (fun m : ℝ ↦
      condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy m -
        (m * (b - 1) / (b - 2) -
          2 * η ^ (b - 1) * (b - 1) / (m ^ (b - 1) * (b - 2)) -
          8 * η ^ (2 * b - 2) * (b - 1) ^ 2 / (m ^ (2 * b - 1) * (b - 2)) -
          2 * η ^ (3 * b - 3) * (b - 1) ^ 2 * (31 * b - 22) / (m ^ (3 * b - 1) * (b - 2))))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (3 * b - 1) := by
  have hb1 : 1 < b := by linarith
  have hb1_ne : b - 1 ≠ 0 := by linarith
  have hb2_ne : b - 2 ≠ 0 := by linarith
  have hprod := prod_poly3_isLittleO hη hb1
    (1 / (b - 2)) (2 : ℝ) (9 * (b - 1)) (16 * (b - 1) * (4 * b - 3))
    1 (-2 * (b - 1)) (-(b - 1) * (5 * b - 2)) (-4 * (b - 1) * (3 * b - 2) * (3 * b - 1))
    (scaled_heavyNoise_num_isLittleO hη hb) (scaled_inv_heavyProxy_prob_isLittleO hη hb1)
  have hc0 : (1 : ℝ) / (b - 2) * 1 = 1 / (b - 2) := by ring
  have hc1 : 1 / (b - 2) * (-2 * (b - 1)) + 2 * 1 = -2 / (b - 2) := by
    field_simp [hb2_ne]; ring
  have hc2 : 1 / (b - 2) * (-(b - 1) * (5 * b - 2)) + 2 * (-2 * (b - 1)) + 9 * (b - 1) * 1 =
      -8 * (b - 1) / (b - 2) := by
    field_simp [hb2_ne]; ring
  have hc3 : 1 / (b - 2) * (-4 * (b - 1) * (3 * b - 2) * (3 * b - 1)) +
      2 * (-(b - 1) * (5 * b - 2)) + 9 * (b - 1) * (-2 * (b - 1)) +
      16 * (b - 1) * (4 * b - 3) * 1 =
      -2 * (b - 1) * (31 * b - 22) / (b - 2) := by
    field_simp [hb2_ne]; ring
  rw [hc0, hc1, hc2, hc3] at hprod
  have hbase := rpow_mul_heavyU_three_isLittleO (r := 1) (c := b - 1) hη hprod
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hinv : (m / η) ^ (b - 1) * (η / m) ^ (b - 1) = 1 := by
    rw [← Real.mul_rpow (div_nonneg hm.le hη.le) (div_nonneg hη.le hm.le),
      show (m / η) * (η / m) = 1 by field_simp [hm.ne', hη.ne'], Real.one_rpow]
  have hm_pow (p : ℝ) : m ^ (p + 1) = m * m ^ p := by
    calc
      m ^ (p + 1) = m ^ (1 + p) := by congr 1; ring
      _ = m ^ (1 : ℝ) * m ^ p := Real.rpow_add hm 1 p
      _ = m * m ^ p := by rw [Real.rpow_one]
  have e1 : m * heavyU η b m = η ^ (b - 1) / m ^ (b - 1) := by
    dsimp [heavyU]
    have hmb : m ^ b = m * m ^ (b - 1) := by
      simpa only [show b - 1 + 1 = b by ring] using hm_pow (b - 1)
    rw [hmb]; field_simp [hm.ne', (Real.rpow_pos_of_pos hm _).ne']
  have e2 : m * heavyU η b m ^ 2 = η ^ (2 * b - 2) / m ^ (2 * b - 1) := by
    dsimp [heavyU]
    have hη2 : (η ^ (b - 1)) ^ 2 = η ^ (2 * b - 2) := by
      rw [pow_two, ← Real.rpow_add hη]; congr 1; ring
    have hm2 : (m ^ b) ^ 2 = m * m ^ (2 * b - 1) := by
      rw [pow_two, ← Real.rpow_add hm, ← hm_pow (2 * b - 1)]; congr 1; ring
    rw [div_pow, hη2, hm2]; field_simp [hm.ne', (Real.rpow_pos_of_pos hm _).ne']
  have e3 : m * heavyU η b m ^ 3 = η ^ (3 * b - 3) / m ^ (3 * b - 1) := by
    dsimp [heavyU]
    have hη3 : (η ^ (b - 1)) ^ 3 = η ^ (3 * b - 3) := by
      rw [pow_succ, pow_two, ← Real.rpow_add hη, ← Real.rpow_add hη]; congr 1; ring
    have hm3 : (m ^ b) ^ 3 = m * m ^ (3 * b - 1) := by
      rw [pow_succ, pow_two, ← Real.rpow_add hm, ← Real.rpow_add hm, ← hm_pow (3 * b - 1)]
      congr 1; ring
    rw [div_pow, hη3, hm3]; field_simp [hm.ne', (Real.rpow_pos_of_pos hm _).ne']
  have hp1 : m ^ (b - 1) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  have hp2 : m ^ (2 * b - 1) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  have hp3 : m ^ (3 * b - 1) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
  rw [Real.rpow_one, condExpAbove_heavyTailMeasure_eq_div hη hb1, div_eq_mul_inv]
  calc
    (b - 1) * m * ((∫ p in {p | m < heavyProxy p}, heavyNoise p ∂heavyTailMeasure η b) *
          (m / η) ^ (b - 1) / (m * (b - 1)) *
        (((heavyTailMeasure η b).real {p | m < heavyProxy p})⁻¹ * (η / m) ^ (b - 1)) -
        (1 / (b - 2) + -2 / (b - 2) * heavyU η b m + -8 * (b - 1) / (b - 2) * heavyU η b m ^ 2 +
          -2 * (b - 1) * (31 * b - 22) / (b - 2) * heavyU η b m ^ 3)) =
        (∫ p in {p | m < heavyProxy p}, heavyNoise p ∂heavyTailMeasure η b) *
            ((heavyTailMeasure η b).real {p | m < heavyProxy p})⁻¹ *
            ((m * (b - 1)) / (m * (b - 1))) * ((m / η) ^ (b - 1) * (η / m) ^ (b - 1)) -
          (m * (b - 1) / (b - 2) - 2 * (b - 1) / (b - 2) * (m * heavyU η b m) -
            8 * (b - 1) ^ 2 / (b - 2) * (m * heavyU η b m ^ 2) -
            2 * (b - 1) ^ 2 * (31 * b - 22) / (b - 2) * (m * heavyU η b m ^ 3)) := by
      ring
    _ = (∫ p in {p | m < heavyProxy p}, heavyNoise p ∂heavyTailMeasure η b) *
            ((heavyTailMeasure η b).real {p | m < heavyProxy p})⁻¹ -
          (m * (b - 1) / (b - 2) -
            2 * η ^ (b - 1) * (b - 1) / (m ^ (b - 1) * (b - 2)) -
            8 * η ^ (2 * b - 2) * (b - 1) ^ 2 / (m ^ (2 * b - 1) * (b - 2)) -
            2 * η ^ (3 * b - 3) * (b - 1) ^ 2 * (31 * b - 22) /
              (m ^ (3 * b - 1) * (b - 2))) := by
      rw [div_self (mul_ne_zero hm.ne' hb1_ne), hinv, mul_one, mul_one, e1, e2, e3]
      field_simp [hb2_ne, hp1, hp2, hp3]

private lemma tendsto_rpow_sub_two_mul_poly3_zero {η b : ℝ} (hb : 2 < b) (c₁ c₂ c₃ : ℝ) :
    Tendsto (fun m : ℝ ↦ m ^ (b - 2) *
      (c₁ * η ^ (2 * b - 2) / m ^ (2 * b - 2) +
        c₂ * η ^ (3 * b - 3) / m ^ (3 * b - 2) +
        c₃ * η ^ (4 * b - 4) / m ^ (4 * b - 2))) atTop (𝓝 0) := by
  have h1 := tendsto_const_div_rpow_atTop (by linarith : 0 < b) (c₁ * η ^ (2 * b - 2))
  have h2 := tendsto_const_div_rpow_atTop (by linarith : 0 < 2 * b) (c₂ * η ^ (3 * b - 3))
  have h3 := tendsto_const_div_rpow_atTop (by linarith : 0 < 3 * b) (c₃ * η ^ (4 * b - 4))
  have hsum := ((h1.add h2).add h3)
  simp only [add_zero] at hsum
  refine hsum.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ ?_)
  have e1 : m ^ (b - 2) / m ^ (2 * b - 2) = (m ^ b)⁻¹ := by
    rw [← Real.rpow_sub hm, show b - 2 - (2 * b - 2) = -b by ring, Real.rpow_neg hm.le]
  have e2 : m ^ (b - 2) / m ^ (3 * b - 2) = (m ^ (2 * b))⁻¹ := by
    rw [← Real.rpow_sub hm, show b - 2 - (3 * b - 2) = -(2 * b) by ring, Real.rpow_neg hm.le]
  have e3 : m ^ (b - 2) / m ^ (4 * b - 2) = (m ^ (3 * b))⁻¹ := by
    rw [← Real.rpow_sub hm, show b - 2 - (4 * b - 2) = -(3 * b) by ring, Real.rpow_neg hm.le]
  calc
    c₁ * η ^ (2 * b - 2) / m ^ b + c₂ * η ^ (3 * b - 3) / m ^ (2 * b) +
        c₃ * η ^ (4 * b - 4) / m ^ (3 * b) =
        c₁ * η ^ (2 * b - 2) * (m ^ (b - 2) / m ^ (2 * b - 2)) +
          c₂ * η ^ (3 * b - 3) * (m ^ (b - 2) / m ^ (3 * b - 2)) +
          c₃ * η ^ (4 * b - 4) * (m ^ (b - 2) / m ^ (4 * b - 2)) := by
      rw [e1, e2, e3]; ring
    _ = _ := by ring

private lemma tendsto_rpow_sub_two_mul_isLittleO {b : ℝ} (hb : 2 < b) {f : ℝ → ℝ}
    (hf : f =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 2)) :
    Tendsto (fun m : ℝ ↦ m ^ (b - 2) * f m) atTop (𝓝 0) := by
  refine ((isBigO_refl (fun m : ℝ ↦ m ^ (b - 2)) atTop).mul_isLittleO hf).trans_tendsto ?_
  refine (tendsto_one_div_rpow_atTop (by linarith : 0 < 3 * b)).congr'
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ ?_)
  dsimp only
  rw [mul_one_div, ← Real.rpow_sub hm, show b - 2 - (4 * b - 2) = -(3 * b) by ring,
    Real.rpow_neg hm.le, one_div]

/-- Counterexample refuting the unnormalized intermediate display in `appendix.tex:785`:
for all $\eta > 0$ and $b > 2$, $\int_{\{M > m\}} \xi\,\mathrm{d}\mathbb{P}$ has leading term
$(b-1)\eta^{b-1}/((b-2)m^{b-2})$, which cannot vanish up to $o(m^{-(4b-2)})$ against the
higher-order terms displayed on `appendix.tex:785`. -/
theorem not_unnormalized_heavyNoise_paper {η b : ℝ} (hη : 0 < η) (hb : 2 < b) :
    ¬ ((fun m : ℝ ↦
        (∫ p in {p | m < heavyProxy p}, heavyNoise p ∂heavyTailMeasure η b) -
          (η ^ (2 * b - 2) / m ^ (2 * b - 2) +
            6 * η ^ (3 * b - 3) * (b - 1) / m ^ (3 * b - 2) +
            12 * η ^ (4 * b - 4) * (b - 1) * (4 * b - 3) / m ^ (4 * b - 2)))
        =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 2)) := by
  intro hpaper
  have hb1 : 1 < b := by linarith
  let L : ℝ := (b - 1) * η ^ (b - 1) / (b - 2)
  have hL_pos : 0 < L := div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hη _)) (by linarith)
  have hrhs_lim : Tendsto (fun m : ℝ ↦ m ^ (b - 2) *
      (η ^ (2 * b - 2) / m ^ (2 * b - 2) +
        6 * η ^ (3 * b - 3) * (b - 1) / m ^ (3 * b - 2) +
        12 * η ^ (4 * b - 4) * (b - 1) * (4 * b - 3) / m ^ (4 * b - 2))) atTop (𝓝 0) :=
    (tendsto_rpow_sub_two_mul_poly3_zero (η := η) hb 1 (6 * (b - 1))
      (12 * (b - 1) * (4 * b - 3))).congr fun m ↦ by ring
  have hpaper_lim := tendsto_rpow_sub_two_mul_isLittleO hb hpaper
  have hI5_lim : Tendsto (fun m : ℝ ↦ m ^ (b - 2) *
      (∫ g in (0 : ℝ)..(m - η), g * Real.exp (-g * ((m - g) / η) ^ (b - 1)))) atTop (𝓝 0) := by
    have hsum := (tendsto_rpow_sub_two_mul_isLittleO hb (lemma_EHT_5 hη hb1)).add hrhs_lim
    rw [zero_add] at hsum
    exact hsum.congr fun m ↦ by ring
  have hI7_lim : Tendsto (fun m : ℝ ↦ m ^ (b - 2) *
      (∫ u in (0 : ℝ)..(m - η),
        η ^ (b - 1) / (m - u) ^ (b - 1) * Real.exp (-u * ((m - u) / η) ^ (b - 1)))) atTop
      (𝓝 0) := by
    have hpoly : Tendsto (fun m : ℝ ↦ m ^ (b - 2) *
        (η ^ (2 * b - 2) / m ^ (2 * b - 2) +
          3 * η ^ (3 * b - 3) * (b - 1) / m ^ (3 * b - 2) +
          4 * η ^ (4 * b - 4) * (b - 1) * (4 * b - 3) / m ^ (4 * b - 2))) atTop (𝓝 0) :=
      (tendsto_rpow_sub_two_mul_poly3_zero (η := η) hb 1 (3 * (b - 1))
        (4 * (b - 1) * (4 * b - 3))).congr fun m ↦ by ring
    have hsum := (tendsto_rpow_sub_two_mul_isLittleO hb (lemma_EHT_7 hη hb1)).add hpoly
    rw [zero_add] at hsum
    exact hsum.congr fun m ↦ by ring
  have hconst_lim : Tendsto (fun _ : ℝ ↦ L) atTop (𝓝 0) := by
    have hcomb := ((hpaper_lim.add hrhs_lim).sub (hI5_lim.const_mul (b - 1))).sub
      (hI7_lim.const_mul (b - 1))
    simp only [mul_zero, add_zero, sub_zero] at hcomb
    refine hcomb.congr' (Eventually.mono (eventually_gt_atTop η) fun m hm ↦ ?_)
    have hm0 : 0 < m := hη.trans hm
    have hmp : m ^ (b - 2) ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
    rw [setIntegral_heavyNoise_heavyProxy_gt hη hb hm]
    dsimp [L]; field_simp [hmp]; ring
  exact hL_pos.ne' (tendsto_nhds_unique (tendsto_const_nhds (x := L)) hconst_lim)

/-- Lemma 4.2 (, `results.tex:227-232`): for $\eta > 0$ and $b > 2$,
$\mathbb{E}[\xi \mid M > m] \sim m (b - 1) / (b - 2)$ and $\mathbb{E}[\xi \mid M > m] \to +\infty$
as $m \to \infty$. -/
theorem lemma_esp_noise_heavy {η b : ℝ} (hη : 0 < η) (hb : 2 < b) :
    (condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy ~[atTop]
        fun m : ℝ ↦ m * (b - 1) / (b - 2)) ∧
      Tendsto (condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy) atTop atTop := by
  let g : ℝ → ℝ := fun m ↦ m * (b - 1) / (b - 2)
  have hb1 : 0 < (b - 1) / (b - 2) := div_pos (by linarith) (by linarith)
  have hb1_ne : b - 1 ≠ 0 := by linarith
  have hb2_ne : b - 2 ≠ 0 := by linarith
  have hdiv_lim : Tendsto (fun m : ℝ ↦
      (condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy m - g m) / m) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℝ ↦
        m⁻¹ * (condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy m -
          (m * (b - 1) / (b - 2) - 2 * η ^ (b - 1) * (b - 1) / (m ^ (b - 1) * (b - 2)) -
            8 * η ^ (2 * b - 2) * (b - 1) ^ 2 / (m ^ (2 * b - 1) * (b - 2)) -
            2 * η ^ (3 * b - 3) * (b - 1) ^ 2 * (31 * b - 22) / (m ^ (3 * b - 1) * (b - 2)))))
        atTop (𝓝 0) := by
      refine ((isBigO_refl (fun m : ℝ ↦ m⁻¹) atTop).mul_isLittleO
        (lemma_esp_noise_heavy_four_term hη hb)).trans_tendsto ?_
      refine (tendsto_one_div_rpow_atTop (by linarith : 0 < 3 * b)).congr'
        (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ ?_)
      have hm_pow : m * m ^ (3 * b - 1) = m ^ (3 * b) := by
        calc
          m * m ^ (3 * b - 1) = m ^ (1 : ℝ) * m ^ (3 * b - 1) := by rw [Real.rpow_one]
          _ = m ^ (1 + (3 * b - 1)) := (Real.rpow_add hm 1 (3 * b - 1)).symm
          _ = m ^ (3 * b) := by ring_nf
      dsimp only
      rw [← hm_pow]
      field_simp [hm.ne', (Real.rpow_pos_of_pos hm _).ne']
    have h1 := tendsto_const_div_rpow_atTop (by linarith : 0 < b)
      (-2 * η ^ (b - 1) * (b - 1) / (b - 2))
    have h2 := tendsto_const_div_rpow_atTop (by linarith : 0 < 2 * b)
      (-8 * η ^ (2 * b - 2) * (b - 1) ^ 2 / (b - 2))
    have h3 := tendsto_const_div_rpow_atTop (by linarith : 0 < 3 * b)
      (-2 * η ^ (3 * b - 3) * (b - 1) ^ 2 * (31 * b - 22) / (b - 2))
    have hsum := (((h0.add h1).add h2).add h3)
    simp only [add_zero] at hsum
    refine hsum.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ ?_)
    have hmul (p : ℝ) : m ^ p * m = m ^ (p + 1) := by
      calc
        m ^ p * m = m ^ p * m ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = m ^ (p + 1) := (Real.rpow_add hm p 1).symm
    have e1 : m ^ (b - 1) * m = m ^ b := by
      simpa only [show b - 1 + 1 = b by ring] using hmul (b - 1)
    have e2 : m ^ (2 * b - 1) * m = m ^ (2 * b) := by
      simpa only [show 2 * b - 1 + 1 = 2 * b by ring] using hmul (2 * b - 1)
    have e3 : m ^ (3 * b - 1) * m = m ^ (3 * b) := by
      simpa only [show 3 * b - 1 + 1 = 3 * b by ring] using hmul (3 * b - 1)
    have hp1 : m ^ (b - 1) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    have hp2 : m ^ (2 * b - 1) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    have hp3 : m ^ (3 * b - 1) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    dsimp [g]
    have h1' : -2 * η ^ (b - 1) * (b - 1) / (b - 2) / m ^ b =
        -(2 * η ^ (b - 1) * (b - 1) / (m ^ (b - 1) * (b - 2))) / m := by
      rw [← e1]; field_simp [hb2_ne, hp1, hm.ne']
    have h2' : -8 * η ^ (2 * b - 2) * (b - 1) ^ 2 / (b - 2) / m ^ (2 * b) =
        -(8 * η ^ (2 * b - 2) * (b - 1) ^ 2 / (m ^ (2 * b - 1) * (b - 2))) / m := by
      rw [← e2]; field_simp [hb2_ne, hp2, hm.ne']
    have h3' : -2 * η ^ (3 * b - 3) * (b - 1) ^ 2 * (31 * b - 22) / (b - 2) / m ^ (3 * b) =
        -(2 * η ^ (3 * b - 3) * (b - 1) ^ 2 * (31 * b - 22) / (m ^ (3 * b - 1) * (b - 2))) /
          m := by
      rw [← e3]; field_simp [hb2_ne, hp3, hm.ne']
    rw [h1', h2', h3']; ring
  have hsub : (fun m : ℝ ↦ condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy m - g m)
      =o[atTop] g := by
    have hdiv_g : Tendsto (fun m : ℝ ↦
        (condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy m - g m) / g m)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℝ ↦
          ((condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy m - g m) / m) /
            ((b - 1) / (b - 2))) atTop (𝓝 0) := by
        simpa only [zero_div] using hdiv_lim.div_const ((b - 1) / (b - 2))
      exact h0.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm ↦ by
        dsimp [g]; field_simp [hm.ne', hb1_ne, hb2_ne])
    refine (isLittleO_iff_tendsto'
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun m hm h0 ↦ ?_)).mpr hdiv_g
    have hgp : 0 < g m := by dsimp [g]; positivity
    exact absurd h0 hgp.ne'
  have heq : condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy ~[atTop] g :=
    IsLittleO.isEquivalent hsub
  have hg_top : Tendsto g atTop atTop :=
    ((Tendsto.const_mul_atTop hb1 tendsto_id).congr fun m ↦ by dsimp [g]; ring)
  exact ⟨heq, heq.symm.tendsto_atTop hg_top⟩

end NoiseExpectation

end Papers.arxiv_2505_23445

end
