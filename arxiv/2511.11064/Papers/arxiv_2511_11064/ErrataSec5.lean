module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Majumder, Nabadwip Sarkar, Molla
   Basir Ahamed, "Differential Operators, Multiple Schwarz Functions, and the Bohr Radius of
   Stable Harmonic Maps", arXiv:2511.11064, https://arxiv.org/abs/2511.11064. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11064.Section5

import PaperLib.Analysis.HarmonicMapping.ShearTheorem
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Section 5 Counterexamples: Harmonic Koebe Map and Divergent Series (`arXiv:2511.11064`)

Formal refutations for the literal statements of Question 5.1, Theorem 5.1, and Remark 5.1(i)–(ii)
in `Majumder.tex` (`\label{Sec-5}`, lines 1083–1109), proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without invoking
any published megatheorem:

1. **Class $\mathcal{S}_H^0 \setminus \mathrm{SHU}$ refutation via the harmonic Koebe map**:
   The harmonic Koebe mapping $HK(z) = HK_h(z) + \overline{HK_g(z)}$, where
   $$HK_h(z) = \frac{z - \frac{1}{2} z^2 + \frac{1}{6} z^3}{(1 - z)^3}, \qquad
     HK_g(z) = \frac{\frac{1}{2} z^2 + \frac{1}{6} z^3}{(1 - z)^3},$$
   belongs to the normalized sense-preserving univalent class $\mathcal{S}_H^0$ on
   `Metric.ball (0 : ℂ) 1` (univalence proved via `Complex.shearTheorem` and directional convexity
   of the Koebe slit domain), omits $-1/6$ (`boundaryDist harmonicKoebe ≤ 1 / 6`), has second
   coefficients $|a_2| + |b_2| = \frac{5}{2} + \frac{1}{2} = 3 > 2$ (hence
   `¬ Complex.IsStableHarmonicUnivalent harmonicKoebe`), and satisfies both
   `bohrMajorantPair Complex.koebeFun 0 t ≤ bohrMajorantPair harmonicKoebeH harmonicKoebeG t` and
   `radialDerivAreaRatio Complex.koebeFun t ≤ radialDerivAreaRatio harmonicKoebe t` on `[0, 1)`.
   Consequently, for every $m \ge 1$, $k \ge 1$, and nonnegative coefficient sequence $a$, the
   Section 5 Bohr inequality fails for `harmonicKoebe` at $r = r_{m,k}$ (`bohrRadius5_1`), since
   the left-hand side is at least $1/4 > 1/6 \ge d(HK(0), \partial HK(\mathbb{D}))$.
2. **Divergent infinite-series witness**: Writing $P_k(t) = \sum_{i=1}^\infty a_i t^i$ with
   $a_i \ge 0$ (`Majumder.tex:1087`) fails both because `1 < radialDerivAreaRatio Complex.koebeFun`
   at `r = 1 / 2` (diverging for `a i = 1`) and because `a₀ i = if i ≤ 1 then 1 else 200 ^ i`
   yields `1 / 12 < r₀` (`bohrEq5_1 1 1 a₀ (1 / 12) < 0`) and
   `1 < 200 * radialDerivAreaRatio Complex.koebeFun r₀`, causing divergence even at `r₀`.

## Source correspondence

Corresponds to `Majumder.tex` (`\label{Sec-5}`, lines 1083–1109):

* `harmonicKoebeH`, `harmonicKoebeG`, `harmonicKoebe`, `harmonicKoebe_isNormalizedHarmonic`,
  `harmonicKoebe_isSensePreservingOn`, `harmonicKoebe_injOn`,
  `harmonicKoebe_notMem_neg_one_sixth`, `boundaryDist_harmonicKoebe_le`,
  `harmonicKoebe_taylorCoeff_h`, `harmonicKoebe_taylorCoeff_g`,
  `harmonicKoebe_not_isStableHarmonicUnivalent`: properties of the harmonic Koebe counterexample.
* `erratum_thm5_1_sh0_false`, `erratum_remark5_1_i_sh0_false`, `erratum_remark5_1_ii_sh0_false`,
  `erratum_question5_1_sh0_false`: refutations of Theorem 5.1, Remark 5.1(i)–(ii), and the
  `bohrRadius5_1` answer to Question 5.1 over $\mathcal{S}_H^0$.
* `erratum_thm5_1_infinite_series_diverges`: divergence of $\sum_{i=1}^\infty a_i (S_r/\pi)^i$.
-/

public section

namespace Papers.arxiv_2511_11064

open Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### The harmonic Koebe mapping $HK = HK_h + \overline{HK_g}$ -/

section HarmonicKoebe

/-- Analytic part $HK_h(z) = (z - \frac{1}{2} z^2 + \frac{1}{6} z^3) / (1 - z)^3$ of the
harmonic Koebe mapping. -/
noncomputable def harmonicKoebeH (z : ℂ) : ℂ :=
  (z - (1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3) / (1 - z) ^ 3

/-- Definitional formula for `harmonicKoebeH`. -/
theorem harmonicKoebeH_def :
    harmonicKoebeH = fun z : ℂ ↦
      (z - (1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3) / (1 - z) ^ 3 := by
  rfl

/-- Pointwise evaluation formula for `harmonicKoebeH`. -/
@[simp, grind =] theorem harmonicKoebeH_apply (z : ℂ) :
    harmonicKoebeH z = (z - (1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3) / (1 - z) ^ 3 := by
  rfl

/-- `harmonicKoebeH` vanishes at `0`. -/
theorem harmonicKoebeH_zero : harmonicKoebeH 0 = 0 := by
  simp [harmonicKoebeH_apply]

/-- Anti-analytic part $HK_g(z) = (\frac{1}{2} z^2 + \frac{1}{6} z^3) / (1 - z)^3$ of the
harmonic Koebe mapping. -/
noncomputable def harmonicKoebeG (z : ℂ) : ℂ :=
  ((1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3) / (1 - z) ^ 3

/-- Definitional formula for `harmonicKoebeG`. -/
theorem harmonicKoebeG_def :
    harmonicKoebeG = fun z : ℂ ↦ ((1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3) / (1 - z) ^ 3 := by
  rfl

/-- Pointwise evaluation formula for `harmonicKoebeG`. -/
@[simp, grind =] theorem harmonicKoebeG_apply (z : ℂ) :
    harmonicKoebeG z = ((1 / 2 : ℂ) * z ^ 2 + (1 / 6 : ℂ) * z ^ 3) / (1 - z) ^ 3 := by
  rfl

/-- `harmonicKoebeG` vanishes at `0`. -/
theorem harmonicKoebeG_zero : harmonicKoebeG 0 = 0 := by
  simp [harmonicKoebeG_apply]

/-- The harmonic Koebe mapping $HK(z) = HK_h(z) + \overline{HK_g(z)}$. -/
noncomputable def harmonicKoebe (z : ℂ) : ℂ :=
  harmonicKoebeH z + conj (harmonicKoebeG z)

/-- Definitional formula for `harmonicKoebe`. -/
theorem harmonicKoebe_def :
    harmonicKoebe = fun z : ℂ ↦ harmonicKoebeH z + conj (harmonicKoebeG z) := by
  rfl

/-- Pointwise evaluation formula for `harmonicKoebe`. -/
@[simp, grind =] theorem harmonicKoebe_apply (z : ℂ) :
    harmonicKoebe z = harmonicKoebeH z + conj (harmonicKoebeG z) := by
  rfl

/-- `harmonicKoebe` vanishes at `0`. -/
theorem harmonicKoebe_zero : harmonicKoebe 0 = 0 := by
  rw [harmonicKoebe_apply, harmonicKoebeH_zero, harmonicKoebeG_zero]
  simp

private lemma one_sub_ne_zero_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero

private lemma one_add_ne_zero_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 + z ≠ 0 := by
  intro h
  have h1 : z = -1 := by linear_combination h
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [h1, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma hasDerivAt_harmonicKoebeH {z : ℂ} (hz : 1 - z ≠ 0) :
    HasDerivAt harmonicKoebeH ((1 + z) / (1 - z) ^ 4) z := by
  rw [harmonicKoebeH_def]
  have d1 : HasDerivAt (fun w : ℂ ↦ w - (1 / 2 : ℂ) * w ^ 2 + (1 / 6 : ℂ) * w ^ 3)
      (1 - (1 / 2 : ℂ) * (2 * z ^ 1) + (1 / 6 : ℂ) * (3 * z ^ 2)) z :=
    ((hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℂ))).add
      ((hasDerivAt_pow 3 z).const_mul (1 / 6 : ℂ))
  have dsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have dden : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 3) (3 * (1 - z) ^ 2 * (-1)) z :=
    dsub.pow 3
  refine (d1.div dden (pow_ne_zero 3 hz)).congr_deriv ?_
  field_simp [hz]
  ring

private lemma hasDerivAt_harmonicKoebeG {z : ℂ} (hz : 1 - z ≠ 0) :
    HasDerivAt harmonicKoebeG (z * (1 + z) / (1 - z) ^ 4) z := by
  rw [harmonicKoebeG_def]
  have d1 : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * w ^ 2 + (1 / 6 : ℂ) * w ^ 3)
      ((1 / 2 : ℂ) * (2 * z ^ 1) + (1 / 6 : ℂ) * (3 * z ^ 2)) z :=
    ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℂ)).add ((hasDerivAt_pow 3 z).const_mul (1 / 6 : ℂ))
  have dsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have dden : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 3) (3 * (1 - z) ^ 2 * (-1)) z :=
    dsub.pow 3
  refine (d1.div dden (pow_ne_zero 3 hz)).congr_deriv ?_
  field_simp [hz]
  ring

/-- `harmonicKoebeH` is complex-analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicKoebeH_analyticOnNhd : AnalyticOnNhd ℂ harmonicKoebeH (ball (0 : ℂ) 1) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_harmonicKoebeH
      (one_sub_ne_zero_ball hz)).differentiableAt.differentiableWithinAt)
    isOpen_ball

/-- `harmonicKoebeG` is complex-analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicKoebeG_analyticOnNhd : AnalyticOnNhd ℂ harmonicKoebeG (ball (0 : ℂ) 1) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_harmonicKoebeG
      (one_sub_ne_zero_ball hz)).differentiableAt.differentiableWithinAt)
    isOpen_ball

/-- `harmonicKoebe` belongs to the normalized harmonic class $\mathcal{H}_0$. -/
theorem harmonicKoebe_isNormalizedHarmonic : Complex.IsNormalizedHarmonic harmonicKoebe := by
  rw [Complex.isNormalizedHarmonic_iff]
  refine ⟨harmonicKoebeH, harmonicKoebeG, harmonicKoebeH_analyticOnNhd,
    harmonicKoebeG_analyticOnNhd, harmonicKoebeH_zero, ?_, harmonicKoebeG_zero, ?_,
    fun _ _ ↦ rfl⟩
  · have h := (hasDerivAt_harmonicKoebeH (one_sub_ne_zero_ball (mem_ball_self one_pos))).deriv
    simpa using h
  · have h := (hasDerivAt_harmonicKoebeG (one_sub_ne_zero_ball (mem_ball_self one_pos))).deriv
    simpa using h

/-- `harmonicKoebe` is sense-preserving on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicKoebe_isSensePreservingOn :
    Complex.IsSensePreservingOn harmonicKoebe (ball (0 : ℂ) 1) := by
  rw [harmonicKoebe_def]
  rw [Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ (harmonicKoebeH_analyticOnNhd z hz).differentiableAt)
    (fun z hz ↦ (harmonicKoebeG_analyticOnNhd z hz).differentiableAt)]
  intro z hz
  have h1z := one_sub_ne_zero_ball hz
  have h1pz := one_add_ne_zero_ball hz
  have dh := (hasDerivAt_harmonicKoebeH h1z).deriv
  have dg := (hasDerivAt_harmonicKoebeG h1z).deriv
  have hrel : deriv harmonicKoebeG z = z * deriv harmonicKoebeH z := by
    rw [dh, dg]
    ring
  have hdh_ne : deriv harmonicKoebeH z ≠ 0 := by
    rw [dh]
    exact div_ne_zero h1pz (pow_ne_zero 4 h1z)
  have hdh_pos : 0 < ‖deriv harmonicKoebeH z‖ := norm_pos_iff.mpr hdh_ne
  rw [hrel, norm_mul]
  calc
    ‖z‖ * ‖deriv harmonicKoebeH z‖ < 1 * ‖deriv harmonicKoebeH z‖ :=
      mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hz) hdh_pos
    _ = ‖deriv harmonicKoebeH z‖ := one_mul _

private lemma harmonicKoebeH_sub_harmonicKoebeG_eqOn :
    Set.EqOn (fun z ↦ harmonicKoebeH z - harmonicKoebeG z) Complex.koebeFun (ball (0 : ℂ) 1) := by
  intro z hz
  have h1z := one_sub_ne_zero_ball hz
  dsimp only
  rw [harmonicKoebeH_apply, harmonicKoebeG_apply, Complex.koebeFun_apply]
  field_simp [h1z]
  ring

private lemma mem_image_koebeFun_iff (ζ : ℂ) :
    ζ ∈ Complex.koebeFun '' ball (0 : ℂ) 1 ↔ 0 < (1 + 4 * ζ).re ∨ (1 + 4 * ζ).im ≠ 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_contra hnot
    push Not at hnot
    have him : (Complex.koebeFun z).im = 0 := by
      have him4 : (1 + 4 * Complex.koebeFun z).im = 4 * (Complex.koebeFun z).im := by simp
      linarith [hnot.2]
    have hre : (Complex.koebeFun z).re ≤ -(1 / 4 : ℝ) := by
      have hre4 : (1 + 4 * Complex.koebeFun z).re = 1 + 4 * (Complex.koebeFun z).re := by simp
      linarith [hnot.1]
    let t : ℝ := -4 * (Complex.koebeFun z).re
    have ht : 1 ≤ t := by dsimp [t]; linarith
    have hko : -((1 / 4 : ℝ) : ℂ) * Complex.exp (-(0 : ℝ) * Complex.I) * (t : ℂ) =
        Complex.koebeFun z := by
      apply Complex.ext
      · dsimp [t]; simp
      · rw [him]; simp
    exact Complex.neg_one_fourth_mul_exp_mul_notMem_image_rotatedKoebeFun 0 ht
      ⟨z, hz, by rw [Complex.rotatedKoebeFun_zero, hko]⟩
  · intro hξ
    let ξ : ℂ := 1 + 4 * ζ
    have hξ' : 0 < ξ.re ∨ ξ.im ≠ 0 := hξ
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      rcases hξ' with hr | hi
      · rw [h0] at hr; simp at hr
      · rw [h0] at hi; simp at hi
    let u : ℂ := (1 / 2 : ℂ) * Complex.log ξ
    let w : ℂ := Complex.exp u
    have hw_sq : w ^ 2 = ξ := by
      dsimp only [w, u]
      rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log ξ + (1 / 2 : ℂ) * Complex.log ξ =
        Complex.log ξ by ring, Complex.exp_log hξ_ne]
    have harg_lt : ξ.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (hξ'.imp le_of_lt id)
    have harg_gt : -Real.pi < ξ.arg := Complex.neg_pi_lt_arg ξ
    have hu_im : u.im = ξ.arg / 2 := by
      dsimp only [u]
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
      ring
    have hcos_pos : 0 < Real.cos u.im := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hw_re : 0 < w.re := by
      dsimp only [w]
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) hcos_pos
    have hw1 : w + 1 ≠ 0 := by
      intro h0
      have hre0 : (w + 1).re = 0 := by rw [h0]; simp
      rw [Complex.add_re, Complex.one_re] at hre0
      linarith
    let z : ℂ := (w - 1) / (w + 1)
    have hz_norm : ‖w - 1‖ < ‖w + 1‖ := by
      have hsq : Complex.normSq (w - 1) < Complex.normSq (w + 1) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
          Complex.one_im, Complex.add_re, Complex.add_im]
        nlinarith
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
      nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hw1)]
      exact hz_norm
    refine ⟨z, hz_ball, ?_⟩
    have hden : 1 - (w - 1) / (w + 1) = 2 / (w + 1) := by
      field_simp [hw1]
      ring
    rw [Complex.koebeFun_apply]
    dsimp only [z]
    rw [hden]
    have hko : ((w - 1) / (w + 1)) / (2 / (w + 1)) ^ 2 = (w ^ 2 - 1) / 4 := by
      field_simp [hw1]
      ring
    rw [hko, hw_sq]
    dsimp only [ξ]
    ring

private lemma isConvexInDirection_image_koebeFun :
    Complex.IsConvexInDirection (Complex.koebeFun '' ball (0 : ℂ) 1) 1 := by
  rw [Complex.isConvexInDirection_iff]
  intro w₁ w₂ hw₁ hw₂ ⟨c, hdiff⟩ y hy
  obtain ⟨s, t, hs0, ht0, hst, rfl⟩ := hy
  have hw₂_im : w₂.im = w₁.im := by
    have him_diff := congrArg Complex.im hdiff
    have him_lhs : (w₂ - w₁).im = w₂.im - w₁.im := Complex.sub_im w₂ w₁
    have him_rhs : ((c : ℂ) * 1).im = 0 := by simp
    linarith
  have hy_im : (s • w₁ + t • w₂).im = w₁.im := by
    have him_y : (s • w₁ + t • w₂).im = s * w₁.im + t * w₂.im := by simp [Complex.real_smul]
    rw [him_y, hw₂_im]
    linear_combination w₁.im * hst
  rw [mem_image_koebeFun_iff]
  by_cases him : w₁.im = 0
  · left
    have h1 := (mem_image_koebeFun_iff w₁).mp hw₁
    have h2 := (mem_image_koebeFun_iff w₂).mp hw₂
    have hre1 : 0 < (1 + 4 * w₁).re := h1.resolve_right (not_not.mpr (by simp [him]))
    have hre2 : 0 < (1 + 4 * w₂).re := h2.resolve_right (not_not.mpr (by simp [hw₂_im, him]))
    have hre_1 : (1 + 4 * w₁).re = 1 + 4 * w₁.re := by simp
    have hre_2 : (1 + 4 * w₂).re = 1 + 4 * w₂.re := by simp
    have hre_y : (1 + 4 * (s • w₁ + t • w₂)).re = 1 + 4 * (s * w₁.re + t * w₂.re) := by
      simp [Complex.real_smul]
    rw [hre_1] at hre1
    rw [hre_2] at hre2
    rw [hre_y]
    have hlin : 1 + 4 * (s * w₁.re + t * w₂.re) =
        s * (1 + 4 * w₁.re) + t * (1 + 4 * w₂.re) := by
      linear_combination hst.symm
    rw [hlin]
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      subst ht1
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hs_pos hre1) (mul_nonneg ht0 hre2.le)
  · right
    have him_y4 : (1 + 4 * (s • w₁ + t • w₂)).im = 4 * (s • w₁ + t • w₂).im := by simp
    rw [him_y4, hy_im]
    exact mul_ne_zero (by norm_num) him

/-- `harmonicKoebe` is univalent (injective) on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicKoebe_injOn : Set.InjOn harmonicKoebe (ball (0 : ℂ) 1) := by
  have hsub_eq : Set.EqOn (fun z ↦ harmonicKoebeH z - (1 : ℂ) ^ 2 * harmonicKoebeG z)
      Complex.koebeFun (ball (0 : ℂ) 1) := fun z hz ↦ by
    simpa only [one_pow, one_mul] using harmonicKoebeH_sub_harmonicKoebeG_eqOn hz
  have hinj_sub : Set.InjOn (fun z ↦ harmonicKoebeH z - (1 : ℂ) ^ 2 * harmonicKoebeG z)
      (ball (0 : ℂ) 1) :=
    Complex.isSchlicht_koebeFun.injOn.congr hsub_eq.symm
  have himg_eq : (fun z ↦ harmonicKoebeH z - (1 : ℂ) ^ 2 * harmonicKoebeG z) '' ball (0 : ℂ) 1 =
      Complex.koebeFun '' ball (0 : ℂ) 1 := Set.image_congr hsub_eq
  have hconv_sub : Complex.IsConvexInDirection
      ((fun z ↦ harmonicKoebeH z - (1 : ℂ) ^ 2 * harmonicKoebeG z) '' ball (0 : ℂ) 1) 1 := by
    rw [himg_eq]
    exact isConvexInDirection_image_koebeFun
  have hshear := (Complex.shearTheorem (u := (1 : ℂ)) norm_one
    harmonicKoebeH_analyticOnNhd harmonicKoebeG_analyticOnNhd
    harmonicKoebe_isSensePreservingOn).mpr ⟨hinj_sub, hconv_sub⟩
  exact hshear.1

private lemma re_moebius_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < ((1 + z) / (1 - z)).re := by
  have h1z := one_sub_ne_zero_ball hz
  have hns : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z
  have hnorm : ‖z‖ ^ 2 < 1 := by
    have := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hre : ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← add_div, Complex.normSq_apply z]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im]
    ring
  rw [hre]
  exact div_pos (sub_pos.mpr hnorm) hns

/-- `harmonicKoebe` omits `-1 / 6` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicKoebe_notMem_neg_one_sixth :
    -(1 / 6 : ℂ) ∉ harmonicKoebe '' ball (0 : ℂ) 1 := by
  rintro ⟨z, hz, heq⟩
  have h1z := one_sub_ne_zero_ball hz
  let w : ℂ := (1 + z) / (1 - z)
  have hw_re : 0 < w.re := re_moebius_pos_of_mem_ball hz
  have hsub : harmonicKoebeH z - harmonicKoebeG z = (1 / 4 : ℂ) * w ^ 2 - 1 / 4 := by
    rw [harmonicKoebeH_apply, harmonicKoebeG_apply]
    dsimp only [w]
    field_simp [h1z]
    ring
  have hadd : harmonicKoebeH z + harmonicKoebeG z = (1 / 6 : ℂ) * w ^ 3 - 1 / 6 := by
    rw [harmonicKoebeH_apply, harmonicKoebeG_apply]
    dsimp only [w]
    field_simp [h1z]
    ring
  have him_eq : (harmonicKoebe z).im = (harmonicKoebeH z - harmonicKoebeG z).im := by
    rw [harmonicKoebe_apply, Complex.add_im, Complex.conj_im, Complex.sub_im]
    ring
  have hre_eq : (harmonicKoebe z).re = (harmonicKoebeH z + harmonicKoebeG z).re := by
    rw [harmonicKoebe_apply, Complex.add_re, Complex.conj_re, Complex.add_re]
  have him0 : (harmonicKoebe z).im = 0 := by rw [heq]; simp
  rw [him_eq, hsub] at him0
  have hw_im_mul : (w ^ 2).im = 0 := by
    have : (1 / 4 : ℝ) * (w ^ 2).im = 0 := by simpa using him0
    linarith
  have hw_im : w.im = 0 := by
    rw [sq, Complex.mul_im] at hw_im_mul
    nlinarith
  have hre0 : (harmonicKoebe z).re = -(1 / 6 : ℝ) := by rw [heq]; simp
  rw [hre_eq, hadd] at hre0
  have hw3_re : (w ^ 3).re = w.re ^ 3 := by
    have hw_real : w = (w.re : ℂ) := Complex.ext rfl hw_im
    rw [hw_real]
    norm_cast
  have hw_re_pow : (1 / 6 : ℝ) * w.re ^ 3 - 1 / 6 = -(1 / 6 : ℝ) := by
    have : ((1 / 6 : ℂ) * w ^ 3 - 1 / 6).re = (1 / 6 : ℝ) * (w ^ 3).re - 1 / 6 := by simp
    linarith [hw3_re]
  have hw_cube_pos : 0 < w.re ^ 3 := pow_pos hw_re 3
  linarith

/-- Upper bound `boundaryDist harmonicKoebe ≤ 1 / 6`. -/
theorem boundaryDist_harmonicKoebe_le : boundaryDist harmonicKoebe ≤ 1 / 6 := by
  have hcompl : (harmonicKoebe '' ball (0 : ℂ) 1)ᶜ.Nonempty :=
    ⟨-(1 / 6 : ℂ), harmonicKoebe_notMem_neg_one_sixth⟩
  rw [boundaryDist_eq_koebeRadius harmonicKoebe_zero hcompl, Complex.koebeRadius_def]
  calc
    Metric.infDist (0 : ℂ) (harmonicKoebe '' ball (0 : ℂ) 1)ᶜ
        ≤ dist (0 : ℂ) (-(1 / 6 : ℂ)) :=
          Metric.infDist_le_dist_of_mem harmonicKoebe_notMem_neg_one_sixth
    _ = 1 / 6 := by rw [dist_zero_left, norm_neg]; norm_num

end HarmonicKoebe

/-! ### Taylor coefficients and instability of `harmonicKoebe` -/

section CoefficientsAndInstability

private lemma deriv_koebeFun_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv Complex.koebeFun z = (1 + z) / (1 - z) ^ 3 := by
  have h1z := one_sub_ne_zero_ball hz
  have hev : Complex.koebeFun =ᶠ[𝓝 z] Complex.rotatedKoebeFun 0 :=
    Filter.Eventually.of_forall fun w ↦ (Complex.rotatedKoebeFun_zero w).symm
  have h1w : 1 - Complex.exp ((0 : ℝ) * Complex.I) * z ≠ 0 := by simpa using h1z
  rw [hev.deriv_eq, (Complex.hasDerivAt_rotatedKoebeFun 0 h1w).deriv]
  simp

private lemma harmonicKoebeH_decomp_eqOn :
    Set.EqOn harmonicKoebeH
      (fun z ↦ (1 / 6 : ℂ) * Complex.convexHalfPlaneFun z +
        (1 / 2 : ℂ) * Complex.koebeFun z +
        (1 / 3 : ℂ) * (z * deriv Complex.koebeFun z))
      (ball (0 : ℂ) 1) := by
  intro z hz
  have h1z := one_sub_ne_zero_ball hz
  dsimp only
  rw [harmonicKoebeH_apply, Complex.convexHalfPlaneFun_apply, Complex.koebeFun_apply,
    deriv_koebeFun_ball hz]
  field_simp [h1z]
  ring

private lemma harmonicKoebeG_decomp_eqOn :
    Set.EqOn harmonicKoebeG
      (fun z ↦ (1 / 6 : ℂ) * Complex.convexHalfPlaneFun z +
        (-(1 / 2 : ℂ)) * Complex.koebeFun z +
        (1 / 3 : ℂ) * (z * deriv Complex.koebeFun z))
      (ball (0 : ℂ) 1) := by
  intro z hz
  have h1z := one_sub_ne_zero_ball hz
  dsimp only
  rw [harmonicKoebeG_apply, Complex.convexHalfPlaneFun_apply, Complex.koebeFun_apply,
    deriv_koebeFun_ball hz]
  field_simp [h1z]
  ring

private lemma taylorCoeff_lincomb_koebe (c₁ c₂ c₃ : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorCoeff
      (fun z ↦ c₁ * Complex.convexHalfPlaneFun z + c₂ * Complex.koebeFun z +
        c₃ * (z * deriv Complex.koebeFun z)) n =
      c₁ + c₂ * (n : ℂ) + c₃ * ((n : ℂ) * (n : ℂ)) := by
  have hl_an : AnalyticAt ℂ Complex.convexHalfPlaneFun 0 :=
    Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht.differentiableOn.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hk_an : AnalyticAt ℂ Complex.koebeFun 0 :=
    Complex.isSchlicht_koebeFun.differentiableOn.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hzd_an : AnalyticAt ℂ (fun z : ℂ ↦ z * deriv Complex.koebeFun z) 0 :=
    analyticAt_id.mul hk_an.deriv
  have hl_c : Complex.taylorCoeff Complex.convexHalfPlaneFun n = 1 := by
    rw [taylorCoeff_convexHalfPlaneFun n]
    split_ifs with h0
    · omega
    · rfl
  have hk_c : Complex.taylorCoeff Complex.koebeFun n = (n : ℂ) := taylorCoeff_koebeFun n
  have hzd_c : Complex.taylorCoeff (fun z : ℂ ↦ z * deriv Complex.koebeFun z) n =
      (n : ℂ) * (n : ℂ) := by
    rw [taylorCoeff_id_mul_deriv hk_an n, hk_c]
  have h1_an : AnalyticAt ℂ (fun z ↦ c₁ * Complex.convexHalfPlaneFun z) 0 :=
    analyticAt_const.mul hl_an
  have h2_an : AnalyticAt ℂ (fun z ↦ c₂ * Complex.koebeFun z) 0 :=
    analyticAt_const.mul hk_an
  have h12_an : AnalyticAt ℂ
      (fun z ↦ c₁ * Complex.convexHalfPlaneFun z + c₂ * Complex.koebeFun z) 0 :=
    h1_an.add h2_an
  have h3_an : AnalyticAt ℂ (fun z ↦ c₃ * (z * deriv Complex.koebeFun z)) 0 :=
    analyticAt_const.mul hzd_an
  rw [taylorCoeff_eq_div]
  have hid :
      iteratedDeriv n
        (fun z ↦ c₁ * Complex.convexHalfPlaneFun z + c₂ * Complex.koebeFun z +
          c₃ * (z * deriv Complex.koebeFun z)) 0 =
      c₁ * iteratedDeriv n Complex.convexHalfPlaneFun 0 +
        c₂ * iteratedDeriv n Complex.koebeFun 0 +
        c₃ * iteratedDeriv n (fun z : ℂ ↦ z * deriv Complex.koebeFun z) 0 := by
    change iteratedDeriv n
      ((fun z ↦ c₁ * Complex.convexHalfPlaneFun z + c₂ * Complex.koebeFun z) +
        (fun z ↦ c₃ * (z * deriv Complex.koebeFun z))) 0 = _
    rw [iteratedDeriv_add h12_an.contDiffAt h3_an.contDiffAt]
    change iteratedDeriv n
        ((fun z ↦ c₁ * Complex.convexHalfPlaneFun z) +
          (fun z ↦ c₂ * Complex.koebeFun z)) 0 + _ = _
    rw [iteratedDeriv_add h1_an.contDiffAt h2_an.contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
  rw [hid]
  have hcomb :
      (c₁ * iteratedDeriv n Complex.convexHalfPlaneFun 0 +
          c₂ * iteratedDeriv n Complex.koebeFun 0 +
          c₃ * iteratedDeriv n (fun z : ℂ ↦ z * deriv Complex.koebeFun z) 0) /
          (n.factorial : ℂ) =
        c₁ * Complex.taylorCoeff Complex.convexHalfPlaneFun n +
          c₂ * Complex.taylorCoeff Complex.koebeFun n +
          c₃ * Complex.taylorCoeff (fun z : ℂ ↦ z * deriv Complex.koebeFun z) n := by
    simp only [taylorCoeff_eq_div]
    ring
  rw [hcomb, hl_c, hk_c, hzd_c, mul_one]

/-- Exact Taylor coefficients of `harmonicKoebeH` for `1 ≤ n`:
`Complex.taylorCoeff harmonicKoebeH n = ((2 * n ^ 2 + 3 * n + 1 : ℕ) : ℂ) / 6`. -/
theorem harmonicKoebe_taylorCoeff_h {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorCoeff harmonicKoebeH n = ((2 * n ^ 2 + 3 * n + 1 : ℕ) : ℂ) / 6 := by
  rw [taylorCoeff_congr_eqOn isOpen_ball (mem_ball_self one_pos) harmonicKoebeH_decomp_eqOn n,
    taylorCoeff_lincomb_koebe (1 / 6 : ℂ) (1 / 2 : ℂ) (1 / 3 : ℂ) hn]
  push_cast
  ring

/-- Exact Taylor coefficients of `harmonicKoebeG` for `1 ≤ n`:
`Complex.taylorCoeff harmonicKoebeG n = (2 * (n : ℂ) ^ 2 - 3 * (n : ℂ) + 1) / 6`.
(Written over `ℂ` rather than `ℕ` to avoid truncated `ℕ` subtraction at `n = 1`, where
the coefficient vanishes.) -/
theorem harmonicKoebe_taylorCoeff_g {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorCoeff harmonicKoebeG n = (2 * (n : ℂ) ^ 2 - 3 * (n : ℂ) + 1) / 6 := by
  rw [taylorCoeff_congr_eqOn isOpen_ball (mem_ball_self one_pos) harmonicKoebeG_decomp_eqOn n,
    taylorCoeff_lincomb_koebe (1 / 6 : ℂ) (-(1 / 2 : ℂ)) (1 / 3 : ℂ) hn]
  ring

/-- `harmonicKoebe` is not stable harmonic univalent (`|a_2| + |b_2| = 3 > 2`). -/
theorem harmonicKoebe_not_isStableHarmonicUnivalent :
    ¬ Complex.IsStableHarmonicUnivalent harmonicKoebe := by
  intro hf
  have hle := hf.taylorCoeff_norm_add_norm_le_of_le_two harmonicKoebeH_analyticOnNhd
    harmonicKoebeG_analyticOnNhd harmonicKoebeG_zero (fun _ _ ↦ rfl) (n := 2) le_rfl
  rw [← taylorCoeff_eq_div, ← taylorCoeff_eq_div,
    harmonicKoebe_taylorCoeff_h (n := 2) (by decide),
    harmonicKoebe_taylorCoeff_g (n := 2) (by decide)] at hle
  norm_num at hle

end CoefficientsAndInstability

/-! ### Majorant and radial-derivative area comparisons on `[0, 1)` -/

section MajorantAndAreaComparisons

private lemma norm_harmonicKoebe_coeff_h {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeff harmonicKoebeH n‖ =
      (2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1) / 6 := by
  rw [harmonicKoebe_taylorCoeff_h hn]
  have hcast : (((2 * n ^ 2 + 3 * n + 1 : ℕ) : ℂ) / 6) =
      (((2 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1) / 6 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_harmonicKoebe_coeff_g {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeff harmonicKoebeG n‖ =
      (2 * (n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) / 6 := by
  rw [harmonicKoebe_taylorCoeff_g hn]
  have hcast : ((2 * (n : ℂ) ^ 2 - 3 * (n : ℂ) + 1) / 6) =
      (((2 * (n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) / 6 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnonneg : 0 ≤ (2 * (n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) / 6 := by nlinarith
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- For all `0 ≤ t < 1`, the Bohr majorant of `Complex.koebeFun` is bounded above by the Bohr
majorant of `(harmonicKoebeH, harmonicKoebeG)`. -/
theorem bohrMajorantPair_koebeFun_le_harmonicKoebe {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    bohrMajorantPair Complex.koebeFun (fun _ ↦ 0) t ≤
      bohrMajorantPair harmonicKoebeH harmonicKoebeG t := by
  have hk_an : AnalyticOnNhd ℂ Complex.koebeFun (ball (0 : ℂ) 1) :=
    Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball
  have hs1 := summable_bohrMajorantPair hk_an (analyticOnNhd_const (v := (0 : ℂ))) ht0 ht1
  have hs2 := summable_bohrMajorantPair harmonicKoebeH_analyticOnNhd
    harmonicKoebeG_analyticOnNhd ht0 ht1
  rw [bohrMajorantPair_apply, bohrMajorantPair_apply]
  refine hs1.tsum_le_tsum (fun n ↦ ?_) hs2
  cases n with
  | zero => simp [Complex.taylorCoeff_zero]
  | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have ha_k : ‖Complex.taylorCoeff Complex.koebeFun (m + 1)‖ = (m + 1 : ℝ) := by
        rw [taylorCoeff_koebeFun, ← Nat.cast_add_one, Complex.norm_natCast]
      have hb_k : ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) (m + 1)‖ = 0 := by
        simp [taylorCoeff_eq_div]
      rw [ha_k, hb_k, add_zero, norm_harmonicKoebe_coeff_h hm1, norm_harmonicKoebe_coeff_g hm1]
      have hm' : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast hm1
      have hcoeff : ((m + 1 : ℕ) : ℝ) ≤
          (2 * ((m + 1 : ℕ) : ℝ) ^ 2 + 3 * ((m + 1 : ℕ) : ℝ) + 1) / 6 +
            (2 * ((m + 1 : ℕ) : ℝ) ^ 2 - 3 * ((m + 1 : ℕ) : ℝ) + 1) / 6 := by
        nlinarith
      push_cast at hcoeff ⊢
      exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg ht0 (m + 1))

/-- For all `0 ≤ t < 1`, `0 ≤ radialDerivAreaRatio Complex.koebeFun t`. -/
theorem radialDerivAreaRatio_koebeFun_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ radialDerivAreaRatio Complex.koebeFun t := by
  rw [radialDerivAreaRatio_koebeFun ht0 ht1]
  have hden : 0 < 1 - t ^ 2 := by nlinarith
  positivity

/-- For all `0 ≤ t < 1`, the radial-derivative disk-area ratio of `Complex.koebeFun` is bounded
above by that of `harmonicKoebe`. -/
theorem radialDerivAreaRatio_koebeFun_le_harmonicKoebe {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    radialDerivAreaRatio Complex.koebeFun t ≤ radialDerivAreaRatio harmonicKoebe t := by
  have hk_an : AnalyticOnNhd ℂ Complex.koebeFun (ball (0 : ℂ) 1) :=
    Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball
  have h1 := hasSum_radialDerivAreaRatio (f := Complex.koebeFun) hk_an
    (analyticOnNhd_const (v := (0 : ℂ))) (fun _ _ ↦ by simp) ht0 ht1
  have h2 := hasSum_radialDerivAreaRatio (f := harmonicKoebe) harmonicKoebeH_analyticOnNhd
    harmonicKoebeG_analyticOnNhd (fun _ _ ↦ rfl) ht0 ht1
  rw [← h1.tsum_eq, ← h2.tsum_eq]
  refine h1.summable.tsum_le_tsum (fun n ↦ ?_) h2.summable
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have ha_k : ‖Complex.taylorCoeff Complex.koebeFun (n + 1)‖ = (n + 1 : ℝ) := by
    rw [taylorCoeff_koebeFun, ← Nat.cast_add_one, Complex.norm_natCast]
  have hb_k : ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) (n + 1)‖ = 0 := by
    simp [taylorCoeff_eq_div]
  rw [ha_k, hb_k, norm_harmonicKoebe_coeff_h hn1, norm_harmonicKoebe_coeff_g hn1]
  have hn' : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hn1
  have hdiff : ((n + 1 : ℕ) : ℝ) ^ 2 - 0 ^ 2 ≤
      ((2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 3 * ((n + 1 : ℕ) : ℝ) + 1) / 6) ^ 2 -
        ((2 * ((n + 1 : ℕ) : ℝ) ^ 2 - 3 * ((n + 1 : ℕ) : ℝ) + 1) / 6) ^ 2 := by
    have hfac :
        ((2 * ((n + 1 : ℕ) : ℝ) ^ 2 + 3 * ((n + 1 : ℕ) : ℝ) + 1) / 6) ^ 2 -
          ((2 * ((n + 1 : ℕ) : ℝ) ^ 2 - 3 * ((n + 1 : ℕ) : ℝ) + 1) / 6) ^ 2 -
          (((n + 1 : ℕ) : ℝ) ^ 2 - 0 ^ 2) =
        ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) - 1) / 3 := by
      ring
    have hnonneg :
        0 ≤ ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) *
          (((n + 1 : ℕ) : ℝ) - 1) / 3 := by
      have h1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith
      have h2 : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) - 1 := by linarith
      have h3 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by linarith
      positivity
    linarith
  push_cast at hdiff ⊢
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) ^ 3))
    (pow_nonneg ht0 _)

end MajorantAndAreaComparisons

/-! ### Section 5 refutations over $\mathcal{S}_H^0$ and divergent-series witnesses -/

section Section5Refutations

/-- Refutation of the literal Theorem 5.1 statement (`Majumder.tex:1087-1095`, `\label{Th-5.1}`)
over $\mathcal{S}_H^0$: for every `m ≥ 1`, `k ≥ 1`, and nonnegative coefficients `a`, at
`r = bohrRadius5_1 m k a hm ha` and `ωm w = w ^ m`, `harmonicKoebe` lies in
$\mathcal{S}_H^0 \setminus \mathrm{SHU}$ yet strictly violates the Bohr inequality. -/
theorem erratum_thm5_1_sh0_false {m k : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i) :
    let r := bohrRadius5_1 m k a hm ha
    let ωm : ℂ → ℂ := fun w ↦ w ^ m
    Complex.IsNormalizedHarmonic harmonicKoebe ∧
      Complex.IsSensePreservingOn harmonicKoebe (ball (0 : ℂ) 1) ∧
      Set.InjOn harmonicKoebe (ball (0 : ℂ) 1) ∧
      ¬ Complex.IsStableHarmonicUnivalent harmonicKoebe ∧
      AnalyticOnNhd ℂ harmonicKoebeH (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ harmonicKoebeG (ball (0 : ℂ) 1) ∧
      harmonicKoebeG 0 = 0 ∧
      Set.EqOn harmonicKoebe (fun w ↦ harmonicKoebeH w + conj (harmonicKoebeG w))
        (ball (0 : ℂ) 1) ∧
      Complex.IsSchwarzMapOfOrder m ωm ∧
      ‖(r : ℂ)‖ ≤ r ∧
      boundaryDist harmonicKoebe <
        bohrMajorantPair harmonicKoebeH harmonicKoebeG ‖ωm (r : ℂ)‖ +
          areaPoly k a (radialDerivAreaRatio harmonicKoebe ‖(r : ℂ)‖) := by
  have hr_mem := bohrRadius5_1_mem_Ioo hm ha
  have hr0 : 0 ≤ bohrRadius5_1 m k a hm ha := hr_mem.1.le
  have hr1 : bohrRadius5_1 m k a hm ha < 1 := hr_mem.2
  have hnorm_r : ‖(bohrRadius5_1 m k a hm ha : ℂ)‖ = bohrRadius5_1 m k a hm ha := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hnorm_rm : ‖(bohrRadius5_1 m k a hm ha : ℂ) ^ m‖ = bohrRadius5_1 m k a hm ha ^ m := by
    rw [norm_pow, hnorm_r]
  have hrm0 : 0 ≤ bohrRadius5_1 m k a hm ha ^ m := pow_nonneg hr0 m
  have hrm1 : bohrRadius5_1 m k a hm ha ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hmaj_le :
      bohrRadius5_1 m k a hm ha ^ m / (1 - bohrRadius5_1 m k a hm ha ^ m) ^ 2 ≤
        bohrMajorantPair harmonicKoebeH harmonicKoebeG ‖(bohrRadius5_1 m k a hm ha : ℂ) ^ m‖ := by
    rw [hnorm_rm, ← bohrMajorantPair_koebeFun hrm0 hrm1]
    exact bohrMajorantPair_koebeFun_le_harmonicKoebe hrm0 hrm1
  have harea_le :
      areaPoly k a
          ((bohrRadius5_1 m k a hm ha ^ 2 + 26 * bohrRadius5_1 m k a hm ha ^ 4 +
              66 * bohrRadius5_1 m k a hm ha ^ 6 + 26 * bohrRadius5_1 m k a hm ha ^ 8 +
              bohrRadius5_1 m k a hm ha ^ 10) /
            (1 - bohrRadius5_1 m k a hm ha ^ 2) ^ 6) ≤
        areaPoly k a (radialDerivAreaRatio harmonicKoebe ‖(bohrRadius5_1 m k a hm ha : ℂ)‖) := by
    rw [hnorm_r, ← radialDerivAreaRatio_koebeFun hr0 hr1]
    exact areaPoly_mono ha (radialDerivAreaRatio_koebeFun_nonneg hr0 hr1)
      (radialDerivAreaRatio_koebeFun_le_harmonicKoebe hr0 hr1)
  have hzero := bohrRadius5_1_eval_eq_zero hm ha
  rw [bohrEq5_1_apply] at hzero
  have hbd : boundaryDist harmonicKoebe ≤ 1 / 6 := boundaryDist_harmonicKoebe_le
  refine ⟨harmonicKoebe_isNormalizedHarmonic, harmonicKoebe_isSensePreservingOn,
    harmonicKoebe_injOn, harmonicKoebe_not_isStableHarmonicUnivalent,
    harmonicKoebeH_analyticOnNhd, harmonicKoebeG_analyticOnNhd, harmonicKoebeG_zero,
    fun _ _ ↦ rfl, Complex.isSchwarzMapOfOrder_pow hm, hnorm_r.le, ?_⟩
  dsimp only
  linarith

/-- Refutation of Remark 5.1(i) (`Majumder.tex:1099`) over $\mathcal{S}_H^0$: at `m = 1`, `k = 1`,
`P₁(t) = t`, and `ω₁ = id`, `harmonicKoebe ∈ S_H^0 \ SHU` strictly violates the inequality at
`r = bohrRadius5_1 1 1 (fun _ ↦ 1) ...`. -/
theorem erratum_remark5_1_i_sh0_false :
    let r := bohrRadius5_1 1 1 (fun _ ↦ 1) le_rfl (fun _ _ ↦ zero_le_one)
    Complex.IsNormalizedHarmonic harmonicKoebe ∧
      Complex.IsSensePreservingOn harmonicKoebe (ball (0 : ℂ) 1) ∧
      Set.InjOn harmonicKoebe (ball (0 : ℂ) 1) ∧
      ¬ Complex.IsStableHarmonicUnivalent harmonicKoebe ∧
      Complex.IsSchwarzMapOfOrder 1 id ∧
      ‖(r : ℂ)‖ ≤ r ∧
      boundaryDist harmonicKoebe <
        bohrMajorantPair harmonicKoebeH harmonicKoebeG ‖(id : ℂ → ℂ) (r : ℂ)‖ +
          radialDerivAreaRatio harmonicKoebe ‖(r : ℂ)‖ := by
  have ha : ∀ i ∈ Finset.Icc 1 1, (0 : ℝ) ≤ (fun _ : ℕ ↦ (1 : ℝ)) i := fun _ _ ↦ zero_le_one
  have h := erratum_thm5_1_sh0_false (m := 1) (k := 1) le_rfl le_rfl ha
  dsimp only at h ⊢
  have hid : (fun w : ℂ ↦ w ^ 1) = id := by ext w; simp
  have hpoly : ∀ t : ℝ, areaPoly 1 (fun _ : ℕ ↦ (1 : ℝ)) t = t := fun t ↦ by
    simp [areaPoly_apply]
  rw [hid, hpoly] at h
  simp only [pow_one, id_eq] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

private lemma areaPoly_split_three_local {k : ℕ} (hk : 3 ≤ k) {lam : ℝ} {a : ℕ → ℝ}
    (ha1 : a 1 = 16 / 9) (ha2 : a 2 = lam) (t : ℝ) :
    areaPoly k a t =
      (16 / 9 : ℝ) * t + lam * t ^ 2 + ∑ i ∈ Finset.Icc 3 k, a i * t ^ i := by
  rw [areaPoly_apply]
  have hsplit1 : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsplit2 : Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp), ha1, ha2]
  ring

/-- Refutation of Remark 5.1(ii) (`\eqref{Eq-5.1}`, `Majumder.tex:1100-1108`) over
$\mathcal{S}_H^0$: for all `k ≥ 3`, `0 ≤ lam`, `a 1 = 16 / 9`, `a 2 = lam`, and `0 ≤ a i` on
`Icc 3 k`, `harmonicKoebe ∈ S_H^0 \ SHU` strictly violates `\eqref{Eq-5.1}` at `ω₁ = id` and
`r = bohrRadius5_1 1 k a ...`. -/
theorem erratum_remark5_1_ii_sh0_false {k : ℕ} (hk : 3 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    {a : ℕ → ℝ} (ha1 : a 1 = 16 / 9) (ha2 : a 2 = lam) (ha3 : ∀ i ∈ Finset.Icc 3 k, 0 ≤ a i) :
    let r := bohrRadius5_1 1 k a le_rfl (remark_5_1_ii_nonneg hlam ha1 ha2 ha3)
    Complex.IsNormalizedHarmonic harmonicKoebe ∧
      Complex.IsSensePreservingOn harmonicKoebe (ball (0 : ℂ) 1) ∧
      Set.InjOn harmonicKoebe (ball (0 : ℂ) 1) ∧
      ¬ Complex.IsStableHarmonicUnivalent harmonicKoebe ∧
      Complex.IsSchwarzMapOfOrder 1 id ∧
      ‖(r : ℂ)‖ ≤ r ∧
      boundaryDist harmonicKoebe <
        bohrMajorantPair harmonicKoebeH harmonicKoebeG ‖(id : ℂ → ℂ) (r : ℂ)‖ +
          (16 / 9 : ℝ) * radialDerivAreaRatio harmonicKoebe ‖(r : ℂ)‖ +
          lam * (radialDerivAreaRatio harmonicKoebe ‖(r : ℂ)‖) ^ 2 +
          ∑ i ∈ Finset.Icc 3 k, a i * (radialDerivAreaRatio harmonicKoebe ‖(r : ℂ)‖) ^ i := by
  have h := erratum_thm5_1_sh0_false (m := 1) (k := k) le_rfl (by omega)
    (remark_5_1_ii_nonneg hlam ha1 ha2 ha3)
  dsimp only at h ⊢
  have hid : (fun w : ℂ ↦ w ^ 1) = id := by ext w; simp
  rw [hid, areaPoly_split_three_local hk ha1 ha2] at h
  simp only [pow_one, id_eq, add_assoc] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- Refutation of the `bohrRadius5_1` answer to Question 5.1 (`Majumder.tex:1083-1086`,
`\label{Qn-5.1}`) over $\mathcal{S}_H^0$: bundles `harmonicKoebe ∈ S_H^0 \ SHU` with the failure
of the Section 5 Bohr inequality at `bohrRadius5_1 m k a hm ha` for every `m ≥ 1`, `k ≥ 1`, and
nonnegative `a`. -/
theorem erratum_question5_1_sh0_false :
    Complex.IsNormalizedHarmonic harmonicKoebe ∧
      Complex.IsSensePreservingOn harmonicKoebe (ball (0 : ℂ) 1) ∧
      Set.InjOn harmonicKoebe (ball (0 : ℂ) 1) ∧
      ¬ Complex.IsStableHarmonicUnivalent harmonicKoebe ∧
      ∀ (m k : ℕ) (hm : 1 ≤ m), 1 ≤ k → ∀ {a : ℕ → ℝ}
        (ha : ∀ i ∈ Finset.Icc 1 k, 0 ≤ a i),
        ¬ (∀ (f h g : ℂ → ℂ),
          Complex.IsNormalizedHarmonic f →
          Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) →
          Set.InjOn f (ball (0 : ℂ) 1) →
          AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
          AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) →
          g 0 = 0 →
          Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) →
          ∀ (ωm : ℂ → ℂ), Complex.IsSchwarzMapOfOrder m ωm →
          ∀ z : ℂ, ‖z‖ ≤ bohrRadius5_1 m k a hm ha →
            bohrMajorantPair h g ‖ωm z‖ + areaPoly k a (radialDerivAreaRatio f ‖z‖) ≤
              boundaryDist f) := by
  refine ⟨harmonicKoebe_isNormalizedHarmonic, harmonicKoebe_isSensePreservingOn,
    harmonicKoebe_injOn, harmonicKoebe_not_isStableHarmonicUnivalent, ?_⟩
  intro m k hm hk a ha hclaim
  have hw := erratum_thm5_1_sh0_false hm hk ha
  have hle := hclaim harmonicKoebe harmonicKoebeH harmonicKoebeG
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1
    (fun w ↦ w ^ m) hw.2.2.2.2.2.2.2.2.1 (bohrRadius5_1 m k a hm ha : ℂ)
    hw.2.2.2.2.2.2.2.2.2.1
  linarith [hw.2.2.2.2.2.2.2.2.2.2]

/-- Divergence of the infinite series $P_k(t) = \sum_{i=1}^\infty a_i t^i$ written literally in
Theorem 5.1 (`Majumder.tex:1087`):
(a) at `r = 1 / 2` and `a = fun _ ↦ 1`, `1 < radialDerivAreaRatio Complex.koebeFun (1 / 2)` so the
series diverges;
(b) even at the exact Bohr radius `r₀ = bohrRadius5_1 1 1 a₀ ...` for the nonnegative sequence
`a₀ i = if i ≤ 1 then 1 else 200 ^ i`, we have `bohrEq5_1 1 1 a₀ (1 / 12) < 0`, `1 / 12 < r₀`,
and `1 < 200 * radialDerivAreaRatio Complex.koebeFun r₀`,
so the infinite series diverges at `r₀`. -/
theorem erratum_thm5_1_infinite_series_diverges :
    let a₁ : ℕ → ℝ := fun _ ↦ 1
    (∀ i : ℕ, 0 ≤ a₁ i) ∧
      1 < radialDerivAreaRatio Complex.koebeFun (1 / 2) ∧
      ¬ Summable (fun i : ℕ ↦
        a₁ (i + 1) * radialDerivAreaRatio Complex.koebeFun (1 / 2) ^ (i + 1)) ∧
    let a₀ : ℕ → ℝ := fun i ↦ if i ≤ 1 then 1 else (200 : ℝ) ^ i
    let ha₀ : ∀ i ∈ Finset.Icc 1 1, 0 ≤ a₀ i := fun i hi ↦ by
      have hi1 : i = 1 := by
        have := Finset.mem_Icc.mp hi
        omega
      simp [a₀, hi1]
    let r₀ := bohrRadius5_1 1 1 a₀ le_rfl ha₀
    (∀ i : ℕ, 0 ≤ a₀ i) ∧
      bohrEq5_1 1 1 a₀ (1 / 12) < 0 ∧
      1 / 12 < r₀ ∧
      1 < 200 * radialDerivAreaRatio Complex.koebeFun r₀ ∧
      ¬ Summable
        (fun i : ℕ ↦ a₀ (i + 1) * radialDerivAreaRatio Complex.koebeFun r₀ ^ (i + 1)) := by
  dsimp only
  have ha1_nonneg : ∀ i : ℕ, (0 : ℝ) ≤ (fun _ : ℕ ↦ (1 : ℝ)) i := fun _ ↦ zero_le_one
  have hk_half : 1 < radialDerivAreaRatio Complex.koebeFun (1 / 2) := by
    rw [radialDerivAreaRatio_koebeFun (by norm_num) (by norm_num)]
    norm_num
  have hnot_sum1 :
      ¬ Summable (fun i : ℕ ↦
        (1 : ℝ) * radialDerivAreaRatio Complex.koebeFun (1 / 2) ^ (i + 1)) := by
    intro hs
    obtain ⟨N, hN⟩ :=
      (hs.tendsto_atTop_zero.eventually (Iio_mem_nhds one_pos)).exists_forall_of_atTop
    have hge : 1 ≤ (1 : ℝ) * radialDerivAreaRatio Complex.koebeFun (1 / 2) ^ (N + 1) := by
      rw [one_mul]
      exact one_le_pow₀ hk_half.le
    linarith [hN N le_rfl]
  let a₀ : ℕ → ℝ := fun i ↦ if i ≤ 1 then 1 else (200 : ℝ) ^ i
  have ha0_all : ∀ i : ℕ, 0 ≤ a₀ i := fun i ↦ by
    dsimp [a₀]
    split_ifs <;> positivity
  have ha0_icc : ∀ i ∈ Finset.Icc 1 1, 0 ≤ a₀ i := fun i _ ↦ ha0_all i
  let r₀ := bohrRadius5_1 1 1 a₀ le_rfl ha0_icc
  have heq_lt : bohrEq5_1 1 1 a₀ (1 / 12) < 0 := by
    have hpoly : areaPoly 1 a₀
        (((1 / 12 : ℝ) ^ 2 + 26 * (1 / 12 : ℝ) ^ 4 + 66 * (1 / 12 : ℝ) ^ 6 +
            26 * (1 / 12 : ℝ) ^ 8 + (1 / 12 : ℝ) ^ 10) /
          (1 - (1 / 12 : ℝ) ^ 2) ^ 6) =
        ((1 / 12 : ℝ) ^ 2 + 26 * (1 / 12 : ℝ) ^ 4 + 66 * (1 / 12 : ℝ) ^ 6 +
            26 * (1 / 12 : ℝ) ^ 8 + (1 / 12 : ℝ) ^ 10) /
          (1 - (1 / 12 : ℝ) ^ 2) ^ 6 := by
      simp [areaPoly_apply, a₀]
    rw [bohrEq5_1_apply, pow_one, hpoly]
    norm_num
  have hr₀_mem := bohrRadius5_1_mem_Ioo le_rfl ha0_icc
  have hr₀_gt : 1 / 12 < r₀ := by
    by_contra hle
    push Not at hle
    have hmono := bohrEq5_1_strictMonoOn (m := 1) (k := 1) le_rfl ha0_icc
    have h0 := bohrRadius5_1_eval_eq_zero le_rfl ha0_icc
    have hle_eq : bohrEq5_1 1 1 a₀ r₀ ≤ bohrEq5_1 1 1 a₀ (1 / 12) :=
      hmono.monotoneOn ⟨hr₀_mem.1.le, hr₀_mem.2⟩ ⟨by norm_num, by norm_num⟩ hle
    linarith
  have h200 : 1 < 200 * radialDerivAreaRatio Complex.koebeFun r₀ := by
    rw [radialDerivAreaRatio_koebeFun hr₀_mem.1.le hr₀_mem.2]
    have hr0 : 0 ≤ r₀ := hr₀_mem.1.le
    have hsq_gt : (1 / 144 : ℝ) < r₀ ^ 2 := by nlinarith
    have hnum : (1 / 144 : ℝ) <
        r₀ ^ 2 + 26 * r₀ ^ 4 + 66 * r₀ ^ 6 + 26 * r₀ ^ 8 + r₀ ^ 10 := by
      have hpos : 0 ≤ 26 * r₀ ^ 4 + 66 * r₀ ^ 6 + 26 * r₀ ^ 8 + r₀ ^ 10 := by positivity
      linarith
    have hden_pos : 0 < (1 - r₀ ^ 2) ^ 6 := by
      have : 0 < 1 - r₀ ^ 2 := by nlinarith [hr₀_mem.1, hr₀_mem.2]
      positivity
    have hden_le : (1 - r₀ ^ 2) ^ 6 ≤ 1 := by
      have h1 : 0 ≤ 1 - r₀ ^ 2 := by nlinarith [hr₀_mem.1, hr₀_mem.2]
      have h2 : 1 - r₀ ^ 2 ≤ 1 := by nlinarith
      exact pow_le_one₀ h1 h2
    have hrat : (1 / 144 : ℝ) <
        (r₀ ^ 2 + 26 * r₀ ^ 4 + 66 * r₀ ^ 6 + 26 * r₀ ^ 8 + r₀ ^ 10) / (1 - r₀ ^ 2) ^ 6 :=
      calc
        (1 / 144 : ℝ) < r₀ ^ 2 + 26 * r₀ ^ 4 + 66 * r₀ ^ 6 + 26 * r₀ ^ 8 + r₀ ^ 10 := hnum
        _ = (r₀ ^ 2 + 26 * r₀ ^ 4 + 66 * r₀ ^ 6 + 26 * r₀ ^ 8 + r₀ ^ 10) / 1 := (div_one _).symm
        _ ≤ (r₀ ^ 2 + 26 * r₀ ^ 4 + 66 * r₀ ^ 6 + 26 * r₀ ^ 8 + r₀ ^ 10) / (1 - r₀ ^ 2) ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    linarith
  have hnot_sum2 :
      ¬ Summable (fun i : ℕ ↦ a₀ (i + 1) * radialDerivAreaRatio Complex.koebeFun r₀ ^ (i + 1)) := by
    intro hs
    obtain ⟨N, hN⟩ :=
      (hs.tendsto_atTop_zero.eventually (Iio_mem_nhds one_pos)).exists_forall_of_atTop
    let M : ℕ := max N 1
    have hM_ge_N : N ≤ M := le_max_left N 1
    have haM : a₀ (M + 1) = (200 : ℝ) ^ (M + 1) := by
      dsimp [a₀]
      split_ifs with h
      · omega
      · rfl
    have hterm : a₀ (M + 1) * radialDerivAreaRatio Complex.koebeFun r₀ ^ (M + 1) =
        (200 * radialDerivAreaRatio Complex.koebeFun r₀) ^ (M + 1) := by
      rw [haM, mul_pow]
    have hge : 1 ≤ a₀ (M + 1) * radialDerivAreaRatio Complex.koebeFun r₀ ^ (M + 1) := by
      rw [hterm]
      exact one_le_pow₀ h200.le
    linarith [hN M hM_ge_N]
  exact ⟨ha1_nonneg, hk_half, hnot_sum1, ha0_all, heq_lt, hr₀_gt, h200, hnot_sum2⟩

end Section5Refutations

end Papers.arxiv_2511_11064
