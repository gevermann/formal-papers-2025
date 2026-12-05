module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Bohr
   inequality and Bohr-Rogosinski inequality for $K$-Quasiconformal harmonic mappings",
   arXiv:2508.00012, https://arxiv.org/abs/2508.00012. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00012.Defs
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Janowski, Order-$\alpha$, and Classical Ma–Minda Kernels and Extremals

Formalizes the Section 3 Ma–Minda kernel specializations (`janowskiPhi`, `orderAlphaPhi`, and
`cayleyCaratheodoryKernel`), their closed-form convex and starlike extremal mappings
(`janowskiConvexExtremal`, `janowskiStarlikeExtremal`), negative real-axis boundary limits
(`negOneExtremalLimit`), repaired Taylor coefficient formulas (`taylorCoeffZero`), Bohr majorant
tail identities (`bohrTailSum`), and the geometric–Ma–Minda equivalences for `IsConvexAnalytic`
and `IsStarlikeUnivalent` (`IsStarlikeOfOrder`).

All results are verified under standard Lean axioms inside `namespace Papers.arxiv_2508_00012`.
-/

public section

open Complex Filter Metric Set Topology
open PaperLib.Complex (IsStarlikeUnivalent)

namespace Papers.arxiv_2508_00012

/-! ### Private analytic and algebraic helpers -/

private lemma ofReal_mem_ball {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact hx

private lemma one_add_ofReal_mul_re_pos {c : ℝ} (hc : |c| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (1 + (c : ℂ) * z).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hcz : |c * z.re| ≤ ‖z‖ := by
    rw [abs_mul]
    calc |c| * |z.re| ≤ 1 * |z.re| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ = |z.re| := one_mul _
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hge : -(‖z‖) ≤ c * z.re := (abs_le.mp hcz).1
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  linarith

private lemma one_add_ofReal_mul_mem_slitPlane {c : ℝ} (hc : |c| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + (c : ℂ) * z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_ofReal_mul_re_pos hc hz))

private lemma one_add_ofReal_mul_ne_zero {c : ℝ} (hc : |c| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + (c : ℂ) * z ≠ 0 :=
  Complex.slitPlane_ne_zero (one_add_ofReal_mul_mem_slitPlane hc hz)

private lemma taylorCoeffZero_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1))
    (n : ℕ) : taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  have hev : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂ :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq]

private lemma taylorCoeffZero_succ_of_hasSum_shift {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ (n + 1)) (f z))
    (n : ℕ) : taylorCoeffZero f (n + 1) = c n := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | m + 1 => c m
  have ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z) := fun z hz ↦
    (hasSum_nat_add_iff' (f := fun k : ℕ ↦ a k * z ^ k) 1).mp (by simpa [a] using hsum z hz)
  simpa [a] using taylorCoeffZero_eq_of_hasSum_on_ball ha (n + 1)

private lemma negOneExtremalLimit_congr {g₁ g₂ : ℂ → ℂ}
    (heq : Set.EqOn g₁ g₂ (Metric.ball 0 1)) :
    negOneExtremalLimit g₁ = negOneExtremalLimit g₂ := by
  simp only [negOneExtremalLimit_def]
  have hmap : Filter.map (fun r : ℝ ↦ -(g₁ (-(r : ℝ))).re) (𝓝[<] (1 : ℝ)) =
      Filter.map (fun r : ℝ ↦ -(g₂ (-(r : ℝ))).re) (𝓝[<] (1 : ℝ)) := by
    refine Filter.map_congr (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ?_)
    have hmem : ((-r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      ofReal_mem_ball ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [Complex.ofReal_neg] at hmem
    dsimp only
    rw [heq hmem]
  exact congrArg Filter.lim hmap

private lemma bohrTailSum_congr_of_eqOn {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (N : ℕ) (r : ℝ) :
    bohrTailSum f₁ N r = bohrTailSum f₂ N r := by
  simp only [bohrTailSum_apply]
  exact tsum_congr fun n ↦ by rw [taylorCoeffZero_eqOn_ball heq (n + N)]

private lemma bohrTailSum_one_eq_re_of_taylorCoeffZero_nonneg {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    (him : ∀ n : ℕ, 1 ≤ n → (taylorCoeffZero f n).im = 0)
    (hre : ∀ n : ℕ, 1 ≤ n → 0 ≤ (taylorCoeffZero f n).re)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bohrTailSum f 1 r = (f r).re := by
  have hfull := hasSum_taylorCoeffZero_mul_pow hf (ofReal_mem_ball ⟨by linarith, hr1⟩)
  have hshift : HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * (r : ℂ) ^ (n + 1)) (f r) := by
    have h1 :=
      (hasSum_nat_add_iff' (f := fun n : ℕ ↦ taylorCoeffZero f n * (r : ℂ) ^ n) 1).mpr hfull
    simpa [Finset.sum_range_one, taylorCoeffZero_zero, hf0] using h1
  have hnorm_sum : HasSum (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) (f r).re := by
    refine (Complex.reCLM.hasSum hshift).congr_fun fun n ↦ ?_
    have hc_eq : taylorCoeffZero f (n + 1) = ((taylorCoeffZero f (n + 1)).re : ℂ) :=
      Complex.ext rfl (him (n + 1) (Nat.succ_pos n))
    rw [hc_eq, Complex.norm_real, Real.norm_of_nonneg (hre (n + 1) (Nat.succ_pos n)),
      Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [bohrTailSum_apply, hnorm_sum.tsum_eq]

/-! ### Section 3.1: Janowski and Order-$\alpha$ Ma–Minda Kernels -/

section Kernels

/-- The Janowski Carathéodory kernel $\phi_{A,B}(z) = \frac{1 + A z}{1 + B z}$ for real
parameters $A, B$. -/
noncomputable def janowskiPhi (A B : ℝ) (z : ℂ) : ℂ :=
  (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z)

/-- Definitional formula for `janowskiPhi`. -/
theorem janowskiPhi_def (A B : ℝ) :
    janowskiPhi A B = fun z ↦ (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z) := by rfl

/-- Pointwise evaluation formula for `janowskiPhi`. -/
@[simp]
theorem janowskiPhi_apply (A B : ℝ) (z : ℂ) :
    janowskiPhi A B z = (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z) := by rfl

/-- Normalization at the origin: `janowskiPhi A B 0 = 1`. -/
theorem janowskiPhi_zero (A B : ℝ) : janowskiPhi A B 0 = 1 := by simp

/-- Derivative at the origin: `deriv (janowskiPhi A B) 0 = (A : ℂ) - B`. -/
theorem deriv_janowskiPhi_zero (A B : ℝ) : deriv (janowskiPhi A B) 0 = (A : ℂ) - B := by
  have hnum : HasDerivAt (fun z : ℂ ↦ 1 + (A : ℂ) * z) (A : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (A : ℂ)).const_add 1
  have hden : HasDerivAt (fun z : ℂ ↦ 1 + (B : ℂ) * z) (B : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (B : ℂ)).const_add 1
  simpa [janowskiPhi_def] using (hnum.fun_div hden (by norm_num : 1 + (B : ℂ) * 0 ≠ 0)).deriv

/-- Holomorphicity of `janowskiPhi A B` on `Metric.ball (0 : ℂ) 1` when `|B| ≤ 1`. -/
theorem differentiableOn_janowskiPhi {A B : ℝ} (hB : |B| ≤ 1) :
    DifferentiableOn ℂ (janowskiPhi A B) (Metric.ball 0 1) := by
  rw [janowskiPhi_def]
  exact ((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id)).div
    ((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id))
    (fun _ hz ↦ one_add_ofReal_mul_ne_zero hB hz)

private lemma norm_one_sub_sq (w : ℂ) : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, zero_sub]
  ring

private lemma inv_one_add_mul_image_ball_eq {B : ℝ} (hB0 : B ≠ 0) (hB1 : |B| ≤ 1) :
    (fun z : ℂ ↦ (1 + (B : ℂ) * z)⁻¹) '' Metric.ball 0 1 =
      {w : ℂ | (1 - B ^ 2) * ‖w‖ ^ 2 - 2 * w.re + 1 < 0} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hne : 1 + (B : ℂ) * z ≠ 0 := one_add_ofReal_mul_ne_zero hB1 hz
    set u : ℂ := (1 + (B : ℂ) * z)⁻¹
    have hu0 : u ≠ 0 := inv_ne_zero hne
    have h1u : 1 - u = (B : ℂ) * z * u := by dsimp only [u]; field_simp [hne]; ring
    have hnorm_sq : ‖1 - u‖ ^ 2 < B ^ 2 * ‖u‖ ^ 2 := by
      have hz1 : ‖z‖ ^ 2 < 1 := by
        simpa [sq_lt_one_iff_abs_lt_one] using mem_ball_zero_iff.mp hz
      rw [h1u, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      nlinarith [mul_pos (sq_pos_of_ne_zero hB0) (sq_pos_of_pos (norm_pos_iff.mpr hu0))]
    calc (1 - B ^ 2) * ‖u‖ ^ 2 - 2 * u.re + 1
        = ‖1 - u‖ ^ 2 - B ^ 2 * ‖u‖ ^ 2 := by rw [norm_one_sub_sq u]; ring
      _ < 0 := sub_neg.mpr hnorm_sq
  · intro hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp only [Set.mem_ofPred_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_re, sub_zero, zero_add] at hw
      linarith
    have hnorm_sq : ‖1 - w‖ ^ 2 < B ^ 2 * ‖w‖ ^ 2 := by
      have h1 : (1 - B ^ 2) * ‖w‖ ^ 2 - 2 * w.re + 1 < 0 := hw
      linarith [norm_one_sub_sq w]
    refine ⟨(w⁻¹ - 1) / (B : ℂ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
        show w⁻¹ - 1 = (1 - w) / w by field_simp [hw0], norm_div, div_div, mul_comm ‖w‖ |B|]
      have hden_pos : 0 < |B| * ‖w‖ := mul_pos (abs_pos.mpr hB0) (norm_pos_iff.mpr hw0)
      rw [div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le, mul_pow, sq_abs]
      exact hnorm_sq
    · have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB0
      dsimp only
      rw [mul_div_cancel₀ _ hBc, add_sub_cancel, inv_inv]

private lemma convex_inv_one_add_mul_ball {B : ℝ} (hB0 : B ≠ 0) (hB1 : |B| ≤ 1) :
    Convex ℝ ((fun z : ℂ ↦ (1 + (B : ℂ) * z)⁻¹) '' Metric.ball 0 1) := by
  rw [inv_one_add_mul_image_ball_eq hB0 hB1]
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  have hw₁' : (1 - B ^ 2) * ‖w₁‖ ^ 2 - 2 * w₁.re + 1 < 0 := hw₁
  have hw₂' : (1 - B ^ 2) * ‖w₂‖ ^ 2 - 2 * w₂.re + 1 < 0 := hw₂
  have hc_nn : 0 ≤ 1 - B ^ 2 := sub_nonneg.mpr (by nlinarith [abs_le.mp hB1])
  have hnorm_conv : ‖a • w₁ + b • w₂‖ ^ 2 ≤ a * ‖w₁‖ ^ 2 + b * ‖w₂‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_im, mul_im, add_zero]
    have hdiff : a * (w₁.re * w₁.re + w₁.im * w₁.im) + b * (w₂.re * w₂.re + w₂.im * w₂.im) -
        ((a * w₁.re + b * w₂.re) * (a * w₁.re + b * w₂.re) +
          (a * w₁.im + b * w₂.im) * (a * w₁.im + b * w₂.im)) =
        a * b * ((w₁.re - w₂.re) ^ 2 + (w₁.im - w₂.im) ^ 2) :=
      calc a * (w₁.re * w₁.re + w₁.im * w₁.im) + b * (w₂.re * w₂.re + w₂.im * w₂.im) -
            ((a * w₁.re + b * w₂.re) * (a * w₁.re + b * w₂.re) +
              (a * w₁.im + b * w₂.im) * (a * w₁.im + b * w₂.im))
          = (a + b) * (a * (w₁.re * w₁.re + w₁.im * w₁.im) +
              b * (w₂.re * w₂.re + w₂.im * w₂.im)) -
              ((a * w₁.re + b * w₂.re) * (a * w₁.re + b * w₂.re) +
                (a * w₁.im + b * w₂.im) * (a * w₁.im + b * w₂.im)) := by rw [hab, one_mul]
        _ = a * b * ((w₁.re - w₂.re) ^ 2 + (w₁.im - w₂.im) ^ 2) := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (w₁.re - w₂.re))
      (sq_nonneg (w₁.im - w₂.im)))]
  have hre_conv : (a • w₁ + b • w₂).re = a * w₁.re + b * w₂.re := by simp [Complex.real_smul]
  have hcomb : a * ((1 - B ^ 2) * ‖w₁‖ ^ 2 - 2 * w₁.re + 1) +
      b * ((1 - B ^ 2) * ‖w₂‖ ^ 2 - 2 * w₂.re + 1) < 0 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1; linarith
      · exact add_neg (mul_neg_of_pos_of_neg ha_pos hw₁') (mul_neg_of_pos_of_neg hb_pos hw₂')
  have h1 := mul_le_mul_of_nonneg_left hnorm_conv hc_nn
  change (1 - B ^ 2) * ‖a • w₁ + b • w₂‖ ^ 2 - 2 * (a • w₁ + b • w₂).re + 1 < 0
  linarith

private lemma convex_image_janowskiPhi {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    Convex ℝ (janowskiPhi A B '' Metric.ball 0 1) := by
  have hB1 : |B| ≤ 1 := abs_le.mpr ⟨hB, by linarith⟩
  by_cases hB0 : B = 0
  · subst hB0
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    refine ⟨a • z₁ + b • z₂, convex_ball (0 : ℂ) 1 hz₁ hz₂ ha hb hab, ?_⟩
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [janowskiPhi_apply, ofReal_zero, zero_mul, add_zero, div_one, Complex.real_smul]
    calc 1 + (A : ℂ) * ((a : ℂ) * z₁ + (b : ℂ) * z₂)
        = ((a : ℂ) + (b : ℂ)) + (A : ℂ) * ((a : ℂ) * z₁ + (b : ℂ) * z₂) := by rw [habc]
      _ = (a : ℂ) * (1 + (A : ℂ) * z₁) + (b : ℂ) * (1 + (A : ℂ) * z₂) := by ring
  · have hconv := convex_inv_one_add_mul_ball hB0 hB1
    have hsplit : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        janowskiPhi A B z = ((A / B : ℝ) : ℂ) +
          ((1 - A / B : ℝ) : ℂ) * (1 + (B : ℂ) * z)⁻¹ := fun z hz ↦ by
      have hne := one_add_ofReal_mul_ne_zero hB1 hz
      have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB0
      have h1Bz' : 1 + z * (B : ℂ) ≠ 0 := by rw [mul_comm]; exact hne
      rw [janowskiPhi_apply, div_eq_iff hne]
      push_cast; field_simp [hBc, hne, h1Bz']; ring
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    obtain ⟨z, hz, hzeq⟩ := hconv ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ ha hb hab
    refine ⟨z, hz, ?_⟩
    rw [hsplit z₁ hz₁, hsplit z₂ hz₂, hsplit z hz]
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    dsimp only at hzeq
    rw [Complex.real_smul, Complex.real_smul] at hzeq ⊢
    rw [hzeq]
    calc ((A / B : ℝ) : ℂ) + ((1 - A / B : ℝ) : ℂ) *
            ((a : ℂ) * (1 + (B : ℂ) * z₁)⁻¹ + (b : ℂ) * (1 + (B : ℂ) * z₂)⁻¹)
        = ((a : ℂ) + (b : ℂ)) * ((A / B : ℝ) : ℂ) + ((1 - A / B : ℝ) : ℂ) *
            ((a : ℂ) * (1 + (B : ℂ) * z₁)⁻¹ + (b : ℂ) * (1 + (B : ℂ) * z₂)⁻¹) := by
          rw [habc, one_mul]
      _ = (a : ℂ) * (((A / B : ℝ) : ℂ) + ((1 - A / B : ℝ) : ℂ) * (1 + (B : ℂ) * z₁)⁻¹) +
            (b : ℂ) * (((A / B : ℝ) : ℂ) + ((1 - A / B : ℝ) : ℂ) * (1 + (B : ℂ) * z₂)⁻¹) := by
          ring

/-- The Janowski kernel `janowskiPhi A B` is a Ma–Minda function for `-1 ≤ B < A ≤ 1`. -/
theorem isMaMindaFunction_janowskiPhi {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    IsMaMindaFunction (janowskiPhi A B) := by
  have hB1 : |B| ≤ 1 := abs_le.mpr ⟨hB, by linarith⟩
  have hA_ge : -1 ≤ A := by linarith
  rw [isMaMindaFunction_iff]
  refine ⟨differentiableOn_janowskiPhi hB1, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, janowskiPhi_zero A B,
    ?_, ?_, fun z hz ↦ ?_, fun z _ ↦ ?_, ?_⟩
  · have h1 := one_add_ofReal_mul_ne_zero hB1 hz₁
    have h2 := one_add_ofReal_mul_ne_zero hB1 hz₂
    simp only [janowskiPhi_apply] at heq
    rw [div_eq_div_iff h1 h2] at heq
    have hdiff : ((A : ℂ) - B) * (z₁ - z₂) = 0 := by linear_combination heq
    have hAB_ne : (A : ℂ) - B ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hBA.ne')
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hAB_ne)
  · rw [deriv_janowskiPhi_zero]; simp only [sub_re, ofReal_re]; linarith
  · rw [deriv_janowskiPhi_zero]; simp
  · have hne : 1 + (B : ℂ) * z ≠ 0 := one_add_ofReal_mul_ne_zero hB1 hz
    rw [janowskiPhi_apply, Complex.div_re]
    have hnsq_pos : 0 < Complex.normSq (1 + (B : ℂ) * z) := Complex.normSq_pos.mpr hne
    have hnum_eq : (1 + (A : ℂ) * z).re * (1 + (B : ℂ) * z).re +
        (1 + (A : ℂ) * z).im * (1 + (B : ℂ) * z).im =
        1 + (A + B) * z.re + A * B * ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, one_im,
        mul_im, zero_add]
      ring
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz_lo : -(‖z‖) ≤ z.re := (abs_le.mp (Complex.abs_re_le_norm z)).1
    have hz_hi : z.re ≤ ‖z‖ := (abs_le.mp (Complex.abs_re_le_norm z)).2
    have hnum_pos : 0 < 1 + (A + B) * z.re + A * B * ‖z‖ ^ 2 := by
      rcases le_total 0 (A + B) with hAB | hAB
      · have h1 : 0 < 1 - A * ‖z‖ := by nlinarith [norm_nonneg z]
        have h2 : 0 < 1 - B * ‖z‖ := by nlinarith [norm_nonneg z]
        nlinarith [mul_pos h1 h2]
      · have h1 : 0 < 1 + A * ‖z‖ := by nlinarith [norm_nonneg z]
        have h2 : 0 < 1 + B * ‖z‖ := by nlinarith [norm_nonneg z]
        nlinarith [mul_pos h1 h2]
    rw [← add_div, hnum_eq]
    exact div_pos hnum_pos hnsq_pos
  · simp [janowskiPhi_apply]
  · exact (convex_image_janowskiPhi hB hBA hA).starConvex
      ⟨0, mem_ball_self one_pos, janowskiPhi_zero A B⟩

/-- The order-$\alpha$ starlike/convex Ma–Minda kernel
$\phi_\alpha(z) = \frac{1 + (1 - 2\alpha) z}{1 - z}$. -/
noncomputable def orderAlphaPhi (α : ℝ) (z : ℂ) : ℂ :=
  (1 + (1 - 2 * (α : ℂ)) * z) / (1 - z)

/-- Definitional formula for `orderAlphaPhi`. -/
theorem orderAlphaPhi_def (α : ℝ) :
    orderAlphaPhi α = fun z ↦ (1 + (1 - 2 * (α : ℂ)) * z) / (1 - z) := by rfl

/-- Pointwise evaluation formula for `orderAlphaPhi`. -/
@[simp]
theorem orderAlphaPhi_apply (α : ℝ) (z : ℂ) :
    orderAlphaPhi α z = (1 + (1 - 2 * (α : ℂ)) * z) / (1 - z) := by rfl

/-- Normalization at the origin: `orderAlphaPhi α 0 = 1`. -/
theorem orderAlphaPhi_zero (α : ℝ) : orderAlphaPhi α 0 = 1 := by simp

/-- Identification `orderAlphaPhi α = janowskiPhi (1 - 2 * α) (-1)`. -/
theorem orderAlphaPhi_eq_janowskiPhi (α : ℝ) :
    orderAlphaPhi α = janowskiPhi (1 - 2 * α) (-1) := by
  ext z; simp only [orderAlphaPhi_apply, janowskiPhi_apply]; push_cast; ring

/-- The kernel `orderAlphaPhi α` is a Ma–Minda function for `0 ≤ α < 1`. -/
theorem isMaMindaFunction_orderAlphaPhi {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsMaMindaFunction (orderAlphaPhi α) := by
  rw [orderAlphaPhi_eq_janowskiPhi]
  exact isMaMindaFunction_janowskiPhi le_rfl (by linarith) (by linarith)

/-- Identification `cayleyCaratheodoryKernel = orderAlphaPhi 0`. -/
theorem cayleyCaratheodoryKernel_eq_orderAlphaPhi_zero :
    cayleyCaratheodoryKernel = orderAlphaPhi 0 := by
  ext z; simp [cayleyCaratheodoryKernel_apply, orderAlphaPhi_apply]

/-- Identification `cayleyCaratheodoryKernel = janowskiPhi 1 (-1)`. -/
theorem cayleyCaratheodoryKernel_eq_janowskiPhi :
    cayleyCaratheodoryKernel = janowskiPhi 1 (-1) := by
  rw [cayleyCaratheodoryKernel_eq_orderAlphaPhi_zero, orderAlphaPhi_eq_janowskiPhi]; norm_num

end Kernels

/-! ### Section 3.2: Closed-Form Janowski Extremals and `Set.EqOn` -/

section JanowskiExtremals

/-- Closed-form Janowski convex extremal $k_{A,B}(z)$ from Remark L605–607. -/
noncomputable def janowskiConvexExtremal (A B : ℝ) (z : ℂ) : ℂ :=
  if B = 0 then (Complex.exp ((A : ℂ) * z) - 1) / (A : ℂ)
  else if A = 0 then Complex.log (1 + (B : ℂ) * z) / (B : ℂ)
  else ((1 + (B : ℂ) * z) ^ ((A / B : ℝ) : ℂ) - 1) / (A : ℂ)

/-- Definitional formula for `janowskiConvexExtremal`. -/
theorem janowskiConvexExtremal_def (A B : ℝ) :
    janowskiConvexExtremal A B = fun z ↦
      if B = 0 then (Complex.exp ((A : ℂ) * z) - 1) / (A : ℂ)
      else if A = 0 then Complex.log (1 + (B : ℂ) * z) / (B : ℂ)
      else ((1 + (B : ℂ) * z) ^ ((A / B : ℝ) : ℂ) - 1) / (A : ℂ) := by rfl

/-- Pointwise evaluation formula for `janowskiConvexExtremal`. -/
@[simp]
theorem janowskiConvexExtremal_apply (A B : ℝ) (z : ℂ) :
    janowskiConvexExtremal A B z =
      if B = 0 then (Complex.exp ((A : ℂ) * z) - 1) / (A : ℂ)
      else if A = 0 then Complex.log (1 + (B : ℂ) * z) / (B : ℂ)
      else ((1 + (B : ℂ) * z) ^ ((A / B : ℝ) : ℂ) - 1) / (A : ℂ) := by rfl

/-- Normalization at the origin: `janowskiConvexExtremal A B 0 = 0`. -/
theorem janowskiConvexExtremal_zero (A B : ℝ) : janowskiConvexExtremal A B 0 = 0 := by
  by_cases hB0 : B = 0 <;> by_cases hA0 : A = 0 <;> simp [hB0, hA0]

/-- Closed-form Janowski starlike extremal $h_{A,B}(z)$ from Remark L733–735. -/
noncomputable def janowskiStarlikeExtremal (A B : ℝ) (z : ℂ) : ℂ :=
  if B = 0 then z * Complex.exp ((A : ℂ) * z)
  else z * (1 + (B : ℂ) * z) ^ (((A - B) / B : ℝ) : ℂ)

/-- Definitional formula for `janowskiStarlikeExtremal`. -/
theorem janowskiStarlikeExtremal_def (A B : ℝ) :
    janowskiStarlikeExtremal A B = fun z ↦
      if B = 0 then z * Complex.exp ((A : ℂ) * z)
      else z * (1 + (B : ℂ) * z) ^ (((A - B) / B : ℝ) : ℂ) := by rfl

/-- Pointwise evaluation formula for `janowskiStarlikeExtremal`. -/
@[simp]
theorem janowskiStarlikeExtremal_apply (A B : ℝ) (z : ℂ) :
    janowskiStarlikeExtremal A B z =
      if B = 0 then z * Complex.exp ((A : ℂ) * z)
      else z * (1 + (B : ℂ) * z) ^ (((A - B) / B : ℝ) : ℂ) := by rfl

/-- Normalization at the origin: `janowskiStarlikeExtremal A B 0 = 0`. -/
theorem janowskiStarlikeExtremal_zero (A B : ℝ) : janowskiStarlikeExtremal A B 0 = 0 := by simp

private noncomputable def janowskiCore (A B : ℝ) (z : ℂ) : ℂ :=
  if B = 0 then Complex.exp ((A : ℂ) * z)
  else (1 + (B : ℂ) * z) ^ (((A - B) / B : ℝ) : ℂ)

private lemma janowskiCore_zero (A B : ℝ) : janowskiCore A B 0 = 1 := by
  by_cases hB0 : B = 0 <;> simp [janowskiCore, hB0]

private lemma janowskiCore_ne_zero {A B : ℝ} (hB1 : |B| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : janowskiCore A B z ≠ 0 := by
  by_cases hB0 : B = 0
  · simp [janowskiCore, hB0, Complex.exp_ne_zero]
  · simp only [janowskiCore, hB0, ↓reduceIte]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (one_add_ofReal_mul_ne_zero hB1 hz))

private lemma hasDerivAt_janowskiCore {A B : ℝ} (hB1 : |B| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (janowskiCore A B)
      (((A : ℂ) - B) / (1 + (B : ℂ) * z) * janowskiCore A B z) z := by
  by_cases hB0 : B = 0
  · have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp ((A : ℂ) * w))
        ((A : ℂ) * Complex.exp ((A : ℂ) * z)) z := by
      have hid : HasDerivAt (fun w : ℂ ↦ (A : ℂ) * w) (A : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (A : ℂ)
      simpa [mul_comm] using hid.cexp
    refine (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [janowskiCore, hB0])).congr_deriv
      (by simp [janowskiCore, hB0])
  · have hlin : HasDerivAt (fun w : ℂ ↦ 1 + (B : ℂ) * w) (B : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (B : ℂ)).const_add 1
    have hpow := hlin.cpow_const (one_add_ofReal_mul_mem_slitPlane hB1 hz)
      (c := (((A - B) / B : ℝ) : ℂ))
    refine (hpow.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp [janowskiCore, hB0])).congr_deriv ?_
    have h1Bz : 1 + (B : ℂ) * z ≠ 0 := one_add_ofReal_mul_ne_zero hB1 hz
    have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB0
    rw [show (((A - B) / B : ℝ) : ℂ) - 1 = (((A - B) / B : ℝ) : ℂ) - (1 : ℂ) from rfl,
      Complex.cpow_sub _ _ h1Bz, Complex.cpow_one]
    simp only [janowskiCore, hB0, ↓reduceIte, ofReal_div, ofReal_sub]
    field_simp [hBc, h1Bz]

/-- Identification of `maMindaStarlikeExtremal (janowskiPhi A B)` with
`janowskiStarlikeExtremal A B` on `Metric.ball (0 : ℂ) 1` for `-1 ≤ B < A ≤ 1`. -/
theorem eqOn_maMindaStarlikeExtremal_janowskiStarlikeExtremal {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    Set.EqOn (maMindaStarlikeExtremal (janowskiPhi A B)) (janowskiStarlikeExtremal A B)
      (Metric.ball 0 1) := by
  have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
  have hB1 : |B| ≤ 1 := abs_le.mpr ⟨hB, by linarith⟩
  have hmul : ∀ w : ℂ, janowskiStarlikeExtremal A B w = w * janowskiCore A B w := fun w ↦ by
    by_cases hB0 : B = 0 <;> simp [janowskiStarlikeExtremal_apply, janowskiCore, hB0]
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (janowskiStarlikeExtremal A B)
        (janowskiCore A B z * janowskiPhi A B z) z := fun z hz ↦ by
    have hp := (hasDerivAt_id' z).fun_mul (hasDerivAt_janowskiCore (A := A) hB1 hz)
    refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ hmul w)).congr_deriv ?_
    have hne := one_add_ofReal_mul_ne_zero hB1 hz
    have h1Bz' : 1 + z * (B : ℂ) ≠ 0 := by rw [mul_comm]; exact hne
    rw [janowskiPhi_apply]; field_simp [hne, h1Bz']; ring
  have hnorm : IsNormalizedAnalytic (janowskiStarlikeExtremal A B) :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt,
        janowskiStarlikeExtremal_zero A B,
        by simpa [janowskiCore_zero, janowskiPhi_zero] using
          (hd 0 (mem_ball_self one_pos)).deriv⟩
  have hds : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope (janowskiStarlikeExtremal A B) 0 z = janowskiCore A B z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hnorm.deriv_zero, janowskiCore_zero]
    · rw [hnorm.dslope_eq_div hz0, hmul z, mul_div_cancel_left₀ _ hz0]
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (janowskiStarlikeExtremal A B) 0 z ≠ 0 :=
    fun z hz ↦ by rw [hds z hz]; exact janowskiCore_ne_zero hB1 hz
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized (janowskiStarlikeExtremal A B) z = janowskiPhi A B z := fun z hz ↦ by
    rw [hnorm.logDerivNormalized_eq_deriv_div_dslope hz (hne z hz), (hd z hz).deriv, hds z hz,
      mul_div_cancel_left₀ _ (janowskiCore_ne_zero hB1 hz)]
  exact (hΦ.eqOn_maMindaStarlikeExtremal_of_logDerivNormalized_eq hnorm hne hlog).symm

/-- Identification of `maMindaConvexExtremal (janowskiPhi A B)` with `janowskiConvexExtremal A B` on
`Metric.ball (0 : ℂ) 1` for `-1 ≤ B < A ≤ 1`. -/
theorem eqOn_maMindaConvexExtremal_janowskiConvexExtremal {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    Set.EqOn (maMindaConvexExtremal (janowskiPhi A B)) (janowskiConvexExtremal A B)
      (Metric.ball 0 1) := by
  have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
  have hB1 : |B| ≤ 1 := abs_le.mpr ⟨hB, by linarith⟩
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (janowskiConvexExtremal A B) (janowskiCore A B z) z := fun z hz ↦ by
    by_cases hB0 : B = 0
    · have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hid : HasDerivAt (fun w : ℂ ↦ (A : ℂ) * w) (A : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (A : ℂ)
      refine ((hid.cexp.sub_const 1).div_const (A : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp [janowskiConvexExtremal_apply, hB0]) |>.congr_deriv ?_
      simp only [janowskiCore, hB0, ↓reduceIte]; field_simp [hAc]
    · by_cases hA0 : A = 0
      · have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB0
        have hlin : HasDerivAt (fun w : ℂ ↦ 1 + (B : ℂ) * w) (B : ℂ) z := by
          simpa using ((hasDerivAt_id z).const_mul (B : ℂ)).const_add 1
        refine ((hlin.clog (one_add_ofReal_mul_mem_slitPlane hB1 hz)).div_const
          (B : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
            simp [janowskiConvexExtremal_apply, hB0, hA0]) |>.congr_deriv ?_
        have hce : (((0 - B) / B : ℝ) : ℂ) = -1 := by push_cast; field_simp [hBc]; ring
        simp only [janowskiCore, hB0, hA0, ↓reduceIte, hce, Complex.cpow_neg_one]
        field_simp [hBc]
      · have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA0
        have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB0
        have hlin : HasDerivAt (fun w : ℂ ↦ 1 + (B : ℂ) * w) (B : ℂ) z := by
          simpa using ((hasDerivAt_id z).const_mul (B : ℂ)).const_add 1
        have hpow := ((hlin.cpow_const (one_add_ofReal_mul_mem_slitPlane hB1 hz)
          (c := ((A / B : ℝ) : ℂ))).sub_const 1).div_const (A : ℂ)
        refine (hpow.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
          simp [janowskiConvexExtremal_apply, hB0, hA0])).congr_deriv ?_
        have hexp : ((A / B : ℝ) : ℂ) - 1 = (((A - B) / B : ℝ) : ℂ) := by
          push_cast; field_simp [hBc]
        simp only [janowskiCore, hB0, ↓reduceIte, ← hexp, ofReal_div]; field_simp [hAc, hBc]
  have hk_norm : IsNormalizedAnalytic (janowskiConvexExtremal A B) :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt,
        janowskiConvexExtremal_zero A B,
        by simpa [janowskiCore_zero] using (hd 0 (mem_ball_self one_pos)).deriv⟩
  have hk_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (janowskiConvexExtremal A B) z ≠ 0 :=
    fun z hz ↦ by rw [(hd z hz).deriv]; exact janowskiCore_ne_zero hB1 hz
  have hd_eqOn : Set.EqOn (deriv (janowskiConvexExtremal A B)) (janowskiCore A B)
      (Metric.ball 0 1) := fun z hz ↦ (hd z hz).deriv
  have heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv (janowskiConvexExtremal A B)) z /
        deriv (janowskiConvexExtremal A B) z = janowskiPhi A B z := fun z hz ↦ by
    have hd2 : deriv (deriv (janowskiConvexExtremal A B)) z = deriv (janowskiCore A B) z :=
      (hd_eqOn.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
    rw [hd2, (hasDerivAt_janowskiCore (A := A) hB1 hz).deriv, hd_eqOn hz]
    have hcore := janowskiCore_ne_zero (A := A) hB1 hz
    have h1Bz := one_add_ofReal_mul_ne_zero hB1 hz
    have h1Bz' : 1 + z * (B : ℂ) ≠ 0 := by rw [mul_comm]; exact h1Bz
    rw [janowskiPhi_apply]
    field_simp [hcore, h1Bz, h1Bz']
    ring
  exact (hΦ.eqOn_maMindaConvexExtremal_of_eq hk_norm hk_ne heq).symm

end JanowskiExtremals

/-! ### Section 3.3: Boundary Limits, Repaired Taylor Coefficients, and Bohr Tail Sums -/

section JanowskiBoundaryAndSeries

private lemma tendsto_negOneExtremalLimit_janowskiConvexExtremal {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    Tendsto (fun r : ℝ ↦ -(janowskiConvexExtremal A B (-r)).re) (𝓝[<] (1 : ℝ))
      (𝓝 (if B = 0 then (1 - Real.exp (-A)) / A
        else if A = 0 then -(Real.log (1 - B) / B)
        else (1 - (1 - B) ^ (A / B)) / A)) := by
  have h1B : 0 < 1 - B := by linarith
  by_cases hB0 : B = 0
  · subst hB0; simp only [↓reduceIte]
    have hc : Continuous (fun r : ℝ ↦ (1 - Real.exp (-A * r)) / A) := by fun_prop
    have hlim : Tendsto (fun r : ℝ ↦ (1 - Real.exp (-A * r)) / A) (𝓝 (1 : ℝ))
        (𝓝 ((1 - Real.exp (-A)) / A)) := by simpa using hc.tendsto (1 : ℝ)
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r _ ↦ ?_
    simp only [janowskiConvexExtremal_apply, ↓reduceIte]
    have hre : ((Complex.exp ((A : ℂ) * -(r : ℂ)) - 1) / (A : ℂ)).re =
        (Real.exp (-A * r) - 1) / A := by
      rw [show (A : ℂ) * -(r : ℂ) = ((-A * r : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [hre]; ring
  · have h1Br : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 - B * r := fun r hr ↦ by nlinarith [hr.1, hr.2]
    have h1B_at : 1 - B * (1 : ℝ) ≠ 0 := by simpa using h1B.ne'
    by_cases hA0 : A = 0
    · subst hA0; simp only [hB0, ↓reduceIte]
      have hlog_c : ContinuousAt (fun r : ℝ ↦ Real.log (1 - B * r)) 1 :=
        ContinuousAt.comp (g := Real.log) (f := fun r : ℝ ↦ 1 - B * r)
          (Real.continuousAt_log h1B_at) (by fun_prop)
      have hlim : Tendsto (fun r : ℝ ↦ -(Real.log (1 - B * r) / B)) (𝓝 (1 : ℝ))
          (𝓝 (-(Real.log (1 - B) / B))) := by
        simpa only [mul_one] using (hlog_c.div_const B).tendsto.neg
      refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
      refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ?_
      simp only [janowskiConvexExtremal_apply, hB0, ↓reduceIte]
      have harg : 1 + (B : ℂ) * -(r : ℂ) = ((1 - B * r : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_log (h1Br r hr).le, ← Complex.ofReal_div, Complex.ofReal_re]
    · simp only [hB0, hA0, ↓reduceIte]
      have hc : ContinuousAt (fun r : ℝ ↦ (1 - (1 - B * r) ^ (A / B)) / A) 1 :=
        (continuousAt_const.sub ((by fun_prop : ContinuousAt (fun r : ℝ ↦ 1 - B * r) 1).rpow_const
          (Or.inl h1B_at))).div_const A
      have hlim : Tendsto (fun r : ℝ ↦ (1 - (1 - B * r) ^ (A / B)) / A) (𝓝 (1 : ℝ))
          (𝓝 ((1 - (1 - B) ^ (A / B)) / A)) := by simpa using hc.tendsto
      refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
      refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ?_
      simp only [janowskiConvexExtremal_apply, hB0, hA0, ↓reduceIte]
      have harg : 1 + (B : ℂ) * -(r : ℂ) = ((1 - B * r : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_cpow (h1Br r hr).le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_div, Complex.ofReal_re]
      ring

/-- Exact formula for `negOneExtremalLimit (janowskiConvexExtremal A B)` (`-1 ≤ B < A ≤ 1`). -/
theorem negOneExtremalLimit_janowskiConvexExtremal {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    negOneExtremalLimit (janowskiConvexExtremal A B) =
      if B = 0 then (1 - Real.exp (-A)) / A
      else if A = 0 then -(Real.log (1 - B) / B)
      else (1 - (1 - B) ^ (A / B)) / A := by
  rw [negOneExtremalLimit_def]
  exact (tendsto_negOneExtremalLimit_janowskiConvexExtremal hB hBA hA).limUnder_eq

/-- Exact formula for `negOneExtremalLimit (maMindaConvexExtremal (janowskiPhi A B))`
(`-1 ≤ B < A ≤ 1`). -/
theorem negOneExtremalLimit_maMindaConvexExtremal_janowskiPhi {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    negOneExtremalLimit (maMindaConvexExtremal (janowskiPhi A B)) =
      if B = 0 then (1 - Real.exp (-A)) / A
      else if A = 0 then -(Real.log (1 - B) / B)
      else (1 - (1 - B) ^ (A / B)) / A := by
  rw [negOneExtremalLimit_congr (eqOn_maMindaConvexExtremal_janowskiConvexExtremal hB hBA hA)]
  exact negOneExtremalLimit_janowskiConvexExtremal hB hBA hA

private lemma tendsto_negOneExtremalLimit_janowskiStarlikeExtremal {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    Tendsto (fun r : ℝ ↦ -(janowskiStarlikeExtremal A B (-r)).re) (𝓝[<] (1 : ℝ))
      (𝓝 (if B = 0 then Real.exp (-A) else (1 - B) ^ ((A - B) / B))) := by
  have h1B : 0 < 1 - B := by linarith
  by_cases hB0 : B = 0
  · subst hB0; simp only [↓reduceIte]
    have hc : Continuous (fun r : ℝ ↦ r * Real.exp (-A * r)) := by fun_prop
    have hlim : Tendsto (fun r : ℝ ↦ r * Real.exp (-A * r)) (𝓝 (1 : ℝ))
        (𝓝 (Real.exp (-A))) := by simpa using hc.tendsto (1 : ℝ)
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r _ ↦ ?_
    simp only [janowskiStarlikeExtremal_apply, ↓reduceIte]
    have harg : (A : ℂ) * -(r : ℂ) = ((-A * r : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_neg r, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  · simp only [hB0, ↓reduceIte]
    have h1Br : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 - B * r := fun r hr ↦ by nlinarith [hr.1, hr.2]
    have h1B_at : 1 - B * (1 : ℝ) ≠ 0 := by simpa using h1B.ne'
    have hc : ContinuousAt (fun r : ℝ ↦ r * (1 - B * r) ^ ((A - B) / B)) 1 :=
      continuousAt_id.mul ((by fun_prop : ContinuousAt (fun r : ℝ ↦ 1 - B * r) 1).rpow_const
        (Or.inl h1B_at))
    have hlim : Tendsto (fun r : ℝ ↦ r * (1 - B * r) ^ ((A - B) / B)) (𝓝 (1 : ℝ))
        (𝓝 ((1 - B) ^ ((A - B) / B))) := by simpa using hc.tendsto
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ?_
    simp only [janowskiStarlikeExtremal_apply, hB0, ↓reduceIte]
    have harg : 1 + (B : ℂ) * -(r : ℂ) = ((1 - B * r : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_cpow (h1Br r hr).le, neg_mul, ← Complex.ofReal_mul,
      neg_re, Complex.ofReal_re, neg_neg]

/-- Exact formula for `negOneExtremalLimit (janowskiStarlikeExtremal A B)` (`-1 ≤ B < A ≤ 1`). -/
theorem negOneExtremalLimit_janowskiStarlikeExtremal {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    negOneExtremalLimit (janowskiStarlikeExtremal A B) =
      if B = 0 then Real.exp (-A) else (1 - B) ^ ((A - B) / B) := by
  rw [negOneExtremalLimit_def]
  exact (tendsto_negOneExtremalLimit_janowskiStarlikeExtremal hB hBA hA).limUnder_eq

/-- Exact formula for `negOneExtremalLimit (maMindaStarlikeExtremal (janowskiPhi A B))`
(`-1 ≤ B < A ≤ 1`). -/
theorem negOneExtremalLimit_maMindaStarlikeExtremal_janowskiPhi {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    negOneExtremalLimit (maMindaStarlikeExtremal (janowskiPhi A B)) =
      if B = 0 then Real.exp (-A) else (1 - B) ^ ((A - B) / B) := by
  rw [negOneExtremalLimit_congr (eqOn_maMindaStarlikeExtremal_janowskiStarlikeExtremal hB hBA hA)]
  exact negOneExtremalLimit_janowskiStarlikeExtremal hB hBA hA

private lemma ring_choose_mul_pow_eq_prod {A B : ℝ} (hB0 : B ≠ 0) (m : ℕ) :
    Ring.choose ((A - B) / B) m * B ^ m =
      ∏ i ∈ Finset.range m, (A - ((i : ℝ) + 1) * B) / ((i : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec : Ring.choose ((A - B) / B) (m + 1) =
        Ring.choose ((A - B) / B) m * (((A - B) / B - (m : ℝ)) / ((m : ℝ) + 1)) := by
      have hdesc : (((m + 1).factorial : ℝ) * Ring.choose ((A - B) / B) (m + 1)) =
          ((m.factorial : ℝ) * Ring.choose ((A - B) / B) m) * ((A - B) / B - (m : ℝ)) := by
        rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
          ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
          _root_.descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast]
        simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hdesc
      have hdiv := congrArg (· / ((m.factorial : ℝ) * ((m : ℝ) + 1))) hdesc
      field_simp [hm1, hmf] at hdiv
      field_simp [hB0, hm1]
      linear_combination hdiv
    rw [Finset.prod_range_succ, ← ih, hrec, pow_succ]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hB0, hm1]; ring

/-- Exact Taylor coefficient formula for `janowskiStarlikeExtremal A B` (`n ≥ 1`, `|B| ≤ 1`). -/
theorem taylorCoeffZero_janowskiStarlikeExtremal {A B : ℝ} (hB1 : |B| ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (janowskiStarlikeExtremal A B) n =
      if B = 0 then ((A ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : ℂ)
      else ((∏ m ∈ Finset.range (n - 1),
        (A - ((m : ℝ) + 1) * B) / ((m : ℝ) + 1) : ℝ) : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  by_cases hB0 : B = 0
  · subst hB0; simp only [↓reduceIte]
    have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ ((A ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * z ^ (m + 1))
          (janowskiStarlikeExtremal A 0 z) := fun z _ ↦ by
      have hexp := (NormedSpace.expSeries_div_hasSum_exp ((A : ℂ) * z)).mul_left z
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      simp only [janowskiStarlikeExtremal_apply, ↓reduceIte]
      refine hexp.congr_fun fun m ↦ ?_
      push_cast; rw [mul_pow, pow_succ']; ring
    exact taylorCoeffZero_succ_of_hasSum_shift hsum k
  · simp only [hB0, ↓reduceIte]
    have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ ((∏ i ∈ Finset.range m,
          (A - ((i : ℝ) + 1) * B) / ((i : ℝ) + 1) : ℝ) : ℂ) * z ^ (m + 1))
          (janowskiStarlikeExtremal A B z) := fun z hz ↦ by
      have hw_eb : (B : ℂ) * z ∈ Metric.eball (0 : ℂ) 1 := by
        rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff, norm_mul,
          Complex.norm_real]
        exact (mul_le_of_le_one_left (norm_nonneg z) hB1).trans_lt (mem_ball_zero_iff.mp hz)
      have hb := ((Complex.one_add_cpow_hasFPowerSeriesOnBall_zero
        (a := (((A - B) / B : ℝ) : ℂ))).hasSum hw_eb).mul_left z
      simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
        zero_add] at hb
      simp only [janowskiStarlikeExtremal_apply, hB0, ↓reduceIte]
      refine hb.congr_fun fun m ↦ ?_
      rw [← Complex.ofReal_choose, ← ring_choose_mul_pow_eq_prod hB0 m, mul_pow, pow_succ']
      push_cast; ring
    exact taylorCoeffZero_succ_of_hasSum_shift hsum k

/-- Exact Taylor coefficient formula for `maMindaStarlikeExtremal (janowskiPhi A B)`
(`n ≥ 1`, `-1 ≤ B < A ≤ 1`). -/
theorem taylorCoeffZero_maMindaStarlikeExtremal_janowskiPhi {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (maMindaStarlikeExtremal (janowskiPhi A B)) n =
      if B = 0 then ((A ^ (n - 1) / ((n - 1).factorial : ℝ) : ℝ) : ℂ)
      else ((∏ m ∈ Finset.range (n - 1),
        (A - ((m : ℝ) + 1) * B) / ((m : ℝ) + 1) : ℝ) : ℂ) := by
  have hB1 : |B| ≤ 1 := abs_le.mpr ⟨hB, by linarith⟩
  rw [taylorCoeffZero_eqOn_ball (eqOn_maMindaStarlikeExtremal_janowskiStarlikeExtremal hB hBA hA) n]
  exact taylorCoeffZero_janowskiStarlikeExtremal hB1 hn

private lemma taylorCoeffZero_maMindaStarlikeExtremal_eq_mul_convex {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (n : ℕ) :
    taylorCoeffZero (maMindaStarlikeExtremal Φ) n =
      (n : ℂ) * taylorCoeffZero (maMindaConvexExtremal Φ) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [taylorCoeffZero_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk_diff : DifferentiableOn ℂ (maMindaConvexExtremal Φ) (Metric.ball 0 1) :=
    hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.differentiableOn
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ taylorCoeffZero (deriv (maMindaConvexExtremal Φ)) m * z ^ (m + 1))
        (maMindaStarlikeExtremal Φ z) := fun z hz ↦ by
    have hs := (hasSum_taylorCoeffZero_mul_pow (hk_diff.deriv isOpen_ball) hz).mul_left z
    rw [hΦ.mul_deriv_maMindaConvexExtremal_eq hz] at hs
    exact hs.congr_fun fun m ↦ by rw [pow_succ']; ring
  rw [taylorCoeffZero_succ_of_hasSum_shift hsum k, taylorCoeffZero_def, taylorCoeffZero_def,
    ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hkf]

private lemma prod_Icc_two_eq_prod_range (f : ℝ → ℝ) (k : ℕ) :
    ∏ m ∈ Finset.Icc 2 (k + 1), f ((m : ℝ) - 1) =
      ∏ i ∈ Finset.range k, f ((i : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ k + 2), ih, Finset.prod_range_succ]
    push_cast; ring_nf

private lemma prod_range_natCast_add_one (k : ℕ) :
    ∏ m ∈ Finset.range k, ((m : ℝ) + 1) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring

/-- Repaired exact Taylor coefficient formula for `maMindaConvexExtremal (janowskiPhi A B)`
(`n ≥ 1`, `-1 ≤ B < A ≤ 1`), including the missing `1 / n!` factor and `2 ≤ m ≤ n` range. -/
theorem taylorCoeffZero_maMindaConvexExtremal_janowskiPhi {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (maMindaConvexExtremal (janowskiPhi A B)) n =
      if B = 0 then ((A ^ (n - 1) / (n.factorial : ℝ) : ℝ) : ℂ)
      else if A = 0 then (((-1 : ℝ) ^ (n - 1) * B ^ (n - 1) / (n : ℝ) : ℝ) : ℂ)
      else (((∏ m ∈ Finset.Icc 2 n, (A - ((m : ℝ) - 1) * B)) / (n.factorial : ℝ) : ℝ) : ℂ) := by
  have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : taylorCoeffZero (maMindaConvexExtremal (janowskiPhi A B)) n =
      taylorCoeffZero (maMindaStarlikeExtremal (janowskiPhi A B)) n / (n : ℂ) := by
    rw [taylorCoeffZero_maMindaStarlikeExtremal_eq_mul_convex hΦ n, mul_div_cancel_left₀ _ hn_ne]
  rw [hdiv, taylorCoeffZero_maMindaStarlikeExtremal_janowskiPhi hB hBA hA hn]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  by_cases hB0 : B = 0
  · subst hB0; simp only [↓reduceIte]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Nat.factorial_succ, Nat.cast_mul]
    congr 1; field_simp [Nat.cast_ne_zero.mpr (by omega : k + 1 ≠ 0)]
  · by_cases hA0 : A = 0
    · subst hA0; simp only [hB0, ↓reduceIte]
      have hprod : ∏ m ∈ Finset.range k, (0 - ((m : ℝ) + 1) * B) / ((m : ℝ) + 1) =
          (-1 : ℝ) ^ k * B ^ k := by
        calc ∏ m ∈ Finset.range k, (0 - ((m : ℝ) + 1) * B) / ((m : ℝ) + 1)
            = ∏ _ ∈ Finset.range k, (-B) := Finset.prod_congr rfl fun m _ ↦ by
                have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hm1]; ring
          _ = (-B) ^ k := by rw [Finset.prod_const, Finset.card_range]
          _ = (-1 : ℝ) ^ k * B ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
      rw [hprod, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    · simp only [hB0, hA0, ↓reduceIte]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div]
      congr 1
      rw [Finset.prod_div_distrib, prod_range_natCast_add_one,
        ← prod_Icc_two_eq_prod_range (fun x : ℝ ↦ A - x * B) k,
        Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm (k.factorial : ℝ) ((k + 1 : ℕ) : ℝ)]

/-- Repaired exact Taylor coefficient formula for `janowskiConvexExtremal A B`
(`n ≥ 1`, `-1 ≤ B < A ≤ 1`). -/
theorem taylorCoeffZero_janowskiConvexExtremal {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (janowskiConvexExtremal A B) n =
      if B = 0 then ((A ^ (n - 1) / (n.factorial : ℝ) : ℝ) : ℂ)
      else if A = 0 then (((-1 : ℝ) ^ (n - 1) * B ^ (n - 1) / (n : ℝ) : ℝ) : ℂ)
      else (((∏ m ∈ Finset.Icc 2 n, (A - ((m : ℝ) - 1) * B)) / (n.factorial : ℝ) : ℝ) : ℂ) := by
  rw [← taylorCoeffZero_eqOn_ball (eqOn_maMindaConvexExtremal_janowskiConvexExtremal hB hBA hA) n]
  exact taylorCoeffZero_maMindaConvexExtremal_janowskiPhi hB hBA hA hn

/-- Positivity of Taylor coefficients of `maMindaStarlikeExtremal (janowskiPhi A B)` when
`B ≤ 0`. -/
theorem taylorCoeffZero_maMindaStarlikeExtremal_janowskiPhi_re_pos {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) (hB0 : B ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < (taylorCoeffZero (maMindaStarlikeExtremal (janowskiPhi A B)) n).re := by
  rw [taylorCoeffZero_maMindaStarlikeExtremal_janowskiPhi hB hBA hA hn]
  split_ifs with hBz
  · rw [Complex.ofReal_re]
    exact div_pos (pow_pos (by linarith) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  · rw [Complex.ofReal_re]
    refine Finset.prod_pos fun m _ ↦ div_pos ?_ (by positivity)
    nlinarith

/-- Positivity of Taylor coefficients of `maMindaConvexExtremal (janowskiPhi A B)` when `B ≤ 0`. -/
theorem taylorCoeffZero_maMindaConvexExtremal_janowskiPhi_re_pos {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) (hB0 : B ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < (taylorCoeffZero (maMindaConvexExtremal (janowskiPhi A B)) n).re := by
  have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
  have hpos := taylorCoeffZero_maMindaStarlikeExtremal_janowskiPhi_re_pos hB hBA hA hB0 hn
  rw [taylorCoeffZero_maMindaStarlikeExtremal_eq_mul_convex hΦ n, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul] at hpos
  exact (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hn)).mp hpos

/-- Explicit `bohrTailSum` formula for `maMindaConvexExtremal (janowskiPhi A B)` (`0 ≤ r < 1`). -/
theorem bohrTailSum_maMindaConvexExtremal_janowskiPhi {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (maMindaConvexExtremal (janowskiPhi A B)) 1 r =
      if B = 0 then (Real.exp (A * r) - 1) / A
      else if A = 0 then Real.log (1 + B * r) / B
      else r + ∑' n : ℕ,
        ((∏ m ∈ Finset.Icc 2 (n + 2), |A - ((m : ℝ) - 1) * B|) / ((n + 2).factorial : ℝ)) *
          r ^ (n + 2) := by
  by_cases hB0 : B = 0
  · subst hB0; simp only [↓reduceIte]
    have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
    have hk_diff := hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.differentiableOn
    rw [bohrTailSum_one_eq_re_of_taylorCoeffZero_nonneg hk_diff (maMindaConvexExtremal_zero _)
      (fun n _ ↦ hΦ.taylorCoeffZero_maMindaConvexExtremal_im_eq_zero n)
      (fun n hn ↦ (taylorCoeffZero_maMindaConvexExtremal_janowskiPhi_re_pos
        hB hBA hA le_rfl hn).le) hr.1 hr.2]
    rw [eqOn_maMindaConvexExtremal_janowskiConvexExtremal hB hBA hA
      (ofReal_mem_ball ⟨by linarith [hr.1], hr.2⟩)]
    simp only [janowskiConvexExtremal_apply, ↓reduceIte]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.ofReal_re]
  · by_cases hA0 : A = 0
    · subst hA0; simp only [hB0, ↓reduceIte]
      have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
      have hk_diff := hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.differentiableOn
      rw [bohrTailSum_one_eq_re_of_taylorCoeffZero_nonneg hk_diff (maMindaConvexExtremal_zero _)
        (fun n _ ↦ hΦ.taylorCoeffZero_maMindaConvexExtremal_im_eq_zero n)
        (fun n hn ↦ (taylorCoeffZero_maMindaConvexExtremal_janowskiPhi_re_pos
          hB hBA hA hBA.le hn).le) hr.1 hr.2]
      rw [eqOn_maMindaConvexExtremal_janowskiConvexExtremal hB hBA hA
        (ofReal_mem_ball ⟨by linarith [hr.1], hr.2⟩)]
      simp only [janowskiConvexExtremal_apply, hB0, ↓reduceIte]
      have harg : 0 ≤ 1 + B * r := by nlinarith [hr.1, hr.2]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_log harg, ← Complex.ofReal_div, Complex.ofReal_re]
    · simp only [hB0, hA0, ↓reduceIte]
      have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
      have hk_diff := hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.differentiableOn
      rw [bohrTailSum_apply, (summable_bohrTailSum_of_ball hk_diff 1 hr.1 hr.2).tsum_eq_zero_add]
      have hterm0 : ‖taylorCoeffZero (maMindaConvexExtremal (janowskiPhi A B)) (0 + 1)‖ *
          r ^ (0 + 1) = r := by
        simp [taylorCoeffZero_one,
          hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.deriv_zero]
      rw [hterm0]; congr 1
      refine tsum_congr fun n ↦ ?_
      rw [taylorCoeffZero_maMindaConvexExtremal_janowskiPhi hB hBA hA (by omega)]
      simp only [hB0, hA0, ↓reduceIte, Nat.add_assoc, Complex.norm_real, Real.norm_eq_abs,
        abs_div, Nat.abs_cast, Finset.abs_prod]

/-- Series expansion of `bohrTailSum (maMindaConvexExtremal (janowskiPhi 0 B)) 1 r`
(`-1 ≤ B < 0`, `0 ≤ r < 1`), matching the `A = 0` case in Remark L612. -/
theorem bohrTailSum_maMindaConvexExtremal_janowskiPhi_zero_eq_tsum {B : ℝ}
    (hB : -1 ≤ B) (hB0 : B < 0) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (maMindaConvexExtremal (janowskiPhi 0 B)) 1 r =
      r + ∑' n : ℕ, (|B| ^ (n + 1) / ((n : ℝ) + 2)) * r ^ (n + 2) := by
  have hΦ := isMaMindaFunction_janowskiPhi hB hB0 (by norm_num)
  have hk_diff := hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.differentiableOn
  rw [bohrTailSum_apply, (summable_bohrTailSum_of_ball hk_diff 1 hr.1 hr.2).tsum_eq_zero_add]
  have hterm0 : ‖taylorCoeffZero (maMindaConvexExtremal (janowskiPhi 0 B)) (0 + 1)‖ *
      r ^ (0 + 1) = r := by
    simp [taylorCoeffZero_one,
      hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.deriv_zero]
  rw [hterm0]; congr 1
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeffZero_maMindaConvexExtremal_janowskiPhi hB hB0 (by norm_num) (by omega)]
  simp only [hB0.ne, ↓reduceIte, Nat.add_sub_cancel, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.cast_add]
  rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + (1 : ℕ) + (1 : ℕ))]
  push_cast; ring_nf

/-- Explicit `bohrTailSum` formula for `janowskiConvexExtremal A B` (`0 ≤ r < 1`). -/
theorem bohrTailSum_janowskiConvexExtremal {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (janowskiConvexExtremal A B) 1 r =
      if B = 0 then (Real.exp (A * r) - 1) / A
      else if A = 0 then Real.log (1 + B * r) / B
      else r + ∑' n : ℕ,
        ((∏ m ∈ Finset.Icc 2 (n + 2), |A - ((m : ℝ) - 1) * B|) / ((n + 2).factorial : ℝ)) *
          r ^ (n + 2) := by
  rw [← bohrTailSum_congr_of_eqOn (eqOn_maMindaConvexExtremal_janowskiConvexExtremal hB hBA hA) 1 r]
  exact bohrTailSum_maMindaConvexExtremal_janowskiPhi hB hBA hA hr

/-- Explicit `bohrTailSum` formula for `maMindaStarlikeExtremal (janowskiPhi A B)` (`0 ≤ r < 1`).
-/
theorem bohrTailSum_maMindaStarlikeExtremal_janowskiPhi {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (maMindaStarlikeExtremal (janowskiPhi A B)) 1 r =
      if B = 0 then r * Real.exp (A * r)
      else r + ∑' n : ℕ,
        (∏ m ∈ Finset.range (n + 1), |(B - A) + B * (m : ℝ)| / ((m : ℝ) + 1)) * r ^ (n + 2) := by
  by_cases hB0 : B = 0
  · subst hB0; simp only [↓reduceIte]
    have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
    have hh_diff :=
      hΦ.isMaMindaStarlike_maMindaStarlikeExtremal.isNormalizedAnalytic.differentiableOn
    rw [bohrTailSum_one_eq_re_of_taylorCoeffZero_nonneg hh_diff (maMindaStarlikeExtremal_zero _)
      (fun n _ ↦ hΦ.taylorCoeffZero_maMindaStarlikeExtremal_im_eq_zero n)
      (fun n hn ↦ (taylorCoeffZero_maMindaStarlikeExtremal_janowskiPhi_re_pos
        hB hBA hA le_rfl hn).le) hr.1 hr.2]
    rw [eqOn_maMindaStarlikeExtremal_janowskiStarlikeExtremal hB hBA hA
      (ofReal_mem_ball ⟨by linarith [hr.1], hr.2⟩)]
    simp only [janowskiStarlikeExtremal_apply, ↓reduceIte]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp only [hB0, ↓reduceIte]
    have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
    have hh_diff :=
      hΦ.isMaMindaStarlike_maMindaStarlikeExtremal.isNormalizedAnalytic.differentiableOn
    rw [bohrTailSum_apply, (summable_bohrTailSum_of_ball hh_diff 1 hr.1 hr.2).tsum_eq_zero_add]
    have hterm0 : ‖taylorCoeffZero (maMindaStarlikeExtremal (janowskiPhi A B)) (0 + 1)‖ *
        r ^ (0 + 1) = r := by
      simp [taylorCoeffZero_one,
        hΦ.isMaMindaStarlike_maMindaStarlikeExtremal.isNormalizedAnalytic.deriv_zero]
    rw [hterm0]; congr 1
    refine tsum_congr fun n ↦ ?_
    rw [taylorCoeffZero_maMindaStarlikeExtremal_janowskiPhi hB hBA hA (by omega)]
    simp only [hB0, ↓reduceIte, Nat.add_sub_cancel, Complex.norm_real, Real.norm_eq_abs,
      Finset.abs_prod]
    congr 1
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
      ← abs_neg (A - ((m : ℝ) + 1) * B)]
    ring_nf

/-- Explicit `bohrTailSum` formula for `janowskiStarlikeExtremal A B` (`0 ≤ r < 1`). -/
theorem bohrTailSum_janowskiStarlikeExtremal {A B : ℝ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (janowskiStarlikeExtremal A B) 1 r =
      if B = 0 then r * Real.exp (A * r)
      else r + ∑' n : ℕ,
        (∏ m ∈ Finset.range (n + 1), |(B - A) + B * (m : ℝ)| / ((m : ℝ) + 1)) * r ^ (n + 2) := by
  rw [← bohrTailSum_congr_of_eqOn
    (eqOn_maMindaStarlikeExtremal_janowskiStarlikeExtremal hB hBA hA) 1 r]
  exact bohrTailSum_maMindaStarlikeExtremal_janowskiPhi hB hBA hA hr

end JanowskiBoundaryAndSeries

/-! ### Section 3.4: Order-$\alpha$ and Classical Specializations -/

section OrderAlphaAndClassical

/-- Closed form for `maMindaConvexExtremal (orderAlphaPhi α)` on `Metric.ball (0 : ℂ) 1`
(`0 ≤ α < 1`). -/
theorem eqOn_maMindaConvexExtremal_orderAlphaPhi {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Set.EqOn (maMindaConvexExtremal (orderAlphaPhi α))
      (fun z ↦ if α = 1 / 2 then -Complex.log (1 - z)
        else (1 - (1 - z) ^ ((2 * α - 1 : ℝ) : ℂ)) / (2 * (α : ℂ) - 1))
      (Metric.ball 0 1) := by
  intro z hz
  rw [orderAlphaPhi_eq_janowskiPhi, eqOn_maMindaConvexExtremal_janowskiConvexExtremal
    le_rfl (by linarith) (by linarith) hz]
  by_cases hhalf : α = 1 / 2
  · subst hhalf
    have hA0 : (1 - 2 * (1 / 2 : ℝ)) = 0 := by norm_num
    simp only [↓reduceIte, janowskiConvexExtremal_apply, neg_eq_zero, one_ne_zero, hA0,
      ofReal_neg, ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg, div_neg, div_one]
  · have hA_ne : 1 - 2 * α ≠ 0 := fun h ↦ hhalf (by linarith)
    simp only [hhalf, ↓reduceIte, janowskiConvexExtremal_apply, neg_eq_zero, one_ne_zero, hA_ne,
      ofReal_neg, ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg]
    rw [show (1 - 2 * α) / (-1 : ℝ) = 2 * α - 1 by ring]
    push_cast
    have hden : 2 * (α : ℂ) - 1 ≠ 0 := by
      have : 2 * α - 1 ≠ 0 := fun h ↦ hhalf (by linarith)
      exact_mod_cast this
    have hden' : 1 - 2 * (α : ℂ) ≠ 0 := by exact_mod_cast hA_ne
    field_simp [hden, hden']
    ring

/-- Every Taylor coefficient at `0` of `maMindaConvexExtremal (orderAlphaPhi α)` is real (`im = 0`).
-/
theorem taylorCoeffZero_maMindaConvexExtremal_orderAlphaPhi_im_eq_zero {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    (taylorCoeffZero (maMindaConvexExtremal (orderAlphaPhi α)) n).im = 0 :=
  (isMaMindaFunction_orderAlphaPhi hα0 hα1).taylorCoeffZero_maMindaConvexExtremal_im_eq_zero n

/-- Positivity of Taylor coefficients of `maMindaConvexExtremal (orderAlphaPhi α)` for `n ≥ 1`. -/
theorem taylorCoeffZero_maMindaConvexExtremal_orderAlphaPhi_re_pos {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < (taylorCoeffZero (maMindaConvexExtremal (orderAlphaPhi α)) n).re := by
  rw [orderAlphaPhi_eq_janowskiPhi]
  exact taylorCoeffZero_maMindaConvexExtremal_janowskiPhi_re_pos le_rfl (by linarith)
    (by linarith) (by norm_num) hn

/-- Exact `bohrTailSum` identity for `maMindaConvexExtremal (orderAlphaPhi α)` on `[0, 1)`. -/
theorem bohrTailSum_maMindaConvexExtremal_orderAlphaPhi {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (maMindaConvexExtremal (orderAlphaPhi α)) 1 r =
      if α = 1 / 2 then -Real.log (1 - r)
      else (1 - (1 - r) ^ (2 * α - 1)) / (2 * α - 1) := by
  have hΦ := isMaMindaFunction_orderAlphaPhi hα0 hα1
  have hk_diff := hΦ.isMaMindaConvex_maMindaConvexExtremal.isNormalizedAnalytic.differentiableOn
  rw [bohrTailSum_one_eq_re_of_taylorCoeffZero_nonneg hk_diff (maMindaConvexExtremal_zero _)
    (fun n _ ↦ hΦ.taylorCoeffZero_maMindaConvexExtremal_im_eq_zero n)
    (fun n hn ↦ (taylorCoeffZero_maMindaConvexExtremal_orderAlphaPhi_re_pos hα0 hα1 hn).le)
    hr.1 hr.2]
  rw [eqOn_maMindaConvexExtremal_orderAlphaPhi hα0 hα1 (ofReal_mem_ball ⟨by linarith [hr.1], hr.2⟩)]
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  by_cases hhalf : α = 1 / 2
  · simp only [hhalf, ↓reduceIte, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log hr1.le, neg_re, Complex.ofReal_re]
  · simp only [hhalf, ↓reduceIte]
    have hpow : (1 - (r : ℂ)) ^ ((2 * α - 1 : ℝ) : ℂ) = (((1 - r) ^ (2 * α - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hr1.le]
    rw [hpow]
    have hcast : ((1 - (((1 - r) ^ (2 * α - 1) : ℝ) : ℂ)) / (2 * (α : ℂ) - 1)) =
        (((1 - (1 - r) ^ (2 * α - 1)) / (2 * α - 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]

/-- Exact `negOneExtremalLimit` for `maMindaConvexExtremal (orderAlphaPhi α)` (`0 ≤ α < 1`). -/
theorem negOneExtremalLimit_maMindaConvexExtremal_orderAlphaPhi {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    negOneExtremalLimit (maMindaConvexExtremal (orderAlphaPhi α)) =
      if α = 1 / 2 then Real.log 2 else ((2 : ℝ) ^ (2 * α - 1) - 1) / (2 * α - 1) := by
  rw [orderAlphaPhi_eq_janowskiPhi,
    negOneExtremalLimit_maMindaConvexExtremal_janowskiPhi le_rfl (by linarith) (by linarith)]
  by_cases hhalf : α = 1 / 2
  · subst hhalf
    have hA0 : (1 - 2 * (1 / 2 : ℝ)) = 0 := by norm_num
    simp only [↓reduceIte, neg_eq_zero, one_ne_zero, hA0, sub_neg_eq_add, div_neg, div_one, neg_neg]
    norm_num
  · have hA_ne : 1 - 2 * α ≠ 0 := fun h ↦ hhalf (by linarith)
    simp only [hhalf, hA_ne, neg_eq_zero, one_ne_zero, ↓reduceIte]
    rw [show (1 - (-1 : ℝ)) = 2 by norm_num, show (1 - 2 * α) / (-1 : ℝ) = 2 * α - 1 by ring,
      show 1 - 2 * α = -(2 * α - 1) by ring, div_neg]
    ring

/-- Closed form for `maMindaStarlikeExtremal (orderAlphaPhi α)` on `Metric.ball (0 : ℂ) 1`
(`0 ≤ α < 1`). -/
theorem eqOn_maMindaStarlikeExtremal_orderAlphaPhi {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Set.EqOn (maMindaStarlikeExtremal (orderAlphaPhi α))
      (fun z ↦ z / (1 - z) ^ ((2 * (1 - α) : ℝ) : ℂ)) (Metric.ball 0 1) := by
  intro z hz
  rw [orderAlphaPhi_eq_janowskiPhi, eqOn_maMindaStarlikeExtremal_janowskiStarlikeExtremal
    le_rfl (by linarith) (by linarith) hz]
  simp only [janowskiStarlikeExtremal_apply, neg_eq_zero, one_ne_zero, ↓reduceIte, ofReal_neg,
    ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg]
  rw [show ((1 - 2 * α - (-1 : ℝ)) / (-1 : ℝ) : ℝ) = -(2 * (1 - α)) by ring, Complex.ofReal_neg,
    Complex.cpow_neg, div_eq_mul_inv]

/-- Every Taylor coefficient at `0` of `maMindaStarlikeExtremal (orderAlphaPhi α)` is real
(`im = 0`). -/
theorem taylorCoeffZero_maMindaStarlikeExtremal_orderAlphaPhi_im_eq_zero {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    (taylorCoeffZero (maMindaStarlikeExtremal (orderAlphaPhi α)) n).im = 0 :=
  (isMaMindaFunction_orderAlphaPhi hα0 hα1).taylorCoeffZero_maMindaStarlikeExtremal_im_eq_zero n

/-- Positivity of Taylor coefficients of `maMindaStarlikeExtremal (orderAlphaPhi α)` for `n ≥ 1`.
-/
theorem taylorCoeffZero_maMindaStarlikeExtremal_orderAlphaPhi_re_pos {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < (taylorCoeffZero (maMindaStarlikeExtremal (orderAlphaPhi α)) n).re := by
  rw [orderAlphaPhi_eq_janowskiPhi]
  exact taylorCoeffZero_maMindaStarlikeExtremal_janowskiPhi_re_pos le_rfl (by linarith)
    (by linarith) (by norm_num) hn

/-- Exact `bohrTailSum` identity for `maMindaStarlikeExtremal (orderAlphaPhi α)` on `[0, 1)`. -/
theorem bohrTailSum_maMindaStarlikeExtremal_orderAlphaPhi {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (maMindaStarlikeExtremal (orderAlphaPhi α)) 1 r =
      r / (1 - r) ^ (2 * (1 - α)) := by
  have hΦ := isMaMindaFunction_orderAlphaPhi hα0 hα1
  have hh_diff :=
    hΦ.isMaMindaStarlike_maMindaStarlikeExtremal.isNormalizedAnalytic.differentiableOn
  rw [bohrTailSum_one_eq_re_of_taylorCoeffZero_nonneg hh_diff (maMindaStarlikeExtremal_zero _)
    (fun n _ ↦ hΦ.taylorCoeffZero_maMindaStarlikeExtremal_im_eq_zero n)
    (fun n hn ↦ (taylorCoeffZero_maMindaStarlikeExtremal_orderAlphaPhi_re_pos hα0 hα1 hn).le)
    hr.1 hr.2]
  rw [eqOn_maMindaStarlikeExtremal_orderAlphaPhi hα0 hα1
    (ofReal_mem_ball ⟨by linarith [hr.1], hr.2⟩)]
  dsimp only
  have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2.le
  have hpow : (1 - (r : ℂ)) ^ ((2 * (1 - α) : ℝ) : ℂ) = (((1 - r) ^ (2 * (1 - α)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hr1]
  rw [hpow, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Exact `negOneExtremalLimit` for `maMindaStarlikeExtremal (orderAlphaPhi α)` (`0 ≤ α < 1`). -/
theorem negOneExtremalLimit_maMindaStarlikeExtremal_orderAlphaPhi {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    negOneExtremalLimit (maMindaStarlikeExtremal (orderAlphaPhi α)) =
      1 / (2 : ℝ) ^ (2 * (1 - α)) := by
  rw [orderAlphaPhi_eq_janowskiPhi,
    negOneExtremalLimit_maMindaStarlikeExtremal_janowskiPhi le_rfl (by linarith) (by linarith)]
  simp only [neg_eq_zero, one_ne_zero, ↓reduceIte]
  rw [show (1 - (-1 : ℝ)) = 2 by norm_num, show (1 - 2 * α - (-1 : ℝ)) / (-1 : ℝ) =
    -(2 * (1 - α)) by ring, Real.rpow_neg (by norm_num), one_div]

/-- Closed form `maMindaConvexExtremal cayleyCaratheodoryKernel z = z / (1 - z)` on
`Metric.ball (0 : ℂ) 1` (repairing the Remark L665 misprint $z/(1-z)^2$). -/
theorem eqOn_maMindaConvexExtremal_cayleyCaratheodoryKernel :
    Set.EqOn (maMindaConvexExtremal cayleyCaratheodoryKernel) (fun z ↦ z / (1 - z))
      (Metric.ball 0 1) := by
  intro z hz
  rw [cayleyCaratheodoryKernel_eq_orderAlphaPhi_zero,
    eqOn_maMindaConvexExtremal_orderAlphaPhi le_rfl zero_lt_one hz]
  have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  simp only [show (0 : ℝ) ≠ 1 / 2 by norm_num, ↓reduceIte, mul_zero, zero_sub, ofReal_neg,
    ofReal_one, Complex.cpow_neg_one, ofReal_zero]
  field_simp [h1z]; ring

/-- Exact Taylor coefficients of `maMindaConvexExtremal cayleyCaratheodoryKernel` (`n ≥ 1`). -/
theorem taylorCoeffZero_maMindaConvexExtremal_cayleyCaratheodoryKernel
    {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (maMindaConvexExtremal cayleyCaratheodoryKernel) n = 1 := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (1 : ℂ) * z ^ (m + 1)) (z / (1 - z)) := fun z hz ↦ by
    have hg := (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).mul_left z
    rw [← div_eq_mul_inv] at hg
    exact hg.congr_fun fun m ↦ by rw [pow_succ']; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [taylorCoeffZero_eqOn_ball eqOn_maMindaConvexExtremal_cayleyCaratheodoryKernel (k + 1)]
  exact taylorCoeffZero_succ_of_hasSum_shift hsum k

/-- Exact `bohrTailSum` identity for `maMindaConvexExtremal cayleyCaratheodoryKernel` on `[0, 1)`.
-/
theorem bohrTailSum_maMindaConvexExtremal_cayleyCaratheodoryKernel
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (maMindaConvexExtremal cayleyCaratheodoryKernel) 1 r = r / (1 - r) := by
  rw [cayleyCaratheodoryKernel_eq_orderAlphaPhi_zero,
    bohrTailSum_maMindaConvexExtremal_orderAlphaPhi le_rfl zero_lt_one hr]
  simp only [show (0 : ℝ) ≠ 1 / 2 by norm_num, ↓reduceIte, mul_zero, zero_sub,
    Real.rpow_neg_one]
  have h1r : 1 - r ≠ 0 := by linarith [hr.2]
  field_simp [h1r]; ring

/-- Exact `negOneExtremalLimit` for `maMindaConvexExtremal cayleyCaratheodoryKernel`: `1 / 2`. -/
theorem negOneExtremalLimit_maMindaConvexExtremal_cayleyCaratheodoryKernel :
    negOneExtremalLimit (maMindaConvexExtremal cayleyCaratheodoryKernel) = 1 / 2 := by
  rw [cayleyCaratheodoryKernel_eq_orderAlphaPhi_zero,
    negOneExtremalLimit_maMindaConvexExtremal_orderAlphaPhi le_rfl zero_lt_one]
  norm_num [Real.rpow_neg_one]

/-- Closed form `maMindaStarlikeExtremal cayleyCaratheodoryKernel z = koebeFun z` on
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_maMindaStarlikeExtremal_cayleyCaratheodoryKernel :
    Set.EqOn (maMindaStarlikeExtremal cayleyCaratheodoryKernel) koebeFun (Metric.ball 0 1) := by
  intro z hz
  rw [cayleyCaratheodoryKernel_eq_orderAlphaPhi_zero,
    eqOn_maMindaStarlikeExtremal_orderAlphaPhi le_rfl zero_lt_one hz, koebeFun_apply]
  norm_num

/-- Exact Taylor coefficients of `maMindaStarlikeExtremal cayleyCaratheodoryKernel`: `(n : ℂ)`. -/
theorem taylorCoeffZero_maMindaStarlikeExtremal_cayleyCaratheodoryKernel (n : ℕ) :
    taylorCoeffZero (maMindaStarlikeExtremal cayleyCaratheodoryKernel) n = (n : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [taylorCoeffZero_zero]
  have hprod : ∀ k : ℕ, ∏ m ∈ Finset.range k, ((1 : ℝ) - ((m : ℝ) + 1) * (-1)) / ((m : ℝ) + 1) =
      (k : ℝ) + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]; push_cast; ring
  rw [cayleyCaratheodoryKernel_eq_janowskiPhi,
    taylorCoeffZero_maMindaStarlikeExtremal_janowskiPhi le_rfl (by norm_num) le_rfl hn]
  simp only [neg_eq_zero, one_ne_zero, ↓reduceIte, hprod]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Nat.cast_add]

/-- Exact `bohrTailSum` identity for `maMindaStarlikeExtremal cayleyCaratheodoryKernel` on `[0, 1)`.
-/
theorem bohrTailSum_maMindaStarlikeExtremal_cayleyCaratheodoryKernel
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (maMindaStarlikeExtremal cayleyCaratheodoryKernel) 1 r = r / (1 - r) ^ 2 := by
  rw [cayleyCaratheodoryKernel_eq_orderAlphaPhi_zero,
    bohrTailSum_maMindaStarlikeExtremal_orderAlphaPhi le_rfl zero_lt_one hr]
  norm_num

/-- Exact `negOneExtremalLimit` for `maMindaStarlikeExtremal cayleyCaratheodoryKernel`: `1 / 4`. -/
theorem negOneExtremalLimit_maMindaStarlikeExtremal_cayleyCaratheodoryKernel :
    negOneExtremalLimit (maMindaStarlikeExtremal cayleyCaratheodoryKernel) = 1 / 4 := by
  rw [cayleyCaratheodoryKernel_eq_orderAlphaPhi_zero,
    negOneExtremalLimit_maMindaStarlikeExtremal_orderAlphaPhi le_rfl zero_lt_one]
  norm_num

end OrderAlphaAndClassical

/-! ### Section 3.5: Geometric and Ma–Minda Class Equivalences -/

section GeometricEquivalences

/-- Every `f ∈ Complex.IsConvexAnalytic` belongs to
`Complex.IsMaMindaConvex Complex.cayleyCaratheodoryKernel`. -/
theorem IsConvexAnalytic.isMaMindaConvex_cayleyCaratheodoryKernel {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) : IsMaMindaConvex cayleyCaratheodoryKernel f := by
  let F : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv f) z / deriv f z
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (differentiableOn_const 1).add
      ((differentiableOn_id.mul
        ((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).deriv isOpen_ball)).div
        (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball)
        (fun z hz ↦ hf.deriv_ne_zero hz))
  have hF_car : IsNormalizedCaratheodory F :=
    isNormalizedCaratheodory_iff.mpr
      ⟨isCaratheodoryOnDisc_iff.mpr
        ⟨hF_diff, fun z hz ↦ (hf.re_one_add_mul_deriv_div_pos hz).le⟩, by simp [F]⟩
  obtain ⟨hω_diff, hω0, hω_norm, hF_eq⟩ := hF_car.cayleySchwarzMap_spec
  refine isMaMindaConvex_iff.mpr ⟨hf.isNormalizedAnalytic, fun z hz ↦ hf.deriv_ne_zero hz,
    isSubordinate_iff.mpr ⟨cayleySchwarzMap F,
      isSchwarzMap_iff.mpr ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr
        ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩,
      fun z hz ↦ by simpa [F, cayleyCaratheodoryKernel_apply] using hF_eq z hz⟩⟩

/-- Equivalence `IsMaMindaConvex cayleyCaratheodoryKernel f ↔ IsConvexAnalytic f`. -/
theorem isMaMindaConvex_cayleyCaratheodoryKernel_iff {f : ℂ → ℂ} :
    IsMaMindaConvex cayleyCaratheodoryKernel f ↔ IsConvexAnalytic f :=
  ⟨fun hf ↦ hf.isConvexAnalytic isNormalizedCaratheodory_cayleyCaratheodoryKernel,
    fun hf ↦ IsConvexAnalytic.isMaMindaConvex_cayleyCaratheodoryKernel hf⟩

/-- Every `f ∈ Complex.IsStarlikeOfOrder α` (`α < 1`) belongs to
`Complex.IsMaMindaStarlike (orderAlphaPhi α)`. -/
theorem IsStarlikeOfOrder.isMaMindaStarlike_orderAlphaPhi {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) : IsMaMindaStarlike (orderAlphaPhi α) f := by
  have hα : α < 1 := hf.lt_one
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  let F : ℂ → ℂ := fun z ↦ (logDerivNormalized f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
  obtain ⟨hω_diff, hω0, hω_norm, hF_eq⟩ := hf.isNormalizedCaratheodory.cayleySchwarzMap_spec
  refine isMaMindaStarlike_iff.mpr ⟨isNormalizedHolomorphicOn_ball_iff.mp hf.1, hf.2.1,
    isSubordinate_iff.mpr ⟨cayleySchwarzMap F,
      isSchwarzMap_iff.mpr ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr
        ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩, fun z hz ↦ ?_⟩⟩
  have hω_lt : ‖cayleySchwarzMap F z‖ < 1 := (hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
  have h1ω : 1 - cayleySchwarzMap F z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hω_lt).ne_zero
  have h1αc : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α.ne'
  rw [Function.comp_apply, orderAlphaPhi_apply]
  have hmul : logDerivNormalized f z - (α : ℂ) =
      (1 + cayleySchwarzMap F z) / (1 - cayleySchwarzMap F z) * ((1 - α : ℝ) : ℂ) := by
    have h1 := congrArg (· * ((1 - α : ℝ) : ℂ)) (hF_eq z hz)
    rwa [div_mul_cancel₀ _ h1αc] at h1
  push_cast at hmul ⊢
  field_simp [h1ω] at hmul ⊢
  linear_combination hmul

/-- Equivalence `IsMaMindaStarlike (orderAlphaPhi α) f ↔ IsStarlikeOfOrder α f` (`α < 1`). -/
theorem isMaMindaStarlike_orderAlphaPhi_iff_isStarlikeOfOrder {α : ℝ} (hα : α < 1) {f : ℂ → ℂ} :
    IsMaMindaStarlike (orderAlphaPhi α) f ↔ IsStarlikeOfOrder α f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ IsStarlikeOfOrder.isMaMindaStarlike_orderAlphaPhi hf⟩
  have hf' := isMaMindaStarlike_iff.mp hf
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf'.2.2
  refine isStarlikeOfOrder_iff.mpr ⟨isNormalizedHolomorphicOn_ball_iff.mpr hf'.1, hf'.2.1,
    fun z hz ↦ ?_⟩
  have hωz := hω.mapsTo hz
  have h1ω : 1 - ω z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hωz)).ne_zero
  have hre_pos : 0 < (cayleyCaratheodoryKernel (ω z)).re :=
    isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hωz
  have hsplit : orderAlphaPhi α (ω z) =
      (α : ℂ) + ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel (ω z) := by
    rw [orderAlphaPhi_apply, cayleyCaratheodoryKernel_apply]
    push_cast; field_simp [h1ω]; ring
  rw [hsub hz, Function.comp_apply, hsplit, add_re, ofReal_re, re_ofReal_mul]
  nlinarith [sub_pos.mpr hα]

/-- Every `f ∈ Complex.IsStarlikeUnivalent` belongs to
`Complex.IsMaMindaStarlike Complex.cayleyCaratheodoryKernel`. -/
theorem IsStarlikeUnivalent.isMaMindaStarlike_cayleyCaratheodoryKernel {f : ℂ → ℂ}
    (hf : IsStarlikeUnivalent f) : IsMaMindaStarlike cayleyCaratheodoryKernel f := by
  rw [cayleyCaratheodoryKernel_eq_orderAlphaPhi_zero]
  exact IsStarlikeOfOrder.isMaMindaStarlike_orderAlphaPhi hf.isStarlikeOfOrder_zero

/-- Equivalence `IsMaMindaStarlike cayleyCaratheodoryKernel f ↔ IsStarlikeUnivalent f`. -/
theorem isMaMindaStarlike_cayleyCaratheodoryKernel_iff {f : ℂ → ℂ} :
    IsMaMindaStarlike cayleyCaratheodoryKernel f ↔ IsStarlikeUnivalent f :=
  ⟨fun hf ↦ PaperLib.Complex.IsStarlikeOfOrder.isStarlikeUnivalent le_rfl
      (hf.isStarlikeOfOrder_zero isNormalizedCaratheodory_cayleyCaratheodoryKernel),
    fun hf ↦ IsStarlikeUnivalent.isMaMindaStarlike_cayleyCaratheodoryKernel hf⟩

end GeometricEquivalences

end Papers.arxiv_2508_00012
