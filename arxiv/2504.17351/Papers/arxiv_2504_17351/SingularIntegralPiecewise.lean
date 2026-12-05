module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17351.SingularIntegralLimits

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Integral Boundary Limits and Oscillation Bounds for Piecewise Moduli

This module establishes the point-dependent piecewise modulus corollaries of Lemmas 1 and 2 in
Section 3.1 of S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex method for solving piecewise
continuous biharmonic problem in domains with corner points" (`arXiv:2504.17351`), proved under
standard Lean axioms.

## Main declarations

* `tendsto_circleIntegral_boundary_limit_piecewise`,
  `exists_bound_diff_circleIntegral_sdiff_cornerNbhd_piecewise`,
  `continuousOn_circleIntegral_sdiff_cornerSet_piecewise`: corollaries of Lemmas 1 and 2 for
  point-dependent piecewise moduli switching between `ω₁'` on `mathcalR X Z ≤ r₀ / 2` and
  `ω₁ + ω₁'` on `r₀ / 2 < mathcalR X Z` (`\eqref{DefOm-tsetrZ}`).

## Source correspondence

Supports the piecewise corner-modulus specialization (`\eqref{DefOm-tsetrZ}` in
`\label{BikhIntToInequaliS}`) of `main.tex` (`arXiv:2504.17351v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_17351

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

/-! ### Section 2: Point-Dependent Piecewise Modulus Corollaries of Lemmas 1 and 2 -/

section PiecewiseModulus

private noncomputable def linRamp (a b t : ℝ) : ℝ :=
  min (max ((t - a) / (b - a)) 0) 1

private lemma linRamp_mem_Icc (a b t : ℝ) : 0 ≤ linRamp a b t ∧ linRamp a b t ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private lemma linRamp_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : linRamp a b t = 0 := by
  have hle : (t - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hab).le
  simp [linRamp, max_eq_right hle]

private lemma linRamp_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : linRamp a b t = 1 := by
  have hge : 1 ≤ (t - a) / (b - a) := (one_le_div (sub_pos.2 hab)).2 (by linarith)
  simp [linRamp, max_eq_left (zero_le_one.trans hge), min_eq_right hge]

private lemma abs_linRamp_sub_le {a b : ℝ} (hab : a < b) (t₁ t₂ : ℝ) :
    |linRamp a b t₁ - linRamp a b t₂| ≤ |t₁ - t₂| / (b - a) := by
  have hmin : ∀ x y : ℝ, |min x 1 - min y 1| ≤ |x - y| := fun x y ↦ by
    rw [min_def, min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
  have hmax : ∀ x y : ℝ, |max x 0 - max y 0| ≤ |x - y| := fun x y ↦ by
    rw [max_def, max_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
  refine (hmin _ _).trans ((hmax _ _).trans_eq ?_)
  rw [← sub_div, abs_div, abs_of_pos (sub_pos.2 hab), sub_sub_sub_cancel_right]

private noncomputable def posModulus (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  if 0 < η then f η else 0

private lemma posModulus_props {f : ℝ → ℝ}
    (hf_pos : ∀ η > 0, 0 < f η) (hf_mono : MonotoneOn f (Ioi 0))
    (hf_bdd : BddAbove (f '' Ioi 0))
    (hf_int : IntervalIntegrable (fun η ↦ f η / η) volume 0 2) :
    (∀ η > 0, 0 < posModulus f η) ∧
      MonotoneOn (posModulus f) (Ioi 0) ∧
      BddAbove (posModulus f '' Ioi 0) ∧
      IntervalIntegrable (fun η ↦ posModulus f η / η) volume 0 2 ∧
      Tendsto (posModulus f) (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ η > 0, 0 < posModulus f η := fun η hη ↦ by simp [posModulus, hη, hf_pos η hη]
  have hmono : MonotoneOn (posModulus f) (Ioi 0) := fun x hx y hy hxy ↦ by
    simp [posModulus, hx.out, hy.out, hf_mono hx hy hxy]
  have hbdd : BddAbove (posModulus f '' Ioi 0) := by
    obtain ⟨M, hM⟩ := hf_bdd
    exact ⟨M, fun _ ⟨η, hη, hy⟩ ↦ hy ▸ by simp [posModulus, hη.out, hM ⟨η, hη, rfl⟩]⟩
  have hint : IntervalIntegrable (fun η ↦ posModulus f η / η) volume 0 2 :=
    hf_int.congr fun η hη ↦ by rw [uIoc_of_le (by norm_num)] at hη; simp [posModulus, hη.1]
  exact ⟨hpos, hmono, hbdd, hint, tendsto_nhdsWithin_zero_of_intervalIntegrable_div hpos hmono hint⟩

private noncomputable def modKernel (χ : ℂ → ℝ) (Ω : ℂ → ℂ → ℂ) (S W : ℂ) : ℂ :=
  if S = W then 0 else (χ W : ℂ) * Ω S W

private lemma modKernel_div_sub_of_one {χ : ℂ → ℝ} {Ω : ℂ → ℂ → ℂ} {W : ℂ} (hχ : χ W = 1) :
    (fun S ↦ modKernel χ Ω S W / (S - W)) = fun S ↦ Ω S W / (S - W) := by
  ext S; simp only [modKernel]; split_ifs with h
  · subst h; simp
  · simp [hχ]

private lemma modKernel_truncCauchy_of_one {χ : ℂ → ℝ} {Ω : ℂ → ℂ → ℂ} {W : ℂ} (hχ : χ W = 1) :
    truncCauchyIntegral (fun S ↦ modKernel χ Ω S W) W =
      truncCauchyIntegral (fun S ↦ Ω S W) W := by
  ext δ
  simp_rw [truncCauchyIntegral_def, congr_fun (modKernel_div_sub_of_one hχ)]

private lemma modKernel_meas {χ : ℂ → ℝ} {Ω : ℂ → ℂ → ℂ} {W : ℂ}
    (hΩ : AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) W) volume) :
    AEStronglyMeasurable (fun θ ↦ modKernel χ Ω (circleMap 0 1 θ) W) volume :=
  (hΩ.const_mul (χ W : ℂ)).congr (by
    filter_upwards [ae_circleMap_notMem_finite (Set.finite_singleton W)] with θ hθ
    have hne : circleMap 0 1 θ ≠ W := fun h ↦ hθ (Set.mem_singleton_iff.2 h)
    simp [modKernel, hne])

private lemma min_piecewise_le_sum {m : ℕ} {X : Fin m → ℂ} {r₀ ρ₀ : ℝ}
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ r₀ / 2)
    {ω₁ ω₁' : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    {ω : ℂ → ℝ → ℝ}
    (hω_le : ∀ Z, mathcalR X Z ≤ r₀ / 2 → ω Z = ω₁')
    (hω_gt : ∀ Z, r₀ / 2 < mathcalR X Z → ω Z = fun η ↦ ω₁ η + ω₁' η)
    {W : ℂ} (hW : ρ₀ ≤ mathcalR X W) {d : ℝ} (hd : 0 < d) :
    min (ω W d / ω W (mathcalR X W / 2)) 1 ≤
      ((ω₁ (r₀ / 4) + ω₁' (r₀ / 4)) / ω₁' (ρ₀ / 2)) *
        min (posModulus (fun η ↦ ω₁ η + ω₁' η) d /
          posModulus (fun η ↦ ω₁ η + ω₁' η) (mathcalR X W / 2)) 1 := by
  have hr4_pos : 0 < r₀ / 4 := by linarith
  have hρ2_pos : 0 < ρ₀ / 2 := half_pos hρ₀_pos
  have hRW2_pos : 0 < mathcalR X W / 2 := by linarith
  simp only [posModulus, hd, hRW2_pos, ↓reduceIte]
  let K : ℝ := (ω₁ (r₀ / 4) + ω₁' (r₀ / 4)) / ω₁' (ρ₀ / 2)
  have h1K : 1 ≤ K := (one_le_div (hω₁'_pos _ hρ2_pos)).2 (by
    linarith [hω₁_pos _ hr4_pos, hω₁'_mono hρ2_pos hr4_pos (by linarith)])
  have hmin_scale : ∀ {a b : ℝ}, a ≤ K * b → min a 1 ≤ K * min b 1 := fun {a b} hab ↦ by
    rcases le_total b 1 with hb | hb
    · rw [min_eq_left hb]; exact (min_le_left _ _).trans hab
    · rw [min_eq_right hb, mul_one]; exact (min_le_right _ _).trans h1K
  refine hmin_scale ?_
  by_cases hle : mathcalR X W ≤ r₀ / 2
  · rw [hω_le W hle]
    have hnum : ω₁' d ≤ ω₁ d + ω₁' d := by linarith [hω₁_pos d hd]
    have hden1 : ω₁' (ρ₀ / 2) ≤ ω₁' (mathcalR X W / 2) := hω₁'_mono hρ2_pos hRW2_pos (by linarith)
    have hden2 : ω₁ (mathcalR X W / 2) + ω₁' (mathcalR X W / 2) ≤ ω₁ (r₀ / 4) + ω₁' (r₀ / 4) :=
      add_le_add (hω₁_mono hRW2_pos hr4_pos (by linarith))
        (hω₁'_mono hRW2_pos hr4_pos (by linarith))
    have hsum_pos : 0 < ω₁ (mathcalR X W / 2) + ω₁' (mathcalR X W / 2) :=
      add_pos (hω₁_pos _ hRW2_pos) (hω₁'_pos _ hRW2_pos)
    calc ω₁' d / ω₁' (mathcalR X W / 2)
        ≤ (ω₁ d + ω₁' d) / ω₁' (ρ₀ / 2) :=
          div_le_div₀ (by linarith [hω₁'_pos d hd]) hnum (hω₁'_pos _ hρ2_pos) hden1
      _ = K * ((ω₁ d + ω₁' d) / (ω₁ (r₀ / 4) + ω₁' (r₀ / 4))) := by
          dsimp [K]
          field_simp [(hω₁'_pos _ hρ2_pos).ne',
            (add_pos (hω₁_pos _ hr4_pos) (hω₁'_pos _ hr4_pos)).ne']
      _ ≤ K * ((ω₁ d + ω₁' d) / (ω₁ (mathcalR X W / 2) + ω₁' (mathcalR X W / 2))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by linarith [hω₁'_pos d hd]) hsum_pos hden2)
            (zero_le_one.trans h1K)
  · rw [hω_gt W (lt_of_not_ge hle)]
    exact le_mul_of_one_le_left (div_nonneg (add_pos (hω₁_pos d hd) (hω₁'_pos d hd)).le
      (add_pos (hω₁_pos _ hRW2_pos) (hω₁'_pos _ hRW2_pos)).le) h1K

private lemma modKernel_pt_bound {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    {Ω : ℂ → ℂ → ℂ} {χ : ℂ → ℝ} {c_eff c_out β : ℝ} (hc_le : c_eff ≤ c_out) (hc_nn : 0 ≤ c_eff)
    (hχ_Icc : ∀ W, 0 ≤ χ W ∧ χ W ≤ 1) {f : ℝ → ℝ} (hf_pos : ∀ η > 0, 0 < f η)
    {S W : ℂ} (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X) (hW_not : W ∉ cornerSet X)
    (h_supp : χ W = 0 ∨ (S ≠ W → ‖Ω S W‖ ≤ (c_eff / (mathcalR X S) ^ β) *
      min (posModulus f ‖S - W‖ / posModulus f (mathcalR X W / 2)) 1)) :
    ‖modKernel χ Ω S W‖ ≤ (c_out / (mathcalR X S) ^ β) *
      min (posModulus f ‖S - W‖ / posModulus f (mathcalR X W / 2)) 1 := by
  have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS.2
  have hRW2_pos : 0 < mathcalR X W / 2 := half_pos ((mathcalR_pos_iff hm W).2 hW_not)
  have h_out_nn : 0 ≤ c_out := hc_nn.trans hc_le
  by_cases hSW : S = W
  · subst hSW
    simp only [modKernel, ↓reduceIte, norm_zero, sub_self, posModulus, lt_irrefl, zero_div,
      min_eq_left zero_le_one, mul_zero, le_rfl]
  · have hSW_pos : 0 < ‖S - W‖ := norm_pos_iff.2 (sub_ne_zero.2 hSW)
    have hmin_nn : 0 ≤ min (posModulus f ‖S - W‖ / posModulus f (mathcalR X W / 2)) 1 := by
      simp only [posModulus, hSW_pos, hRW2_pos, ↓reduceIte]
      exact le_min (div_nonneg (hf_pos _ hSW_pos).le (hf_pos _ hRW2_pos).le) zero_le_one
    simp only [modKernel, hSW, ↓reduceIte]
    rcases h_supp with h0 | hbd
    · rw [h0]; simp only [Complex.ofReal_zero, zero_mul, norm_zero]; positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_Icc W).1]
      refine ((mul_le_of_le_one_left (norm_nonneg _) (hχ_Icc W).2).trans (hbd hSW)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hc_le (Real.rpow_nonneg hRS_pos.le β)) hmin_nn

private lemma modKernel_diff_bound {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ} {χ : ℂ → ℝ}
    {c_eff β β₀ L : ℝ} (hc_nn : 0 ≤ c_eff) (hβ₀ : 0 ≤ β₀) (hL_nn : 0 ≤ L)
    (hχ_Icc : ∀ W, 0 ≤ χ W ∧ χ W ≤ 1)
    (hχ_lip : ∀ W₁ W₂, |χ W₁ - χ W₂| ≤ L * ‖W₁ - W₂‖)
    {f : ℝ → ℝ} (hf_pos : ∀ η > 0, 0 < f η)
    {Z₀ Z S : ℂ} (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X)
    (hS : S ∈ sphere (0 : ℂ) 1 \ cornerSet X) (h2 : 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖)
    (h_supp : χ Z = 0 ∧ χ Z₀ = 0 ∨ (S ≠ Z → S ≠ Z₀ →
      ‖Ω S Z₀‖ ≤ (c_eff / (mathcalR X S) ^ β) *
        min (posModulus f ‖S - Z₀‖ / posModulus f (mathcalR X Z₀ / 2)) 1 ∧
      ‖Ω S Z - Ω S Z₀‖ ≤ (c_eff / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
        min (posModulus f ‖S - Z₀‖ / posModulus f (mathcalR X Z₀ / 2)) 1 *
          (‖Z - Z₀‖ / ‖S - Z₀‖))) :
    ‖modKernel χ Ω S Z - modKernel χ Ω S Z₀‖ ≤
      (((1 + 2 * L * 2 ^ β₀) * c_eff) / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
        min (posModulus f ‖S - Z₀‖ / posModulus f (mathcalR X Z₀ / 2)) 1 *
          (‖Z - Z₀‖ / ‖S - Z₀‖) := by
  have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS.2
  have hRZ₀_pos : 0 < mathcalR X Z₀ := (mathcalR_pos_iff hm Z₀).2 hZ₀.2
  by_cases hZZ₀ : Z = Z₀
  · subst hZZ₀; simp
  have hZZ₀_pos : 0 < ‖Z - Z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hZZ₀)
  have hSZ₀_pos : 0 < ‖S - Z₀‖ := by linarith
  have hSZ_pos : 0 < ‖S - Z‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub S Z Z₀; linarith
  have hSZ : S ≠ Z := sub_ne_zero.1 (norm_pos_iff.1 hSZ_pos)
  have hSZ₀ : S ≠ Z₀ := sub_ne_zero.1 (norm_pos_iff.1 hSZ₀_pos)
  simp only [modKernel, hSZ, hSZ₀, ↓reduceIte]
  have hmin_nn : 0 ≤ min (posModulus f ‖S - Z₀‖ / posModulus f (mathcalR X Z₀ / 2)) 1 := by
    simp only [posModulus, hSZ₀_pos, half_pos hRZ₀_pos, ↓reduceIte]
    exact le_min (div_nonneg (hf_pos _ hSZ₀_pos).le (hf_pos _ (half_pos hRZ₀_pos)).le) zero_le_one
  rcases h_supp with ⟨h0Z, h0Z₀⟩ | hbd
  · rw [h0Z, h0Z₀]; simp only [Complex.ofReal_zero, zero_mul, sub_self, norm_zero]; positivity
  · obtain ⟨hbdZ₀, hdiffZ⟩ := hbd hSZ hSZ₀
    have hSZ₀_le2 : ‖S - Z₀‖ ≤ 2 := by
      linarith [norm_sub_le S Z₀, mem_sphere_zero_iff_norm.1 hS.1,
        mem_sphere_zero_iff_norm.1 hZ₀.1]
    have hRZ₀_pow : (mathcalR X Z₀) ^ β₀ ≤ 2 ^ β₀ :=
      Real.rpow_le_rpow hRZ₀_pos.le (mathcalR_le_two hm hX (sphere_subset_closedBall hZ₀.1)) hβ₀
    have h1_pow : 1 ≤ 2 ^ β₀ / (mathcalR X Z₀) ^ β₀ :=
      (one_le_div (Real.rpow_pos_of_pos hRZ₀_pos β₀)).2 hRZ₀_pow
    have hχ_norm : ‖(χ Z : ℂ) - (χ Z₀ : ℂ)‖ ≤ 2 * L * (‖Z - Z₀‖ / ‖S - Z₀‖) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc |χ Z - χ Z₀| ≤ L * ‖Z - Z₀‖ := hχ_lip Z Z₀
        _ ≤ (L * ‖Z - Z₀‖) * (2 / ‖S - Z₀‖) :=
            le_mul_of_one_le_right (by positivity) ((one_le_div hSZ₀_pos).2 hSZ₀_le2)
        _ = 2 * L * (‖Z - Z₀‖ / ‖S - Z₀‖) := by ring
    have ht1 : ‖(χ Z : ℂ) * (Ω S Z - Ω S Z₀)‖ ≤
        (c_eff / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
          min (posModulus f ‖S - Z₀‖ / posModulus f (mathcalR X Z₀ / 2)) 1 *
            (‖Z - Z₀‖ / ‖S - Z₀‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_Icc Z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_Icc Z).2).trans hdiffZ
    have ht2 : ‖((χ Z : ℂ) - (χ Z₀ : ℂ)) * Ω S Z₀‖ ≤
        ((2 * L * 2 ^ β₀ * c_eff) / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
          min (posModulus f ‖S - Z₀‖ / posModulus f (mathcalR X Z₀ / 2)) 1 *
            (‖Z - Z₀‖ / ‖S - Z₀‖) := by
      rw [norm_mul]
      calc ‖(χ Z : ℂ) - (χ Z₀ : ℂ)‖ * ‖Ω S Z₀‖
          ≤ (2 * L * (‖Z - Z₀‖ / ‖S - Z₀‖)) *
              ((c_eff / (mathcalR X S) ^ β) *
                min (posModulus f ‖S - Z₀‖ / posModulus f (mathcalR X Z₀ / 2)) 1) :=
            mul_le_mul hχ_norm hbdZ₀ (norm_nonneg _) (by positivity)
        _ ≤ (2 * L * (‖Z - Z₀‖ / ‖S - Z₀‖)) *
              ((c_eff / (mathcalR X S) ^ β) *
                min (posModulus f ‖S - Z₀‖ / posModulus f (mathcalR X Z₀ / 2)) 1) *
              (2 ^ β₀ / (mathcalR X Z₀) ^ β₀) :=
            le_mul_of_one_le_right (by positivity) h1_pow
        _ = _ := by ring
    rw [show (χ Z : ℂ) * Ω S Z - (χ Z₀ : ℂ) * Ω S Z₀ =
      (χ Z : ℂ) * (Ω S Z - Ω S Z₀) + ((χ Z : ℂ) - (χ Z₀ : ℂ)) * Ω S Z₀ by ring]
    exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

private lemma nonneg_of_piecewise_bdry {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ} {Ω : ℂ → ℂ → ℂ}
    {c β r₀ : ℝ} {ω₁ ω₁' : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    {ω : ℂ → ℝ → ℝ}
    (hω_le : ∀ Z, mathcalR X Z ≤ r₀ / 2 → ω Z = ω₁')
    (hω_gt : ∀ Z, r₀ / 2 < mathcalR X Z → ω Z = fun η ↦ ω₁ η + ω₁' η)
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω T ‖S - T‖ / ω T (mathcalR X T / 2)) 1) :
    0 ≤ c := by
  obtain ⟨T, hT⟩ := sphere_sdiff_cornerSet_nonempty X
  obtain ⟨S, hS'⟩ := sphere_sdiff_cornerSet_nonempty (Fin.cons T X)
  have hST : S ≠ T := fun h ↦ hS'.2 ⟨0, by simp [h]⟩
  have hS_not : S ∉ cornerSet X := fun hmem ↦ by
    obtain ⟨j, rfl⟩ := (mem_cornerSet_iff X S).1 hmem
    exact hS'.2 ⟨j.succ, by simp⟩
  have hST_pos : 0 < ‖S - T‖ := norm_pos_iff.2 (sub_ne_zero.2 hST)
  have hRT_pos : 0 < mathcalR X T / 2 := half_pos ((mathcalR_pos_iff hm T).2 hT.2)
  have hRS_pos : 0 < (mathcalR X S) ^ β :=
    Real.rpow_pos_of_pos ((mathcalR_pos_iff hm S).2 hS_not) β
  have hω_pos_T : ∀ η > 0, 0 < ω T η := fun η hη ↦ by
    by_cases hle : mathcalR X T ≤ r₀ / 2
    · rw [hω_le T hle]; exact hω₁'_pos η hη
    · rw [hω_gt T (lt_of_not_ge hle)]; exact add_pos (hω₁_pos η hη) (hω₁'_pos η hη)
  have hmin : 0 < min (ω T ‖S - T‖ / ω T (mathcalR X T / 2)) 1 :=
    lt_min (div_pos (hω_pos_T _ hST_pos) (hω_pos_T _ hRT_pos)) one_pos
  have hc_div := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (h_bdry S ⟨hS'.1, hS_not⟩ T hT)) hmin
  exact (div_nonneg_iff.1 hc_div).elim (fun h ↦ h.1) (fun h ↦ absurd hRS_pos (not_lt_of_ge h.2))

private noncomputable def nearChi {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) (W : ℂ) : ℝ :=
  1 - linRamp ((5 / 16) * r₀) ((3 / 8) * r₀) (mathcalR X W)

private noncomputable def farChi {m : ℕ} (X : Fin m → ℂ) (r₀ : ℝ) (W : ℂ) : ℝ :=
  linRamp (r₀ / 10) (r₀ / 8) (mathcalR X W)

private lemma nearChi_props {m : ℕ} (X : Fin m → ℂ) {r₀ : ℝ} (hr₀_pos : 0 < r₀) :
    (∀ W, 0 ≤ nearChi X r₀ W ∧ nearChi X r₀ W ≤ 1) ∧
      (∀ W₁ W₂, |nearChi X r₀ W₁ - nearChi X r₀ W₂| ≤ (16 / r₀) * ‖W₁ - W₂‖) ∧
      (∀ {W}, (3 / 8) * r₀ ≤ mathcalR X W → nearChi X r₀ W = 0) ∧
      (∀ {W}, mathcalR X W ≤ (5 / 16) * r₀ → nearChi X r₀ W = 1) := by
  have hab : (5 / 16) * r₀ < (3 / 8) * r₀ := by linarith
  refine ⟨fun W ↦ ?_, fun W₁ W₂ ↦ ?_, fun hW ↦ by simp [nearChi, linRamp_of_ge hab hW],
    fun hW ↦ by simp [nearChi, linRamp_of_le hab hW]⟩
  · obtain ⟨h0, h1⟩ := linRamp_mem_Icc ((5 / 16) * r₀) ((3 / 8) * r₀) (mathcalR X W)
    exact ⟨by dsimp [nearChi]; linarith, by dsimp [nearChi]; linarith⟩
  · rw [show nearChi X r₀ W₁ - nearChi X r₀ W₂ =
      -(linRamp ((5 / 16) * r₀) ((3 / 8) * r₀) (mathcalR X W₁) -
        linRamp ((5 / 16) * r₀) ((3 / 8) * r₀) (mathcalR X W₂)) by dsimp [nearChi]; ring, abs_neg]
    calc _ ≤ |mathcalR X W₁ - mathcalR X W₂| / ((3 / 8) * r₀ - (5 / 16) * r₀) :=
          abs_linRamp_sub_le hab _ _
      _ ≤ ‖W₁ - W₂‖ / (r₀ / 16) := by
          rw [show (3 / 8) * r₀ - (5 / 16) * r₀ = r₀ / 16 by ring]
          exact div_le_div_of_nonneg_right (norm_sub_le_mathcalR X W₁ W₂) (by positivity)
      _ = (16 / r₀) * ‖W₁ - W₂‖ := by ring

private lemma farChi_props {m : ℕ} (X : Fin m → ℂ) {r₀ : ℝ} (hr₀_pos : 0 < r₀) :
    (∀ W, 0 ≤ farChi X r₀ W ∧ farChi X r₀ W ≤ 1) ∧
      (∀ W₁ W₂, |farChi X r₀ W₁ - farChi X r₀ W₂| ≤ (40 / r₀) * ‖W₁ - W₂‖) ∧
      (∀ {W}, mathcalR X W ≤ r₀ / 10 → farChi X r₀ W = 0) ∧
      (∀ {W}, r₀ / 8 ≤ mathcalR X W → farChi X r₀ W = 1) := by
  have hab : r₀ / 10 < r₀ / 8 := by linarith
  refine ⟨fun W ↦ linRamp_mem_Icc _ _ _, fun W₁ W₂ ↦ ?_,
    fun hW ↦ linRamp_of_le hab hW, fun hW ↦ linRamp_of_ge hab hW⟩
  calc |farChi X r₀ W₁ - farChi X r₀ W₂|
      ≤ |mathcalR X W₁ - mathcalR X W₂| / (r₀ / 8 - r₀ / 10) := abs_linRamp_sub_le hab _ _
    _ ≤ ‖W₁ - W₂‖ / (r₀ / 40) := by
        rw [show r₀ / 8 - r₀ / 10 = r₀ / 40 by ring]
        exact div_le_div_of_nonneg_right (norm_sub_le_mathcalR X W₁ W₂) (by positivity)
    _ = (40 / r₀) * ‖W₁ - W₂‖ := by ring

private lemma near_modKernel_bounds {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ} {E : Set ℂ}
    {r₀ c β β₀ : ℝ} (hc_nn : 0 ≤ c) (hr₀_pos : 0 < r₀) (hβ₀ : 0 ≤ β₀)
    {ω₁' : ℝ → ℝ} (hω₁'_pos : ∀ η > 0, 0 < ω₁' η)
    {ω : ℂ → ℝ → ℝ} (hω_le : ∀ Z, mathcalR X Z ≤ r₀ / 2 → ω Z = ω₁')
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω T ‖S - T‖ / ω T (mathcalR X T / 2)) 1)
    (h_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedDiskAt E (mathcalR X Z₀ / 4) Z₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖Ω S Z - Ω S Z₀‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
        min (ω Z₀ ‖S - Z₀‖ / ω Z₀ (mathcalR X Z₀ / 2)) 1 * (‖Z - Z₀‖ / ‖S - Z₀‖)) :
    let c_n := (1 + 2 * (16 / r₀) * 2 ^ β₀) * c
    (∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖modKernel (nearChi X r₀) Ω S T‖ ≤ (c_n / (mathcalR X S) ^ β) *
        min (posModulus ω₁' ‖S - T‖ / posModulus ω₁' (mathcalR X T / 2)) 1) ∧
    (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedDiskAt E (mathcalR X Z₀ / 4) Z₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖modKernel (nearChi X r₀) Ω S Z - modKernel (nearChi X r₀) Ω S Z₀‖ ≤
        (c_n / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
          min (posModulus ω₁' ‖S - Z₀‖ / posModulus ω₁' (mathcalR X Z₀ / 2)) 1 *
            (‖Z - Z₀‖ / ‖S - Z₀‖)) := by
  obtain ⟨hIcc, hlip, hzero, _⟩ := nearChi_props X hr₀_pos
  have hc_le : c ≤ (1 + 2 * (16 / r₀) * 2 ^ β₀) * c :=
    le_mul_of_one_le_left hc_nn (by linarith [show 0 ≤ 2 * (16 / r₀) * 2 ^ β₀ by positivity])
  refine ⟨fun S hS T hT ↦ modKernel_pt_bound hm hc_le
    hc_nn hIcc hω₁'_pos hS hT.2 ?_, fun Z₀ hZ₀ Z hZ S hS h2 ↦
    modKernel_diff_bound hm hX hc_nn hβ₀ (by positivity) hIcc hlip hω₁'_pos hZ₀ hS h2 ?_⟩
  · by_cases hge : (3 / 8) * r₀ ≤ mathcalR X T
    · exact Or.inl (hzero hge)
    · refine Or.inr fun hST ↦ ?_
      have hST_pos : 0 < ‖S - T‖ := norm_pos_iff.2 (sub_ne_zero.2 hST)
      have hRT2_pos : 0 < mathcalR X T / 2 := half_pos ((mathcalR_pos_iff hm T).2 hT.2)
      simpa [posModulus, hST_pos, hRT2_pos, hω_le T (by linarith)] using h_bdry S hS T hT
  · by_cases hge : r₀ / 2 ≤ mathcalR X Z₀
    · have hRZ : (3 / 8) * r₀ ≤ mathcalR X Z := by
        have h1 := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X Z₀ Z)).1
        rw [norm_sub_rev Z₀ Z] at h1; linarith [(mem_closedDiskAt_iff.1 hZ.1).2]
      exact Or.inl ⟨hzero hRZ, hzero (by linarith)⟩
    · refine Or.inr fun _ hSZ₀ ↦ ?_
      have hSZ₀_pos : 0 < ‖S - Z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hSZ₀)
      have hRZ₀2_pos : 0 < mathcalR X Z₀ / 2 := half_pos ((mathcalR_pos_iff hm Z₀).2 hZ₀.2)
      have hle : mathcalR X Z₀ ≤ r₀ / 2 := (lt_of_not_ge hge).le
      exact ⟨by simpa [posModulus, hSZ₀_pos, hRZ₀2_pos, hω_le Z₀ hle] using h_bdry S hS Z₀ hZ₀,
        by simpa [posModulus, hSZ₀_pos, hRZ₀2_pos, hω_le Z₀ hle] using h_diff Z₀ hZ₀ Z hZ S hS h2⟩

private lemma far_modKernel_bounds {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ} {E : Set ℂ}
    {r₀ c β β₀ : ℝ} (hc_nn : 0 ≤ c) (hr₀_pos : 0 < r₀) (hβ₀ : 0 ≤ β₀)
    {ω₁ ω₁' : ℝ → ℝ} (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    {ω : ℂ → ℝ → ℝ}
    (hω_le : ∀ Z, mathcalR X Z ≤ r₀ / 2 → ω Z = ω₁')
    (hω_gt : ∀ Z, r₀ / 2 < mathcalR X Z → ω Z = fun η ↦ ω₁ η + ω₁' η)
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω T ‖S - T‖ / ω T (mathcalR X T / 2)) 1)
    (h_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedDiskAt E (mathcalR X Z₀ / 4) Z₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖Ω S Z - Ω S Z₀‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
        min (ω Z₀ ‖S - Z₀‖ / ω Z₀ (mathcalR X Z₀ / 2)) 1 * (‖Z - Z₀‖ / ‖S - Z₀‖)) :
    let K_f := (ω₁ (r₀ / 4) + ω₁' (r₀ / 4)) / ω₁' ((r₀ / 16) / 2)
    let c_f := (1 + 2 * (40 / r₀) * 2 ^ β₀) * (K_f * c)
    let f_sum := fun η ↦ ω₁ η + ω₁' η
    (∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖modKernel (farChi X r₀) Ω S T‖ ≤ (c_f / (mathcalR X S) ^ β) *
        min (posModulus f_sum ‖S - T‖ / posModulus f_sum (mathcalR X T / 2)) 1) ∧
    (∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedDiskAt E (mathcalR X Z₀ / 4) Z₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖modKernel (farChi X r₀) Ω S Z - modKernel (farChi X r₀) Ω S Z₀‖ ≤
        (c_f / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
          min (posModulus f_sum ‖S - Z₀‖ / posModulus f_sum (mathcalR X Z₀ / 2)) 1 *
            (‖Z - Z₀‖ / ‖S - Z₀‖)) := by
  obtain ⟨hIcc, hlip, hzero, _⟩ := farChi_props X hr₀_pos
  let K_f : ℝ := (ω₁ (r₀ / 4) + ω₁' (r₀ / 4)) / ω₁' ((r₀ / 16) / 2)
  have hKf_nn : 0 ≤ K_f := div_nonneg
    (add_pos (hω₁_pos _ (by positivity)) (hω₁'_pos _ (by positivity))).le
    (hω₁'_pos _ (by positivity)).le
  have hc_eff_nn : 0 ≤ K_f * c := mul_nonneg hKf_nn hc_nn
  have hc_eff_le : K_f * c ≤ (1 + 2 * (40 / r₀) * 2 ^ β₀) * (K_f * c) :=
    le_mul_of_one_le_left hc_eff_nn (by linarith [show 0 ≤ 2 * (40 / r₀) * 2 ^ β₀ by positivity])
  have hf_sum_pos : ∀ η > 0, 0 < ω₁ η + ω₁' η := fun η hη ↦ add_pos (hω₁_pos η hη) (hω₁'_pos η hη)
  refine ⟨fun S hS T hT ↦ modKernel_pt_bound hm hc_eff_le
    hc_eff_nn hIcc hf_sum_pos hS hT.2 ?_, fun Z₀ hZ₀ Z hZ S hS h2 ↦
    modKernel_diff_bound hm hX hc_eff_nn hβ₀ (by positivity) hIcc hlip hf_sum_pos hZ₀ hS h2 ?_⟩
  · by_cases hle : mathcalR X T ≤ r₀ / 10
    · exact Or.inl (hzero hle)
    · refine Or.inr fun hST ↦ ?_
      have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS.2
      have hmin := min_piecewise_le_sum (ρ₀ := r₀ / 16) (by positivity) (by linarith)
        hω₁_pos hω₁_mono hω₁'_pos hω₁'_mono hω_le hω_gt (W := T) (by linarith)
        (norm_pos_iff.2 (sub_ne_zero.2 hST))
      exact ((h_bdry S hS T hT).trans (mul_le_mul_of_nonneg_left hmin
        (div_nonneg hc_nn (Real.rpow_nonneg hRS_pos.le β)))).trans_eq (by dsimp [K_f]; ring)
  · by_cases hle : mathcalR X Z₀ ≤ r₀ / 16
    · have hRZ : mathcalR X Z ≤ r₀ / 10 := by
        have h1 := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X Z Z₀)).1
        linarith [(mem_closedDiskAt_iff.1 hZ.1).2]
      exact Or.inl ⟨hzero hRZ, hzero (by linarith)⟩
    · refine Or.inr fun _ hSZ₀ ↦ ?_
      have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS.2
      have hRZ₀_pos : 0 < mathcalR X Z₀ := (mathcalR_pos_iff hm Z₀).2 hZ₀.2
      have hmin := min_piecewise_le_sum (ρ₀ := r₀ / 16) (by positivity) (by linarith)
        hω₁_pos hω₁_mono hω₁'_pos hω₁'_mono hω_le hω_gt (W := Z₀) (by linarith)
        (norm_pos_iff.2 (sub_ne_zero.2 hSZ₀))
      refine ⟨((h_bdry S hS Z₀ hZ₀).trans (mul_le_mul_of_nonneg_left hmin
        (div_nonneg hc_nn (Real.rpow_nonneg hRS_pos.le β)))).trans_eq (by dsimp [K_f]; ring),
        ((h_diff Z₀ hZ₀ Z hZ S hS h2).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmin (div_nonneg hc_nn (mul_nonneg
            (Real.rpow_nonneg hRS_pos.le β) (Real.rpow_nonneg hRZ₀_pos.le β₀))))
          (div_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq (by dsimp [K_f]; ring)⟩

private lemma sumModulus_props {ω₁ ω₁' : ℝ → ℝ}
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0)) (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2) :
    (∀ η > 0, 0 < ω₁ η + ω₁' η) ∧ MonotoneOn (fun η ↦ ω₁ η + ω₁' η) (Ioi 0) ∧
      BddAbove ((fun η ↦ ω₁ η + ω₁' η) '' Ioi 0) ∧
      IntervalIntegrable (fun η ↦ (ω₁ η + ω₁' η) / η) volume 0 2 := by
  refine ⟨fun η hη ↦ add_pos (hω₁_pos η hη) (hω₁'_pos η hη), hω₁_mono.add hω₁'_mono, ?_,
    (hω₁_int.add hω₁'_int).congr fun η _ ↦ by ring⟩
  obtain ⟨M₁, hM₁⟩ := hω₁_bdd; obtain ⟨M₁', hM₁'⟩ := hω₁'_bdd
  exact ⟨M₁ + M₁', fun _ ⟨η, hη, hy⟩ ↦ hy ▸ add_le_add (hM₁ ⟨η, hη, rfl⟩) (hM₁' ⟨η, hη, rfl⟩)⟩

/-- **Lemma 1 (piecewise corner-modulus corollary)** (`\label{contBikhIntCorPs}`,
`\eqref{DefOm-tsetrZ}`): interior boundary limit for kernels `Ω` satisfying local bounds with a
point-dependent modulus `ω Z` equal to `ω₁'` when `mathcalR X Z ≤ r₀ / 2` and `ω₁ + ω₁'` when
`r₀ / 2 < mathcalR X Z`. -/
theorem tendsto_circleIntegral_boundary_limit_piecewise {m : ℕ} (hm : 0 < m) {X : Fin m → ℂ}
    (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ Z ∈ closedBall (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) Z) volume)
    {r₀ c β β₀ : ℝ} (hr₀_pos : 0 < r₀) (hβ_nn : 0 ≤ β) (hβ_lt : β < 1) (hβ₀ : 0 ≤ β₀)
    {ω₁ ω₁' : ℝ → ℝ}
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    {ω : ℂ → ℝ → ℝ}
    (hω_le : ∀ Z, mathcalR X Z ≤ r₀ / 2 → ω Z = ω₁')
    (hω_gt : ∀ Z, r₀ / 2 < mathcalR X Z → ω Z = fun η ↦ ω₁ η + ω₁' η)
    (h_dom : ∀ Z ∈ ball (0 : ℂ) 1, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S Z‖ ≤ (c / (mathcalR X S) ^ β) * min (ω Z ‖S - Z‖ / ω Z (mathcalR X Z / 2)) 1)
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω T ‖S - T‖ / ω T (mathcalR X T / 2)) 1)
    (h_diff : ∀ Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ Z ∈ closedDiskAt (closedBall (0 : ℂ) 1) (mathcalR X Z₀ / 4) Z₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖Z - Z₀‖ ≤ ‖S - Z₀‖ →
      ‖Ω S Z - Ω S Z₀‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X Z₀) ^ β₀)) *
        min (ω Z₀ ‖S - Z₀‖ / ω Z₀ (mathcalR X Z₀ / 2)) 1 * (‖Z - Z₀‖ / ‖S - Z₀‖))
    {Z₀ : ℂ} (hZ₀ : Z₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X) :
    CircleIntegrable (fun S ↦ Ω S Z₀ / (S - Z₀)) 0 1 ∧
      HasCauchyPV (fun S ↦ Ω S Z₀) Z₀ (∮ S in C(0, 1), Ω S Z₀ / (S - Z₀)) ∧
      Tendsto (fun Z ↦ ∮ S in C(0, 1), Ω S Z / (S - Z)) (𝓝[ball (0 : ℂ) 1] Z₀)
        (𝓝 (cauchyPV (fun S ↦ Ω S Z₀) Z₀)) := by
  have hc_nn : 0 ≤ c := nonneg_of_piecewise_bdry hm hω₁_pos hω₁'_pos hω_le hω_gt h_bdry
  by_cases hZ₀_near : mathcalR X Z₀ ≤ (9 / 32) * r₀
  · obtain ⟨hp_pos, hp_mono, hp_bdd, hp_int, hp_lim⟩ :=
      posModulus_props hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
    obtain ⟨hIcc, _, hzero, hone⟩ := nearChi_props X hr₀_pos
    obtain ⟨h_bdry_n, h_diff_n⟩ := near_modKernel_bounds hm hX hc_nn hr₀_pos hβ₀ hω₁'_pos
      hω_le h_bdry h_diff
    let c_n : ℝ := (1 + 2 * (16 / r₀) * 2 ^ β₀) * c
    have h_dom_n : ∀ Z ∈ ball (0 : ℂ) 1, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ‖modKernel (nearChi X r₀) Ω S Z‖ ≤ (c_n / (mathcalR X S) ^ β) *
          min (posModulus ω₁' ‖S - Z‖ / posModulus ω₁' (mathcalR X Z / 2)) 1 := by
      intro Z hZ S hS
      have hZ_not : Z ∉ cornerSet X := fun hmem ↦ by
        obtain ⟨k, rfl⟩ := (mem_cornerSet_iff X Z).1 hmem
        linarith [mem_sphere_zero_iff_norm.1 (hX k), mem_ball_zero_iff.1 hZ]
      refine modKernel_pt_bound hm (le_mul_of_one_le_left hc_nn
        (le_add_of_nonneg_right (by positivity))) hc_nn hIcc
        hω₁'_pos hS hZ_not ?_
      by_cases hge : (3 / 8) * r₀ ≤ mathcalR X Z
      · exact Or.inl (hzero hge)
      · refine Or.inr fun hSZ ↦ ?_
        have hSZ_pos : 0 < ‖S - Z‖ := norm_pos_iff.2 (sub_ne_zero.2 hSZ)
        have hRZ2_pos : 0 < mathcalR X Z / 2 := half_pos ((mathcalR_pos_iff hm Z).2 hZ_not)
        simpa [posModulus, hSZ_pos, hRZ2_pos, hω_le Z (by linarith)] using h_dom Z hZ S hS
    have hres := tendsto_circleIntegral_boundary_limit hm hX
      (fun Z hZ ↦ modKernel_meas (hΩ_meas Z hZ)) hβ_nn hβ_lt hβ₀ hp_pos hp_mono hp_lim hp_pos
      hp_mono hp_bdd hp_int hp_pos hp_mono hp_bdd hp_lim h_dom_n h_bdry_n h_diff_n hZ₀
    have hχZ₀ : nearChi X r₀ Z₀ = 1 := hone (by linarith)
    rw [modKernel_div_sub_of_one hχZ₀, hasCauchyPV_def, modKernel_truncCauchy_of_one hχZ₀,
      ← hasCauchyPV_def, cauchyPV_def, modKernel_truncCauchy_of_one hχZ₀, ← cauchyPV_def] at hres
    refine ⟨hres.1, hres.2.1, hres.2.2.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds Z₀
      (by positivity : 0 < r₀ / 32))] with Z hZ
    have hRZ : mathcalR X Z ≤ (5 / 16) * r₀ := by
      have h1 := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X Z Z₀)).1
      linarith [mem_ball_iff_norm.1 hZ]
    rw [modKernel_div_sub_of_one (hone hRZ)]
  · obtain ⟨hsum_pos, hsum_mono, hsum_bdd, hsum_int⟩ := sumModulus_props hω₁_pos hω₁_mono hω₁_bdd
      hω₁_int hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
    obtain ⟨hp_pos, hp_mono, hp_bdd, hp_int, hp_lim⟩ :=
      posModulus_props hsum_pos hsum_mono hsum_bdd hsum_int
    obtain ⟨hIcc, _, hzero, hone⟩ := farChi_props X hr₀_pos
    obtain ⟨h_bdry_f, h_diff_f⟩ := far_modKernel_bounds hm hX hc_nn hr₀_pos hβ₀ hω₁_pos hω₁_mono
      hω₁'_pos hω₁'_mono hω_le hω_gt h_bdry h_diff
    let K_f : ℝ := (ω₁ (r₀ / 4) + ω₁' (r₀ / 4)) / ω₁' ((r₀ / 16) / 2)
    let c_f : ℝ := (1 + 2 * (40 / r₀) * 2 ^ β₀) * (K_f * c)
    have hc_eff_nn : 0 ≤ K_f * c := mul_nonneg (div_nonneg
      (add_pos (hω₁_pos _ (by positivity)) (hω₁'_pos _ (by positivity))).le
      (hω₁'_pos _ (by positivity)).le) hc_nn
    have h_dom_f : ∀ Z ∈ ball (0 : ℂ) 1, ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X,
        ‖modKernel (farChi X r₀) Ω S Z‖ ≤ (c_f / (mathcalR X S) ^ β) *
          min (posModulus (fun η ↦ ω₁ η + ω₁' η) ‖S - Z‖ /
            posModulus (fun η ↦ ω₁ η + ω₁' η) (mathcalR X Z / 2)) 1 := by
      intro Z hZ S hS
      have hZ_not : Z ∉ cornerSet X := fun hmem ↦ by
        obtain ⟨k, rfl⟩ := (mem_cornerSet_iff X Z).1 hmem
        linarith [mem_sphere_zero_iff_norm.1 (hX k), mem_ball_zero_iff.1 hZ]
      refine modKernel_pt_bound hm (le_mul_of_one_le_left hc_eff_nn
        (le_add_of_nonneg_right (by positivity))) hc_eff_nn
        hIcc hsum_pos hS hZ_not ?_
      by_cases hle : mathcalR X Z ≤ r₀ / 10
      · exact Or.inl (hzero hle)
      · refine Or.inr fun hSZ ↦ ?_
        have hRS_pos : 0 < mathcalR X S := (mathcalR_pos_iff hm S).2 hS.2
        have hmin := min_piecewise_le_sum (ρ₀ := r₀ / 16) (by positivity) (by linarith)
          hω₁_pos hω₁_mono hω₁'_pos hω₁'_mono hω_le hω_gt (W := Z) (by linarith)
          (norm_pos_iff.2 (sub_ne_zero.2 hSZ))
        exact ((h_dom Z hZ S hS).trans (mul_le_mul_of_nonneg_left hmin
          (div_nonneg hc_nn (Real.rpow_nonneg hRS_pos.le β)))).trans_eq (by dsimp [K_f]; ring)
    have hres := tendsto_circleIntegral_boundary_limit hm hX
      (fun Z hZ ↦ modKernel_meas (hΩ_meas Z hZ)) hβ_nn hβ_lt hβ₀ hp_pos hp_mono hp_lim hp_pos
      hp_mono hp_bdd hp_int hp_pos hp_mono hp_bdd hp_lim h_dom_f h_bdry_f h_diff_f hZ₀
    have hχZ₀ : farChi X r₀ Z₀ = 1 := hone (by linarith [lt_of_not_ge hZ₀_near])
    rw [modKernel_div_sub_of_one hχZ₀, hasCauchyPV_def, modKernel_truncCauchy_of_one hχZ₀,
      ← hasCauchyPV_def, cauchyPV_def, modKernel_truncCauchy_of_one hχZ₀, ← cauchyPV_def] at hres
    refine ⟨hres.1, hres.2.1, hres.2.2.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds Z₀
      (by positivity : 0 < r₀ / 32))] with Z hZ
    have hRZ : r₀ / 8 ≤ mathcalR X Z := by
      have h1 := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X Z Z₀)).2
      linarith [mem_ball_iff_norm.1 hZ, lt_of_not_ge hZ₀_near]
    rw [modKernel_div_sub_of_one (hone hRZ)]

private lemma posModulus_osc_eq {f : ℝ → ℝ} {r β₀ ε : ℝ} (hr : 0 < r) (hε_nn : 0 ≤ ε)
    (hε_le2 : ε ≤ 2) :
    ε / r ^ (1 + β₀) +
      (ε / (r ^ β₀ * posModulus f (r / 2))) * (∫ η in ε..2, posModulus f η / η ^ 2) +
      (1 / posModulus f (r / 2)) *
        ((∫ η in (0 : ℝ)..ε, posModulus f η / η) +
          ε * (∫ η in ε..2, posModulus f η / η ^ 2)) =
    ε / r ^ (1 + β₀) +
      (ε / (r ^ β₀ * f (r / 2))) * (∫ η in ε..2, f η / η ^ 2) +
      (1 / f (r / 2)) *
        ((∫ η in (0 : ℝ)..ε, f η / η) + ε * (∫ η in ε..2, f η / η ^ 2)) := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hi1 : ∫ η in (0 : ℝ)..ε, posModulus f η / η = ∫ η in (0 : ℝ)..ε, f η / η :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
      rw [uIoc_of_le hε_nn] at hη; simp [posModulus, hη.1])
  rcases eq_or_lt_of_le hε_nn with rfl | hε_pos
  · simp [posModulus, hr2]
  · have hi2 : ∫ η in ε..2, posModulus f η / η ^ 2 = ∫ η in ε..2, f η / η ^ 2 :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun η hη ↦ by
        rw [uIoc_of_le hε_le2] at hη; simp [posModulus, hε_pos.trans hη.1])
    rw [hi1, hi2]; simp only [posModulus, hr2, ↓reduceIte]

/-- **Lemma 2 (piecewise corner-modulus quantitative estimate)** (`\label{BoDiffBikhIntCorPs}`,
`\eqref{DiffBoudIntCo}`, `\eqref{DefOm-tsetrZ}`): quantitative boundary oscillation bound for
kernels `Ω` with a point-dependent modulus `ω T` equal to `ω₁'` on `mathcalR X T ≤ r₀ / 2` and
`ω₁ + ω₁'` on `r₀ / 2 < mathcalR X T`. -/
theorem exists_bound_diff_circleIntegral_sdiff_cornerNbhd_piecewise {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) T) volume)
    {r₀ c β β₀ : ℝ} (hr₀_pos : 0 < r₀) (hβ_nn : 0 ≤ β) (hβ_lt : β < 1) (hβ₀ : 0 ≤ β₀)
    {ω₁ ω₁' : ℝ → ℝ}
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    {ω : ℂ → ℝ → ℝ}
    (hω_le : ∀ Z, mathcalR X Z ≤ r₀ / 2 → ω Z = ω₁')
    (hω_gt : ∀ Z, r₀ / 2 < mathcalR X Z → ω Z = fun η ↦ ω₁ η + ω₁' η)
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω T ‖S - T‖ / ω T (mathcalR X T / 2)) 1)
    (h_diff : ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X T₀ / 4) T₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖T - T₀‖ ≤ ‖S - T₀‖ →
      ‖Ω S T - Ω S T₀‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X T₀) ^ β₀)) *
        min (ω T₀ ‖S - T₀‖ / ω T₀ (mathcalR X T₀ / 2)) 1 * (‖T - T₀‖ / ‖S - T₀‖)) :
    ∃ C ≥ 0, ∀ r : ℝ, 0 < r → r < mathcalR0 X / 4 →
      ∀ T ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
      ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerNbhd (sphere (0 : ℂ) 1) r X,
      ‖T - T₀‖ ≤ r / 8 →
      ‖(∮ S in C(0, 1), Ω S T / (S - T)) - (∮ S in C(0, 1), Ω S T₀ / (S - T₀))‖ ≤
        (C / r ^ β) * max
          (‖T - T₀‖ / r ^ (1 + β₀) +
            (‖T - T₀‖ / (r ^ β₀ * ω₁' (r / 2))) * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2) +
            (1 / ω₁' (r / 2)) *
              ((∫ η in (0 : ℝ)..‖T - T₀‖, ω₁' η / η) +
                ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2)))
          (‖T - T₀‖ / r ^ (1 + β₀) +
            (‖T - T₀‖ / (r ^ β₀ * (ω₁ (r / 2) + ω₁' (r / 2)))) *
              (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2) +
            (1 / (ω₁ (r / 2) + ω₁' (r / 2))) *
              ((∫ η in (0 : ℝ)..‖T - T₀‖, (ω₁ η + ω₁' η) / η) +
                ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2))) := by
  have hc_nn : 0 ≤ c := nonneg_of_piecewise_bdry hm hω₁_pos hω₁'_pos hω_le hω_gt h_bdry
  obtain ⟨hp'_pos, hp'_mono, hp'_bdd, hp'_int, _⟩ :=
    posModulus_props hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
  obtain ⟨hsum_pos, hsum_mono, hsum_bdd, hsum_int⟩ := sumModulus_props hω₁_pos hω₁_mono hω₁_bdd
    hω₁_int hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
  obtain ⟨hp_pos, hp_mono, hp_bdd, hp_int, _⟩ :=
    posModulus_props hsum_pos hsum_mono hsum_bdd hsum_int
  obtain ⟨h_bdry_n, h_diff_n⟩ := near_modKernel_bounds hm hX hc_nn hr₀_pos hβ₀ hω₁'_pos
    hω_le h_bdry h_diff
  obtain ⟨h_bdry_f, h_diff_f⟩ := far_modKernel_bounds hm hX hc_nn hr₀_pos hβ₀ hω₁_pos hω₁_mono
    hω₁'_pos hω₁'_mono hω_le hω_gt h_bdry h_diff
  obtain ⟨C_n, hC_n_nn, hC_n⟩ := exists_bound_diff_circleIntegral_sdiff_cornerNbhd hm hX hX_inj
    (fun T hT ↦ modKernel_meas (hΩ_meas T hT)) hβ_nn hβ_lt hβ₀ hp'_pos hp'_mono hp'_bdd hp'_int
    hp'_pos hp'_mono hp'_bdd h_bdry_n h_diff_n
  obtain ⟨C_f, hC_f_nn, hC_f⟩ := exists_bound_diff_circleIntegral_sdiff_cornerNbhd hm hX hX_inj
    (fun T hT ↦ modKernel_meas (hΩ_meas T hT)) hβ_nn hβ_lt hβ₀ hp_pos hp_mono hp_bdd hp_int
    hp_pos hp_mono hp_bdd h_bdry_f h_diff_f
  obtain ⟨_, _, _, hone_n⟩ := nearChi_props X hr₀_pos
  obtain ⟨_, _, _, hone_f⟩ := farChi_props X hr₀_pos
  have hosc_nn : ∀ (f : ℝ → ℝ) (hf_pos : ∀ η > 0, 0 < f η) {r ε : ℝ},
      0 < r → 0 ≤ ε → ε ≤ 2 →
      0 ≤ ε / r ^ (1 + β₀) + (ε / (r ^ β₀ * f (r / 2))) * (∫ η in ε..2, f η / η ^ 2) +
        (1 / f (r / 2)) * ((∫ η in (0 : ℝ)..ε, f η / η) + ε * (∫ η in ε..2, f η / η ^ 2)) := by
    intro f hf_pos r ε hr_pos hε_nn hε_le2
    rcases eq_or_lt_of_le hε_nn with rfl | hpos
    · simp
    · have hsq_nn : 0 ≤ ∫ η in ε..2, f η / η ^ 2 :=
        intervalIntegral.integral_nonneg hε_le2 fun η hη ↦
          div_nonneg (hf_pos η (hpos.trans_le hη.1)).le (sq_nonneg η)
      have hd_nn : 0 ≤ ∫ η in (0 : ℝ)..ε, f η / η :=
        intervalIntegral.integral_nonneg hpos.le fun η hη ↦
          if h0 : η = 0 then by simp [h0]
          else div_nonneg (hf_pos η (lt_of_le_of_ne hη.1 (Ne.symm h0))).le hη.1
      have := hf_pos (r / 2) (half_pos hr_pos); positivity
  refine ⟨max C_n C_f, hC_n_nn.trans (le_max_left _ _), fun r hr_pos hr_lt T hT T₀ hT₀ hε_le ↦ ?_⟩
  have hε_le2 : ‖T - T₀‖ ≤ 2 := by
    linarith [norm_sub_le T T₀, mem_sphere_zero_iff_norm.1 hT.1, mem_sphere_zero_iff_norm.1 hT₀.1]
  have hRT := lt_mathcalR_of_mem_sdiff_cornerNbhd hm hT
  have hRT₀ := lt_mathcalR_of_mem_sdiff_cornerNbhd hm hT₀
  have hfar_case : r₀ / 8 ≤ mathcalR X T → r₀ / 8 ≤ mathcalR X T₀ →
      ‖(∮ S in C(0, 1), Ω S T / (S - T)) - (∮ S in C(0, 1), Ω S T₀ / (S - T₀))‖ ≤
        (max C_n C_f / r ^ β) * max
          (‖T - T₀‖ / r ^ (1 + β₀) +
            (‖T - T₀‖ / (r ^ β₀ * ω₁' (r / 2))) * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2) +
            (1 / ω₁' (r / 2)) *
              ((∫ η in (0 : ℝ)..‖T - T₀‖, ω₁' η / η) +
                ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, ω₁' η / η ^ 2)))
          (‖T - T₀‖ / r ^ (1 + β₀) +
            (‖T - T₀‖ / (r ^ β₀ * (ω₁ (r / 2) + ω₁' (r / 2)))) *
              (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2) +
            (1 / (ω₁ (r / 2) + ω₁' (r / 2))) *
              ((∫ η in (0 : ℝ)..‖T - T₀‖, (ω₁ η + ω₁' η) / η) +
                ‖T - T₀‖ * (∫ η in ‖T - T₀‖..2, (ω₁ η + ω₁' η) / η ^ 2))) := fun h1 h2 ↦ by
    have hbd := hC_f r hr_pos hr_lt T hT T₀ hT₀ hε_le
    rw [modKernel_div_sub_of_one (hone_f h1), modKernel_div_sub_of_one (hone_f h2),
      posModulus_osc_eq hr_pos (norm_nonneg _) hε_le2] at hbd
    exact hbd.trans (mul_le_mul (div_le_div_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hr_pos.le β)) (le_max_right _ _)
      (hosc_nn _ hsum_pos hr_pos (norm_nonneg _) hε_le2)
      (div_nonneg (hC_n_nn.trans (le_max_left _ _)) (Real.rpow_nonneg hr_pos.le β)))
  by_cases hr_far : r₀ / 4 ≤ r
  · exact hfar_case (by linarith) (by linarith)
  · by_cases hT₀_near : mathcalR X T₀ ≤ (9 / 32) * r₀
    · have h1 : mathcalR X T ≤ (5 / 16) * r₀ := by
        have hlip := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X T T₀)).1; linarith
      have hbd := hC_n r hr_pos hr_lt T hT T₀ hT₀ hε_le
      rw [modKernel_div_sub_of_one (hone_n h1), modKernel_div_sub_of_one (hone_n (by linarith)),
        posModulus_osc_eq hr_pos (norm_nonneg _) hε_le2] at hbd
      exact hbd.trans (mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hr_pos.le β)) (le_max_left _ _)
        (hosc_nn _ hω₁'_pos hr_pos (norm_nonneg _) hε_le2)
        (div_nonneg (hC_n_nn.trans (le_max_left _ _)) (Real.rpow_nonneg hr_pos.le β)))
    · have h1 : r₀ / 8 ≤ mathcalR X T := by
        have hlip := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X T T₀)).2
        linarith [lt_of_not_ge hr_far, lt_of_not_ge hT₀_near]
      exact hfar_case h1 (by linarith [lt_of_not_ge hT₀_near])

/-- **Lemma 2 (piecewise corner-modulus continuity)** (`\label{BoDiffBikhIntCorPs}`,
`\eqref{DefOm-tsetrZ}`): continuity on `sphere 0 1 \ cornerSet X` of
`T ↦ ∮ S in C(0, 1), Ω S T / (S - T)` under point-dependent piecewise moduli. -/
theorem continuousOn_circleIntegral_sdiff_cornerSet_piecewise {m : ℕ} (hm : 0 < m)
    {X : Fin m → ℂ} (hX : ∀ j, X j ∈ sphere (0 : ℂ) 1) (hX_inj : Function.Injective X)
    {Ω : ℂ → ℂ → ℂ}
    (hΩ_meas : ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      AEStronglyMeasurable (fun θ ↦ Ω (circleMap 0 1 θ) T) volume)
    {r₀ c β β₀ : ℝ} (hr₀_pos : 0 < r₀) (hβ_nn : 0 ≤ β) (hβ_lt : β < 1) (hβ₀ : 0 ≤ β₀)
    {ω₁ ω₁' : ℝ → ℝ}
    (hω₁_pos : ∀ η > 0, 0 < ω₁ η) (hω₁_mono : MonotoneOn ω₁ (Ioi 0))
    (hω₁_bdd : BddAbove (ω₁ '' Ioi 0))
    (hω₁_int : IntervalIntegrable (fun η ↦ ω₁ η / η) volume 0 2)
    (hω₁'_pos : ∀ η > 0, 0 < ω₁' η) (hω₁'_mono : MonotoneOn ω₁' (Ioi 0))
    (hω₁'_bdd : BddAbove (ω₁' '' Ioi 0))
    (hω₁'_int : IntervalIntegrable (fun η ↦ ω₁' η / η) volume 0 2)
    {ω : ℂ → ℝ → ℝ}
    (hω_le : ∀ Z, mathcalR X Z ≤ r₀ / 2 → ω Z = ω₁')
    (hω_gt : ∀ Z, r₀ / 2 < mathcalR X Z → ω Z = fun η ↦ ω₁ η + ω₁' η)
    (h_bdry : ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, ∀ T ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ‖Ω S T‖ ≤ (c / (mathcalR X S) ^ β) * min (ω T ‖S - T‖ / ω T (mathcalR X T / 2)) 1)
    (h_diff : ∀ T₀ ∈ sphere (0 : ℂ) 1 \ cornerSet X,
      ∀ T ∈ closedDiskAt (sphere (0 : ℂ) 1) (mathcalR X T₀ / 4) T₀ \ cornerSet X,
      ∀ S ∈ sphere (0 : ℂ) 1 \ cornerSet X, 2 * ‖T - T₀‖ ≤ ‖S - T₀‖ →
      ‖Ω S T - Ω S T₀‖ ≤ (c / ((mathcalR X S) ^ β * (mathcalR X T₀) ^ β₀)) *
        min (ω T₀ ‖S - T₀‖ / ω T₀ (mathcalR X T₀ / 2)) 1 * (‖T - T₀‖ / ‖S - T₀‖)) :
    ContinuousOn (fun T ↦ ∮ S in C(0, 1), Ω S T / (S - T))
      (sphere (0 : ℂ) 1 \ cornerSet X) := by
  have hc_nn : 0 ≤ c := nonneg_of_piecewise_bdry hm hω₁_pos hω₁'_pos hω_le hω_gt h_bdry
  obtain ⟨hp'_pos, hp'_mono, hp'_bdd, hp'_int, hp'_lim⟩ :=
    posModulus_props hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
  obtain ⟨hsum_pos, hsum_mono, hsum_bdd, hsum_int⟩ := sumModulus_props hω₁_pos hω₁_mono hω₁_bdd
    hω₁_int hω₁'_pos hω₁'_mono hω₁'_bdd hω₁'_int
  obtain ⟨hp_pos, hp_mono, hp_bdd, hp_int, hp_lim⟩ :=
    posModulus_props hsum_pos hsum_mono hsum_bdd hsum_int
  obtain ⟨h_bdry_n, h_diff_n⟩ := near_modKernel_bounds hm hX hc_nn hr₀_pos hβ₀ hω₁'_pos
    hω_le h_bdry h_diff
  obtain ⟨h_bdry_f, h_diff_f⟩ := far_modKernel_bounds hm hX hc_nn hr₀_pos hβ₀ hω₁_pos hω₁_mono
    hω₁'_pos hω₁'_mono hω_le hω_gt h_bdry h_diff
  have hcont_n := continuousOn_circleIntegral_sdiff_cornerSet hm hX hX_inj
    (fun T hT ↦ modKernel_meas (hΩ_meas T hT)) hβ_nn hβ_lt hβ₀ hp'_pos hp'_mono hp'_bdd hp'_int
    hp'_pos hp'_mono hp'_bdd hp'_lim h_bdry_n h_diff_n
  have hcont_f := continuousOn_circleIntegral_sdiff_cornerSet hm hX hX_inj
    (fun T hT ↦ modKernel_meas (hΩ_meas T hT)) hβ_nn hβ_lt hβ₀ hp_pos hp_mono hp_bdd hp_int
    hp_pos hp_mono hp_bdd hp_lim h_bdry_f h_diff_f
  obtain ⟨_, _, _, hone_n⟩ := nearChi_props X hr₀_pos
  obtain ⟨_, _, _, hone_f⟩ := farChi_props X hr₀_pos
  intro T₀ hT₀
  by_cases hT₀_near : mathcalR X T₀ ≤ (9 / 32) * r₀
  · refine (hcont_n T₀ hT₀).congr_of_eventuallyEq ?_ (by
      rw [modKernel_div_sub_of_one (hone_n (by linarith))])
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds T₀
      (by positivity : 0 < r₀ / 32))] with T hT
    have hRT : mathcalR X T ≤ (5 / 16) * r₀ := by
      have h1 := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X T T₀)).1
      linarith [mem_ball_iff_norm.1 hT]
    rw [modKernel_div_sub_of_one (hone_n hRT)]
  · refine (hcont_f T₀ hT₀).congr_of_eventuallyEq ?_
      (by rw [modKernel_div_sub_of_one (hone_f (by linarith [lt_of_not_ge hT₀_near]))])
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds T₀
      (by positivity : 0 < r₀ / 32))] with T hT
    have hRT : r₀ / 8 ≤ mathcalR X T := by
      have h1 := (abs_sub_le_iff.1 (norm_sub_le_mathcalR X T T₀)).2
      linarith [mem_ball_iff_norm.1 hT, lt_of_not_ge hT₀_near]
    rw [modKernel_div_sub_of_one (hone_f hRT)]

end PiecewiseModulus

end Papers.arxiv_2504_17351
