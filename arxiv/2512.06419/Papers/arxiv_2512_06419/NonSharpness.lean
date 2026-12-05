/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sujoy Majumder,
   Nabadwip Sarkar, Ming-Sheng Liu, "Multidimensional analogues of the improved Bohr's
   inequality", arXiv:2512.06419, https://arxiv.org/abs/2512.06419. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06419.Defs
public import Papers.arxiv_2512_06419.Background1D
public import Papers.arxiv_2512_06419.PolydiskLemmas
public import PaperLib.Analysis.SeveralComplexVariables.BohrRadius.Defs

/-!
# Dimension-$n \ge 2$ Non-Sharpness Theorems for `arXiv:2512.06419`

Formalizes zero-`sorry`, standard-Lean-axioms disproofs of all six multidimensional sharpness
claims in `arXiv:2512.06419` (`P4-Aha_Maj_Sar-25-11-2025.tex:196-218, 428-599`) on the unit
polydisc `IsBoundedByOneOnPolydisc n` whenever `n ≥ 2`:

* `Papers.arxiv_2512_06419.theorem2_1_not_sharp_coeff_ge_two` and
  `theorem2_1_coeff_sharpness_ge_two_refutation`: `lam₁` enlarges to `16 * lam₁`.
* `Papers.arxiv_2512_06419.theorem2_2_not_sharp_coeff_ge_two` and
  `theorem2_2_coeff_sharpness_ge_two_refutation`: `lam₂` enlarges to `16 * lam₂`.
* `Papers.arxiv_2512_06419.theorem2_3_not_sharp_coeff_ge_two` and
  `theorem2_3_coeff_sharpness_ge_two_refutation`: `p₀` enlarges to `4 * p₀`.
* `Papers.arxiv_2512_06419.theorem2_1_not_sharp_radius_ge_two` and
  `theorem2_1_radius_sharpness_ge_two_refutation`: radius `1/(3n)` enlarges to `11 / (30 * n)`.
* `Papers.arxiv_2512_06419.theorem2_2_not_sharp_radius_ge_two` and
  `theorem2_2_radius_sharpness_ge_two_refutation`: radius `1/(3n)` enlarges to `11 / (30 * n)`.
* `Papers.arxiv_2512_06419.theorem2_3_not_sharp_radius_ge_two` and
  `theorem2_3_radius_sharpness_ge_two_refutation`: radius `r₀/n` enlarges to `6 * r₀ / (5 * n)`.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_06419

private lemma mobius_le_of_le {a t₁ t₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ht1 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (_ht2 : t₂ < 1) :
    (a + t₁) / (1 + a * t₁) ≤ (a + t₂) / (1 + a * t₂) := by
  have ht2_nn : 0 ≤ t₂ := ht1.trans ht12
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht12) (by nlinarith : 0 ≤ 1 - a ^ 2)]

private lemma area_quarter_bd {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {r : Fin n → ℝ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 1 / Real.sqrt 2)
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ ρ / (n : ℝ)) :
    polydiscAreaSum f r ≤
      (1 / 4 : ℝ) * (ρ ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * ρ ^ 2) ^ 2) := by
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let u : ℝ := ρ / 2
  have hu0 : 0 ≤ u := div_nonneg hρ0 (by norm_num)
  have hu_le : u ≤ ρ := div_le_self hρ0 (by norm_num)
  have hr' : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ u := fun j ↦
    ⟨(hr j).1, (hr j).2.trans (div_le_div_of_nonneg_left hρ0 (by norm_num) hn_ge)⟩
  have hbd := polydiscAreaSum_le_of_le_inv_sqrt_two hf hr' hu0 (hu_le.trans hρ2)
  have hρ1 : ρ < 1 := hρ2.trans_lt ((div_lt_one (by positivity)).mpr
    (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)))
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have ha2 : ‖f 0‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha1
  have hden1 : 0 < 1 - ‖f 0‖ ^ 2 * ρ ^ 2 := by nlinarith [sq_nonneg ρ, sq_nonneg ‖f 0‖]
  have hden2 : 1 - ‖f 0‖ ^ 2 * ρ ^ 2 ≤ 1 - ‖f 0‖ ^ 2 * u ^ 2 := by
    have husq : u ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hu0 hu_le 2
    nlinarith [sq_nonneg ‖f 0‖]
  have hden_sq : (1 - ‖f 0‖ ^ 2 * ρ ^ 2) ^ 2 ≤ (1 - ‖f 0‖ ^ 2 * u ^ 2) ^ 2 :=
    pow_le_pow_left₀ hden1.le hden2 2
  have husq_eq : u ^ 2 = (1 / 4 : ℝ) * ρ ^ 2 := by dsimp [u]; ring
  calc polydiscAreaSum f r
      ≤ u ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * u ^ 2) ^ 2 := hbd
    _ ≤ u ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * ρ ^ 2) ^ 2 :=
        div_le_div₀ (by positivity) le_rfl (sq_pos_of_pos hden1) hden_sq
    _ = (1 / 4 : ℝ) * (ρ ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * ρ ^ 2) ^ 2) := by
        rw [husq_eq]; ring

private lemma tail_le_quarter_n_one_third {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hz : ∀ j : Fin n, ‖z j‖ ≤ ρ / (n : ℝ)) :
    (ρ / (n : ℝ) ≤ ‖f 0‖ →
      polydiscTailMajorant f z ≤ ρ / Real.sqrt 2 * (1 - ‖f 0‖ ^ 2) / (1 - ‖f 0‖ * ρ)) ∧
    (‖f 0‖ < ρ / (n : ℝ) →
      polydiscTailMajorant f z ≤
        ρ / Real.sqrt 2 * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - ρ ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let u : ℝ := ρ / (n : ℝ)
  have hu0 : 0 < u := div_pos hρ0 hn_pos
  have hu1 : u < 1 := (div_le_self hρ0.le (by linarith)).trans_lt hρ1
  have hrad := polydiscTailMajorant_le_radial hf.differentiableOn hz hu1
  have hlem := lemma1_part_c (by omega) hf hu0.le hu1
  have hsqrt2 : Real.sqrt 2 ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_ge
  have hnu_le : Real.sqrt (n : ℝ) * u ≤ ρ / Real.sqrt 2 := by
    have heq : Real.sqrt (n : ℝ) * u = ρ / Real.sqrt (n : ℝ) := by
      dsimp [u]
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity),
        mul_right_comm, Real.mul_self_sqrt hn_pos.le, mul_comm]
    rw [heq]
    exact div_le_div_of_nonneg_left hρ0.le (Real.sqrt_pos.mpr (by norm_num)) hsqrt2
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hdom : (n : ℝ) * ‖f 0‖ * u < 1 := by
      rw [show (n : ℝ) * ‖f 0‖ * u = ‖f 0‖ * ρ by dsimp [u]; field_simp [hn_pos.ne']]
      nlinarith [norm_nonneg (f 0)]
    have hden : 1 - (n : ℝ) * ‖f 0‖ * u = 1 - ‖f 0‖ * ρ := by
      dsimp [u]; field_simp [hn_pos.ne']
    refine (hrad.trans (hlem.1 h1 hdom)).trans ?_
    rw [hden]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnu_le (by nlinarith [norm_nonneg (f 0)]))
      (by nlinarith [norm_nonneg (f 0)])
  · have hnusq : (n : ℝ) * u ^ 2 ≤ ρ ^ 2 := by
      rw [show (n : ℝ) * u ^ 2 = ρ ^ 2 / (n : ℝ) by dsimp [u]; field_simp [hn_pos.ne']]
      exact div_le_self (sq_nonneg ρ) (by linarith)
    have hdom : (n : ℝ) * u ^ 2 < 1 := hnusq.trans_lt (by nlinarith)
    have hden_pos : 0 < 1 - ρ ^ 2 := by nlinarith
    have hden_le : Real.sqrt (1 - ρ ^ 2) ≤ Real.sqrt (1 - (n : ℝ) * u ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    refine (hrad.trans (hlem.2 h2 hdom)).trans ?_
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hnu_le (Real.sqrt_nonneg _))
      (Real.sqrt_pos.mpr hden_pos) hden_le

private lemma area_quarter_one_third_bd {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {r : Fin n → ℝ}
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / (3 * (n : ℝ))) :
    (16 / 9 : ℝ) * polydiscAreaSum f r ≤ 16 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 ∧
      ∀ lam : ℝ, 0 ≤ lam → (16 * lam) * (polydiscAreaSum f r) ^ 2 ≤
        81 * lam * (1 - ‖f 0‖ ^ 2) ^ 4 / (9 - ‖f 0‖ ^ 2) ^ 4 := by
  have h13 : (1 / 3 : ℝ) ≤ 1 / Real.sqrt 2 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num))
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 3 ^ 2)).le
  have hr' : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ (1 / 3 : ℝ) / (n : ℝ) := fun j ↦
    ⟨(hr j).1, (hr j).2.trans_eq (by ring)⟩
  have harea : polydiscAreaSum f r ≤
      (1 / 4 : ℝ) * (9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2) := by
    refine (area_quarter_bd hn hf (by norm_num) h13 hr').trans_eq ?_
    have h1 : 0 < 1 - ‖f 0‖ ^ 2 * (1 / 3 : ℝ) ^ 2 := by
      nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)]
    have h2 : 0 < 9 - ‖f 0‖ ^ 2 := by nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)]
    congr 1
    rw [div_eq_div_iff (pow_ne_zero 2 h1.ne') (pow_ne_zero 2 h2.ne')]
    ring
  have harea_le : polydiscAreaSum f r ≤ 9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 :=
    harea.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
  have ha16 : (16 / 9 : ℝ) * polydiscAreaSum f r ≤
      16 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 :=
    (mul_le_mul_of_nonneg_left harea_le (by norm_num)).trans_eq (by ring)
  have harea_sq : (polydiscAreaSum f r) ^ 2 ≤
      ((1 / 4 : ℝ) * (9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (polydiscAreaSum_nonneg f r) harea 2
  refine ⟨ha16, fun lam hlam ↦ (mul_le_mul_of_nonneg_left harea_sq
    (mul_nonneg (by norm_num) hlam)).trans_eq ?_⟩
  simp only [mul_pow, div_pow, ← pow_mul]
  ring

private lemma tail_quarter_one_third_le {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ))) :
    ((1 / 3 : ℝ) / (n : ℝ) ≤ ‖f 0‖ →
      polydiscTailMajorant f z ≤ (1 - ‖f 0‖ ^ 2) / (3 - ‖f 0‖)) ∧
    (‖f 0‖ < (1 / 3 : ℝ) / (n : ℝ) →
      polydiscTailMajorant f z ≤ Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt 8) := by
  have htail := tail_le_quarter_n_one_third hn hf (ρ := 1 / 3) (by norm_num) (by norm_num)
    (fun j ↦ (hz j).trans_eq (by ring))
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  refine ⟨fun hcase ↦ (htail.1 hcase).trans ?_, fun hcase ↦ (htail.2 hcase).trans ?_⟩
  · have hden1 : 0 < 1 - ‖f 0‖ * (1 / 3 : ℝ) := by linarith
    have hden2 : 0 < 3 - ‖f 0‖ := by linarith
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_self (by norm_num) hsqrt2) (by nlinarith)) hden1.le).trans_eq ?_
    field_simp
  · have hsqrt8 : Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) = Real.sqrt 8 / 3 := by
      rw [show (1 : ℝ) - (1 / 3) ^ 2 = 8 / 9 by norm_num, Real.sqrt_div (by norm_num),
        show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hsqrt8]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_self (by norm_num) hsqrt2) (Real.sqrt_nonneg _)) (by positivity)).trans_eq
      (by field_simp)

/-- Non-sharpness of $\lambda_1$ in Theorem 2.1 for $n \ge 2$: replacing $\lambda_1$ by
`16 * lam₁` still preserves the `≤ 1` inequality on `IsBoundedByOneOnPolydisc n`. -/
theorem theorem2_1_not_sharp_coeff_ge_two {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ)))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / (3 * (n : ℝ))) :
    polydiscBohrMajorant f z + (16 / 9 : ℝ) * polydiscAreaSum f r +
      (16 * lam₁) * (polydiscAreaSum f r) ^ 2 ≤ 1 := by
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun j _ ↦ mem_ball_zero_iff.mpr
      ((hz j).trans_lt ((div_lt_one (by positivity : (0 : ℝ) < 3 * n)).mpr (by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith)))
  obtain ⟨ha16, hlam_fn⟩ := area_quarter_one_third_bd hn hf hr
  have hlam := hlam_fn lam₁ lam₁_pos.le
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have htail := tail_quarter_one_third_le hn hf hz
  rw [polydiscBohrMajorant_eq_norm_zero_add_tail hf.differentiableOn hz_mem]
  rcases le_or_gt ((1 / 3 : ℝ) / (n : ℝ)) ‖f 0‖ with hcase | hcase
  · have ht := htail.1 hcase
    linarith [theoremC_case1_ineq ha0 ha1]
  · have ht := htail.2 hcase
    have hlt3 : ‖f 0‖ ≤ 1 / 3 :=
      hcase.le.trans (div_le_self (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n)))
    linarith [theoremC_case2_ineq ha0 hlt3]

/-- Non-sharpness of $\lambda_2$ in Theorem 2.2 for $n \ge 2$: replacing $\lambda_2$ by
`16 * lam₂` still preserves the `≤ 1` inequality on `IsBoundedByOneOnPolydisc n`. -/
theorem theorem2_2_not_sharp_coeff_ge_two {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ)))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / (3 * (n : ℝ))) :
    ‖f z‖ ^ 2 + polydiscTailMajorant f z + (16 / 9 : ℝ) * polydiscAreaSum f r +
      (16 * lam₂) * (polydiscAreaSum f r) ^ 2 ≤ 1 := by
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun j _ ↦ mem_ball_zero_iff.mpr
      ((hz j).trans_lt ((div_lt_one (by positivity : (0 : ℝ) < 3 * n)).mpr (by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith)))
  have hz_norm : ‖z‖ ≤ 1 / 3 := ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hz).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith))
  have hfz : ‖f z‖ ≤ (1 + 3 * ‖f 0‖) / (3 + ‖f 0‖) :=
    (lemma2_schwarz_pick hf hz_mem).trans ((mobius_le_of_le ha0 ha1 (norm_nonneg z) hz_norm
      (by norm_num)).trans_eq (by
        have : 1 + ‖f 0‖ * (1 / 3 : ℝ) ≠ 0 := by positivity
        have : 3 + ‖f 0‖ ≠ 0 := by positivity
        field_simp; ring))
  have hfz_sq : ‖f z‖ ^ 2 ≤ ((1 + 3 * ‖f 0‖) / (3 + ‖f 0‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfz 2
  obtain ⟨ha16, hlam_fn⟩ := area_quarter_one_third_bd hn hf hr
  have hlam := hlam_fn lam₂ lam₂_pos.le
  have htail := tail_quarter_one_third_le hn hf hz
  rcases le_or_gt ((1 / 3 : ℝ) / (n : ℝ)) ‖f 0‖ with hcase | hcase
  · have ht := htail.1 hcase
    linarith [theoremD_case1_ineq ha0 ha1]
  · have ht := htail.2 hcase
    have hlt3 : ‖f 0‖ ≤ 1 / 3 :=
      hcase.le.trans (div_le_self (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n)))
    linarith [theoremD_case2_ineq ha0 hlt3]

/-- Non-sharpness of $p_0 = 2(\sqrt{5} - 1)$ in Theorem 2.3 for $n \ge 2$: replacing $p_0$ by
`4 * p₀` still preserves the `≤ 1` inequality on `IsBoundedByOneOnPolydisc n`. -/
theorem theorem2_3_not_sharp_coeff_ge_two {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ r₀ / (n : ℝ))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ r₀ / (n : ℝ)) :
    ‖f z‖ + polydiscTailMajorant f z + (4 * p₀) * polydiscAreaSum f r ≤ 1 := by
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun j _ ↦ mem_ball_zero_iff.mpr
      ((hz j).trans_lt ((div_lt_one (by positivity : (0 : ℝ) < n)).mpr (by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith [r₀_lt_one])))
  have hz_norm : ‖z‖ ≤ r₀ :=
    ((pi_norm_le_iff_of_nonneg (div_nonneg r₀_pos.le (by positivity))).mpr hz).trans
      (div_le_self r₀_pos.le (by exact_mod_cast (by omega : 1 ≤ n)))
  have hfz : ‖f z‖ ≤ (r₀ + ‖f 0‖) / (1 + r₀ * ‖f 0‖) :=
    (lemma2_schwarz_pick hf hz_mem).trans ((mobius_le_of_le ha0 ha1 (norm_nonneg z) hz_norm
      r₀_lt_one).trans_eq (by ring))
  have hr0_sq2 : r₀ ≤ 1 / Real.sqrt 2 := by
    have h5 : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hr₀ : r₀ ≤ 1 / 2 := by linarith [r₀_def]
    refine (le_div_iff₀ (by positivity)).mpr ?_
    calc r₀ * Real.sqrt 2 ≤ (1 / 2) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right hr₀ (Real.sqrt_nonneg 2)
      _ ≤ (1 / 2) * 2 := by linarith
      _ = 1 := by norm_num
  have harea := area_quarter_bd hn hf r₀_pos.le hr0_sq2 hr
  have hp : (4 * p₀) * polydiscAreaSum f r ≤
      p₀ * (r₀ ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r₀ ^ 2) ^ 2) :=
    (mul_le_mul_of_nonneg_left harea (mul_nonneg (by norm_num) p₀_pos.le)).trans_eq (by ring)
  have htail := tail_le_quarter_n_one_third hn hf r₀_pos r₀_lt_one hz
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rcases le_or_gt (r₀ / (n : ℝ)) ‖f 0‖ with hcase | hcase
  · have ht : polydiscTailMajorant f z ≤ r₀ * (1 - ‖f 0‖ ^ 2) / (1 - r₀ * ‖f 0‖) :=
      (htail.1 hcase).trans (by
        have hden : 0 < 1 - ‖f 0‖ * r₀ := by nlinarith [r₀_pos, r₀_lt_one]
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_self r₀_pos.le hsqrt2) (by nlinarith)) hden.le).trans_eq ?_
        rw [mul_comm ‖f 0‖ r₀])
    linarith [theoremE_case1_ineq ha0 ha1]
  · have ht : polydiscTailMajorant f z ≤ r₀ * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - r₀ ^ 2) :=
      (htail.2 hcase).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_self r₀_pos.le hsqrt2) (Real.sqrt_nonneg _))
        (by positivity))
    have hlt_r₀ : ‖f 0‖ ≤ r₀ :=
      hcase.le.trans (div_le_self r₀_pos.le (by exact_mod_cast (by omega : 1 ≤ n)))
    linarith [theoremE_case2_ineq ha0 hlt_r₀]

private lemma radius_11_30_tail_le {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 11 / (30 * (n : ℝ))) :
    (11 / (30 * (n : ℝ)) ≤ ‖f 0‖ → polydiscTailMajorant f z ≤ (1 - ‖f 0‖ ^ 2) / (3 - ‖f 0‖)) ∧
    (‖f 0‖ < 11 / (30 * (n : ℝ)) →
      polydiscTailMajorant f z ≤ Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt 8) := by
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have htail := tail_le_quarter_n_one_third hn hf (ρ := 11 / 30) (by norm_num) (by norm_num)
    (fun j ↦ (hz j).trans_eq (by ring))
  have hsqrt2_gt : 14 / 10 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨fun hcase ↦ ?_, fun hcase ↦ ?_⟩
  · have hc' : (11 / 30 : ℝ) / (n : ℝ) ≤ ‖f 0‖ := hcase.trans_eq' (by ring)
    refine (htail.1 hc').trans ?_
    have hden1 : 0 < 1 - ‖f 0‖ * (11 / 30 : ℝ) := by linarith
    have hden2 : 0 < 3 - ‖f 0‖ := by linarith
    rw [div_le_div_iff₀ hden1 hden2]
    have hfac : (11 / 30 : ℝ) / Real.sqrt 2 * (3 - ‖f 0‖) ≤ 1 - ‖f 0‖ * (11 / 30 : ℝ) := by
      have hk : (11 / 30 : ℝ) / Real.sqrt 2 ≤ 11 / 42 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt2_gt |>.trans_eq (by norm_num)
      nlinarith
    have h1a : 0 ≤ 1 - ‖f 0‖ ^ 2 := by nlinarith
    calc (11 / 30 : ℝ) / Real.sqrt 2 * (1 - ‖f 0‖ ^ 2) * (3 - ‖f 0‖)
        = (1 - ‖f 0‖ ^ 2) * ((11 / 30 : ℝ) / Real.sqrt 2 * (3 - ‖f 0‖)) := by ring
      _ ≤ (1 - ‖f 0‖ ^ 2) * (1 - ‖f 0‖ * (11 / 30 : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac h1a
  · have hc' : ‖f 0‖ < (11 / 30 : ℝ) / (n : ℝ) := hcase.trans_eq (by ring)
    refine (htail.2 hc').trans ?_
    have hrat : (11 / 30 : ℝ) / Real.sqrt 2 / Real.sqrt (1 - (11 / 30 : ℝ) ^ 2) ≤
        1 / Real.sqrt 8 := by
      have hs1 : 0 < Real.sqrt (1 - (11 / 30 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
      have hs8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) hs1) hs8]
      refine le_of_sq_le_sq ?_ (by positivity)
      simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - (11 / 30 : ℝ) ^ 2)]
      norm_num
    calc (11 / 30 : ℝ) / Real.sqrt 2 * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - (11 / 30 : ℝ) ^ 2)
        = ((11 / 30 : ℝ) / Real.sqrt 2 / Real.sqrt (1 - (11 / 30 : ℝ) ^ 2)) *
            Real.sqrt (1 - ‖f 0‖ ^ 2) := by ring
      _ ≤ (1 / Real.sqrt 8) * Real.sqrt (1 - ‖f 0‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hrat (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt 8 := by ring

private lemma area_11_30_bd {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {r : Fin n → ℝ}
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 11 / (30 * (n : ℝ))) :
    (16 / 9 : ℝ) * polydiscAreaSum f r ≤ 16 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 ∧
      ∀ lam : ℝ, 0 ≤ lam → lam * (polydiscAreaSum f r) ^ 2 ≤
        81 * lam * (1 - ‖f 0‖ ^ 2) ^ 4 / (9 - ‖f 0‖ ^ 2) ^ 4 := by
  have hr13 : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / 3 := fun j ↦
    ⟨(hr j).1, (hr j).2.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith))⟩
  have h13 : (1 / 3 : ℝ) ≤ 1 / Real.sqrt 2 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num))
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 3 ^ 2)).le
  have harea : polydiscAreaSum f r ≤ 9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 :=
    (polydiscAreaSum_le_of_le_inv_sqrt_two hf hr13 (by norm_num) h13).trans_eq (by
      have h1 : 0 < 1 - ‖f 0‖ ^ 2 * (1 / 3 : ℝ) ^ 2 := by
        nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)]
      have h2 : 0 < 9 - ‖f 0‖ ^ 2 := by nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)]
      rw [div_eq_div_iff (pow_ne_zero 2 h1.ne') (pow_ne_zero 2 h2.ne')]; ring)
  have harea_sq : (polydiscAreaSum f r) ^ 2 ≤ 81 * (1 - ‖f 0‖ ^ 2) ^ 4 / (9 - ‖f 0‖ ^ 2) ^ 4 :=
    (pow_le_pow_left₀ (polydiscAreaSum_nonneg f r) harea 2).trans_eq
      (by rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]; norm_num)
  exact ⟨(mul_le_mul_of_nonneg_left harea (by norm_num)).trans_eq (by ring),
    fun lam hlam ↦ (mul_le_mul_of_nonneg_left harea_sq hlam).trans_eq (by ring)⟩

/-- Non-sharpness of the radius `1 / (3n)` in Theorem 2.1 for $n \ge 2$: `functionalA f z r ≤ 1`
still holds on the strictly larger polydisc `11 / (30 * n) > 1 / (3 * n)`. -/
theorem theorem2_1_not_sharp_radius_ge_two {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 11 / (30 * (n : ℝ)))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 11 / (30 * (n : ℝ))) :
    functionalA f z r ≤ 1 := by
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun j _ ↦ mem_ball_zero_iff.mpr
      ((hz j).trans_lt ((div_lt_one (by positivity : (0 : ℝ) < 30 * n)).mpr (by
        have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)))
  obtain ⟨ha16, hlam_fn⟩ := area_11_30_bd hn hf hr
  have hlam := hlam_fn lam₁ lam₁_pos.le
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have htail := radius_11_30_tail_le hn hf hz
  rw [functionalA_def, polydiscBohrMajorant_eq_norm_zero_add_tail hf.differentiableOn hz_mem]
  rcases le_or_gt (11 / (30 * (n : ℝ))) ‖f 0‖ with hcase | hcase
  · have ht := htail.1 hcase
    linarith [theoremC_case1_ineq ha0 ha1]
  · have ht := htail.2 hcase
    have hlt3 : ‖f 0‖ ≤ 1 / 3 := hcase.le.trans ((div_le_div_iff₀ (by positivity)
      (by norm_num)).mpr (by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith))
    linarith [theoremC_case2_ineq ha0 hlt3]

/-- Non-sharpness of the radius `1 / (3n)` in Theorem 2.2 for $n \ge 2$: `functionalB f z r ≤ 1`
still holds on the strictly larger polydisc `11 / (30 * n) > 1 / (3 * n)`. -/
theorem theorem2_2_not_sharp_radius_ge_two {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 11 / (30 * (n : ℝ)))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 11 / (30 * (n : ℝ))) :
    functionalB f z r ≤ 1 := by
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun j _ ↦ mem_ball_zero_iff.mpr
      ((hz j).trans_lt ((div_lt_one (by positivity : (0 : ℝ) < 30 * n)).mpr (by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)))
  have hz_norm : ‖z‖ ≤ 1 / 3 := ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hz).trans
    ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith))
  have hfz : ‖f z‖ ≤ (1 + 3 * ‖f 0‖) / (3 + ‖f 0‖) :=
    (lemma2_schwarz_pick hf hz_mem).trans ((mobius_le_of_le ha0 ha1 (norm_nonneg z) hz_norm
      (by norm_num)).trans_eq (by
        have : 1 + ‖f 0‖ * (1 / 3 : ℝ) ≠ 0 := by positivity
        have : 3 + ‖f 0‖ ≠ 0 := by positivity
        field_simp; ring))
  have hfz_sq : ‖f z‖ ^ 2 ≤ ((1 + 3 * ‖f 0‖) / (3 + ‖f 0‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfz 2
  obtain ⟨ha16, hlam_fn⟩ := area_11_30_bd hn hf hr
  have hlam := hlam_fn lam₂ lam₂_pos.le
  have htail := radius_11_30_tail_le hn hf hz
  rw [functionalB_def]
  rcases le_or_gt (11 / (30 * (n : ℝ))) ‖f 0‖ with hcase | hcase
  · have ht := htail.1 hcase
    linarith [theoremD_case1_ineq ha0 ha1]
  · have ht := htail.2 hcase
    have hlt3 : ‖f 0‖ ≤ 1 / 3 := hcase.le.trans ((div_le_div_iff₀ (by positivity)
      (by norm_num)).mpr (by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith))
    linarith [theoremD_case2_ineq ha0 hlt3]

/-- Non-sharpness of the radius `r₀ / n` in Theorem 2.3 for $n \ge 2$: `functionalC f z r ≤ 1`
still holds on the strictly larger polydisc `6 * r₀ / (5 * n) > r₀ / n`. -/
theorem theorem2_3_not_sharp_radius_ge_two {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 6 * r₀ / (5 * (n : ℝ)))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 6 * r₀ / (5 * (n : ℝ))) :
    functionalC f z r ≤ 1 := by
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have h5 : Real.sqrt 5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr0_14 : r₀ < 1 / 4 := by linarith [r₀_def]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ n :=
    (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun j _ ↦ mem_ball_zero_iff.mpr
      ((hz j).trans_lt ((div_lt_one (by positivity : (0 : ℝ) < 5 * n)).mpr (by nlinarith)))
  have hle_r₀ : 6 * r₀ / (5 * (n : ℝ)) ≤ r₀ :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 5 * n)).mpr (by nlinarith [r₀_pos])
  have hz_norm : ‖z‖ ≤ r₀ :=
    ((pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg (by norm_num) r₀_pos.le)
      (by positivity))).mpr hz).trans hle_r₀
  have hfz : ‖f z‖ ≤ (r₀ + ‖f 0‖) / (1 + r₀ * ‖f 0‖) :=
    (lemma2_schwarz_pick hf hz_mem).trans ((mobius_le_of_le ha0 ha1 (norm_nonneg z) hz_norm
      r₀_lt_one).trans_eq (by ring))
  have hr_le_r₀ : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ r₀ := fun j ↦
    ⟨(hr j).1, (hr j).2.trans hle_r₀⟩
  have hr0_sq2 : r₀ ≤ 1 / Real.sqrt 2 := by
    have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    refine (le_div_iff₀ (by positivity)).mpr ?_
    calc r₀ * Real.sqrt 2 ≤ (1 / 4) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right hr0_14.le (Real.sqrt_nonneg 2)
      _ ≤ (1 / 4) * 2 := by linarith
      _ ≤ 1 := by norm_num
  have harea := polydiscAreaSum_le_of_le_inv_sqrt_two hf hr_le_r₀ r₀_pos.le hr0_sq2
  have hp : p₀ * polydiscAreaSum f r ≤
      p₀ * (r₀ ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * r₀ ^ 2) ^ 2) :=
    mul_le_mul_of_nonneg_left harea p₀_pos.le
  let ρ : ℝ := 6 * r₀ / 5
  have hρ0 : 0 < ρ := by dsimp [ρ]; exact div_pos (mul_pos (by norm_num) r₀_pos) (by norm_num)
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hz' : ∀ j : Fin n, ‖z j‖ ≤ ρ / (n : ℝ) := fun j ↦
    (hz j).trans_eq (by dsimp [ρ]; ring)
  have htail := tail_le_quarter_n_one_third hn hf hρ0 hρ1 hz'
  have hsqrt2_gt : 14 / 10 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [functionalC_def]
  rcases le_or_gt (ρ / (n : ℝ)) ‖f 0‖ with hcase | hcase
  · have ht1 := htail.1 hcase
    have hsub : ρ / Real.sqrt 2 * (1 - ‖f 0‖ ^ 2) / (1 - ‖f 0‖ * ρ) ≤
        r₀ * (1 - ‖f 0‖ ^ 2) / (1 - r₀ * ‖f 0‖) := by
      have hden1 : 0 < 1 - ‖f 0‖ * ρ := by nlinarith
      have hden2 : 0 < 1 - r₀ * ‖f 0‖ := by nlinarith [r₀_pos]
      rw [div_le_div_iff₀ hden1 hden2]
      have hfac : (6 / 5 : ℝ) / Real.sqrt 2 * (1 - r₀ * ‖f 0‖) ≤ 1 - ‖f 0‖ * ρ := by
        have hk : (6 / 5 : ℝ) / Real.sqrt 2 ≤ 6 / 7 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt2_gt |>.trans_eq (by norm_num)
        have hpos : 0 ≤ 1 - r₀ * ‖f 0‖ := by nlinarith [r₀_pos]
        dsimp [ρ]
        nlinarith [r₀_pos, mul_le_mul_of_nonneg_right hk hpos]
      have h1a : 0 ≤ 1 - ‖f 0‖ ^ 2 := by nlinarith
      have heq1 : ρ / Real.sqrt 2 * (1 - ‖f 0‖ ^ 2) * (1 - r₀ * ‖f 0‖) =
          (r₀ * (1 - ‖f 0‖ ^ 2)) * ((6 / 5 : ℝ) / Real.sqrt 2 * (1 - r₀ * ‖f 0‖)) := by
        dsimp [ρ]; ring
      rw [heq1]
      exact (mul_le_mul_of_nonneg_left hfac (mul_nonneg r₀_pos.le h1a)).trans_eq (by ring)
    have ht := ht1.trans hsub
    linarith [theoremE_case1_ineq ha0 ha1]
  · have ht2 := htail.2 hcase
    have hsub : ρ / Real.sqrt 2 * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - ρ ^ 2) ≤
        r₀ * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - r₀ ^ 2) := by
      have hs1 : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hs2 : 0 < Real.sqrt (1 - r₀ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [r₀_pos])
      have hrat : (6 / 5 : ℝ) / Real.sqrt 2 / Real.sqrt (1 - ρ ^ 2) ≤
          1 / Real.sqrt (1 - r₀ ^ 2) := by
        rw [div_div, div_le_div_iff₀ (mul_pos (by positivity) hs1) hs2]
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (by nlinarith [r₀_pos]), mul_pow, mul_pow,
          Real.sq_sqrt (by norm_num), Real.sq_sqrt (by nlinarith), one_pow, one_mul]
        dsimp [ρ]
        nlinarith [sq_nonneg r₀, r₀_pos, hr0_14]
      calc ρ / Real.sqrt 2 * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - ρ ^ 2)
          = ((6 / 5 : ℝ) / Real.sqrt 2 / Real.sqrt (1 - ρ ^ 2)) *
              (r₀ * Real.sqrt (1 - ‖f 0‖ ^ 2)) := by dsimp [ρ]; ring
        _ ≤ (1 / Real.sqrt (1 - r₀ ^ 2)) * (r₀ * Real.sqrt (1 - ‖f 0‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right hrat (mul_nonneg r₀_pos.le (Real.sqrt_nonneg _))
        _ = r₀ * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - r₀ ^ 2) := by ring
    have ht := ht2.trans hsub
    have hlt_r₀ : ‖f 0‖ ≤ r₀ :=
      hcase.le.trans (by dsimp [ρ]; rw [div_div]; exact hle_r₀)
    linarith [theoremE_case2_ineq ha0 hlt_r₀]

/-- Standard-Lean-axioms disproof of sharpness of `lam₁` in Theorem 2.1 for each `n ≥ 2`. -/
theorem theorem2_1_coeff_sharpness_ge_two_refutation {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ c : ℝ,
      (∀ (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
        IsBoundedByOneOnPolydisc n f →
        (∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ))) →
        (∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / (3 * (n : ℝ))) →
        polydiscBohrMajorant f z + (16 / 9 : ℝ) * polydiscAreaSum f r +
          c * (polydiscAreaSum f r) ^ 2 ≤ 1) →
      c ≤ lam₁ := by
  intro hall
  have hle := hall (16 * lam₁) fun _ _ _ hf hz hr ↦
    theorem2_1_not_sharp_coeff_ge_two hn hf hz hr
  linarith [lam₁_pos]

/-- Standard-Lean-axioms disproof of sharpness of `lam₂` in Theorem 2.2 for each `n ≥ 2`. -/
theorem theorem2_2_coeff_sharpness_ge_two_refutation {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ c : ℝ,
      (∀ (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
        IsBoundedByOneOnPolydisc n f →
        (∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ))) →
        (∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / (3 * (n : ℝ))) →
        ‖f z‖ ^ 2 + polydiscTailMajorant f z + (16 / 9 : ℝ) * polydiscAreaSum f r +
          c * (polydiscAreaSum f r) ^ 2 ≤ 1) →
      c ≤ lam₂ := by
  intro hall
  have hle := hall (16 * lam₂) fun _ _ _ hf hz hr ↦
    theorem2_2_not_sharp_coeff_ge_two hn hf hz hr
  linarith [lam₂_pos]

/-- Standard-Lean-axioms disproof of sharpness of `p₀` in Theorem 2.3 for each `n ≥ 2`. -/
theorem theorem2_3_coeff_sharpness_ge_two_refutation {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ c : ℝ,
      (∀ (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
        IsBoundedByOneOnPolydisc n f →
        (∀ j : Fin n, ‖z j‖ ≤ r₀ / (n : ℝ)) →
        (∀ j : Fin n, 0 ≤ r j ∧ r j ≤ r₀ / (n : ℝ)) →
        ‖f z‖ + polydiscTailMajorant f z + c * polydiscAreaSum f r ≤ 1) →
      c ≤ p₀ := by
  intro hall
  have hle := hall (4 * p₀) fun _ _ _ hf hz hr ↦
    theorem2_3_not_sharp_coeff_ge_two hn hf hz hr
  linarith [p₀_pos]

/-- Standard-Lean-axioms disproof of sharpness of radius `1 / (3n)` in Theorem 2.1 for each
`n ≥ 2`. -/
theorem theorem2_1_radius_sharpness_ge_two_refutation {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ R : ℝ,
      (∀ (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
        IsBoundedByOneOnPolydisc n f →
        (∀ j : Fin n, ‖z j‖ ≤ R) →
        (∀ j : Fin n, 0 ≤ r j ∧ r j ≤ R) →
        functionalA f z r ≤ 1) →
      R ≤ 1 / (3 * (n : ℝ)) := by
  intro hall
  have hle := hall (11 / (30 * (n : ℝ))) fun _ _ _ hf hz hr ↦
    theorem2_1_not_sharp_radius_ge_two hn hf hz hr
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [le_div_iff₀ (by positivity)] at hle
  have hmul : 11 / (30 * (n : ℝ)) * (3 * (n : ℝ)) = 11 / 10 := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- Standard-Lean-axioms disproof of sharpness of radius `1 / (3n)` in Theorem 2.2 for each
`n ≥ 2`. -/
theorem theorem2_2_radius_sharpness_ge_two_refutation {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ R : ℝ,
      (∀ (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
        IsBoundedByOneOnPolydisc n f →
        (∀ j : Fin n, ‖z j‖ ≤ R) →
        (∀ j : Fin n, 0 ≤ r j ∧ r j ≤ R) →
        functionalB f z r ≤ 1) →
      R ≤ 1 / (3 * (n : ℝ)) := by
  intro hall
  have hle := hall (11 / (30 * (n : ℝ))) fun _ _ _ hf hz hr ↦
    theorem2_2_not_sharp_radius_ge_two hn hf hz hr
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [le_div_iff₀ (by positivity)] at hle
  have hmul : 11 / (30 * (n : ℝ)) * (3 * (n : ℝ)) = 11 / 10 := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- Standard-Lean-axioms disproof of sharpness of radius `r₀ / n` in Theorem 2.3 for each
`n ≥ 2`. -/
theorem theorem2_3_radius_sharpness_ge_two_refutation {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ R : ℝ,
      (∀ (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) (r : Fin n → ℝ),
        IsBoundedByOneOnPolydisc n f →
        (∀ j : Fin n, ‖z j‖ ≤ R) →
        (∀ j : Fin n, 0 ≤ r j ∧ r j ≤ R) →
        functionalC f z r ≤ 1) →
      R ≤ r₀ / (n : ℝ) := by
  intro hall
  have hle := hall (6 * r₀ / (5 * (n : ℝ))) fun _ _ _ hf hz hr ↦
    theorem2_3_not_sharp_radius_ge_two hn hf hz hr
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [le_div_iff₀ hn_pos] at hle
  have hmul : 6 * r₀ / (5 * (n : ℝ)) * (n : ℝ) = 6 * r₀ / 5 := by
    field_simp [hn_pos.ne']
  linarith [r₀_pos]

end Papers.arxiv_2512_06419
