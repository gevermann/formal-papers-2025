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

/-!
# Main Polydisc Bohr Inequalities and 1D Sharpness for `arXiv:2512.06419`

Formalizes the repaired multidimensional Bohr-type inequalities Theorems 2.1, 2.2, and 2.3
of `arXiv:2512.06419` (`P4-Aha_Maj_Sar-25-11-2025.tex:196-218, 360-600`) for all
dimensions $n \ge 1$ on the unit polydisc `Complex.lpUnitBall ⊤ n`, together with equality
attainment and sharpness in dimension $n = 1$ via `coordZeroExtremal 1 _ a`, and
standing-hypothesis non-vacuity.

## Main declarations

* `Papers.arxiv_2512_06419.theorem2_1`: repaired Theorem 2.1 (`functionalA f z r ≤ 1`) for
  `IsBoundedByOneOnPolydisc n f` on `‖z j‖ ≤ 1 / (3 * n)` and `0 ≤ r j ≤ 1 / (3 * n)`.
* `Papers.arxiv_2512_06419.theorem2_2`: repaired Theorem 2.2 (`functionalB f z r ≤ 1`) for
  `IsBoundedByOneOnPolydisc n f` on `‖z j‖ ≤ 1 / (3 * n)` and `0 ≤ r j ≤ 1 / (3 * n)`.
* `Papers.arxiv_2512_06419.theorem2_3`: repaired Theorem 2.3 (`functionalC f z r ≤ 1`) for
  `IsBoundedByOneOnPolydisc n f` on `‖z j‖ ≤ r₀ / n` and `0 ≤ r j ≤ r₀ / n`.
* `Papers.arxiv_2512_06419.theorem2_1_eq_n_one`, `theorem2_1_sharp_coeff_n_one`,
  `theorem2_1_sharp_radius_n_one`, `theorem2_2_eq_n_one`, `theorem2_2_sharp_coeff_n_one`,
  `theorem2_2_sharp_radius_n_one`, `theorem2_3_sharp_radius_n_one`, `theorem2_3_sharp_coeff_n_one`:
  dimension-$1$ equality attainment and parameter sharpness.
* `Papers.arxiv_2512_06419.standing_hypotheses_nonvacuous`: non-degenerate inhabitation witness
  for the standing polydisc hypotheses in dimension $n \ge 2$.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_06419

/-! ### Section 1: Repaired Polydisc Bohr Inequalities (Theorems 2.1–2.3) -/

private lemma scaled_radius_lt_one {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ1 : ρ < 1) :
    ρ / (n : ℝ) < 1 :=
  (div_lt_one (Nat.cast_pos.mpr hn)).mpr (hρ1.trans_le (by exact_mod_cast hn))

private lemma mem_lpUnitBall_of_coord_le {n : ℕ} {z : Fin n → ℂ} {R : ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ R) (hR1 : R < 1) :
    z ∈ Complex.lpUnitBall ⊤ n :=
  (Complex.lpUnitBall_top_eq_pi_ball n).symm ▸ fun j _ ↦
    mem_ball_zero_iff.mpr ((hz j).trans_lt hR1)

private lemma norm_apply_le_mobius_scaled {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hz : ∀ j : Fin n, ‖z j‖ ≤ ρ / (n : ℝ)) :
    ‖f z‖ ≤ (ρ + ‖f 0‖) / (1 + ‖f 0‖ * ρ) := by
  have hRn : ρ / (n : ℝ) < 1 := scaled_radius_lt_one hn hρ1
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ n := mem_lpUnitBall_of_coord_le hz hRn
  have hz_norm : ‖z‖ ≤ ρ :=
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hz).trans
      (div_le_self hρ0.le (by exact_mod_cast hn))
  have hsp := lemma2_schwarz_pick hf hz_mem
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  refine hsp.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz_norm) (by nlinarith : 0 ≤ 1 - ‖f 0‖ ^ 2)]

private lemma polydiscAreaSum_le_scaled {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {r : Fin n → ℝ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 1 / Real.sqrt 2)
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ ρ / (n : ℝ)) :
    polydiscAreaSum f r ≤
      ρ ^ 2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (1 - ‖f 0‖ ^ 2 * ρ ^ 2) ^ 2 := by
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hun : 0 ≤ ρ / (n : ℝ) := div_nonneg hρ0 (by positivity)
  have hun_le : ρ / (n : ℝ) ≤ ρ := div_le_self hρ0 hn_ge
  have hbd := polydiscAreaSum_le_of_le_inv_sqrt_two hf hr hun (hun_le.trans hρ2)
  have hρ1 : ρ < 1 := hρ2.trans_lt ((div_lt_one (by positivity)).mpr
    (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)))
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have ha2 : ‖f 0‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha1
  have hρsq : (ρ / (n : ℝ)) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hun hun_le 2
  have hden1 : 0 < 1 - ‖f 0‖ ^ 2 * ρ ^ 2 := by nlinarith [sq_nonneg ρ, sq_nonneg ‖f 0‖]
  have hden2 : 1 - ‖f 0‖ ^ 2 * ρ ^ 2 ≤ 1 - ‖f 0‖ ^ 2 * (ρ / (n : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg ‖f 0‖]
  have hden_sq : (1 - ‖f 0‖ ^ 2 * ρ ^ 2) ^ 2 ≤ (1 - ‖f 0‖ ^ 2 * (ρ / (n : ℝ)) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hden1.le hden2 2
  refine hbd.trans (div_le_div₀ (by positivity) ?_ (sq_pos_of_pos hden1) hden_sq)
  exact mul_le_mul_of_nonneg_right hρsq (sq_nonneg _)

private lemma polydiscTailMajorant_le_scaled {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hz : ∀ j : Fin n, ‖z j‖ ≤ ρ / (n : ℝ)) :
    (ρ / (n : ℝ) ≤ ‖f 0‖ →
      polydiscTailMajorant f z ≤ ρ * (1 - ‖f 0‖ ^ 2) / (1 - ‖f 0‖ * ρ)) ∧
    (‖f 0‖ < ρ / (n : ℝ) →
      polydiscTailMajorant f z ≤ ρ * Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt (1 - ρ ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let u : ℝ := ρ / (n : ℝ)
  have hu0 : 0 < u := div_pos hρ0 hn_pos
  have hu1 : u < 1 := (div_le_self hρ0.le hn_ge).trans_lt hρ1
  have hrad := polydiscTailMajorant_le_radial hf.differentiableOn hz hu1
  have hlem := lemma1_part_c hn hf hu0.le hu1
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ n :=
    Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
  have hnu_le : Real.sqrt (n : ℝ) * u ≤ ρ := by
    calc Real.sqrt (n : ℝ) * u ≤ (n : ℝ) * u := mul_le_mul_of_nonneg_right hsqrt_le hu0.le
      _ = ρ := by dsimp [u]; field_simp [hn_pos.ne']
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
      exact div_le_self (sq_nonneg ρ) hn_ge
    have hdom : (n : ℝ) * u ^ 2 < 1 := hnusq.trans_lt (by nlinarith)
    have hden_pos : 0 < 1 - ρ ^ 2 := by nlinarith
    have hden_le : Real.sqrt (1 - ρ ^ 2) ≤ Real.sqrt (1 - (n : ℝ) * u ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    refine (hrad.trans (hlem.2 h2 hdom)).trans ?_
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hnu_le (Real.sqrt_nonneg _))
      (Real.sqrt_pos.mpr hden_pos) hden_le

private lemma one_third_le_inv_sqrt_two : (1 / 3 : ℝ) ≤ 1 / Real.sqrt 2 :=
  one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num))
    ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < 3 ^ 2)).le

private lemma r₀_le_inv_sqrt_two : r₀ ≤ 1 / Real.sqrt 2 := by
  have h5 : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr₀ : r₀ ≤ 1 / 2 := by linarith [r₀_def]
  refine (le_div_iff₀ (by positivity)).mpr ?_
  calc r₀ * Real.sqrt 2 ≤ (1 / 2) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_right hr₀ (Real.sqrt_nonneg 2)
    _ ≤ (1 / 2) * 2 := by linarith
    _ = 1 := by norm_num

private lemma polydiscAreaSum_one_third_bd {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {r : Fin n → ℝ}
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / (3 * (n : ℝ))) :
    polydiscAreaSum f r ≤ 9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 := by
  have hr' : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ (1 / 3 : ℝ) / (n : ℝ) := fun j ↦
    ⟨(hr j).1, (hr j).2.trans_eq (by ring)⟩
  refine (polydiscAreaSum_le_scaled hn hf (by norm_num) one_third_le_inv_sqrt_two hr').trans_eq ?_
  have h1 : 0 < 1 - ‖f 0‖ ^ 2 * (1 / 3 : ℝ) ^ 2 := by
    nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)]
  have h2 : 0 < 9 - ‖f 0‖ ^ 2 := by nlinarith [hf.norm_apply_zero_le_one, norm_nonneg (f 0)]
  rw [div_eq_div_iff (pow_ne_zero 2 h1.ne') (pow_ne_zero 2 h2.ne')]; ring

private lemma tail_one_third_eq_div_three_sub {a : ℝ} (ha : a ≤ 1) :
    (1 / 3 : ℝ) * (1 - a ^ 2) / (1 - a * (1 / 3)) = (1 - a ^ 2) / (3 - a) := by
  have h1 : 1 - a * (1 / 3 : ℝ) ≠ 0 := by linarith
  have h2 : 3 - a ≠ 0 := by linarith
  field_simp

private lemma tail_one_third_eq_div_sqrt_eight (a : ℝ) :
    (1 / 3 : ℝ) * Real.sqrt (1 - a ^ 2) / Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) =
      Real.sqrt (1 - a ^ 2) / Real.sqrt 8 := by
  have hsqrt8 : Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) = Real.sqrt 8 / 3 := by
    rw [show (1 : ℝ) - (1 / 3) ^ 2 = 8 / 9 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsqrt8]; field_simp

/-- **Theorem 2.1 (repaired)** (`\label{Th-2.1}`,
`P4-Aha_Maj_Sar-25-11-2025.tex:196-200, 360-426`): for $n \ge 1$ and $f$ holomorphic with
$|f(z)| \le 1$ on $\mathbb{P}\Delta(0; 1_n)$, one has
$\mathcal{A}_f(z, r) = M_f(|z|) + \frac{16}{9} S + \lambda_1 S^2 \le 1$ whenever
$|z_j| \le 1/(3n)$ and $0 \le r_j \le 1/(3n)$ for all $j$. -/
theorem theorem2_1 {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ)))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / (3 * (n : ℝ))) :
    functionalA f z r ≤ 1 := by
  have hz_mem : z ∈ Complex.lpUnitBall ⊤ n := mem_lpUnitBall_of_coord_le hz
    ((div_lt_one (by positivity : (0 : ℝ) < 3 * n)).mpr (by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith))
  have hmaj : polydiscBohrMajorant f z = ‖f 0‖ + polydiscTailMajorant f z :=
    polydiscBohrMajorant_eq_norm_zero_add_tail hf.differentiableOn hz_mem
  have harea := polydiscAreaSum_one_third_bd hn hf hr
  have harea_sq : (polydiscAreaSum f r) ^ 2 ≤ 81 * (1 - ‖f 0‖ ^ 2) ^ 4 / (9 - ‖f 0‖ ^ 2) ^ 4 :=
    (pow_le_pow_left₀ (polydiscAreaSum_nonneg f r) harea 2).trans_eq
      (by rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]; norm_num)
  have ha16 : (16 / 9 : ℝ) * polydiscAreaSum f r ≤
      16 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 :=
    (mul_le_mul_of_nonneg_left harea (by norm_num)).trans_eq (by ring)
  have hlam : lam₁ * (polydiscAreaSum f r) ^ 2 ≤
      81 * lam₁ * (1 - ‖f 0‖ ^ 2) ^ 4 / (9 - ‖f 0‖ ^ 2) ^ 4 :=
    (mul_le_mul_of_nonneg_left harea_sq lam₁_pos.le).trans_eq (by ring)
  have htail := polydiscTailMajorant_le_scaled hn hf (ρ := 1 / 3) (by norm_num) (by norm_num)
    (fun j ↦ (hz j).trans_eq (by ring))
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  rw [functionalA_def, hmaj]
  rcases le_or_gt ((1 / 3 : ℝ) / (n : ℝ)) ‖f 0‖ with hcase | hcase
  · have ht := (htail.1 hcase).trans_eq (tail_one_third_eq_div_three_sub ha1)
    linarith [theoremC_case1_ineq ha0 ha1]
  · have ht := (htail.2 hcase).trans_eq (tail_one_third_eq_div_sqrt_eight _)
    have hlt3 : ‖f 0‖ ≤ 1 / 3 :=
      hcase.le.trans (div_le_self (by norm_num) (by exact_mod_cast hn))
    linarith [theoremC_case2_ineq ha0 hlt3]

/-- **Theorem 2.2 (repaired)** (`\label{Th-2.2}`,
`P4-Aha_Maj_Sar-25-11-2025.tex:207-210, 471-512`): for $n \ge 1$ and $f$ holomorphic with
$|f(z)| \le 1$ on $\mathbb{P}\Delta(0; 1_n)$, one has
$|f(z)|^2 + \sum_{|\alpha|\ge 1} |a_\alpha| |z|^\alpha + \frac{16}{9} S + \lambda_2 S^2 \le 1$
whenever $|z_j| \le 1/(3n)$ and $0 \le r_j \le 1/(3n)$ for all $j$. -/
theorem theorem2_2 {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ 1 / (3 * (n : ℝ)))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1 / (3 * (n : ℝ))) :
    functionalB f z r ≤ 1 := by
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have hfz : ‖f z‖ ≤ (1 + 3 * ‖f 0‖) / (3 + ‖f 0‖) :=
    (norm_apply_le_mobius_scaled hn hf (ρ := 1 / 3) (by norm_num) (by norm_num)
      (fun j ↦ (hz j).trans_eq (by ring))).trans_eq (by
        have h1 : 1 + ‖f 0‖ * (1 / 3 : ℝ) ≠ 0 := by positivity
        have h2 : 3 + ‖f 0‖ ≠ 0 := by positivity
        field_simp)
  have hfz_sq : ‖f z‖ ^ 2 ≤ ((1 + 3 * ‖f 0‖) / (3 + ‖f 0‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hfz 2
  have harea := polydiscAreaSum_one_third_bd hn hf hr
  have harea_sq : (polydiscAreaSum f r) ^ 2 ≤ 81 * (1 - ‖f 0‖ ^ 2) ^ 4 / (9 - ‖f 0‖ ^ 2) ^ 4 :=
    (pow_le_pow_left₀ (polydiscAreaSum_nonneg f r) harea 2).trans_eq
      (by rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]; norm_num)
  have ha16 : (16 / 9 : ℝ) * polydiscAreaSum f r ≤
      16 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 :=
    (mul_le_mul_of_nonneg_left harea (by norm_num)).trans_eq (by ring)
  have hlam : lam₂ * (polydiscAreaSum f r) ^ 2 ≤
      81 * lam₂ * (1 - ‖f 0‖ ^ 2) ^ 4 / (9 - ‖f 0‖ ^ 2) ^ 4 :=
    (mul_le_mul_of_nonneg_left harea_sq lam₂_pos.le).trans_eq (by ring)
  have htail := polydiscTailMajorant_le_scaled hn hf (ρ := 1 / 3) (by norm_num) (by norm_num)
    (fun j ↦ (hz j).trans_eq (by ring))
  rw [functionalB_def]
  rcases le_or_gt ((1 / 3 : ℝ) / (n : ℝ)) ‖f 0‖ with hcase | hcase
  · have ht := (htail.1 hcase).trans_eq (tail_one_third_eq_div_three_sub ha1)
    linarith [theoremD_case1_ineq ha0 ha1]
  · have ht := (htail.2 hcase).trans_eq (tail_one_third_eq_div_sqrt_eight _)
    have hlt3 : ‖f 0‖ ≤ 1 / 3 :=
      hcase.le.trans (div_le_self (by norm_num) (by exact_mod_cast hn))
    linarith [theoremD_case2_ineq ha0 hlt3]

/-- **Theorem 2.3 (repaired)** (`\label{Th-2.3}`,
`P4-Aha_Maj_Sar-25-11-2025.tex:213-217, 559-586`): for $n \ge 1$ and $f$ holomorphic with
$|f(z)| \le 1$ on $\mathbb{P}\Delta(0; 1_n)$, one has
$|f(z)| + \sum_{|\alpha|\ge 1} |a_\alpha| |z|^\alpha + p_0 S \le 1$ whenever
$|z_j| \le r_0 / n$ and $0 \le r_j \le r_0 / n$ for all $j$, where $r_0 = \sqrt{5} - 2$ and
$p_0 = 2(\sqrt{5} - 1)$. -/
theorem theorem2_3 {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℂ) → ℂ}
    (hf : IsBoundedByOneOnPolydisc n f) {z : Fin n → ℂ} {r : Fin n → ℝ}
    (hz : ∀ j : Fin n, ‖z j‖ ≤ r₀ / (n : ℝ))
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ r₀ / (n : ℝ)) :
    functionalC f z r ≤ 1 := by
  have ha0 : 0 ≤ ‖f 0‖ := norm_nonneg _
  have ha1 : ‖f 0‖ ≤ 1 := hf.norm_apply_zero_le_one
  have hfz : ‖f z‖ ≤ (r₀ + ‖f 0‖) / (1 + r₀ * ‖f 0‖) :=
    (norm_apply_le_mobius_scaled hn hf r₀_pos r₀_lt_one hz).trans_eq (by rw [mul_comm ‖f 0‖ r₀])
  have harea := polydiscAreaSum_le_scaled hn hf r₀_pos.le r₀_le_inv_sqrt_two hr
  have hp := mul_le_mul_of_nonneg_left harea p₀_pos.le
  have htail := polydiscTailMajorant_le_scaled hn hf r₀_pos r₀_lt_one hz
  rw [functionalC_def]
  rcases le_or_gt (r₀ / (n : ℝ)) ‖f 0‖ with hcase | hcase
  · have ht : polydiscTailMajorant f z ≤ r₀ * (1 - ‖f 0‖ ^ 2) / (1 - r₀ * ‖f 0‖) :=
      (htail.1 hcase).trans_eq (by rw [mul_comm ‖f 0‖ r₀])
    linarith [theoremE_case1_ineq ha0 ha1]
  · have ht := htail.2 hcase
    have hlt_r₀ : ‖f 0‖ ≤ r₀ :=
      hcase.le.trans (div_le_self r₀_pos.le (by exact_mod_cast hn))
    linarith [theoremE_case2_ineq ha0 hlt_r₀]

/-! ### Section 2: Dimension $n = 1$ Equality Attainment and Sharpness -/

private lemma isBoundedByOneOnPolydisc_lift1D {g : ℂ → ℂ} (hg : Complex.IsBoundedByOneOnDisc g) :
    IsBoundedByOneOnPolydisc 1 (fun z : Fin 1 → ℂ ↦ g (z 0)) := by
  have hm : MapsTo (fun z : Fin 1 → ℂ ↦ z 0) (Complex.lpUnitBall ⊤ 1) (ball (0 : ℂ) 1) :=
    fun _ hz ↦ mem_ball_zero_iff.mpr
      (Complex.norm_apply_lt_one_of_mem_lpUnitBall ENNReal.zero_lt_top hz 0)
  exact (isBoundedByOneOnPolydisc_def _ _).mpr
    ⟨hg.differentiableOn.comp (differentiable_apply 0).differentiableOn hm, hg.mapsTo.comp hm⟩

private lemma antidiagonalTuple_one_eq (k : ℕ) :
    Finset.Nat.antidiagonalTuple 1 k = {fun _ ↦ k} := by
  ext α
  rw [Finset.mem_singleton, Finset.Nat.mem_antidiagonalTuple, Finset.sum_eq_single 0
    (fun j _ hj ↦ absurd (Fin.eq_zero j) hj) (fun h ↦ absurd (Finset.mem_univ 0) h)]
  exact ⟨fun h ↦ funext fun j ↦ by rw [Fin.eq_zero j, h], fun h ↦ by rw [h]⟩

private lemma holomorphicTaylorCoeff_lift1D {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (α : Fin 1 → ℕ) :
    Complex.holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ g (z 0)) 0 α =
      Complex.taylorCoeffAtZero g (α 0) := by
  have ho := Complex.isOpen_lpUnitBall le_top 1
  have hc := Complex.isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top 1
  have hm : MapsTo (fun z : Fin 1 → ℂ ↦ z 0) (Complex.lpUnitBall ⊤ 1) (ball (0 : ℂ) 1) :=
    fun _ hz ↦ mem_ball_zero_iff.mpr
      (Complex.norm_apply_lt_one_of_mem_lpUnitBall ENNReal.zero_lt_top hz 0)
  have hd : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ g (z 0)) (Complex.lpUnitBall ⊤ 1) :=
    hg.comp (differentiable_apply 0).differentiableOn hm
  have huniq : Complex.holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ g (z 0)) 0 =
      fun β : Fin 1 → ℕ ↦ Complex.taylorCoeffAtZero g (β 0) := by
    refine (Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt
      (Complex.nonempty_lpUnitBall ENNReal.zero_lt_top 1) ho hc hd).unique
      (fun _ hz ↦ Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt ho hc hd hz)
      fun z hz ↦ ?_
    have hs : HasSum (fun k : ℕ ↦ Complex.taylorCoeffAtZero g k * z 0 ^ k) (g (z 0)) :=
      Complex.hasSum_taylorCoeffAtZero_mul_pow hg (hm hz)
    refine (((Equiv.funUnique (Fin 1) ℕ).hasSum_iff).mpr hs).congr_fun fun β ↦ ?_
    simp [Equiv.funUnique, smul_eq_mul, mul_comm]
  exact congr_fun huniq α

private lemma polydiscBohrMajorant_lift1D {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (w : ℂ) :
    polydiscBohrMajorant (fun z : Fin 1 → ℂ ↦ g (z 0)) (fun _ ↦ w) =
      Complex.bohrMajorant g ‖w‖ := by
  rw [polydiscBohrMajorant_def, Complex.bohrMajorant_def]
  rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [holomorphicTaylorCoeff_lift1D hg]
  simp [Equiv.funUnique]

private lemma polydiscTailMajorant_lift1D {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (w : ℂ) :
    polydiscTailMajorant (fun z : Fin 1 → ℂ ↦ g (z 0)) (fun _ ↦ w) =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero g (k + 1)‖ * ‖w‖ ^ (k + 1) := by
  rw [polydiscTailMajorant_def]
  refine tsum_congr fun k ↦ ?_
  rw [antidiagonalTuple_one_eq, Finset.sum_singleton, holomorphicTaylorCoeff_lift1D hg]
  simp

private lemma polydiscAreaSum_lift1D {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    polydiscAreaSum (fun z : Fin 1 → ℂ ↦ g (z 0)) (fun _ ↦ ρ) =
      Complex.discSubdiskArea g ρ / Real.pi := by
  rw [polydiscAreaSum_def, Complex.discSubdiskArea_div_pi_eq_tsum_succ hg hρ0 hρ1]
  refine tsum_congr fun k ↦ ?_
  rw [antidiagonalTuple_one_eq, Finset.sum_singleton, holomorphicTaylorCoeff_lift1D hg]
  simp [pow_mul, mul_assoc]

/-- In dimension $n = 1$, equality holds in Theorem 2.1 at `coordZeroExtremal 1 _ a₁` and
`r = 1 / 3` (`P4-Aha_Maj_Sar-25-11-2025.tex:201-204, 447`). -/
theorem theorem2_1_eq_n_one :
    functionalA (coordZeroExtremal 1 Nat.zero_lt_one a₁)
      (fun _ ↦ (1 / 3 : ℂ)) (fun _ ↦ 1 / 3) = 1 := by
  have ha := a₁_mem_Ioo
  have ha_abs : |a₁| < 1 := by rw [abs_of_nonneg ha.1.le]; exact ha.2
  have h1d := (Complex.isUnitDiscSelfMap_bohrExtremal ha_abs).1
  rw [show coordZeroExtremal 1 Nat.zero_lt_one a₁ =
      fun z : Fin 1 → ℂ ↦ Complex.bohrExtremal a₁ (z 0) from
    funext (coordZeroExtremal_apply 1 Nat.zero_lt_one a₁)]
  rw [functionalA_def, polydiscBohrMajorant_lift1D h1d, polydiscAreaSum_lift1D h1d (by norm_num)
    (by norm_num)]
  simpa [show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num] using theoremC_eq_bohrExtremal

/-- In dimension $n = 1$, the constant `lam₁` in Theorem 2.1 cannot be increased. -/
theorem theorem2_1_sharp_coeff_n_one {lam : ℝ} (hlam : lam₁ < lam) :
    ∃ f : (Fin 1 → ℂ) → ℂ, IsBoundedByOneOnPolydisc 1 f ∧
      1 < polydiscBohrMajorant f (fun _ ↦ (1 / 3 : ℂ)) +
        (16 / 9 : ℝ) * polydiscAreaSum f (fun _ ↦ 1 / 3) +
        lam * (polydiscAreaSum f (fun _ ↦ 1 / 3)) ^ 2 := by
  obtain ⟨g, hg, hgt⟩ := theoremC_sharp hlam
  refine ⟨fun z ↦ g (z 0), isBoundedByOneOnPolydisc_lift1D hg.isBoundedByOneOnDisc, ?_⟩
  rw [polydiscBohrMajorant_lift1D hg.differentiableOn,
    polydiscAreaSum_lift1D hg.differentiableOn (by norm_num) (by norm_num)]
  simpa [show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num] using hgt

/-- In dimension $n = 1$, the radius `1 / 3` in Theorem 2.1 cannot be increased. -/
theorem theorem2_1_sharp_radius_n_one {ρ : ℝ} (hρ3 : 1 / 3 < ρ) (hρ1 : ρ < 1) :
    ∃ f : (Fin 1 → ℂ) → ℂ, IsBoundedByOneOnPolydisc 1 f ∧
      1 < functionalA f (fun _ ↦ (ρ : ℂ)) (fun _ ↦ ρ) := by
  obtain ⟨g, hg, hgt⟩ := theoremA_sharp_radius hρ3 hρ1
  have hρ0 : 0 ≤ ρ := by linarith
  refine ⟨fun z ↦ g (z 0), isBoundedByOneOnPolydisc_lift1D hg.isBoundedByOneOnDisc, ?_⟩
  rw [functionalA_def, polydiscBohrMajorant_lift1D hg.differentiableOn,
    polydiscAreaSum_lift1D hg.differentiableOn hρ0 hρ1, Complex.norm_of_nonneg hρ0]
  nlinarith [lam₁_pos.le, sq_nonneg (Complex.discSubdiskArea g ρ / Real.pi)]

/-- In dimension $n = 1$, equality holds in Theorem 2.2 at `coordZeroExtremal 1 _ a₂`,
`z = -1 / 3`, and `r = 1 / 3` (`P4-Aha_Maj_Sar-25-11-2025.tex:210, 536`). -/
theorem theorem2_2_eq_n_one :
    functionalB (coordZeroExtremal 1 Nat.zero_lt_one a₂)
      (fun _ ↦ -(1 / 3 : ℂ)) (fun _ ↦ 1 / 3) = 1 := by
  have ha := a₂_mem_Ioo
  have ha_abs : |a₂| < 1 := by rw [abs_of_nonneg ha.1.le]; exact ha.2
  have h1d := (Complex.isUnitDiscSelfMap_bohrExtremal ha_abs).1
  rw [show coordZeroExtremal 1 Nat.zero_lt_one a₂ =
      fun z : Fin 1 → ℂ ↦ Complex.bohrExtremal a₂ (z 0) from
    funext (coordZeroExtremal_apply 1 Nat.zero_lt_one a₂)]
  rw [functionalB_def, polydiscTailMajorant_lift1D h1d, polydiscAreaSum_lift1D h1d (by norm_num)
    (by norm_num)]
  simpa [show ‖-(1 / 3 : ℂ)‖ = 1 / 3 by norm_num] using theoremD_eq_bohrExtremal

/-- In dimension $n = 1$, the constant `lam₂` in Theorem 2.2 cannot be increased. -/
theorem theorem2_2_sharp_coeff_n_one {lam : ℝ} (hlam : lam₂ < lam) :
    ∃ f : (Fin 1 → ℂ) → ℂ, IsBoundedByOneOnPolydisc 1 f ∧
      1 < ‖f (fun _ ↦ -(1 / 3 : ℂ))‖ ^ 2 + polydiscTailMajorant f (fun _ ↦ -(1 / 3 : ℂ)) +
        (16 / 9 : ℝ) * polydiscAreaSum f (fun _ ↦ 1 / 3) +
        lam * (polydiscAreaSum f (fun _ ↦ 1 / 3)) ^ 2 := by
  have ha := a₂_mem_Ioo
  have ha_abs : |a₂| < 1 := by rw [abs_of_nonneg ha.1.le]; exact ha.2
  let f : (Fin 1 → ℂ) → ℂ := coordZeroExtremal 1 Nat.zero_lt_one a₂
  refine ⟨f, isBoundedByOneOnPolydisc_coordZeroExtremal Nat.zero_lt_one ha_abs.le, ?_⟩
  have harea : 0 < polydiscAreaSum f (fun _ ↦ 1 / 3) := by
    rw [polydiscAreaSum_const, lemma1_part_a_eq_coordZeroExtremal Nat.zero_lt_one ha_abs
      (by norm_num) (by norm_num)]
    have h1 : 0 < 1 - a₂ ^ 2 := by nlinarith [ha.1, ha.2]
    have h2 : 0 < 1 - a₂ ^ 2 * (1 / 3 : ℝ) ^ 2 := by nlinarith [ha.1, ha.2]
    positivity
  have heq := theorem2_2_eq_n_one
  rw [functionalB_def] at heq
  nlinarith [sq_pos_of_pos harea]

/-- In dimension $n = 1$, the radius `1 / 3` in Theorem 2.2 cannot be increased. -/
theorem theorem2_2_sharp_radius_n_one {ρ : ℝ} (hρ3 : 1 / 3 < ρ) (hρ1 : ρ < 1) :
    ∃ f : (Fin 1 → ℂ) → ℂ, ∃ z : Fin 1 → ℂ, IsBoundedByOneOnPolydisc 1 f ∧
      (∀ j : Fin 1, ‖z j‖ = ρ) ∧ 1 < functionalB f z (fun _ ↦ ρ) := by
  obtain ⟨g, w, hg, hw, hgt⟩ := theoremB_part_b_sharp hρ3 hρ1
  rw [hw] at hgt
  have hρ0 : 0 ≤ ρ := by linarith
  refine ⟨fun u ↦ g (u 0), fun _ ↦ w, isBoundedByOneOnPolydisc_lift1D hg.isBoundedByOneOnDisc,
    fun _ ↦ hw, ?_⟩
  rw [functionalB_def, polydiscTailMajorant_lift1D hg.differentiableOn,
    polydiscAreaSum_lift1D hg.differentiableOn hρ0 hρ1, hw]
  dsimp only
  have ha0 : 0 ≤ Complex.discSubdiskArea g ρ / Real.pi :=
    div_nonneg (Complex.discSubdiskArea_nonneg g ρ) Real.pi_pos.le
  nlinarith [lam₂_pos.le, sq_nonneg (Complex.discSubdiskArea g ρ / Real.pi)]

/-- In dimension $n = 1$, the radius `r₀ = √5 - 2` in Theorem 2.3 cannot be increased. -/
theorem theorem2_3_sharp_radius_n_one {ρ : ℝ} (hρ0 : r₀ < ρ) (hρ1 : ρ < 1) :
    ∃ f : (Fin 1 → ℂ) → ℂ, ∃ z : Fin 1 → ℂ, IsBoundedByOneOnPolydisc 1 f ∧
      (∀ j : Fin 1, ‖z j‖ = ρ) ∧ 1 < functionalC f z (fun _ ↦ ρ) := by
  obtain ⟨g, w, hg, hw, hgt⟩ := theoremE_sharp_radius hρ0 hρ1
  rw [hw] at hgt
  have hρ_nn : 0 ≤ ρ := r₀_pos.le.trans hρ0.le
  refine ⟨fun u ↦ g (u 0), fun _ ↦ w, isBoundedByOneOnPolydisc_lift1D hg.isBoundedByOneOnDisc,
    fun _ ↦ hw, ?_⟩
  rw [functionalC_def, polydiscTailMajorant_lift1D hg.differentiableOn,
    polydiscAreaSum_lift1D hg.differentiableOn hρ_nn hρ1, hw]
  dsimp only
  exact hgt

/-- In dimension $n = 1$, the coefficient `p₀ = 2(√5 - 1)` in Theorem 2.3 cannot be increased. -/
theorem theorem2_3_sharp_coeff_n_one {p : ℝ} (hp : p₀ < p) :
    ∃ f : (Fin 1 → ℂ) → ℂ, ∃ z : Fin 1 → ℂ, IsBoundedByOneOnPolydisc 1 f ∧
      (∀ j : Fin 1, ‖z j‖ = r₀) ∧
      1 < ‖f z‖ + polydiscTailMajorant f z + p * polydiscAreaSum f (fun _ ↦ r₀) := by
  obtain ⟨g, w, hg, hw, hgt⟩ := theoremE_sharp_coeff hp
  rw [hw] at hgt
  refine ⟨fun u ↦ g (u 0), fun _ ↦ w, isBoundedByOneOnPolydisc_lift1D hg.isBoundedByOneOnDisc,
    fun _ ↦ hw, ?_⟩
  rw [polydiscTailMajorant_lift1D hg.differentiableOn,
    polydiscAreaSum_lift1D hg.differentiableOn r₀_pos.le r₀_lt_one, hw]
  dsimp only
  exact hgt

/-! ### Section 3: Non-Vacuity of Standing Hypotheses -/

/-- Non-vacuity witness showing that the standing hypotheses of Lemma 1, Lemma 2, and Theorems
2.1–2.3 (both the unit-polydisc bound and the weaker scaled-polydisc bound) are jointly
inhabited in dimension $n \ge 2$ by a nonconstant map with nonvanishing area sum. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (n : ℕ) (f : (Fin n → ℂ) → ℂ),
      2 ≤ n ∧ IsBoundedByOneOnPolydisc n f ∧
      DifferentiableOn ℂ f (Complex.lpUnitBall ⊤ n) ∧
      MapsTo f (scaledPolydisc n (1 / (n : ℝ))) (closedBall (0 : ℂ) 1) ∧
      f 0 ≠ 0 ∧ 0 < polydiscAreaSum f (fun _ ↦ 1 / (3 * (n : ℝ))) := by
  let f : (Fin 2 → ℂ) → ℂ := coordZeroExtremal 2 (by norm_num) (1 / 2)
  have hf : IsBoundedByOneOnPolydisc 2 f :=
    isBoundedByOneOnPolydisc_coordZeroExtremal (by norm_num) (by norm_num)
  have hsub : scaledPolydisc 2 (1 / (2 : ℝ)) ⊆ Complex.lpUnitBall ⊤ 2 := by
    intro z hz
    rw [Complex.lpUnitBall_top_eq_pi_ball]
    intro j _
    rw [mem_ball_zero_iff]
    exact (mem_scaledPolydisc_iff.mp hz j).trans (by norm_num)
  have harea : 0 < polydiscAreaSum f (fun _ ↦ 1 / (3 * (2 : ℝ))) := by
    rw [polydiscAreaSum_const, lemma1_part_a_eq_coordZeroExtremal (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num
  refine ⟨2, f, le_rfl, hf, hf.differentiableOn, hf.mapsTo.mono_left hsub, ?_, harea⟩
  simp [f, coordZeroExtremal_apply, Complex.bohrExtremal_apply]

end Papers.arxiv_2512_06419
