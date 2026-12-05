module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Bohr inequalities for holomorphic mappings in higher-dimensional complex Banach
   spaces", arXiv:2511.18953, https://arxiv.org/abs/2511.18953. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18953.KeyLemmas

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import PaperLib.Analysis.Complex.Bohr.SchwarzPick

/-!
# Refined Bohr Inequalities for Higher-Dimensional Polydisc Maps (`arXiv:2511.18953`)

Formalizes Theorem 3.2, its sharpness, its counterexample and repairs for
`p = 2` and `m ≥ 3`, and Example 3.2 from
`P14_Allu_Biswas_Mandal.tex` (L221–L310) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_18953.theorem2_p_one`: Theorem 3.2 for `p = 1` and radius `1 / 5`, proved
  for all `m : ℕ` without using the flawed uniform-maximizer step Eq. (\ref{c5}).
- `Papers.arxiv_2511_18953.theorem2_p_two_counterexample_fin3`: explicit counterexample
  `F(z) = (z, z^2, z^3)` at `z = 1 / 3` giving LHS `487 / 486 > 1` for `p = 2`, `m = 3`.
- `Papers.arxiv_2511_18953.theorem2_p_two_counterexample_of_three_le`: pullback counterexample
  for every nontrivial complex normed space `X` and `3 ≤ m`.
- `Papers.arxiv_2511_18953.theorem2_p_two_componentwise`,
  `Papers.arxiv_2511_18953.theorem2_p_two_fin1`,
  `Papers.arxiv_2511_18953.theorem2_p_two_commonMaxCoord`: repairs of Theorem 3.2 for `p = 2`
  and radius `1 / 3` (componentwise for all `m`, scalar-codomain `m = 1`, and under a common
  maximizing coordinate).
- `Papers.arxiv_2511_18953.theorem2_sharpness`: sharpness of `r₁ = 1 / 5` (`p = 1`) and
  `r₂ = 1 / 3` (`p = 2`) for `[NeZero m]` and `[Nontrivial X]`.
- `Papers.arxiv_2511_18953.example_3_2`: Example 3.2 showing necessity of
  `∀ i, ‖F 0 i‖ = ‖F 0‖`.
- `Papers.arxiv_2511_18953.theorem2_joint_nonvacuity`: concrete joint non-vacuity check on
  `X = Fin 2 → ℂ`, `m = 2`.

## Source correspondence

- `P14_Allu_Biswas_Mandal.tex` (`arXiv:2511.18953`):
  - Theorem 3.2 (`\label{Th2}`, `L221-L288`): `theorem2_p_one`, `theorem2_p_two_componentwise`,
    `theorem2_p_two_fin1`, `theorem2_p_two_commonMaxCoord`, `theorem2_sharpness`.
  - Source erratum (`L239-L242`, `p = 2`, `m ≥ 3`): `theorem2_p_two_counterexample_fin3`,
    `theorem2_p_two_counterexample_of_three_le`.
  - Example 3.2 (`L290-L310`): `example_3_2`.
-/

public section

namespace Papers.arxiv_2511_18953

open Filter Metric Set Topology
open scoped Topology

section Helpers

private lemma norm_fin_one (y : Fin 1 → ℂ) : ‖y‖ = ‖y 0‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
    rw [Fin.eq_zero j]) (norm_le_pi_norm y 0)

private lemma norm_sub_zero_coord_le_tsum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (i : Fin m) {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    ‖F z i - F 0 i‖ ≤ ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z i‖ := by
  let F₁ : X → Fin 1 → ℂ := fun w _ ↦ F w i
  have hF₁ : DifferentiableOn ℂ F₁ (Metric.ball (0 : X) 1) :=
    differentiableOn_pi.mpr fun _ ↦ differentiableOn_pi.mp hF i
  have hmaps₁ : Set.MapsTo F₁ (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin 1 → ℂ) 1) :=
    fun w hw ↦ mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦
      ((pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp (hmaps hw))) i)
  have hbound := norm_sub_zero_le_tsum_taylorHomogPoly hF₁ hmaps₁ hz
  have hpoly (n : ℕ) :
      ‖Complex.taylorHomogPoly F₁ (n + 1) z‖ =
        ‖Complex.taylorHomogPoly F (n + 1) z i‖ := by
    rw [norm_fin_one,
      Complex.taylorHomogPoly_apply_pi (Metric.ball_mem_nhds 0 one_pos) hF₁ (n + 1) z 0,
      ← Complex.taylorHomogPoly_apply_pi (Metric.ball_mem_nhds 0 one_pos) hF (n + 1) z i]
  simpa only [norm_fin_one (F₁ z - F₁ 0), Pi.sub_apply, F₁, hpoly] using hbound

private lemma refined_tail_coord_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (i : Fin m) {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z i‖) +
      (1 / (1 + ‖F 0 i‖) + ‖z‖ / (1 - ‖z‖)) *
        (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z i‖ ^ 2) ≤
      (1 - ‖F 0 i‖ ^ 2) * ‖z‖ / (1 - ‖z‖) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have hzero (n : ℕ) : Complex.taylorHomogPoly F (n + 1) 0 i = 0 := by
      rw [(Complex.taylorHomogPoly F (n + 1)).map_zero (Nat.succ_pos n), Pi.zero_apply]
    simp only [hzero, norm_zero, tsum_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, zero_div, le_refl]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let z₀ : X := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hz₀_norm : ‖z₀‖ = 1 := by
      simp [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hz_eq : ((‖z‖ : ℝ) : ℂ) • z₀ = z := by
      simp [z₀, smul_smul, mul_inv_cancel₀ hz_pos.ne']
    let g : ℂ → ℂ := coordSlice F z₀ i
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
      differentiableOn_coordSlice hF hz₀_norm.le i
    have hg_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g w‖ ≤ 1 := fun w hw ↦
      mem_closedBall_zero_iff.mp (mapsTo_coordSlice_closedBall hmaps hz₀_norm.le i hw)
    have hcoeff (n : ℕ) :
        ‖Complex.taylorHomogPoly F (n + 1) z i‖ =
          ‖Complex.taylorCoeffZero g (n + 1)‖ * ‖z‖ ^ (n + 1) := by
      have h1 : Complex.taylorHomogPoly F (n + 1) z i =
          ((‖z‖ : ℝ) : ℂ) ^ (n + 1) * Complex.taylorCoeffZero g (n + 1) := by
        calc Complex.taylorHomogPoly F (n + 1) z i
            = Complex.taylorHomogPoly F (n + 1) (((‖z‖ : ℝ) : ℂ) • z₀) i := by rw [hz_eq]
          _ = ((((‖z‖ : ℝ) : ℂ) ^ (n + 1)) • Complex.taylorHomogPoly F (n + 1) z₀) i := by
              rw [Complex.taylorHomogPoly_smul]
          _ = ((‖z‖ : ℝ) : ℂ) ^ (n + 1) * Complex.taylorHomogPoly F (n + 1) z₀ i := rfl
          _ = ((‖z‖ : ℝ) : ℂ) ^ (n + 1) * Complex.taylorCoeffZero g (n + 1) := by
              rw [taylorCoeffZero_coordSlice hF z₀ i (n + 1)]
      rw [h1, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, mul_comm]
    have hcoeff_sq (n : ℕ) :
        ‖Complex.taylorHomogPoly F (n + 1) z i‖ ^ 2 =
          ‖Complex.taylorCoeffZero g (n + 1)‖ ^ 2 * ‖z‖ ^ (2 * (n + 1)) := by
      rw [hcoeff n, mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul]
    have hg0 : g 0 = F 0 i := coordSlice_zero F z₀ i
    have htail := lemma_2_3_pvw_refined_tail hg_diff hg_bd hz_pos.le hz_lt
    simp_rw [← hcoeff_sq, ← hcoeff, hg0] at htail
    exact htail

private lemma sq_add_two_mul_one_sub_sq_mul_div_le_one {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : r ≤ 1 / 3) :
    a ^ 2 + 2 * ((1 - a ^ 2) * r / (1 - r)) ≤ 1 := by
  have hr1 : 0 < 1 - r := by linarith
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have h1 : r / (1 - r) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hr1 (by norm_num)]
    linarith
  have h2 : (1 - a ^ 2) * r / (1 - r) = (1 - a ^ 2) * (r / (1 - r)) := by ring
  nlinarith

end Helpers

section TheoremTwoAndRepairs

/-- Refined Bohr inequality for holomorphic mappings from the unit ball into the closed unit
polydisc with uniform initial coordinate moduli, exponent `1`, and radius `1 / 5`. -/
theorem theorem2_p_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖)
    {z : X} (hz : ‖z‖ ≤ 1 / 5) :
    ‖F z - F 0‖ + ‖F 0‖ + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
      (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
        ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤ 1 := by
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := mem_ball_zero_iff.mpr (by linarith)
  have h0_le : ‖F 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  rcases eq_or_lt_of_le h0_le with h01 | hx_lt
  · have hpoly0 (n : ℕ) : Complex.taylorHomogPoly F (n + 1) z = 0 :=
      taylorHomogPoly_eq_zero_of_norm_zero_eq_one hF hmaps ha h01 z (Nat.succ_pos n)
    have hdiff_eq : ‖F z - F 0‖ = 0 := le_antisymm (by
      have hsub := norm_sub_zero_le_tsum_taylorHomogPoly hF hmaps hz_ball
      simpa only [hpoly0, norm_zero, tsum_zero] using hsub) (norm_nonneg _)
    simp only [hdiff_eq, h01, hpoly0, norm_zero, tsum_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add, le_refl]
  · set x : ℝ := ‖F 0‖
    set r : ℝ := ‖z‖
    have hx0 : 0 ≤ x := norm_nonneg _
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr1 : r < 1 := by linarith
    have hr2_lt : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
    have hdiff := norm_sub_zero_le_tsum_taylorHomogPoly hF hmaps hz_ball
    have hlin := tsum_norm_taylorHomogPoly_le hF hmaps ha hz_ball
    have hsq := tsum_norm_taylorHomogPoly_sq_le hF hmaps ha hz_ball
    have hc_nn : 0 ≤ 1 / (1 + x) + r / (1 - r) := by positivity
    have hlin_bound : r / (1 - r) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sub_pos.mpr hr1) (by norm_num)]; linarith
    have hsq_bound : r ^ 2 / (1 - r ^ 2) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (sub_pos.mpr hr2_lt) (by norm_num)]; nlinarith
    have h1x2_nn : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr (pow_le_one₀ hx0 hx_lt.le)
    have h1x_pos : (1 + x : ℝ) ≠ 0 := by positivity
    have hid :
        x + 2 * ((1 - x ^ 2) * (1 / 4)) +
            (1 / (1 + x) + 1 / 4) * ((1 - x ^ 2) ^ 2 * (1 / 24)) =
          1 - (1 - x) ^ 2 * (48 - (1 + x) * (5 + x)) / 96 := by
      field_simp [h1x_pos]; ring
    have hgap_nn : 0 ≤ (1 - x) ^ 2 * (48 - (1 + x) * (5 + x)) / 96 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (by norm_num)
    calc ‖F z - F 0‖ + x + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
          (1 / (1 + x) + r / (1 - r)) *
            ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2
        ≤ ((1 - x ^ 2) * r / (1 - r)) + x + ((1 - x ^ 2) * r / (1 - r)) +
            (1 / (1 + x) + r / (1 - r)) * ((1 - x ^ 2) ^ 2 * r ^ 2 / (1 - r ^ 2)) := by
          gcongr; exact hdiff.trans hlin
      _ = x + 2 * ((1 - x ^ 2) * (r / (1 - r))) +
            (1 / (1 + x) + r / (1 - r)) * ((1 - x ^ 2) ^ 2 * (r ^ 2 / (1 - r ^ 2))) := by ring
      _ ≤ x + 2 * ((1 - x ^ 2) * (1 / 4)) +
            (1 / (1 + x) + 1 / 4) * ((1 - x ^ 2) ^ 2 * (1 / 24)) := by
          have h1 := mul_le_mul_of_nonneg_left hlin_bound h1x2_nn
          have h2 := mul_le_mul_of_nonneg_left hsq_bound (sq_nonneg (1 - x ^ 2))
          have h3 : 0 ≤ (1 - x ^ 2) ^ 2 * (r ^ 2 / (1 - r ^ 2)) :=
            mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sub_pos.mpr hr2_lt).le)
          nlinarith
      _ = 1 - (1 - x) ^ 2 * (48 - (1 + x) * (5 + x)) / 96 := hid
      _ ≤ 1 := by linarith

/-- Componentwise refined Bohr inequality for holomorphic mappings from the unit ball into the
closed unit polydisc, with exponent `2` and radius `1 / 3`. -/
theorem theorem2_p_two_componentwise {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (i : Fin m) {z : X} (hz : ‖z‖ ≤ 1 / 3) :
    ‖F z i - F 0 i‖ + ‖F 0 i‖ ^ 2 +
      ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z i‖ +
      (1 / (1 + ‖F 0 i‖) + ‖z‖ / (1 - ‖z‖)) *
        ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z i‖ ^ 2 ≤ 1 := by
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := mem_ball_zero_iff.mpr (by linarith)
  have h0_le : ‖F 0 i‖ ≤ 1 :=
    ((pi_norm_le_iff_of_nonneg zero_le_one).mp
      (mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos)))) i
  have htail := refined_tail_coord_le hF hmaps i hz_ball
  have hquad_nn :
      0 ≤ (1 / (1 + ‖F 0 i‖) + ‖z‖ / (1 - ‖z‖)) *
        ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z i‖ ^ 2 := by
    have hz1 : 0 ≤ 1 - ‖z‖ := by linarith [norm_nonneg z]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hdiff : ‖F z i - F 0 i‖ ≤ (1 - ‖F 0 i‖ ^ 2) * ‖z‖ / (1 - ‖z‖) :=
    (norm_sub_zero_coord_le_tsum hF hmaps i hz_ball).trans (by linarith)
  have hmain := sq_add_two_mul_one_sub_sq_mul_div_le_one (norm_nonneg (F 0 i)) h0_le hz
  linarith

/-- Refined Bohr inequality for scalar-codomain (`Fin 1 → ℂ`) holomorphic mappings on the unit
ball of a complex normed space, with exponent `2` and radius `1 / 3`. -/
theorem theorem2_p_two_fin1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → Fin 1 → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin 1 → ℂ) 1))
    {z : X} (hz : ‖z‖ ≤ 1 / 3) :
    ‖F z - F 0‖ + ‖F 0‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
      (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
        ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤ 1 := by
  have h0 : ‖F 0‖ = ‖F 0 0‖ := norm_fin_one (F 0)
  have hdiff : ‖F z - F 0‖ = ‖F z 0 - F 0 0‖ := norm_fin_one (F z - F 0)
  have hpoly (n : ℕ) :
      ‖Complex.taylorHomogPoly F (n + 1) z‖ =
        ‖Complex.taylorHomogPoly F (n + 1) z 0‖ :=
    norm_fin_one _
  simpa only [h0, hdiff, hpoly] using theorem2_p_two_componentwise hF hmaps 0 hz

/-- Refined Bohr inequality for exponent `2` and radius `1 / 3` for arbitrary codomain dimension
`m : ℕ`, assuming uniform initial coordinate moduli and a common maximizing coordinate `i₀`
for all homogeneous Taylor polynomials `Pₙ(z)` (`n ≥ 1`). -/
theorem theorem2_p_two_commonMaxCoord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖)
    {z : X} (hz : ‖z‖ ≤ 1 / 3)
    (hmax : ∃ i₀ : Fin m, ∀ n : ℕ, 1 ≤ n →
      ‖Complex.taylorHomogPoly F n z i₀‖ = ‖Complex.taylorHomogPoly F n z‖) :
    ‖F z - F 0‖ + ‖F 0‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
      (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
        ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤ 1 := by
  obtain ⟨i₀, hi₀⟩ := hmax
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := mem_ball_zero_iff.mpr (by linarith)
  have h0_le : ‖F 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hpoly (n : ℕ) :
      ‖Complex.taylorHomogPoly F (n + 1) z‖ =
        ‖Complex.taylorHomogPoly F (n + 1) z i₀‖ :=
    (hi₀ (n + 1) (Nat.succ_pos n)).symm
  have htail := refined_tail_coord_le hF hmaps i₀ hz_ball
  have hquad_nn :
      0 ≤ (1 / (1 + ‖F 0 i₀‖) + ‖z‖ / (1 - ‖z‖)) *
        ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z i₀‖ ^ 2 := by
    have hz1 : 0 ≤ 1 - ‖z‖ := by linarith [norm_nonneg z]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hdiff : ‖F z - F 0‖ ≤ (1 - ‖F 0‖ ^ 2) * ‖z‖ / (1 - ‖z‖) := by
    have h1 := norm_sub_zero_le_tsum_taylorHomogPoly hF hmaps hz_ball
    simp_rw [hpoly] at h1
    rw [← ha i₀]
    linarith
  have htail' :
      (∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖) +
        (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
          ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤
        (1 - ‖F 0‖ ^ 2) * ‖z‖ / (1 - ‖z‖) := by
    simpa only [hpoly, ha i₀] using htail
  have hmain := sq_add_two_mul_one_sub_sq_mul_div_le_one (norm_nonneg (F 0)) h0_le hz
  linarith

end TheoremTwoAndRepairs

section Counterexample

private noncomputable def counterexampleCoords (m : ℕ) : Fin m → ℂ → ℂ :=
  fun i t ↦
    if (i : ℕ) = 0 then t
    else if (i : ℕ) = 1 then t ^ 2
    else if (i : ℕ) = 2 then t ^ 3
    else 0

private lemma differentiableOn_counterexampleCoords (m : ℕ) (i : Fin m) :
    DifferentiableOn ℂ (counterexampleCoords m i) (Metric.ball (0 : ℂ) 1) := by
  unfold counterexampleCoords
  split_ifs
  · exact differentiable_id.differentiableOn
  · exact (differentiable_id.pow 2).differentiableOn
  · exact (differentiable_id.pow 3).differentiableOn
  · exact differentiableOn_const _

private lemma mapsTo_counterexampleCoords (m : ℕ) (i : Fin m) :
    Set.MapsTo (counterexampleCoords m i)
      (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
  intro t ht
  rw [mem_ball_zero_iff] at ht
  rw [mem_closedBall_zero_iff]
  have ht_nn : 0 ≤ ‖t‖ := norm_nonneg t
  unfold counterexampleCoords
  split_ifs
  · exact ht.le
  · rw [norm_pow]; exact pow_le_one₀ ht_nn ht.le
  · rw [norm_pow]; exact pow_le_one₀ ht_nn ht.le
  · simp

private lemma counterexample_pullback_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} (hm : 3 ≤ m) {z₀ : X} (hz₀ : ‖z₀‖ = 1) {l : StrongDual ℂ X}
    (hl : l ∈ supportingSet z₀) :
    let F : X → Fin m → ℂ := piCompDual (counterexampleCoords m) l
    let z : X := ((1 / 3 : ℝ) : ℂ) • z₀
    DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
      Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1) ∧
      (∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) ∧
      ‖z‖ ≤ 1 / 3 ∧
      ‖F z - F 0‖ + ‖F 0‖ ^ 2 +
          ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
          (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
            ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 = 487 / 486 := by
  intro F z
  have hl_norm : ‖l‖ = 1 := (mem_supportingSet_iff.mp hl).1
  have hl_z₀ : l z₀ = 1 := by
    rw [(mem_supportingSet_iff.mp hl).2, hz₀, Complex.ofReal_one]
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : X) 1) :=
    differentiableOn_piCompDual (differentiableOn_counterexampleCoords m) hl_norm.le
  have hF_maps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1) :=
    mapsTo_piCompDual_closedBall (mapsTo_counterexampleCoords m) hl_norm.le
  have hF0 : F 0 = 0 := by
    ext i
    simp only [F, piCompDual_apply, map_zero, counterexampleCoords, Pi.zero_apply]
    split_ifs <;> norm_num
  have ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖ := fun i ↦ by simp [hF0]
  have hz_norm : ‖z‖ = 1 / 3 := by
    simp only [z, norm_smul, Complex.norm_real, hz₀, mul_one]
    norm_num
  have hl_z : l z = (1 / 3 : ℂ) := by
    simp only [z, map_smul, hl_z₀, smul_eq_mul, mul_one]
    push_cast
    rfl
  have hFz_norm : ‖F z‖ = 1 / 3 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · simp only [F, piCompDual_apply, hl_z, counterexampleCoords]
      split_ifs <;> norm_num
    · have h0 := norm_le_pi_norm (F z) ⟨0, by omega⟩
      have hv : ‖F z ⟨0, by omega⟩‖ = 1 / 3 := by
        simp only [F, piCompDual_apply, hl_z, counterexampleCoords]
        norm_num
      linarith
  have hpoly_apply (k : ℕ) (i : Fin m) :
      Complex.taylorHomogPoly F k z i =
        Complex.taylorCoeffZero (counterexampleCoords m i) k * (1 / 3 : ℂ) ^ k := by
    rw [taylorHomogPoly_piCompDual (differentiableOn_counterexampleCoords m)
      hl_norm.le k z i, hl_z]
  have htc_coord (k : ℕ) (i : Fin m) :
      Complex.taylorCoeffZero (counterexampleCoords m i) k =
        if (i : ℕ) = 0 then (if k = 1 then 1 else 0)
        else if (i : ℕ) = 1 then (if k = 2 then 1 else 0)
        else if (i : ℕ) = 2 then (if k = 3 then 1 else 0)
        else 0 := by
    unfold counterexampleCoords
    by_cases h0 : (i : ℕ) = 0
    · simp only [h0, ↓reduceIte]
      rw [show (fun t : ℂ ↦ t) = fun t ↦ t ^ 1 from funext fun t ↦ (pow_one t).symm,
        Complex.taylorCoeffZero_pow 1 k]
    · by_cases h1 : (i : ℕ) = 1
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
        rw [Complex.taylorCoeffZero_pow 2 k]
      · by_cases h2 : (i : ℕ) = 2
        · simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
          rw [Complex.taylorCoeffZero_pow 3 k]
        · simp only [h0, h1, h2, ↓reduceIte]
          rw [show (fun _ : ℂ ↦ (0 : ℂ)) = 0 from rfl, Complex.taylorCoeffZero_zero_fun]
  have hnorm_p1 : ‖Complex.taylorHomogPoly F 1 z‖ = 1 / 3 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · rw [hpoly_apply 1 i, htc_coord 1 i]; split_ifs <;> norm_num
    · refine le_trans ?_ (norm_le_pi_norm (Complex.taylorHomogPoly F 1 z) ⟨0, by omega⟩)
      rw [hpoly_apply 1 ⟨0, by omega⟩, htc_coord 1 ⟨0, by omega⟩]; norm_num
  have hnorm_p2 : ‖Complex.taylorHomogPoly F 2 z‖ = 1 / 9 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · rw [hpoly_apply 2 i, htc_coord 2 i]; split_ifs <;> norm_num
    · refine le_trans ?_ (norm_le_pi_norm (Complex.taylorHomogPoly F 2 z) ⟨1, by omega⟩)
      rw [hpoly_apply 2 ⟨1, by omega⟩, htc_coord 2 ⟨1, by omega⟩]; norm_num
  have hnorm_p3 : ‖Complex.taylorHomogPoly F 3 z‖ = 1 / 27 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · rw [hpoly_apply 3 i, htc_coord 3 i]; split_ifs <;> norm_num
    · refine le_trans ?_ (norm_le_pi_norm (Complex.taylorHomogPoly F 3 z) ⟨2, by omega⟩)
      rw [hpoly_apply 3 ⟨2, by omega⟩, htc_coord 3 ⟨2, by omega⟩]; norm_num
  have hnorm_tail {n : ℕ} (hn : n ∉ Finset.range 3) :
      ‖Complex.taylorHomogPoly F (n + 1) z‖ = 0 := by
    rw [Finset.mem_range, not_lt] at hn
    have hzero : Complex.taylorHomogPoly F (n + 1) z = 0 := by
      ext i
      rw [hpoly_apply (n + 1) i, htc_coord (n + 1) i, Pi.zero_apply]
      simp [show n ≠ 0 by omega, show n + 1 ≠ 2 by omega, show n + 1 ≠ 3 by omega]
    rw [hzero, norm_zero]
  have hsum1 : ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ = 13 / 27 := by
    rw [tsum_eq_sum (s := Finset.range 3) fun n hn ↦ hnorm_tail hn,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceAdd, hnorm_p1, hnorm_p2, hnorm_p3]
    norm_num
  have hsum2 : ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 = 91 / 729 := by
    rw [tsum_eq_sum (s := Finset.range 3) fun n hn ↦ by rw [hnorm_tail hn, sq, mul_zero],
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceAdd, hnorm_p1, hnorm_p2, hnorm_p3]
    norm_num
  refine ⟨hF_diff, hF_maps, ha, hz_norm.le, ?_⟩
  rw [hF0, sub_zero, hFz_norm, norm_zero, hz_norm, hsum1, hsum2]
  norm_num

/-- Explicit counterexample on `X = ℂ`, `m = 3`: the map `F(z) = (z, z^2, z^3)` satisfies all
hypotheses of the higher-dimensional Bohr inequality with `a = 0` at `z = 1 / 3`, yet the `p = 2`
refined Bohr sum evaluates to `487 / 486 > 1`. -/
theorem theorem2_p_two_counterexample_fin3 :
    let F : ℂ → Fin 3 → ℂ := fun w ↦ ![w, w ^ 2, w ^ 3]
    let z : ℂ := ((1 / 3 : ℝ) : ℂ)
    DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : Fin 3 → ℂ) 1) ∧
      (∀ i : Fin 3, ‖F 0 i‖ = ‖F 0‖) ∧
      ‖z‖ ≤ 1 / 3 ∧
      ‖F z - F 0‖ + ‖F 0‖ ^ 2 +
          ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
          (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
            ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 = 487 / 486 ∧
      1 < ‖F z - F 0‖ + ‖F 0‖ ^ 2 +
          ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
          (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
            ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 := by
  intro F z
  let l : StrongDual ℂ ℂ := ContinuousLinearMap.id ℂ ℂ
  have hl : l ∈ supportingSet (1 : ℂ) := by
    rw [mem_supportingSet_iff]
    simp [l]
  have hF_eq : F = piCompDual (counterexampleCoords 3) l := by
    ext w i
    fin_cases i <;> simp [F, piCompDual_apply, counterexampleCoords, l]
  have hz_eq : z = ((1 / 3 : ℝ) : ℂ) • (1 : ℂ) := by simp [z]
  obtain ⟨hd, hm, ha, hzr, heq⟩ :=
    counterexample_pullback_eq (X := ℂ) (m := 3) le_rfl (norm_one : ‖(1 : ℂ)‖ = 1) hl
  rw [← hF_eq] at hd hm ha heq
  rw [← hz_eq] at hzr heq
  exact ⟨hd, hm, ha, hzr, heq, by rw [heq]; norm_num⟩

/-- Pullback counterexample for every nontrivial complex normed space `X` and `3 ≤ m`: there
exists a holomorphic map `F : ball 0 1 → closedBall 0 1` with `∀ i, ‖F 0 i‖ = ‖F 0‖` and `z : X`
with `‖z‖ ≤ 1 / 3` violating the `p = 2` refined Bohr inequality. -/
theorem theorem2_p_two_counterexample_of_three_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X] {m : ℕ} (hm : 3 ≤ m) :
    ∃ (F : X → Fin m → ℂ) (z : X),
      DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
      Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1) ∧
      (∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) ∧
      ‖z‖ ≤ 1 / 3 ∧
      1 < ‖F z - F 0‖ + ‖F 0‖ ^ 2 +
          ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
          (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
            ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : X)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let z₀ : X := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hz₀_norm : ‖z₀‖ = 1 := by
    simp [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne']
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀_norm]; exact one_ne_zero)
  obtain ⟨l, hl⟩ := nonempty_supportingSet hz₀_ne
  obtain ⟨hd, hm', ha, hzr, heq⟩ := counterexample_pullback_eq hm hz₀_norm hl
  exact ⟨_, _, hd, hm', ha, hzr, by rw [heq]; norm_num⟩

end Counterexample

section SharpnessAndExample

private lemma example_3_2_mono {a₁ a₂ : ℝ} (ha₁_pos : 0 < a₁) (ha₁_sq : 1 / 2 < a₁ ^ 2)
    (h12 : a₁ < a₂) {n : ℕ} (hn : n ≤ 2) :
    (1 - a₂ ^ 2) * a₂ ^ n ≤ (1 - a₁ ^ 2) * a₁ ^ n := by
  have ha₂_pos : 0 < a₂ := ha₁_pos.trans h12
  have ha₂_sq : 1 / 2 < a₂ ^ 2 := by nlinarith
  interval_cases n
  · simp only [pow_zero, mul_one]; nlinarith
  · simp only [pow_one]
    have hdiff_fac : (1 - a₁ ^ 2) * a₁ - (1 - a₂ ^ 2) * a₂ =
        (a₂ - a₁) * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 1) := by ring
    have hpos_fac : 0 ≤ a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 1 := by nlinarith
    have hmul : 0 ≤ (a₂ - a₁) * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 1) :=
      mul_nonneg (by linarith) hpos_fac
    linarith
  · have hdiff_fac : (1 - a₁ ^ 2) * a₁ ^ 2 - (1 - a₂ ^ 2) * a₂ ^ 2 =
        (a₂ ^ 2 - a₁ ^ 2) * (a₁ ^ 2 + a₂ ^ 2 - 1) := by ring
    have hsq_diff : 0 ≤ a₂ ^ 2 - a₁ ^ 2 := by nlinarith
    have hpos_fac : 0 ≤ a₁ ^ 2 + a₂ ^ 2 - 1 := by nlinarith
    have hmul : 0 ≤ (a₂ ^ 2 - a₁ ^ 2) * (a₁ ^ 2 + a₂ ^ 2 - 1) :=
      mul_nonneg hsq_diff hpos_fac
    linarith

private lemma example_3_2_gap {a₂ c : ℝ} {p : ℕ} (hp : p = 1 ∨ p = 2)
    (ha₂_pos : 0 < a₂) (ha₂_lt : a₂ < 1)
    (hmin : 1 - min (1 / 2) (c / 3) < a₂) :
    1 < a₂ ^ p + c := by
  have ha2p_ge : a₂ ^ 2 ≤ a₂ ^ p := by
    rcases hp with rfl | rfl
    · rw [pow_one]; nlinarith
    · exact le_rfl
  have ha2_sq_gt : 1 < a₂ ^ 2 + c := by
    by_cases hc1 : 1 ≤ c
    · have ha₂_sq_pos : 0 < a₂ ^ 2 := sq_pos_of_pos ha₂_pos
      linarith
    · push Not at hc1
      have hmin_eq : min (1 / 2) (c / 3) = c / 3 := min_eq_right (by linarith)
      rw [hmin_eq] at hmin
      have hc3 : 0 < 1 - c / 3 := by linarith
      have hsq : (1 - c / 3) ^ 2 < a₂ ^ 2 := by nlinarith
      nlinarith
  linarith

private lemma norm_taylorCoeffZero_blaschkeInvol_mul_pow {a r : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r) (n : ℕ) :
    ‖Complex.taylorCoeffZero (Complex.blaschkeInvol a) (n + 1) * (r : ℂ) ^ (n + 1)‖ =
      (1 - a ^ 2) * a ^ n * r ^ (n + 1) := by
  simp only [Complex.taylorCoeffZero_blaschkeInvol a (Nat.succ_pos n),
    show n + 1 - 1 = n from rfl, norm_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hr0]
  have h1a : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
    rw [show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by nlinarith only [ha0, ha1])]
  rw [h1a]
  ring

/-- Sharpness of the refined Bohr radii `r₁ = 1 / 5` (`p = 1`) and `r₂ = 1 / 3` (`p = 2`) for any
nontrivial complex normed space `X` and positive dimension `m`. -/
theorem theorem2_sharpness {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    {m : ℕ} [NeZero m] {p : ℕ} (hp : p = 1 ∨ p = 2)
    {r : ℝ} (hr : r ∈ Set.Ioo (if p = 1 then (1 / 5 : ℝ) else 1 / 3) 1) :
    ∃ (F : X → Fin m → ℂ) (z : X),
      DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
      Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1) ∧
      (∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) ∧
      z ∈ Metric.ball (0 : X) 1 ∧
      ‖z‖ = r ∧
      1 < ‖F z - F 0‖ + ‖F 0‖ ^ p +
          ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
          (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
            ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 := by
  have : Nonempty (Fin m) := ⟨0⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let z₀ : X := ((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀
  have hz₀_norm : ‖z₀‖ = 1 := by
    simp [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le),
      inv_mul_cancel₀ hx₀_pos.ne']
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀_norm]; exact one_ne_zero)
  obtain ⟨l, hl⟩ := nonempty_supportingSet hz₀_ne
  have hl_norm : ‖l‖ = 1 := (mem_supportingSet_iff.mp hl).1
  have hl_z₀ : l z₀ = 1 := by
    rw [(mem_supportingSet_iff.mp hl).2, hz₀_norm, Complex.ofReal_one]
  have hr0 : 0 < r := by
    rcases hp with rfl | rfl
    · simp only [↓reduceIte] at hr; linarith [hr.1]
    · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hr; linarith [hr.1]
  have hr1 : r < 1 := hr.2
  let u : Fin m → ℂ := fun _ ↦ 1
  let z : X := (r : ℂ) • z₀
  have hz_norm : ‖z‖ = r := by
    simp [z, norm_smul, Real.norm_of_nonneg hr0.le, hz₀_norm]
  have hz_mem : z ∈ Metric.ball (0 : X) 1 := mem_ball_zero_iff.mpr (by rwa [hz_norm])
  have hl_z : l z = (r : ℂ) := by
    simp [z, hl_z₀]
  let g : ℝ → ℝ := fun lam ↦
    (1 - lam ^ 2) * r / (1 - lam * r) + lam ^ p + (1 - lam ^ 2) * r / (1 - r)
  let d : ℝ → ℝ := fun lam ↦ (g lam - 1) / (1 - lam)
  have hlim_sum : Tendsto
      (fun lam : ℝ ↦ (1 + lam) * r / (1 - lam * r) + (1 + lam) * r / (1 - r))
      (𝓝[<] (1 : ℝ)) (𝓝 (4 * r / (1 - r))) := by
    have hcont : ContinuousAt
        (fun lam : ℝ ↦ (1 + lam) * r / (1 - lam * r) + (1 + lam) * r / (1 - r)) 1 :=
      ContinuousAt.add
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using sub_ne_zero.mpr hr1.ne'))
        (ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hr1.ne'))
    have hval : (1 + (1 : ℝ)) * r / (1 - 1 * r) + (1 + 1) * r / (1 - r) = 4 * r / (1 - r) := by
      ring
    exact hval ▸ (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hexists_pos : ∃ lam ∈ Set.Ioo (0 : ℝ) 1, 1 < g lam := by
    have hfin : ∃ lam ∈ Set.Ioo (0 : ℝ) 1, 0 < d lam := by
      rcases hp with rfl | rfl
      · simp only [↓reduceIte] at hr
        have hr5 : 1 / 5 < r := hr.1
        have hev : ∀ᶠ lam in 𝓝[<] (1 : ℝ),
            d lam = (1 + lam) * r / (1 - lam * r) + (1 + lam) * r / (1 - r) - 1 := by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with lam hlam
          have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.2.ne'
          have h1lr : 1 - lam * r ≠ 0 :=
            sub_ne_zero.mpr (by nlinarith [hlam.1, hlam.2, hr0, hr1])
          have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
          dsimp only [d, g]; rw [pow_one]; field_simp [h1lam, h1lr, h1r]; ring
        have hlim_d : Tendsto d (𝓝[<] (1 : ℝ)) (𝓝 (4 * r / (1 - r) - 1)) :=
          (hlim_sum.sub tendsto_const_nhds).congr' (hev.mono fun _ h ↦ h.symm)
        have hpos : 0 < 4 * r / (1 - r) - 1 := by
          rw [sub_pos, lt_div_iff₀ (sub_pos.mpr hr1)]; linarith
        obtain ⟨lam, hpos_lam, hmem⟩ :=
          ((hlim_d.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
        exact ⟨lam, hmem, hpos_lam⟩
      · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hr
        have hr3 : 1 / 3 < r := hr.1
        have hev : ∀ᶠ lam in 𝓝[<] (1 : ℝ),
            d lam = (1 + lam) * r / (1 - lam * r) + (1 + lam) * r / (1 - r) - (1 + lam) := by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with lam hlam
          have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.2.ne'
          have h1lr : 1 - lam * r ≠ 0 :=
            sub_ne_zero.mpr (by nlinarith [hlam.1, hlam.2, hr0, hr1])
          have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
          dsimp only [d, g]; field_simp [h1lam, h1lr, h1r]; ring
        have hlim_1p : Tendsto (fun lam : ℝ ↦ 1 + lam) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
          have hcont : ContinuousAt (fun lam : ℝ ↦ 1 + lam) 1 := by fun_prop
          simpa [one_add_one_eq_two] using hcont.tendsto.mono_left nhdsWithin_le_nhds
        have hlim_d : Tendsto d (𝓝[<] (1 : ℝ)) (𝓝 (4 * r / (1 - r) - 2)) :=
          (hlim_sum.sub hlim_1p).congr' (hev.mono fun _ h ↦ h.symm)
        have hpos : 0 < 4 * r / (1 - r) - 2 := by
          rw [sub_pos, lt_div_iff₀ (sub_pos.mpr hr1)]; linarith
        obtain ⟨lam, hpos_lam, hmem⟩ :=
          ((hlim_d.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
        exact ⟨lam, hmem, hpos_lam⟩
    obtain ⟨lam, hlam_mem, hlam_pos⟩ := hfin
    refine ⟨lam, hlam_mem, ?_⟩
    have hmul := (lt_div_iff₀ (sub_pos.mpr hlam_mem.2)).mp hlam_pos
    linarith
  obtain ⟨lam, hlam_mem, hg_gt⟩ := hexists_pos
  have hlam_abs : |lam| < 1 := by rw [abs_of_pos hlam_mem.1]; exact hlam_mem.2
  let F : X → Fin m → ℂ := rankOnePolydiscMap (Complex.blaschkeInvol lam) l u
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : X) 1) :=
    differentiableOn_rankOnePolydiscMap (Complex.differentiableOn_blaschkeInvol hlam_abs)
      hl_norm.le u
  have hF_maps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1) :=
    mapsTo_closedBall_rankOnePolydiscMap
      (Complex.mapsTo_closedBall_blaschkeInvol hlam_abs) hl_norm.le (fun _ ↦ by simp [u])
  have hF0_eq : F 0 = fun _ : Fin m ↦ (lam : ℂ) := by ext i; simp [F, u]
  have hF0_norm : ‖F 0‖ = lam := by
    rw [hF0_eq, pi_norm_const, Complex.norm_real, Real.norm_of_nonneg hlam_mem.1.le]
  have ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖ := fun i ↦ by
    rw [hF0_norm, hF0_eq]
    simp [Complex.norm_real, Real.norm_of_nonneg hlam_mem.1.le]
  have hFz_sub_norm : ‖F z - F 0‖ = (1 - lam ^ 2) * r / (1 - lam * r) := by
    have h1lr : (1 : ℂ) - (lam : ℂ) * (r : ℂ) ≠ 0 := by
      have hne : (1 - lam * r : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (by nlinarith [hlam_mem.1, hlam_mem.2, hr0, hr1])
      exact_mod_cast hne
    have hdiff_c : F z - F 0 = fun _ : Fin m ↦
        (-(((1 - lam ^ 2) * r / (1 - lam * r) : ℝ) : ℂ)) := by
      ext i
      simp only [Pi.sub_apply, F, rankOnePolydiscMap_apply, hl_z, u, mul_one,
        Complex.blaschkeInvol_apply, map_zero]
      push_cast; field_simp [h1lr]; ring
    have hnn : 0 ≤ (1 - lam ^ 2) * r / (1 - lam * r) := by
      have h1 : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam_mem.1, hlam_mem.2]
      have h2 : 0 < 1 - lam * r := by nlinarith [hlam_mem.1, hlam_mem.2, hr0, hr1]
      positivity
    rw [hdiff_c, pi_norm_const, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hpoly_norm (n : ℕ) :
      ‖Complex.taylorHomogPoly F (n + 1) z‖ =
        ‖Complex.taylorCoeffZero (Complex.blaschkeInvol lam) (n + 1)‖ * r ^ (n + 1) := by
    have hfun : Complex.taylorHomogPoly F (n + 1) z = fun _ : Fin m ↦
        Complex.taylorCoeffZero (Complex.blaschkeInvol lam) (n + 1) * (r : ℂ) ^ (n + 1) := by
      ext i
      rw [taylorHomogPoly_rankOnePolydiscMap
        (Complex.differentiableOn_blaschkeInvol hlam_abs) hl_norm.le u (n + 1) z i, hl_z]
      simp [u]
    rw [hfun, pi_norm_const, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have htail := Complex.refined_bohr_tail_one_blaschkeInvol_eq hlam_abs hr0.le hr1
  have hbl0 : ‖Complex.blaschkeInvol lam 0‖ = lam := by
    rw [Complex.blaschkeInvol_zero_right, Complex.norm_real, Real.norm_of_nonneg hlam_mem.1.le]
  rw [hbl0] at htail
  have hsum_eq :
      ‖F z - F 0‖ + ‖F 0‖ ^ p + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
          (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
            ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 = g lam := by
    simp_rw [hpoly_norm]
    rw [hFz_sub_norm, hF0_norm, hz_norm]
    have hsq_rw : (fun n : ℕ ↦ (‖Complex.taylorCoeffZero (Complex.blaschkeInvol lam) (n + 1)‖ *
        r ^ (n + 1)) ^ 2) = fun n ↦
        ‖Complex.taylorCoeffZero (Complex.blaschkeInvol lam) (n + 1)‖ ^ 2 *
          r ^ (2 * (n + 1)) := by
      funext n
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul]
    rw [hsq_rw]
    dsimp only [g]
    linarith [htail]
  exact ⟨F, z, hF_diff, hF_maps, ha, hz_mem, hz_norm, by rw [hsum_eq]; exact hg_gt⟩

/-- Necessity of uniform initial coordinate moduli: for `z₀` on the unit sphere,
`l ∈ supportingSet z₀`, `a₁ ∈ (√(1/2), 1)`, `p ∈ {1, 2}`, and `r ∈ (0, 1)`, there exists
`δ ∈ (a₁, 1)` such that for every `a₂ ∈ (δ, 1)`, the two-component Blaschke-involution map
satisfies `DifferentiableOn`, `MapsTo`, and exceeds `1` in the refined Bohr sum at `r • z₀`. -/
theorem example_3_2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {z₀ : X} (hz₀ : ‖z₀‖ = 1) {l : StrongDual ℂ X} (hl : l ∈ supportingSet z₀)
    {a₁ : ℝ} (ha₁ : a₁ ∈ Set.Ioo (Real.sqrt (1 / 2)) 1)
    {p : ℕ} (hp : p = 1 ∨ p = 2) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ ∈ Set.Ioo a₁ 1, ∀ a₂ ∈ Set.Ioo δ 1,
      let F : X → Fin 2 → ℂ := fun w ↦
        ![((a₁ : ℂ) - l w) / (1 - (a₁ : ℂ) * l w),
          ((a₂ : ℂ) - l w) / (1 - (a₂ : ℂ) * l w)]
      let z : X := (r : ℂ) • z₀
      DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
        Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) ∧
        1 < ‖F z - F 0‖ + ‖F 0‖ ^ p +
            ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
            (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
              ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 := by
  have hl_norm : ‖l‖ = 1 := (mem_supportingSet_iff.mp hl).1
  have hl_z₀ : l z₀ = 1 := by
    rw [(mem_supportingSet_iff.mp hl).2, hz₀, Complex.ofReal_one]
  have hsqrt_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have ha₁_pos : 0 < a₁ := hsqrt_pos.trans ha₁.1
  have ha₁_lt : a₁ < 1 := ha₁.2
  have ha₁_sq_gt : 1 / 2 < a₁ ^ 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith [ha₁.1, hsqrt_pos]
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  let c : ℝ := (1 - a₁ ^ 2) * r * (1 + a₁ * r + a₁ ^ 2 * r ^ 2)
  have hc_pos : 0 < c := by
    have h1 : 0 < 1 - a₁ ^ 2 := by nlinarith
    positivity
  let δ : ℝ := max ((a₁ + 1) / 2) (1 - min (1 / 2) (c / 3))
  have hδ_gt : a₁ < δ := lt_max_of_lt_left (by linarith)
  have hδ_lt : δ < 1 := by
    refine max_lt (by linarith) ?_
    have hmin_pos : 0 < min (1 / 2) (c / 3) := lt_min (by norm_num) (by linarith)
    linarith
  refine ⟨δ, ⟨hδ_gt, hδ_lt⟩, fun a₂ ha₂ ↦ ?_⟩
  intro F z
  have ha₂_gt_a₁ : a₁ < a₂ := hδ_gt.trans ha₂.1
  have ha₂_pos : 0 < a₂ := ha₁_pos.trans ha₂_gt_a₁
  have ha₂_lt : a₂ < 1 := ha₂.2
  have ha₁_abs : |a₁| < 1 := by rw [abs_of_pos ha₁_pos]; exact ha₁_lt
  have ha₂_abs : |a₂| < 1 := by rw [abs_of_pos ha₂_pos]; exact ha₂_lt
  let gs : Fin 2 → ℂ → ℂ := ![Complex.blaschkeInvol a₁, Complex.blaschkeInvol a₂]
  have hF_eq : F = piCompDual gs l := by
    ext w i
    fin_cases i <;> simp [F, gs, piCompDual_apply, Complex.blaschkeInvol_apply]
  have hgs_diff : ∀ i : Fin 2, DifferentiableOn ℂ (gs i) (Metric.ball (0 : ℂ) 1) :=
    Fin.forall_fin_two.mpr ⟨Complex.differentiableOn_blaschkeInvol ha₁_abs,
      Complex.differentiableOn_blaschkeInvol ha₂_abs⟩
  have hgs_maps : ∀ i : Fin 2,
      Set.MapsTo (gs i) (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
    Fin.forall_fin_two.mpr ⟨Complex.mapsTo_closedBall_blaschkeInvol ha₁_abs,
      Complex.mapsTo_closedBall_blaschkeInvol ha₂_abs⟩
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : X) 1) :=
    hF_eq ▸ differentiableOn_piCompDual hgs_diff hl_norm.le
  have hF_maps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) :=
    hF_eq ▸ mapsTo_piCompDual_closedBall hgs_maps hl_norm.le
  have hz_norm : ‖z‖ = r := by
    simp [z, norm_smul, Real.norm_of_nonneg hr0.le, hz₀]
  have hz_mem : z ∈ Metric.ball (0 : X) 1 := mem_ball_zero_iff.mpr (by rwa [hz_norm])
  have hl_z : l z = (r : ℂ) := by simp [z, hl_z₀]
  have hF0_0 : ‖F 0 0‖ = a₁ := by simp [F, Complex.norm_real, Real.norm_of_nonneg ha₁_pos.le]
  have hF0_1 : ‖F 0 1‖ = a₂ := by simp [F, Complex.norm_real, Real.norm_of_nonneg ha₂_pos.le]
  have hF0_norm : ‖F 0‖ = a₂ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg ha₂_pos.le).mpr
      (Fin.forall_fin_two.mpr ⟨hF0_0.le.trans ha₂_gt_a₁.le, hF0_1.le⟩)) ?_
    have h1 := norm_le_pi_norm (F 0) 1
    linarith [hF0_1]
  have hcoord0 (n : ℕ) :
      ‖Complex.taylorHomogPoly F (n + 1) z 0‖ = (1 - a₁ ^ 2) * a₁ ^ n * r ^ (n + 1) := by
    rw [hF_eq, taylorHomogPoly_piCompDual hgs_diff hl_norm.le (n + 1) z 0, hl_z]
    exact norm_taylorCoeffZero_blaschkeInvol_mul_pow ha₁_pos ha₁_lt hr0.le n
  have hcoord1 (n : ℕ) :
      ‖Complex.taylorHomogPoly F (n + 1) z 1‖ = (1 - a₂ ^ 2) * a₂ ^ n * r ^ (n + 1) := by
    rw [hF_eq, taylorHomogPoly_piCompDual hgs_diff hl_norm.le (n + 1) z 1, hl_z]
    exact norm_taylorCoeffZero_blaschkeInvol_mul_pow ha₂_pos ha₂_lt hr0.le n
  have hpoly_norm (n : ℕ) (hn : n ≤ 2) :
      ‖Complex.taylorHomogPoly F (n + 1) z‖ = (1 - a₁ ^ 2) * a₁ ^ n * r ^ (n + 1) := by
    have hnn : 0 ≤ (1 - a₁ ^ 2) * a₁ ^ n * r ^ (n + 1) := by
      have h1 : 0 ≤ 1 - a₁ ^ 2 := by nlinarith only [ha₁_pos, ha₁_lt]
      positivity
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hnn).mpr
      (Fin.forall_fin_two.mpr ⟨(hcoord0 n).le, ?_⟩)) ((hcoord0 n).symm.trans_le
        (norm_le_pi_norm _ 0))
    rw [hcoord1 n]
    exact mul_le_mul_of_nonneg_right
      (example_3_2_mono ha₁_pos ha₁_sq_gt ha₂_gt_a₁ hn) (pow_nonneg hr0.le _)
  have hsumm := summable_norm_taylorHomogPoly hF_diff hF_maps hz_mem
  have hsum_range : ∑ n ∈ Finset.range 3, ‖Complex.taylorHomogPoly F (n + 1) z‖ = c := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hpoly_norm 0 (by omega), hpoly_norm 1 (by omega), hpoly_norm 2 (by omega)]
    dsimp only [c]; ring
  have hc_le : c ≤ ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ :=
    hsum_range ▸ hsumm.sum_le_tsum (Finset.range 3) fun _ _ ↦ norm_nonneg _
  have hquad_nn :
      0 ≤ (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
        ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 := by
    have hz1 : 0 ≤ 1 - ‖z‖ := by rw [hz_norm]; linarith only [hr1]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hmin_lt : 1 - min (1 / 2) (c / 3) < a₂ := (le_max_right _ _ : _ ≤ δ).trans_lt ha₂.1
  have hgap := example_3_2_gap hp ha₂_pos ha₂_lt hmin_lt
  refine ⟨hF_diff, hF_maps, ?_⟩
  rw [hF0_norm] at hquad_nn ⊢
  linarith only [norm_nonneg (F z - F 0), hc_le, hquad_nn, hgap]

/-- Concrete joint non-vacuity sanity check on `X = Fin 2 → ℂ` and `m = 2`, exhibiting a
non-constant holomorphic map `F` and a nonzero point `z` simultaneously satisfying all hypotheses
and conclusions of the `p = 1` inequality and the common-maximizing-coordinate `p = 2`
inequality. -/
theorem theorem2_joint_nonvacuity :
    let F : (Fin 2 → ℂ) → Fin 2 → ℂ := fun w _ ↦ (1 / 2 : ℂ) * (1 + w 0)
    let z : Fin 2 → ℂ := ![((1 / 5 : ℝ) : ℂ), 0]
    DifferentiableOn ℂ F (Metric.ball (0 : Fin 2 → ℂ) 1) ∧
      Set.MapsTo F (Metric.ball (0 : Fin 2 → ℂ) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) ∧
      (∀ i : Fin 2, ‖F 0 i‖ = ‖F 0‖) ∧
      z ≠ 0 ∧
      F z ≠ F 0 ∧
      ‖z‖ ≤ 1 / 5 ∧
      ‖z‖ ≤ 1 / 3 ∧
      (∃ i₀ : Fin 2, ∀ n : ℕ, 1 ≤ n →
        ‖Complex.taylorHomogPoly F n z i₀‖ = ‖Complex.taylorHomogPoly F n z‖) ∧
      (‖F z - F 0‖ + ‖F 0‖ + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
        (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
          ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤ 1) ∧
      (‖F z - F 0‖ + ‖F 0‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ +
        (1 / (1 + ‖F 0‖) + ‖z‖ / (1 - ‖z‖)) *
          ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤ 1) := by
  intro F z
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : Fin 2 → ℂ) 1) :=
    differentiableOn_pi.mpr fun _ ↦
      (((differentiable_const (1 : ℂ)).add (differentiable_apply 0)).const_mul
        (1 / 2 : ℂ)).differentiableOn
  have hF_maps : Set.MapsTo F (Metric.ball (0 : Fin 2 → ℂ) 1)
      (Metric.closedBall (0 : Fin 2 → ℂ) 1) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _
    have hw0 : ‖w 0‖ < 1 := (norm_le_pi_norm w 0).trans_lt hw
    dsimp only [F]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have htri : ‖(1 : ℂ) + w 0‖ ≤ ‖(1 : ℂ)‖ + ‖w 0‖ := norm_add_le _ _
    simp only [norm_one] at htri
    linarith
  have ha : ∀ i : Fin 2, ‖F 0 i‖ = ‖F 0‖ := fun _ ↦ by
    have hconst : F 0 = fun _ : Fin 2 ↦ (1 / 2 : ℂ) := by ext j; simp [F]
    rw [hconst, pi_norm_const]
  have hz_ne : z ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [z, Matrix.cons_val_zero, Pi.zero_apply] at h0; norm_num at h0
  have hFz_ne : F z ≠ F 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [F, z, Matrix.cons_val_zero, Pi.zero_apply, add_zero, mul_one] at h0
    norm_num at h0
  have hz_norm : ‖z‖ = 1 / 5 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_) ?_
    · refine Fin.forall_fin_two.mpr ⟨?_, by simp [z]⟩
      simp only [z, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs]; norm_num
    · refine le_trans ?_ (norm_le_pi_norm z 0)
      simp only [z, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hz5 : ‖z‖ ≤ 1 / 5 := hz_norm.le
  have hz3 : ‖z‖ ≤ 1 / 3 := by linarith
  have hmax : ∃ i₀ : Fin 2, ∀ n : ℕ, 1 ≤ n →
      ‖Complex.taylorHomogPoly F n z i₀‖ = ‖Complex.taylorHomogPoly F n z‖ := by
    refine ⟨0, fun n _ ↦ ?_⟩
    have hconst : Complex.taylorHomogPoly F n z =
        fun _ : Fin 2 ↦ Complex.taylorHomogPoly F n z 0 := funext fun i ↦ by
      rw [Complex.taylorHomogPoly_apply_pi (Metric.ball_mem_nhds 0 one_pos) hF_diff n z i,
        Complex.taylorHomogPoly_apply_pi (Metric.ball_mem_nhds 0 one_pos) hF_diff n z 0]
    conv_rhs => rw [hconst, pi_norm_const]
  exact ⟨hF_diff, hF_maps, ha, hz_ne, hFz_ne, hz5, hz3, hmax,
    theorem2_p_one hF_diff hF_maps ha hz5,
    theorem2_p_two_commonMaxCoord hF_diff hF_maps ha hz3 hmax⟩

end SharpnessAndExample

end Papers.arxiv_2511_18953
