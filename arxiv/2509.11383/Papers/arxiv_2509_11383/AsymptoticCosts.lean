module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin (Franklin) Feng, Yue Hu, and Xu Kuang,
   "Prioritizing Recurrent Services", arXiv:2509.11383 (2025-09-14),
   https://arxiv.org/abs/2509.11383v1.
   Original paper copyright (c) 2025 Lin (Franklin) Feng, Yue Hu, and Xu Kuang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2509_11383.SmallLoadDuration

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-Load Asymptotic Holding-Cost Expansions (`\varepsilon \to 0^+`)

Formalization of the third-order small-load ($\varepsilon \to 0^+$) asymptotic expansions of the
Stage-A and Stage-B holding costs (`\eqref{eq:C_iA}`, `\eqref{eq:C_iB}`) and the small-load
holding-cost comparison in Appendix A.2.1 of Lin
(Franklin) Feng, Yue Hu, and Xu Kuang, *Prioritizing Recurrent Services* (`arXiv:2509.11383`,
2025-09-14).

## Main declarations

- `Papers.arxiv_2509_11383.stageA_cost_taylor3`,
  `Papers.arxiv_2509_11383.stageB_cost_taylor3`: third-order small-load expansions of
  $C_i^{(A)}/\mu$ and $C_i^{(B)}/\mu$ in $x = \varepsilon/\mu$.
- `Papers.arxiv_2509_11383.small_load_stageAB_cost_lt`: strict cost advantage of prioritizing
  class `1` over class `0` for sufficiently small $\varepsilon > 0$ when $\kappa_0 > \kappa_1$.

## Source correspondence

- Appendix A.2.1 (`\eqref{eq:C_iA}`, `\eqref{eq:C_iB}`, lines 473–492):
  `stageA_cost_taylor3`, `stageB_cost_taylor3`, `small_load_stageAB_cost_lt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2509_11383

private lemma pow_le_pow_chain {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x ^ 4 ≤ x ^ 3 ∧ x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := by
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  have hx4 : x ^ 4 ≤ x ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  exact ⟨hx4, hx3, hx2⟩

/-- Third-order small-load expansion of the Stage-A holding cost (`\eqref{eq:C_iA}`):
$|C_i^{(A)} / \mu - (\frac{3}{2} x^2 + \frac{2}{3} \gamma_i r_i x^3)| \le C x^4$ for
$0 < x \le 1$. -/
theorem stageA_cost_taylor3 {ri γi μ : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hγi : 0 < γi) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps ti : ℝ}, 0 ≤ ti →
      eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))) →
      0 < eps / μ → eps / μ ≤ 1 →
      let x : ℝ := eps / μ
      let costA : ℝ := 2 * eps * ti - (1 - ri) * μ / 2 * ti ^ 2 -
        ri * μ / γi * (ti - (1 - Real.exp (-γi * ti)) / γi)
      |costA / μ - ((3 / 2) * x ^ 2 + (2 / 3) * γi * ri * x ^ 3)| ≤ C * x ^ 4 := by
  obtain ⟨Kt2, hKt2, ht2⟩ := stageA_time_taylor2 hri₀ hri₁ hγi hμ
  obtain ⟨Kt3, hKt3, ht3⟩ := stageA_time_taylor3 hri₀ hri₁ hγi hμ
  obtain ⟨B, _, _, C₃, hB, _, _, _, hpow⟩ :=
    stageA_time_power_bounds hri₀ hri₁ hγi hμ
  let Q₂ : ℝ := Kt2 * (B + 1 + ri * γi / 2) + (ri * γi / 2) ^ 2
  refine ⟨2 * Kt3 + (1 / 2) * Q₂ + (ri * γi / 6) * C₃ + (ri * γi ^ 2 / 24) * B ^ 4 +
      γi ^ 2 * ri * (3 * ri + 1) / 3,
    by positivity, fun {eps ti} hti heq hx₀ hx₁ ↦ ?_⟩
  set x : ℝ := eps / μ
  set costA : ℝ := 2 * eps * ti - (1 - ri) * μ / 2 * ti ^ 2 -
    ri * μ / γi * (ti - (1 - Real.exp (-γi * ti)) / γi)
  obtain ⟨_, hti_le_B, _, _, _, hdiff3_nn, hdiff3, _, hti_pow4⟩ := hpow hti heq rfl hx₀ hx₁
  rw [← show x = eps / μ from rfl] at hti_le_B hdiff3_nn hdiff3 hti_pow4
  have hx_pow := pow_le_pow_chain hx₀.le hx₁
  obtain ⟨ht4_lo, ht4_hi⟩ := exp_neg_taylor4_bounds (mul_nonneg hγi.le hti)
  rw [← neg_mul] at ht4_lo ht4_hi
  have hγne : γi ≠ 0 := hγi.ne'
  have hμne : μ ≠ 0 := hμ.ne'
  have hcostA_div : costA / μ =
      2 * x * ti - (1 - ri) / 2 * ti ^ 2 -
      (ri / γi) * (ti - (1 - Real.exp (-γi * ti)) / γi) := by
    dsimp only [costA, x]
    field_simp
  have hcostA_id : costA / μ =
      2 * x * ti - (1 / 2) * ti ^ 2 + (ri * γi / 6) * ti ^ 3 -
      (ri / γi ^ 2) * (Real.exp (-γi * ti) -
        (1 - γi * ti + (γi * ti) ^ 2 / 2 - (γi * ti) ^ 3 / 6)) := by
    rw [hcostA_div]; field_simp; ring
  have hquad_bound : |(ti ^ 2 - x ^ 2) - (ri * γi) * x ^ 3| ≤ Q₂ * x ^ 4 := by
    let p : ℝ := x + (ri * γi / 2) * x ^ 2
    have hp_err : |ti - p| ≤ Kt2 * x ^ 3 := ht2 hti heq hx₀ hx₁
    have hp_sum : |ti + p| ≤ (B + 1 + ri * γi / 2) * x := by
      rw [abs_of_nonneg (by positivity)]
      have hqx : (ri * γi / 2) * x ^ 2 ≤ (ri * γi / 2) * x :=
        mul_le_mul_of_nonneg_left hx_pow.2.2 (by positivity)
      dsimp only [p]
      linarith only [hti_le_B, hqx, show (B + 1 + ri * γi / 2) * x =
        B * x + x + (ri * γi / 2) * x by ring]
    have hid2 : (ti ^ 2 - x ^ 2) - (ri * γi) * x ^ 3 =
        (ti - p) * (ti + p) + (ri * γi / 2) ^ 2 * x ^ 4 := by
      dsimp only [p]; ring
    rw [hid2]
    calc |(ti - p) * (ti + p) + (ri * γi / 2) ^ 2 * x ^ 4|
        ≤ |(ti - p) * (ti + p)| + |(ri * γi / 2) ^ 2 * x ^ 4| := abs_add_le _ _
      _ = |ti - p| * |ti + p| + (ri * γi / 2) ^ 2 * x ^ 4 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ri * γi / 2) ^ 2 * x ^ 4)]
      _ ≤ (Kt2 * x ^ 3) * ((B + 1 + ri * γi / 2) * x) + (ri * γi / 2) ^ 2 * x ^ 4 := by
          gcongr
      _ = Q₂ * x ^ 4 := by dsimp only [Q₂]; ring
  have ht3_b := abs_le.1 (ht3 hti heq hx₀ hx₁)
  have hq_b := abs_le.1 hquad_bound
  have hrem_exp : 0 ≤ (ri / γi ^ 2) * (Real.exp (-γi * ti) -
        (1 - γi * ti + (γi * ti) ^ 2 / 2 - (γi * ti) ^ 3 / 6)) ∧
      (ri / γi ^ 2) * (Real.exp (-γi * ti) -
        (1 - γi * ti + (γi * ti) ^ 2 / 2 - (γi * ti) ^ 3 / 6)) ≤
      (ri * γi ^ 2 / 24) * B ^ 4 * x ^ 4 := by
    refine ⟨mul_nonneg (by positivity) ht4_lo, ?_⟩
    calc (ri / γi ^ 2) * (Real.exp (-γi * ti) -
            (1 - γi * ti + (γi * ti) ^ 2 / 2 - (γi * ti) ^ 3 / 6))
        ≤ (ri / γi ^ 2) * ((γi * ti) ^ 4 / 24) :=
          mul_le_mul_of_nonneg_left ht4_hi (by positivity)
      _ = (ri * γi ^ 2 / 24) * ti ^ 4 := by field_simp
      _ ≤ (ri * γi ^ 2 / 24) * (B ^ 4 * x ^ 4) :=
          mul_le_mul_of_nonneg_left hti_pow4 (by positivity)
      _ = (ri * γi ^ 2 / 24) * B ^ 4 * x ^ 4 := by ring
  have hmain_id : (2 * x * ti - (1 / 2) * ti ^ 2 + (ri * γi / 6) * ti ^ 3) -
      ((3 / 2) * x ^ 2 + (2 / 3) * γi * ri * x ^ 3) =
      2 * x * (ti - (x + (ri * γi / 2) * x ^ 2 + (γi ^ 2 * ri * (3 * ri - 1) / 6) * x ^ 3)) -
      ((1 / 2) * ((ti ^ 2 - x ^ 2) - (ri * γi) * x ^ 3)) +
      (ri * γi / 6) * (ti ^ 3 - x ^ 3) +
      (γi ^ 2 * ri * (3 * ri - 1) / 3) * x ^ 4 := by ring
  have hx54 : x ^ 5 ≤ x ^ 4 := by
    calc x ^ 5 = x ^ 4 * x := by ring
      _ ≤ x ^ 4 * 1 := mul_le_mul_of_nonneg_left hx₁ (by positivity)
      _ = x ^ 4 := mul_one _
  have hxt_lo : -2 * Kt3 * x ^ 4 ≤
      2 * x * (ti - (x + (ri * γi / 2) * x ^ 2 + (γi ^ 2 * ri * (3 * ri - 1) / 6) * x ^ 3)) := by
    have h1 := mul_le_mul_of_nonneg_left ht3_b.1 (by positivity : 0 ≤ 2 * x)
    have h2 : (2 * Kt3) * x ^ 5 ≤ (2 * Kt3) * x ^ 4 :=
      mul_le_mul_of_nonneg_left hx54 (by positivity : 0 ≤ 2 * Kt3)
    linarith only [h1, h2,
      show 2 * x * (-Kt3 * (eps / μ) ^ 4) = -((2 * Kt3) * x ^ 5) by dsimp only [x]; ring,
      show -2 * Kt3 * x ^ 4 = -((2 * Kt3) * x ^ 4) by ring]
  have hxt_hi :
      2 * x * (ti - (x + (ri * γi / 2) * x ^ 2 + (γi ^ 2 * ri * (3 * ri - 1) / 6) * x ^ 3)) ≤
      2 * Kt3 * x ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left ht3_b.2 (by positivity : 0 ≤ 2 * x)
    have h2 : 2 * x * (Kt3 * (eps / μ) ^ 4) ≤ 2 * Kt3 * x ^ 4 := by
      rw [show 2 * x * (Kt3 * (eps / μ) ^ 4) = (2 * Kt3) * x ^ 5 by dsimp only [x]; ring,
        show 2 * Kt3 * x ^ 4 = (2 * Kt3) * x ^ 4 by ring]
      exact mul_le_mul_of_nonneg_left hx54 (by positivity : 0 ≤ 2 * Kt3)
    linarith only [h1, h2]
  have hc3_lo : 0 ≤ (ri * γi / 6) * (ti ^ 3 - x ^ 3) := mul_nonneg (by positivity) hdiff3_nn
  have hc3_hi : (ri * γi / 6) * (ti ^ 3 - x ^ 3) ≤ (ri * γi / 6) * C₃ * x ^ 4 := by
    calc (ri * γi / 6) * (ti ^ 3 - x ^ 3) ≤ (ri * γi / 6) * (C₃ * x ^ 4) :=
          mul_le_mul_of_nonneg_left hdiff3 (by positivity)
      _ = (ri * γi / 6) * C₃ * x ^ 4 := by ring
  have hrem4 : -(γi ^ 2 * ri * (3 * ri + 1) / 3) * x ^ 4 ≤
      (γi ^ 2 * ri * (3 * ri - 1) / 3) * x ^ 4 ∧
      (γi ^ 2 * ri * (3 * ri - 1) / 3) * x ^ 4 ≤
      (γi ^ 2 * ri * (3 * ri + 1) / 3) * x ^ 4 := by
    have h1 : -(3 * ri + 1) ≤ 3 * ri - 1 := by linarith only [hri₀]
    have h2 : 3 * ri - 1 ≤ 3 * ri + 1 := by linarith only []
    refine ⟨?_, ?_⟩
    · have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (γi ^ 2 * ri / 3) * x ^ 4)
      linarith only [h1',
        show (γi ^ 2 * ri / 3) * x ^ 4 * -(3 * ri + 1) =
          -(γi ^ 2 * ri * (3 * ri + 1) / 3) * x ^ 4 by ring,
        show (γi ^ 2 * ri / 3) * x ^ 4 * (3 * ri - 1) =
          (γi ^ 2 * ri * (3 * ri - 1) / 3) * x ^ 4 by ring]
    · have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (γi ^ 2 * ri / 3) * x ^ 4)
      linarith only [h2',
        show (γi ^ 2 * ri / 3) * x ^ 4 * (3 * ri - 1) =
          (γi ^ 2 * ri * (3 * ri - 1) / 3) * x ^ 4 by ring,
        show (γi ^ 2 * ri / 3) * x ^ 4 * (3 * ri + 1) =
          (γi ^ 2 * ri * (3 * ri + 1) / 3) * x ^ 4 by ring]
  have hhalf_lo : -(1 / 2) * (Q₂ * x ^ 4) ≤ (1 / 2) * (ti ^ 2 - x ^ 2 - ri * γi * x ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_left hq_b.1 (by positivity : 0 ≤ (1 : ℝ) / 2)
    linarith only [h1, show (1 / 2 : ℝ) * -(Q₂ * x ^ 4) = -(1 / 2) * (Q₂ * x ^ 4) by ring]
  have hhalf_hi : (1 / 2) * (ti ^ 2 - x ^ 2 - ri * γi * x ^ 3) ≤ (1 / 2) * (Q₂ * x ^ 4) :=
    mul_le_mul_of_nonneg_left hq_b.2 (by positivity : 0 ≤ (1 : ℝ) / 2)
  dsimp only
  have hsub_swap :
      (2 * x * ti - (1 / 2) * ti ^ 2 + (ri * γi / 6) * ti ^ 3 -
        (ri / γi ^ 2) * (Real.exp (-γi * ti) -
          (1 - γi * ti + (γi * ti) ^ 2 / 2 - (γi * ti) ^ 3 / 6))) -
      ((3 / 2) * x ^ 2 + (2 / 3) * γi * ri * x ^ 3) =
      (2 * x * ti - (1 / 2) * ti ^ 2 + (ri * γi / 6) * ti ^ 3 -
        ((3 / 2) * x ^ 2 + (2 / 3) * γi * ri * x ^ 3)) -
      (ri / γi ^ 2) * (Real.exp (-γi * ti) -
        (1 - γi * ti + (γi * ti) ^ 2 / 2 - (γi * ti) ^ 3 / 6)) := by ring
  have hC_exp :
      (2 * Kt3 + (1 / 2) * Q₂ + (ri * γi / 6) * C₃ + (ri * γi ^ 2 / 24) * B ^ 4 +
        γi ^ 2 * ri * (3 * ri + 1) / 3) * x ^ 4 =
      2 * Kt3 * x ^ 4 + (1 / 2) * (Q₂ * x ^ 4) + (ri * γi / 6) * C₃ * x ^ 4 +
      (ri * γi ^ 2 / 24) * B ^ 4 * x ^ 4 + (γi ^ 2 * ri * (3 * ri + 1) / 3) * x ^ 4 := by ring
  have hs1 : 0 ≤ 2 * Kt3 * x ^ 4 := by positivity
  have hs2 : 0 ≤ (1 / 2) * (Q₂ * x ^ 4) := by positivity
  have hs3 : 0 ≤ (ri * γi / 6) * C₃ * x ^ 4 := by positivity
  have hs4 : 0 ≤ (γi ^ 2 * ri * (3 * ri + 1) / 3) * x ^ 4 := by positivity
  have hs5 : 0 ≤ (ri * γi ^ 2 / 24) * B ^ 4 * x ^ 4 := by positivity
  rw [hcostA_id, hsub_swap, abs_le]
  generalize (ri / γi ^ 2) * (Real.exp (-γi * ti) -
    (1 - γi * ti + (γi * ti) ^ 2 / 2 - (γi * ti) ^ 3 / 6)) = Rexp at hrem_exp ⊢
  constructor
  · linarith only [hxt_lo, hhalf_hi, hc3_lo, hrem_exp.2, hmain_id, hrem4.1, hC_exp,
      hs1, hs2, hs3, hs4, hs5]
  · linarith only [hxt_hi, hhalf_lo, hc3_hi, hrem_exp.1, hmain_id, hrem4.2, hC_exp,
      hs1, hs2, hs3, hs4, hs5]

private lemma resonantReturnIntegral_ge_sub_sq {γj lami s : ℝ}
    (hγj : 0 ≤ γj) (hlami : 0 ≤ lami) (hs : 0 ≤ s) :
    s - (γj + lami) * s ^ 2 ≤ resonantReturnIntegral γj lami s := by
  rw [resonantReturnIntegral_apply]
  have hmono := intervalIntegral.integral_mono_on hs
    (Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun u : ℝ ↦ 1 - (γj + lami) * s) 0 s)
    (Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-γj * (s - u)) * Real.exp (-lami * u)) 0 s)
    fun u hu ↦ by
      have hu0 : 0 ≤ u := hu.1
      have hus : u ≤ s := hu.2
      have harg : -((γj + lami) * s) ≤ -(γj * (s - u) + lami * u) := by
        nlinarith [mul_nonneg hγj hu0, mul_nonneg hlami (sub_nonneg.2 hus)]
      have h1 := Real.one_sub_le_exp_neg ((γj + lami) * s)
      have h2 := Real.exp_le_exp.2 harg
      rw [← Real.exp_add]
      refine h1.trans (h2.trans_eq ?_)
      congr 1; ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [hmono, show (s - 0) * (1 - (γj + lami) * s) = s - (γj + lami) * s ^ 2 by ring]

private lemma continuous_resonantReturnIntegral (γj lami : ℝ) :
    Continuous (resonantReturnIntegral γj lami) := by
  have heq_r : resonantReturnIntegral γj lami =
      fun s ↦ Real.exp (-γj * s) * ∫ u in (0 : ℝ)..s, Real.exp ((γj - lami) * u) := by
    ext s
    rw [resonantReturnIntegral_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [heq_r]
  exact (Continuous.comp Real.continuous_exp (continuous_const.mul continuous_id)).mul
    (intervalIntegral.continuous_primitive
      (fun _ _ ↦ (Continuous.comp Real.continuous_exp
        (continuous_const.mul continuous_id)).intervalIntegrable _ _) 0)

private lemma stageB_cost_expansion_terms {ri rj γi γj D x ai Δj : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hrj₀ : 0 < rj) (hrj₁ : rj < 1)
    (hγi : 0 < γi) (hγj : 0 < γj) (hx : 0 ≤ x) (hΔj : 0 ≤ Δj)
    (hai_nn : 0 ≤ ai) (hai_le_x : ai ≤ (ri * γi / (1 - ri)) * x)
    (hΔj_pow3 : Δj ^ 3 ≤ D ^ 3 * x ^ 3) (hΔj_pow4 : Δj ^ 4 ≤ D ^ 4 * x ^ 4) :
    let lami : ℝ := (1 - ri) * γi
    ((1 - rj) / 2) * ai * Δj ^ 2 -
        (1 - rj) * (ri * γi / (1 - ri)) * (lami / 6) * D ^ 3 * x ^ 4 ≤
      (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) ∧
    (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) ≤
      ((1 - rj) / 2) * ai * Δj ^ 2 ∧
    -(rj / 2) * Δj ^ 2 + (rj * γj / 6) * Δj ^ 3 -
        (rj * γj ^ 2 / 24) * D ^ 4 * x ^ 4 ≤
      -(rj / γj) * (Δj + (Real.exp (-γj * Δj) - 1) / γj) ∧
    -(rj / γj) * (Δj + (Real.exp (-γj * Δj) - 1) / γj) ≤
      -(rj / 2) * Δj ^ 2 + (rj * γj / 6) * Δj ^ 3 ∧
    (rj / 2) * ai * Δj ^ 2 -
        rj * ((γj + lami) / 3) * (ri * γi / (1 - ri)) * D ^ 3 * x ^ 4 ≤
      rj * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s ∧
    rj * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s ≤
      (rj / 2) * ai * Δj ^ 2 := by
  intro lami
  have h1mri : 0 < 1 - ri := sub_pos.2 hri₁
  have h1mrj : 0 < 1 - rj := sub_pos.2 hrj₁
  have hlami : 0 < lami := mul_pos h1mri hγi
  have hlne : lami ≠ 0 := hlami.ne'
  have hγjne : γj ≠ 0 := hγj.ne'
  obtain ⟨hl3_lo, hl3_hi⟩ := exp_neg_taylor3_bounds (mul_nonneg hlami.le hΔj)
  rw [← neg_mul] at hl3_lo hl3_hi
  have ht1_lo : ((1 - rj) / 2) * ai * Δj ^ 2 -
      (1 - rj) * (ri * γi / (1 - ri)) * (lami / 6) * D ^ 3 * x ^ 4 ≤
      (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) := by
    have h1 : (lami / 2) * Δj ^ 2 - (lami ^ 2 / 6) * Δj ^ 3 ≤
        Δj + (Real.exp (-lami * Δj) - 1) / lami := by
      have h2 : lami * Δj - (lami * Δj) ^ 2 / 2 + (lami * Δj) ^ 3 / 6 ≥
          1 - Real.exp (-lami * Δj) := by
        linarith
      calc (lami / 2) * Δj ^ 2 - (lami ^ 2 / 6) * Δj ^ 3
          = (lami * Δj - (lami * Δj - (lami * Δj) ^ 2 / 2 + (lami * Δj) ^ 3 / 6)) / lami := by
              field_simp; ring
        _ ≤ (lami * Δj - (1 - Real.exp (-lami * Δj))) / lami :=
              div_le_div_of_nonneg_right (by linarith) hlami.le
        _ = Δj + (Real.exp (-lami * Δj) - 1) / lami := by field_simp; ring
    have hmul : ((1 - rj) * ai / lami) * ((lami / 2) * Δj ^ 2 - (lami ^ 2 / 6) * Δj ^ 3) ≤
        (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsimp : ((1 - rj) * ai / lami) * ((lami / 2) * Δj ^ 2 - (lami ^ 2 / 6) * Δj ^ 3) =
        ((1 - rj) / 2) * ai * Δj ^ 2 - (1 - rj) * ai * (lami / 6) * Δj ^ 3 := by
      field_simp
    have hcub : (1 - rj) * ai * (lami / 6) * Δj ^ 3 ≤
        (1 - rj) * (ri * γi / (1 - ri)) * (lami / 6) * D ^ 3 * x ^ 4 := by
      calc (1 - rj) * ai * (lami / 6) * Δj ^ 3 ≤
            (1 - rj) * ((ri * γi / (1 - ri)) * x) * (lami / 6) * (D ^ 3 * x ^ 3) := by gcongr
        _ = (1 - rj) * (ri * γi / (1 - ri)) * (lami / 6) * D ^ 3 * x ^ 4 := by ring
    linarith only [hmul, hsimp, hcub]
  have ht1_hi : (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) ≤
      ((1 - rj) / 2) * ai * Δj ^ 2 := by
    have h1 : Δj + (Real.exp (-lami * Δj) - 1) / lami ≤ (lami / 2) * Δj ^ 2 := by
      calc Δj + (Real.exp (-lami * Δj) - 1) / lami
          = (lami * Δj - (1 - Real.exp (-lami * Δj))) / lami := by field_simp; ring
        _ ≤ (lami * Δj - (lami * Δj - (lami * Δj) ^ 2 / 2)) / lami :=
              div_le_div_of_nonneg_right (by linarith) hlami.le
        _ = (lami / 2) * Δj ^ 2 := by field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 - rj) * ai / lami)
    have hsimp : ((1 - rj) * ai / lami) * ((lami / 2) * Δj ^ 2) =
        ((1 - rj) / 2) * ai * Δj ^ 2 := by field_simp
    linarith only [hmul, hsimp]
  obtain ⟨hg4_lo, hg4_hi⟩ := exp_neg_taylor4_bounds (mul_nonneg hγj.le hΔj)
  rw [← neg_mul] at hg4_lo hg4_hi
  have ht2_lo : -(rj / 2) * Δj ^ 2 + (rj * γj / 6) * Δj ^ 3 -
      (rj * γj ^ 2 / 24) * D ^ 4 * x ^ 4 ≤
      -(rj / γj) * (Δj + (Real.exp (-γj * Δj) - 1) / γj) := by
    have h1 : Δj + (Real.exp (-γj * Δj) - 1) / γj ≤
        (γj / 2) * Δj ^ 2 - (γj ^ 2 / 6) * Δj ^ 3 + (γj ^ 3 / 24) * Δj ^ 4 := by
      calc Δj + (Real.exp (-γj * Δj) - 1) / γj
          = (γj * Δj - (1 - Real.exp (-γj * Δj))) / γj := by field_simp; ring
        _ ≤ (γj * Δj - (γj * Δj - (γj * Δj) ^ 2 / 2 + (γj * Δj) ^ 3 / 6 -
              (γj * Δj) ^ 4 / 24)) / γj :=
              div_le_div_of_nonneg_right (by linarith) hγj.le
        _ = (γj / 2) * Δj ^ 2 - (γj ^ 2 / 6) * Δj ^ 3 + (γj ^ 3 / 24) * Δj ^ 4 := by
              field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hrj₀.le hγj.le)
    have hsimp : (rj / γj) * ((γj / 2) * Δj ^ 2 - (γj ^ 2 / 6) * Δj ^ 3 +
        (γj ^ 3 / 24) * Δj ^ 4) =
        (rj / 2) * Δj ^ 2 - (rj * γj / 6) * Δj ^ 3 + (rj * γj ^ 2 / 24) * Δj ^ 4 := by
      field_simp
    have hq4 : (rj * γj ^ 2 / 24) * Δj ^ 4 ≤ (rj * γj ^ 2 / 24) * D ^ 4 * x ^ 4 := by
      calc (rj * γj ^ 2 / 24) * Δj ^ 4 ≤ (rj * γj ^ 2 / 24) * (D ^ 4 * x ^ 4) :=
            mul_le_mul_of_nonneg_left hΔj_pow4 (by positivity)
        _ = (rj * γj ^ 2 / 24) * D ^ 4 * x ^ 4 := by ring
    linarith only [hmul, hsimp, hq4]
  have ht2_hi : -(rj / γj) * (Δj + (Real.exp (-γj * Δj) - 1) / γj) ≤
      -(rj / 2) * Δj ^ 2 + (rj * γj / 6) * Δj ^ 3 := by
    have h1 : (γj / 2) * Δj ^ 2 - (γj ^ 2 / 6) * Δj ^ 3 ≤
        Δj + (Real.exp (-γj * Δj) - 1) / γj := by
      calc (γj / 2) * Δj ^ 2 - (γj ^ 2 / 6) * Δj ^ 3
          = (γj * Δj - (γj * Δj - (γj * Δj) ^ 2 / 2 + (γj * Δj) ^ 3 / 6)) / γj := by
              field_simp; ring
        _ ≤ (γj * Δj - (1 - Real.exp (-γj * Δj))) / γj :=
              div_le_div_of_nonneg_right (by linarith) hγj.le
        _ = Δj + (Real.exp (-γj * Δj) - 1) / γj := by field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hrj₀.le hγj.le)
    have hsimp : (rj / γj) * ((γj / 2) * Δj ^ 2 - (γj ^ 2 / 6) * Δj ^ 3) =
        (rj / 2) * Δj ^ 2 - (rj * γj / 6) * Δj ^ 3 := by field_simp
    linarith only [hmul, hsimp]
  have hres_int_lo : Δj ^ 2 / 2 - ((γj + lami) / 3) * Δj ^ 3 ≤
      ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s := by
    have hmono := intervalIntegral.integral_mono_on hΔj
      (Continuous.intervalIntegrable (μ := volume)
        (by fun_prop : Continuous fun s : ℝ ↦ s - (γj + lami) * s ^ 2) 0 Δj)
      ((continuous_resonantReturnIntegral γj lami).intervalIntegrable 0 Δj)
      fun s hs ↦ resonantReturnIntegral_ge_sub_sq hγj.le hlami.le hs.1
    have hprim : ∫ s in (0 : ℝ)..Δj, (s - (γj + lami) * s ^ 2) =
        Δj ^ 2 / 2 - ((γj + lami) / 3) * Δj ^ 3 := by
      have hd : ∀ s, HasDerivAt (fun t ↦ t ^ 2 / 2 - ((γj + lami) / 3) * t ^ 3)
          (s - (γj + lami) * s ^ 2) s := fun s ↦ by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
          convert (hasDerivAt_id' s).mul (hasDerivAt_id' s) using 1
          · ext t; simp [pow_two]
          · ring
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
          convert hsq.div_const 2 using 1
          ring
        have h2 : HasDerivAt (fun t : ℝ ↦ ((γj + lami) / 3) * t ^ 3)
            ((γj + lami) * s ^ 2) s := by
          have hcub : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * s ^ 2) s := by
            convert hsq.mul (hasDerivAt_id' s) using 1
            · ext t; dsimp [Pi.mul_apply]; ring
            · ring
          convert hcub.const_mul ((γj + lami) / 3) using 1
          ring
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δj)]
      simp
    linarith only [hmono, hprim]
  have hres_int_hi : ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s ≤ Δj ^ 2 / 2 := by
    have hmono := intervalIntegral.integral_mono_on hΔj
      ((continuous_resonantReturnIntegral γj lami).intervalIntegrable 0 Δj)
      (Continuous.intervalIntegrable (μ := volume)
        (by fun_prop : Continuous fun s : ℝ ↦ s) 0 Δj)
      fun s hs ↦ resonantReturnIntegral_le_min hγj.le hlami.le hs.1
    have hprim : ∫ s in (0 : ℝ)..Δj, s = Δj ^ 2 / 2 := by
      have hd : ∀ s, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := fun s ↦ by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
          convert (hasDerivAt_id' s).mul (hasDerivAt_id' s) using 1
          · ext t; simp [pow_two]
          · ring
        convert hsq.div_const 2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δj)]
      simp
    linarith only [hmono, hprim]
  have ht3_lo : (rj / 2) * ai * Δj ^ 2 -
      rj * ((γj + lami) / 3) * (ri * γi / (1 - ri)) * D ^ 3 * x ^ 4 ≤
      rj * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s := by
    have h1 := mul_le_mul_of_nonneg_left hres_int_lo (mul_nonneg hrj₀.le hai_nn)
    have hcub : rj * ai * ((γj + lami) / 3) * Δj ^ 3 ≤
        rj * ((γj + lami) / 3) * (ri * γi / (1 - ri)) * D ^ 3 * x ^ 4 := by
      calc rj * ai * ((γj + lami) / 3) * Δj ^ 3 ≤
            rj * ((ri * γi / (1 - ri)) * x) * ((γj + lami) / 3) * (D ^ 3 * x ^ 3) := by gcongr
        _ = rj * ((γj + lami) / 3) * (ri * γi / (1 - ri)) * D ^ 3 * x ^ 4 := by ring
    linarith only [h1, hcub]
  have ht3_hi : rj * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s ≤
      (rj / 2) * ai * Δj ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hres_int_hi (mul_nonneg hrj₀.le hai_nn)
    linarith only [h1]
  exact ⟨ht1_lo, ht1_hi, ht2_lo, ht2_hi, ht3_lo, ht3_hi⟩

/-- Third-order small-load expansion of the Stage-B holding cost (`\eqref{eq:C_iB}`):
$|C_i^{(B)} / \mu - (\frac{1}{2} x^2 + (\frac{1}{2} \gamma_i r_i +
\frac{1}{6} \gamma_j r_j) x^3)| \le C x^4$ for small $x > 0$. -/
theorem stageB_cost_taylor3 {ri rj γi γj μ : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hrj₀ : 0 < rj) (hrj₁ : rj < 1)
    (hγi : 0 < γi) (hγj : 0 < γj) (hμ : 0 < μ) :
    ∃ (x₀ C : ℝ), 0 < x₀ ∧ 0 ≤ C ∧ ∀ {eps ti Δj : ℝ}, 0 ≤ ti → 0 ≤ Δj →
      eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))) →
      (let lami : ℝ := (1 - ri) * γi
       let ai : ℝ := ri * (1 - Real.exp (-γi * ti))
       Δj - (ai / lami) * (1 - Real.exp (-lami * Δj)) =
         (eps - (rj * μ / γj * (1 - Real.exp (-γj * Δj)) -
           rj * μ * ai * resonantReturnIntegral γj lami Δj)) / ((1 - rj) * μ)) →
      0 < eps / μ → eps / μ ≤ x₀ →
      let x : ℝ := eps / μ
      let lami : ℝ := (1 - ri) * γi
      let ai : ℝ := ri * (1 - Real.exp (-γi * ti))
      let costB : ℝ := eps * Δj - (1 - rj) * μ / 2 * Δj ^ 2 +
        (1 - rj) * μ * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) -
        rj * μ / γj * (Δj + (Real.exp (-γj * Δj) - 1) / γj) +
        rj * μ * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s
      |costB / μ - ((1 / 2) * x ^ 2 + ((1 / 2) * γi * ri + (1 / 6) * γj * rj) * x ^ 3)| ≤
        C * x ^ 4 := by
  obtain ⟨Ka, hKa, ha_t2⟩ := stageA_alloc_taylor2 hri₀ hri₁ hγi hμ
  obtain ⟨x₀, D, hx₀_pos, hx₀_le_one, h1_le_D, hpowB⟩ :=
    stageB_duration_power_bounds hri₀ hri₁ hrj₀ hrj₁ hγi hγj hμ
  obtain ⟨x₁, Kd, hx₁_pos, hKd, hd_t2⟩ :=
    stageB_duration_taylor2 hri₀ hri₁ hrj₀ hrj₁ hγi hγj hμ
  have h1mri : 0 < 1 - ri := sub_pos.2 hri₁
  have h1mrj : 0 < 1 - rj := sub_pos.2 hrj₁
  let c₂ : ℝ := γi * ri + γj * rj / 2
  let Q_d : ℝ := Kd * (D + 1 + c₂) + c₂ ^ 2
  refine ⟨min x₀ x₁,
    Kd + (1 / 2) * Q_d +
      (1 / 2) * (ri * γi * (c₂ + Kd) * (D + 1) + (1 - ri) * ri * γi ^ 2 / 2 + Ka * D ^ 2) +
      (rj * γj / 6) * (c₂ + Kd) * (D ^ 2 + D + 1) +
      (1 - rj) * (ri * γi / (1 - ri)) * ((1 - ri) * γi / 6) * D ^ 3 +
      (rj * γj ^ 2 / 24) * D ^ 4 +
      rj * ((γj + (1 - ri) * γi) / 3) * (ri * γi / (1 - ri)) * D ^ 3,
    lt_min hx₀_pos hx₁_pos, by positivity, fun {eps ti Δj} hti hΔj hti_eq hΔj_eq hx₀ hx₁ ↦ ?_⟩
  set x : ℝ := eps / μ
  set lami : ℝ := (1 - ri) * γi
  set ai : ℝ := ri * (1 - Real.exp (-γi * ti))
  set costB : ℝ := eps * Δj - (1 - rj) * μ / 2 * Δj ^ 2 +
    (1 - rj) * μ * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) -
    rj * μ / γj * (Δj + (Real.exp (-γj * Δj) - 1) / γj) +
    rj * μ * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s
  have hx_le_x₀ : x ≤ x₀ := hx₁.trans (min_le_left _ _)
  have hx_le_x₁ : x ≤ x₁ := hx₁.trans (min_le_right _ _)
  have hx_le_one : x ≤ 1 := hx_le_x₀.trans hx₀_le_one
  have hx_pow := pow_le_pow_chain hx₀.le hx_le_one
  have hlami : 0 < lami := mul_pos h1mri hγi
  obtain ⟨hai_nn, hai_le_x, hx_le_Δj, hΔj_le_D, hΔj_pow2, hΔj_pow3, hΔj_pow4⟩ :=
    hpowB hti hΔj hti_eq hΔj_eq hx₀ hx_le_x₀
  have hμne : μ ≠ 0 := hμ.ne'
  have hlne : lami ≠ 0 := hlami.ne'
  have hγjne : γj ≠ 0 := hγj.ne'
  have hcostB_div : costB / μ =
      x * Δj - (1 - rj) / 2 * Δj ^ 2 +
      (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) -
      rj / γj * (Δj + (Real.exp (-γj * Δj) - 1) / γj) +
      rj * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s := by
    dsimp only [costB, x]
    field_simp
  obtain ⟨ht1_lo, ht1_hi, ht2_lo, ht2_hi, ht3_lo, ht3_hi⟩ :=
    stageB_cost_expansion_terms hri₀ hri₁ hrj₀ hrj₁ hγi hγj hx₀.le hΔj
      hai_nn hai_le_x hΔj_pow3 hΔj_pow4
  have hd_b := abs_le.1 (hd_t2 hti hΔj hti_eq hΔj_eq hx₀ hx_le_x₁)
  have ha_t2_b := abs_le.1 (ha_t2 hti hti_eq hx₀ hx_le_one)
  have hdiff2_nn : 0 ≤ Δj ^ 2 - x ^ 2 := by nlinarith only [hx_le_Δj, hx₀]
  have hdiff3_nn : 0 ≤ Δj ^ 3 - x ^ 3 := by
    rw [show Δj ^ 3 - x ^ 3 = (Δj - x) * (Δj ^ 2 + Δj * x + x ^ 2) by ring]
    exact mul_nonneg (sub_nonneg.2 hx_le_Δj) (by positivity)
  have hdiff3_le : Δj ^ 3 - x ^ 3 ≤ (c₂ + Kd) * (D ^ 2 + D + 1) * x ^ 4 := by
    have hfac : Δj ^ 3 - x ^ 3 = (Δj - x) * (Δj ^ 2 + Δj * x + x ^ 2) := by ring
    have hkd3 : Kd * x ^ 3 ≤ Kd * x ^ 2 := mul_le_mul_of_nonneg_left hx_pow.2.1 hKd
    have h1 : Δj - x ≤ (c₂ + Kd) * x ^ 2 := by
      dsimp only [c₂]
      linarith only [hd_b.2, hkd3]
    have hdx : Δj * x ≤ D * x ^ 2 := by
      calc Δj * x ≤ (D * x) * x := mul_le_mul_of_nonneg_right hΔj_le_D hx₀.le
        _ = D * x ^ 2 := by ring
    have hquad : Δj ^ 2 + Δj * x + x ^ 2 ≤ (D ^ 2 + D + 1) * x ^ 2 := by
      linarith only [hΔj_pow2, hdx]
    calc Δj ^ 3 - x ^ 3 = (Δj - x) * (Δj ^ 2 + Δj * x + x ^ 2) := hfac
      _ ≤ ((c₂ + Kd) * x ^ 2) * ((D ^ 2 + D + 1) * x ^ 2) :=
          mul_le_mul h1 hquad (by positivity) (by positivity)
      _ = (c₂ + Kd) * (D ^ 2 + D + 1) * x ^ 4 := by ring
  have hquad_d : |(Δj ^ 2 - x ^ 2) - 2 * c₂ * x ^ 3| ≤ Q_d * x ^ 4 := by
    let p : ℝ := x + c₂ * x ^ 2
    have hp_err : |Δj - p| ≤ Kd * x ^ 3 := by
      dsimp only [p, c₂]; exact hd_t2 hti hΔj hti_eq hΔj_eq hx₀ hx_le_x₁
    have hp_sum : |Δj + p| ≤ (D + 1 + c₂) * x := by
      rw [abs_of_nonneg (by positivity)]
      have hc2x : c₂ * x ^ 2 ≤ c₂ * x := mul_le_mul_of_nonneg_left hx_pow.2.2 (by positivity)
      dsimp only [p]
      linarith only [hΔj_le_D, hc2x]
    have hid2 : (Δj ^ 2 - x ^ 2) - 2 * c₂ * x ^ 3 =
        (Δj - p) * (Δj + p) + c₂ ^ 2 * x ^ 4 := by dsimp only [p]; ring
    rw [hid2]
    calc |(Δj - p) * (Δj + p) + c₂ ^ 2 * x ^ 4|
        ≤ |(Δj - p) * (Δj + p)| + |c₂ ^ 2 * x ^ 4| := abs_add_le _ _
      _ = |Δj - p| * |Δj + p| + c₂ ^ 2 * x ^ 4 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c₂ ^ 2 * x ^ 4)]
      _ ≤ (Kd * x ^ 3) * ((D + 1 + c₂) * x) + c₂ ^ 2 * x ^ 4 := by gcongr
      _ = Q_d * x ^ 4 := by dsimp only [Q_d]; ring
  have hai_d2_lo : ri * γi * x ^ 3 -
      ((1 - ri) * ri * γi ^ 2 / 2 + Ka * D ^ 2) * x ^ 4 ≤ ai * Δj ^ 2 := by
    have h1 : ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 - Ka * x ^ 3 ≤ ai := by
      dsimp only [ai, x]; linarith only [ha_t2_b.1]
    have h2 : (ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 - Ka * x ^ 3) * x ^ 2 ≤
        ai * Δj ^ 2 := by
      calc (ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 - Ka * x ^ 3) * x ^ 2
          ≤ ai * x ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
        _ ≤ ai * Δj ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith only [hdiff2_nn]) hai_nn
    have h3 : Ka * x ^ 5 ≤ Ka * D ^ 2 * x ^ 4 := by
      have hx54 : x ^ 5 ≤ x ^ 4 := by
        calc x ^ 5 = x ^ 4 * x := by ring
          _ ≤ x ^ 4 * 1 := mul_le_mul_of_nonneg_left hx_le_one (by positivity)
          _ = x ^ 4 := mul_one _
      have hD2 : 1 ≤ D ^ 2 := by nlinarith only [h1_le_D]
      have hKa1 : Ka * x ^ 4 ≤ Ka * D ^ 2 * x ^ 4 := by
        calc Ka * x ^ 4 = Ka * 1 * x ^ 4 := by ring
          _ ≤ Ka * D ^ 2 * x ^ 4 := by gcongr
      exact (mul_le_mul_of_nonneg_left hx54 hKa).trans hKa1
    linarith only [h2, h3,
      show (ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 - Ka * x ^ 3) * x ^ 2 =
        ri * γi * x ^ 3 - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 4 - Ka * x ^ 5 by ring]
  have hai_d2_hi : ai * Δj ^ 2 ≤ ri * γi * x ^ 3 +
      (ri * γi * (c₂ + Kd) * (D + 1) + Ka * D ^ 2) * x ^ 4 := by
    have h1 : ai ≤ ri * γi * x + Ka * x ^ 3 := by
      have h2 : ai ≤ ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 + Ka * x ^ 3 := by
        dsimp only [ai, x]; linarith only [ha_t2_b.2]
      have : 0 ≤ ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 := by positivity
      linarith only [h2, this]
    have hd2_le : Δj ^ 2 ≤ x ^ 2 + (c₂ + Kd) * (D + 1) * x ^ 3 := by
      have hfac : Δj ^ 2 - x ^ 2 = (Δj - x) * (Δj + x) := by ring
      have hkd3 : Kd * x ^ 3 ≤ Kd * x ^ 2 := mul_le_mul_of_nonneg_left hx_pow.2.1 hKd
      have hdx1 : Δj - x ≤ (c₂ + Kd) * x ^ 2 := by
        dsimp only [c₂]; linarith only [hd_b.2, hkd3]
      have hdx2 : Δj + x ≤ (D + 1) * x := by linarith only [hΔj_le_D]
      calc Δj ^ 2 = x ^ 2 + (Δj - x) * (Δj + x) := by ring
        _ ≤ x ^ 2 + ((c₂ + Kd) * x ^ 2) * ((D + 1) * x) := by gcongr
        _ = x ^ 2 + (c₂ + Kd) * (D + 1) * x ^ 3 := by ring
    have hsplit : (ri * γi * x + Ka * x ^ 3) * Δj ^ 2 ≤
        (ri * γi * x) * (x ^ 2 + (c₂ + Kd) * (D + 1) * x ^ 3) + (Ka * x ^ 3) * (D ^ 2 * x ^ 2) := by
      have ha_part : (ri * γi * x) * Δj ^ 2 ≤
          (ri * γi * x) * (x ^ 2 + (c₂ + Kd) * (D + 1) * x ^ 3) :=
        mul_le_mul_of_nonneg_left hd2_le (by positivity)
      have kb_part : (Ka * x ^ 3) * Δj ^ 2 ≤ (Ka * x ^ 3) * (D ^ 2 * x ^ 2) :=
        mul_le_mul_of_nonneg_left hΔj_pow2 (by positivity)
      linarith only [ha_part, kb_part, show (ri * γi * x + Ka * x ^ 3) * Δj ^ 2 =
        (ri * γi * x) * Δj ^ 2 + (Ka * x ^ 3) * Δj ^ 2 by ring]
    have hkd : (Ka * x ^ 3) * (D ^ 2 * x ^ 2) ≤ Ka * D ^ 2 * x ^ 4 := by
      have hx54 : x ^ 5 ≤ x ^ 4 := by
        calc x ^ 5 = x ^ 4 * x := by ring
          _ ≤ x ^ 4 * 1 := mul_le_mul_of_nonneg_left hx_le_one (by positivity)
          _ = x ^ 4 := mul_one _
      calc (Ka * x ^ 3) * (D ^ 2 * x ^ 2) = (Ka * D ^ 2) * x ^ 5 := by ring
        _ ≤ (Ka * D ^ 2) * x ^ 4 := by gcongr
        _ = Ka * D ^ 2 * x ^ 4 := by ring
    have hcalc : (ri * γi * x) * (x ^ 2 + (c₂ + Kd) * (D + 1) * x ^ 3) =
        ri * γi * x ^ 3 + (ri * γi * (c₂ + Kd) * (D + 1)) * x ^ 4 := by ring
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg Δj)
    linarith only [hsplit, hkd, hcalc, hmul]
  have hmain_id : (x * Δj - (1 / 2) * Δj ^ 2 + (1 / 2) * ai * Δj ^ 2 + (rj * γj / 6) * Δj ^ 3) -
      ((1 / 2) * x ^ 2 + ((1 / 2) * γi * ri + (1 / 6) * γj * rj) * x ^ 3) =
      x * (Δj - (x + c₂ * x ^ 2)) - ((1 / 2) * ((Δj ^ 2 - x ^ 2) - 2 * c₂ * x ^ 3)) +
      (1 / 2) * (ai * Δj ^ 2 - ri * γi * x ^ 3) +
      (rj * γj / 6) * (Δj ^ 3 - x ^ 3) := by dsimp only [c₂]; ring
  have hq_b := abs_le.1 hquad_d
  have hxd_lo : 0 ≤ Kd * x ^ 4 + x * (Δj - (x + c₂ * x ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hd_b.1 hx₀.le
    dsimp only [c₂] at h1 ⊢
    linarith only [h1, show x * (-Kd * x ^ 3) = -(Kd * x ^ 4) by ring]
  have hxd_hi : x * (Δj - (x + c₂ * x ^ 2)) ≤ Kd * x ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hd_b.2 hx₀.le
    dsimp only [c₂] at h1 ⊢
    linarith only [h1, show x * (Kd * x ^ 3) = Kd * x ^ 4 by ring]
  have hc3_hi : (rj * γj / 6) * (Δj ^ 3 - x ^ 3) ≤
      (rj * γj / 6) * (c₂ + Kd) * (D ^ 2 + D + 1) * x ^ 4 := by
    calc (rj * γj / 6) * (Δj ^ 3 - x ^ 3) ≤
          (rj * γj / 6) * ((c₂ + Kd) * (D ^ 2 + D + 1) * x ^ 4) :=
            mul_le_mul_of_nonneg_left hdiff3_le (by positivity)
      _ = (rj * γj / 6) * (c₂ + Kd) * (D ^ 2 + D + 1) * x ^ 4 := by ring
  have hc3_lo : 0 ≤ (rj * γj / 6) * (Δj ^ 3 - x ^ 3) := mul_nonneg (by positivity) hdiff3_nn
  have hai_d2_lo' :
      -(((1 - ri) * ri * γi ^ 2 / 2 + Ka * D ^ 2) * x ^ 4) ≤
      ai * Δj ^ 2 - ri * γi * x ^ 3 := by
    linarith only [hai_d2_lo,
      show -(((1 - ri) * ri * γi ^ 2 / 2 + Ka * D ^ 2) * x ^ 4) =
        -((1 - ri) * ri * γi ^ 2 / 2 + Ka * D ^ 2) * x ^ 4 by ring]
  have hai_d2_hi' :
      ai * Δj ^ 2 - ri * γi * x ^ 3 ≤
      (ri * γi * (c₂ + Kd) * (D + 1) + Ka * D ^ 2) * x ^ 4 := by
    linarith only [hai_d2_hi]
  dsimp only []
  rw [hcostB_div, abs_le]
  have hsub_t2 : x * Δj - (1 - rj) / 2 * Δj ^ 2 +
      (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) -
      rj / γj * (Δj + (Real.exp (-γj * Δj) - 1) / γj) +
      rj * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s =
      x * Δj - (1 - rj) / 2 * Δj ^ 2 +
      (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) +
      (-(rj / γj) * (Δj + (Real.exp (-γj * Δj) - 1) / γj)) +
      rj * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s := by
    rw [sub_eq_add_neg (x * Δj - (1 - rj) / 2 * Δj ^ 2 + _), ← neg_mul (rj / γj)]
  rw [hsub_t2]
  change ((1 - rj) / 2) * ai * Δj ^ 2 -
      (1 - rj) * (ri * γi / (1 - ri)) * (lami / 6) * D ^ 3 * x ^ 4 ≤
      (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) at ht1_lo
  change (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) ≤
      ((1 - rj) / 2) * ai * Δj ^ 2 at ht1_hi
  change -(rj / 2) * Δj ^ 2 + (rj * γj / 6) * Δj ^ 3 -
      (rj * γj ^ 2 / 24) * D ^ 4 * x ^ 4 ≤
      -(rj / γj) * (Δj + (Real.exp (-γj * Δj) - 1) / γj) at ht2_lo
  change (rj / 2) * ai * Δj ^ 2 -
      rj * ((γj + lami) / 3) * (ri * γi / (1 - ri)) * D ^ 3 * x ^ 4 ≤
      rj * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s at ht3_lo
  change rj * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s ≤
      (rj / 2) * ai * Δj ^ 2 at ht3_hi
  generalize (1 - rj) * ai / lami *
    (Δj + (Real.exp (-lami * Δj) - 1) / lami) = T1 at ht1_lo ht1_hi ⊢
  generalize -(rj / γj) * (Δj + (Real.exp (-γj * Δj) - 1) / γj) = T2 at ht2_lo ht2_hi ⊢
  generalize rj * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s =
    T3 at ht3_lo ht3_hi ⊢
  dsimp only [lami] at ht1_lo ht1_hi ht3_lo ht3_hi ⊢
  clear hpowB hd_t2 hΔj_eq costB hcostB_div hd_b ha_t2_b hquad_d hai_d2_lo hai_d2_hi
  have hKd_nn : 0 ≤ Kd * x ^ 4 := by positivity
  have hqd_nn : 0 ≤ (1 / 2) * (Q_d * x ^ 4) := by positivity
  have hcA_nn : 0 ≤ (1 / 2) * (ri * γi * (c₂ + Kd) * (D + 1)) * x ^ 4 := by positivity
  have hcB_nn : 0 ≤ (1 / 2) * ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 4 := by positivity
  have hcE_nn : 0 ≤ (1 / 2) * (Ka * D ^ 2) * x ^ 4 := by positivity
  have hc4_nn : 0 ≤ (rj * γj / 6) * (c₂ + Kd) * (D ^ 2 + D + 1) * x ^ 4 := by positivity
  have hc5_nn : 0 ≤ (1 - rj) * (ri * γi / (1 - ri)) * ((1 - ri) * γi / 6) * D ^ 3 * x ^ 4 := by
    positivity
  have hc6_nn : 0 ≤ (rj * γj ^ 2 / 24) * D ^ 4 * x ^ 4 := by positivity
  have hc7_nn : 0 ≤ rj * ((γj + (1 - ri) * γi) / 3) * (ri * γi / (1 - ri)) * D ^ 3 * x ^ 4 := by
    positivity
  generalize Q_d = qd at hq_b hqd_nn ⊢
  generalize ri * γi * (c₂ + Kd) * (D + 1) = cA at hai_d2_hi' hcA_nn ⊢
  generalize (1 - ri) * ri * γi ^ 2 / 2 = cB at hai_d2_lo' hcB_nn ⊢
  generalize Ka * D ^ 2 = cE at hai_d2_lo' hai_d2_hi' hcE_nn ⊢
  generalize (rj * γj / 6) * (c₂ + Kd) * (D ^ 2 + D + 1) = c4 at hc3_hi hc4_nn ⊢
  generalize (1 - rj) * (ri * γi / (1 - ri)) * ((1 - ri) * γi / 6) * D ^ 3 = c5 at ht1_lo hc5_nn ⊢
  generalize (rj * γj ^ 2 / 24) * D ^ 4 = c6 at ht2_lo hc6_nn ⊢
  generalize rj * ((γj + (1 - ri) * γi) / 3) * (ri * γi / (1 - ri)) * D ^ 3 = c7 at ht3_lo hc7_nn ⊢
  have hhalf_q_lo : 0 ≤ (1 / 2) * (qd * x ^ 4) + (1 / 2) * (Δj ^ 2 - x ^ 2 - 2 * c₂ * x ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_left hq_b.1 (by positivity : 0 ≤ (1 : ℝ) / 2)
    linarith only [h1, show (1 / 2 : ℝ) * -(qd * x ^ 4) = -((1 / 2) * (qd * x ^ 4)) by ring]
  have hhalf_q_hi : (1 / 2) * (Δj ^ 2 - x ^ 2 - 2 * c₂ * x ^ 3) ≤ (1 / 2) * (qd * x ^ 4) :=
    mul_le_mul_of_nonneg_left hq_b.2 (by positivity : 0 ≤ (1 : ℝ) / 2)
  have hhalf_ai_lo : 0 ≤ (1 / 2) * cB * x ^ 4 + (1 / 2) * cE * x ^ 4 +
      (1 / 2) * (ai * Δj ^ 2 - ri * γi * x ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_left hai_d2_lo' (by positivity : 0 ≤ (1 : ℝ) / 2)
    linarith only [h1,
      show (1 / 2 : ℝ) * -((cB + cE) * x ^ 4) =
        -((1 / 2) * cB * x ^ 4 + (1 / 2) * cE * x ^ 4) by ring]
  have hhalf_ai_hi : (1 / 2) * (ai * Δj ^ 2 - ri * γi * x ^ 3) ≤
      (1 / 2) * cA * x ^ 4 + (1 / 2) * cE * x ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hai_d2_hi' (by positivity : 0 ≤ (1 : ℝ) / 2)
    linarith only [h1,
      show (1 / 2 : ℝ) * ((cA + cE) * x ^ 4) =
        (1 / 2) * cA * x ^ 4 + (1 / 2) * cE * x ^ 4 by ring]
  have hdist7 :
      (Kd + (1 / 2) * qd + (1 / 2) * (cA + cB + cE) + c4 + c5 + c6 + c7) * x ^ 4 =
      Kd * x ^ 4 + (1 / 2) * (qd * x ^ 4) +
      (1 / 2) * cA * x ^ 4 + (1 / 2) * cB * x ^ 4 + (1 / 2) * cE * x ^ 4 +
      c4 * x ^ 4 + c5 * x ^ 4 + c6 * x ^ 4 + c7 * x ^ 4 := by ring
  have hrj_ai : (1 - rj) / 2 * ai * Δj ^ 2 + (rj / 2) * ai * Δj ^ 2 = (1 / 2) * ai * Δj ^ 2 := by
    ring
  have hrj_d2 : x * Δj - (1 - rj) / 2 * Δj ^ 2 + (-(rj / 2) * Δj ^ 2) =
      x * Δj - (1 / 2) * Δj ^ 2 := by ring
  constructor
  · linarith only [ht1_lo, ht2_lo, ht3_lo, hmain_id, hxd_lo, hhalf_q_hi, hhalf_ai_lo, hc3_lo,
      hdist7, hrj_ai, hrj_d2, hKd_nn, hqd_nn, hcA_nn, hc4_nn]
  · linarith only [ht1_hi, ht2_hi, ht3_hi, hmain_id, hxd_hi, hhalf_q_lo, hhalf_ai_hi, hc3_hi,
      hdist7, hrj_ai, hrj_d2, hKd_nn, hqd_nn, hcB_nn, hc5_nn, hc6_nn, hc7_nn]

/-- Strict small-load holding-cost advantage of prioritizing class `1` (`i = 1`) over class `0`
(`i = 0`) when $\kappa_0 > \kappa_1$: for sufficiently small $\varepsilon > 0$,
$C_1^{(A)} + C_1^{(B)} < C_0^{(A)} + C_0^{(B)}$ (`\label{subsec:proof_opt_policy_SDP}`,
Appendix A.2.1). -/
theorem small_load_stageAB_cost_lt {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 < r k) (hr₁ : ∀ k, r k < 1) (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ)
    (hκ : effectiveReturnRate r γ 1 < effectiveReturnRate r γ 0) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ eps₀ →
      ∀ {t₀ Δ₁ t₁ Δ₀ : ℝ} {q₀ q₁ : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)} {u₀ u₁ : ℝ → Fin 2 → ℝ},
        (0 < t₀ ∧ 0 < Δ₁ ∧
          (∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ (fixedPriorityPolicy γ μ 0)
            (fixedPrioritySymmetricInit eps) T q₀ u₀) ∧
          (∀ t, t₀ + Δ₁ ≤ t → (q₀ t).1 0 = 0 ∧ (q₀ t).1 1 = 0) ∧
          eps = μ * ((1 - r 0) * t₀ + (r 0 / γ 0) * (1 - Real.exp (-γ 0 * t₀))) ∧
          (let lam0 : ℝ := (1 - r 0) * γ 0
           let a0 : ℝ := r 0 * (1 - Real.exp (-γ 0 * t₀))
           Δ₁ - (a0 / lam0) * (1 - Real.exp (-lam0 * Δ₁)) =
             (eps - (r 1 * μ / γ 1 * (1 - Real.exp (-γ 1 * Δ₁)) -
               r 1 * μ * a0 * resonantReturnIntegral (γ 1) lam0 Δ₁)) / ((1 - r 1) * μ)) ∧
          holdingCost (t₀ + Δ₁) q₀ =
            (2 * eps * t₀ - (1 - r 0) * μ / 2 * t₀ ^ 2 -
              r 0 * μ / γ 0 * (t₀ - (1 - Real.exp (-γ 0 * t₀)) / γ 0)) +
            (eps * Δ₁ - (1 - r 1) * μ / 2 * Δ₁ ^ 2 +
              (1 - r 1) * μ * (r 0 * (1 - Real.exp (-γ 0 * t₀))) / ((1 - r 0) * γ 0) *
                (Δ₁ + (Real.exp (-((1 - r 0) * γ 0) * Δ₁) - 1) / ((1 - r 0) * γ 0)) -
              r 1 * μ / γ 1 * (Δ₁ + (Real.exp (-γ 1 * Δ₁) - 1) / γ 1) +
              r 1 * μ * (r 0 * (1 - Real.exp (-γ 0 * t₀))) *
                ∫ s in (0 : ℝ)..Δ₁, resonantReturnIntegral (γ 1) ((1 - r 0) * γ 0) s)) →
        (0 < t₁ ∧ 0 < Δ₀ ∧
          (∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ (fixedPriorityPolicy γ μ 1)
            (fixedPrioritySymmetricInit eps) T q₁ u₁) ∧
          (∀ t, t₁ + Δ₀ ≤ t → (q₁ t).1 0 = 0 ∧ (q₁ t).1 1 = 0) ∧
          eps = μ * ((1 - r 1) * t₁ + (r 1 / γ 1) * (1 - Real.exp (-γ 1 * t₁))) ∧
          (let lam1 : ℝ := (1 - r 1) * γ 1
           let a1 : ℝ := r 1 * (1 - Real.exp (-γ 1 * t₁))
           Δ₀ - (a1 / lam1) * (1 - Real.exp (-lam1 * Δ₀)) =
             (eps - (r 0 * μ / γ 0 * (1 - Real.exp (-γ 0 * Δ₀)) -
               r 0 * μ * a1 * resonantReturnIntegral (γ 0) lam1 Δ₀)) / ((1 - r 0) * μ)) ∧
          holdingCost (t₁ + Δ₀) q₁ =
            (2 * eps * t₁ - (1 - r 1) * μ / 2 * t₁ ^ 2 -
              r 1 * μ / γ 1 * (t₁ - (1 - Real.exp (-γ 1 * t₁)) / γ 1)) +
            (eps * Δ₀ - (1 - r 0) * μ / 2 * Δ₀ ^ 2 +
              (1 - r 0) * μ * (r 1 * (1 - Real.exp (-γ 1 * t₁))) / ((1 - r 1) * γ 1) *
                (Δ₀ + (Real.exp (-((1 - r 1) * γ 1) * Δ₀) - 1) / ((1 - r 1) * γ 1)) -
              r 0 * μ / γ 0 * (Δ₀ + (Real.exp (-γ 0 * Δ₀) - 1) / γ 0) +
              r 0 * μ * (r 1 * (1 - Real.exp (-γ 1 * t₁))) *
                ∫ s in (0 : ℝ)..Δ₀, resonantReturnIntegral (γ 0) ((1 - r 1) * γ 1) s)) →
        holdingCost (t₁ + Δ₀) q₁ < holdingCost (t₀ + Δ₁) q₀ := by
  obtain ⟨KA0, hKA0, hA0⟩ := stageA_cost_taylor3 (hr₀ 0) (hr₁ 0) (hγ 0) hμ
  obtain ⟨KA1, hKA1, hA1⟩ := stageA_cost_taylor3 (hr₀ 1) (hr₁ 1) (hγ 1) hμ
  obtain ⟨xB0, KB0, hxB0, hKB0, hB0⟩ :=
    stageB_cost_taylor3 (hr₀ 0) (hr₁ 0) (hr₀ 1) (hr₁ 1) (hγ 0) (hγ 1) hμ
  obtain ⟨xB1, KB1, hxB1, hKB1, hB1⟩ :=
    stageB_cost_taylor3 (hr₀ 1) (hr₁ 1) (hr₀ 0) (hr₁ 0) (hγ 1) (hγ 0) hμ
  have hκ_pos : 0 < γ 0 * r 0 - γ 1 * r 1 := by
    simp only [effectiveReturnRate_apply] at hκ
    linarith
  let x₀ : ℝ :=
    min (min 1 (min xB0 xB1)) ((γ 0 * r 0 - γ 1 * r 1) / (2 * (KA0 + KB0 + KA1 + KB1 + 1)))
  have hx₀_pos : 0 < x₀ :=
    lt_min (lt_min zero_lt_one (lt_min hxB0 hxB1)) (div_pos hκ_pos (by positivity))
  refine ⟨μ * x₀, mul_pos hμ hx₀_pos,
    fun {eps} heps_pos heps_le {t₀ Δ₁ t₁ Δ₀ q₀ q₁ u₀ u₁} hf₀ hf₁ ↦ ?_⟩
  rcases hf₀ with ⟨ht₀, hΔ₁, _, _, ht₀_eq, hΔ₁_eq, hcost₀⟩
  rcases hf₁ with ⟨ht₁, hΔ₀, _, _, ht₁_eq, hΔ₀_eq, hcost₁⟩
  set x : ℝ := eps / μ
  have hx_pos : 0 < x := div_pos heps_pos hμ
  have hx_le_x₀ : x ≤ x₀ := (div_le_iff₀' hμ).2 heps_le
  have hx_le_one : x ≤ 1 := hx_le_x₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx_le_xB0 : x ≤ xB0 :=
    hx_le_x₀.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hx_le_xB1 : x ≤ xB1 :=
    hx_le_x₀.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hx_le_gap : x ≤ (γ 0 * r 0 - γ 1 * r 1) / (2 * (KA0 + KB0 + KA1 + KB1 + 1)) :=
    hx_le_x₀.trans (min_le_right _ _)
  have bA0 := abs_le.1 (hA0 ht₀.le ht₀_eq hx_pos hx_le_one)
  have bA1 := abs_le.1 (hA1 ht₁.le ht₁_eq hx_pos hx_le_one)
  have bB0 := abs_le.1 (hB0 ht₀.le hΔ₁.le ht₀_eq hΔ₁_eq hx_pos hx_le_xB0)
  have bB1 := abs_le.1 (hB1 ht₁.le hΔ₀.le ht₁_eq hΔ₀_eq hx_pos hx_le_xB1)
  have hdiv_lt : holdingCost (t₁ + Δ₀) q₁ / μ < holdingCost (t₀ + Δ₁) q₀ / μ := by
    have hsplit₀ : holdingCost (t₀ + Δ₁) q₀ / μ =
        (2 * eps * t₀ - (1 - r 0) * μ / 2 * t₀ ^ 2 -
          r 0 * μ / γ 0 * (t₀ - (1 - Real.exp (-γ 0 * t₀)) / γ 0)) / μ +
        (eps * Δ₁ - (1 - r 1) * μ / 2 * Δ₁ ^ 2 +
          (1 - r 1) * μ * (r 0 * (1 - Real.exp (-γ 0 * t₀))) / ((1 - r 0) * γ 0) *
            (Δ₁ + (Real.exp (-((1 - r 0) * γ 0) * Δ₁) - 1) / ((1 - r 0) * γ 0)) -
          r 1 * μ / γ 1 * (Δ₁ + (Real.exp (-γ 1 * Δ₁) - 1) / γ 1) +
          r 1 * μ * (r 0 * (1 - Real.exp (-γ 0 * t₀))) *
            ∫ s in (0 : ℝ)..Δ₁, resonantReturnIntegral (γ 1) ((1 - r 0) * γ 0) s) / μ := by
      rw [hcost₀, add_div]
    have hsplit₁ : holdingCost (t₁ + Δ₀) q₁ / μ =
        (2 * eps * t₁ - (1 - r 1) * μ / 2 * t₁ ^ 2 -
          r 1 * μ / γ 1 * (t₁ - (1 - Real.exp (-γ 1 * t₁)) / γ 1)) / μ +
        (eps * Δ₀ - (1 - r 0) * μ / 2 * Δ₀ ^ 2 +
          (1 - r 0) * μ * (r 1 * (1 - Real.exp (-γ 1 * t₁))) / ((1 - r 1) * γ 1) *
            (Δ₀ + (Real.exp (-((1 - r 1) * γ 1) * Δ₀) - 1) / ((1 - r 1) * γ 1)) -
          r 0 * μ / γ 0 * (Δ₀ + (Real.exp (-γ 0 * Δ₀) - 1) / γ 0) +
          r 0 * μ * (r 1 * (1 - Real.exp (-γ 1 * t₁))) *
            ∫ s in (0 : ℝ)..Δ₀, resonantReturnIntegral (γ 0) ((1 - r 1) * γ 1) s) / μ := by
      rw [hcost₁, add_div]
    have hK_lt : (KA0 + KB0 + KA1 + KB1) * x ^ 4 < ((γ 0 * r 0 - γ 1 * r 1) / 2) * x ^ 3 := by
      have h1 : (KA0 + KB0 + KA1 + KB1 + 1) * x ≤ (γ 0 * r 0 - γ 1 * r 1) / 2 := by
        rw [le_div_iff₀ (by positivity)] at hx_le_gap
        linarith only [hx_le_gap]
      have h2 : (KA0 + KB0 + KA1 + KB1) * x < (γ 0 * r 0 - γ 1 * r 1) / 2 := by
        linarith only [h1, hx_pos, show (KA0 + KB0 + KA1 + KB1 + 1) * x =
          (KA0 + KB0 + KA1 + KB1) * x + x by ring]
      have h3 : ((KA0 + KB0 + KA1 + KB1) * x) * x ^ 3 < ((γ 0 * r 0 - γ 1 * r 1) / 2) * x ^ 3 :=
        mul_lt_mul_of_pos_right h2 (pow_pos hx_pos 3)
      linarith only [h3, show ((KA0 + KB0 + KA1 + KB1) * x) * x ^ 3 =
        (KA0 + KB0 + KA1 + KB1) * x ^ 4 by ring]
    have hhalf_pos : 0 < ((γ 0 * r 0 - γ 1 * r 1) / 2) * x ^ 3 := by positivity
    linarith only [hsplit₀, hsplit₁, bA0.1, bB0.1, bA1.2, bB1.2, hK_lt, hhalf_pos]
  exact (div_lt_div_iff_of_pos_right hμ).1 hdiv_lt

end Papers.arxiv_2509_11383

