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
# Large-Load Asymptotic Holding-Cost Expansions (`\varepsilon \to \infty`)

Formalization of the large-load ($\varepsilon \to \infty$) Stage-A and Stage-B asymptotic
holding-cost bounds and strict holding-cost comparison (`\eqref{eq:Delta_j_inf}`, Appendix A.2.2)
of Lin (Franklin) Feng, Yue Hu, and Xu Kuang, *Prioritizing Recurrent Services*
(`arXiv:2509.11383`, 2025-09-14).

## Main declarations

- `Papers.arxiv_2509_11383.large_load_stageAB_cost_lt`: Appendix A.2.2 proving that for
  sufficiently large initial load $\varepsilon \ge \varepsilon_0$, prioritizing class `0` achieves
  strictly lower cumulative holding cost than prioritizing class `1` whenever $0 < r_0 < r_1 < 1$.

## Source correspondence

- Appendix A.2.2 (`\eqref{eq:Delta_j_inf}`, lines 493–542): `large_load_stageAB_cost_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2509_11383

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

private lemma resonantReturnIntegral_le_inv {γj lami s : ℝ}
    (hγj : 0 < γj) (hlami : 0 ≤ lami) (hs : 0 ≤ s) :
    resonantReturnIntegral γj lami s ≤ 1 / γj := by
  rw [resonantReturnIntegral_apply]
  have hle_exp : ∫ u in (0 : ℝ)..s, Real.exp (-γj * (s - u)) * Real.exp (-lami * u) ≤
      ∫ u in (0 : ℝ)..s, Real.exp (-γj * (s - u)) := by
    refine intervalIntegral.integral_mono_on hs
      (Continuous.intervalIntegrable (by fun_prop) 0 s)
      (Continuous.intervalIntegrable (by fun_prop) 0 s) fun u hu ↦ ?_
    have hexp1 : Real.exp (-lami * u) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.1])
    exact mul_le_of_le_one_right (Real.exp_pos _).le hexp1
  have hint : ∫ u in (0 : ℝ)..s, Real.exp (-γj * (s - u)) = (1 - Real.exp (-γj * s)) / γj := by
    have hd : ∀ u, HasDerivAt (fun x ↦ Real.exp (-γj * (s - x)) / γj)
        (Real.exp (-γj * (s - u))) u := fun u ↦ by
      have hl : HasDerivAt (fun x ↦ -γj * (s - x)) γj u := by
        refine (((hasDerivAt_id u).const_sub s).const_mul (-γj)).congr_deriv ?_
        ring
      refine (hl.exp.div_const γj).congr_deriv ?_
      field_simp [hγj.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      (Continuous.intervalIntegrable (by fun_prop) 0 s)]
    simp only [sub_self, sub_zero, mul_zero, Real.exp_zero]
    ring
  have hsub1 : (1 - Real.exp (-γj * s)) / γj ≤ 1 / γj :=
    div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hγj.le
  linarith only [hle_exp, hint, hsub1]

private lemma stageA_large_load_cost_bound {ri γi μ : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hγi : 0 < γi) (hμ : 0 < μ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {eps ti : ℝ}, 0 ≤ ti →
      eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))) →
      1 ≤ eps / μ →
      let x : ℝ := eps / μ
      let costA : ℝ := 2 * eps * ti - (1 - ri) * μ / 2 * ti ^ 2 -
        ri * μ / γi * (ti - (1 - Real.exp (-γi * ti)) / γi)
      |costA / μ - (3 / (2 * (1 - ri))) * x ^ 2| ≤ K * x := by
  have h1mr : 0 < 1 - ri := sub_pos.2 hri₁
  let Mt : ℝ := ri / ((1 - ri) * γi)
  refine ⟨((1 - ri) / 2) * Mt ^ 2 + Mt + ri / ((1 - ri) * γi), by positivity,
    fun {eps ti} hti heq hx₁ ↦ ?_⟩
  set x : ℝ := eps / μ
  set costA : ℝ := 2 * eps * ti - (1 - ri) * μ / 2 * ti ^ 2 -
    ri * μ / γi * (ti - (1 - Real.exp (-γi * ti)) / γi)
  obtain ⟨_, hti_le, hti_ge⟩ := stageA_time_bounds hri₀ hri₁ hγi hμ hti heq
  have hμne : μ ≠ 0 := hμ.ne'
  have hγne : γi ≠ 0 := hγi.ne'
  have h1mrne : 1 - ri ≠ 0 := h1mr.ne'
  have hcostA_div : costA / μ =
      2 * x * ti - (1 - ri) / 2 * ti ^ 2 -
      (ri / γi) * (ti - (1 - Real.exp (-γi * ti)) / γi) := by
    dsimp only [costA, x]
    field_simp
  have hsq_id : 2 * x * ti - (1 - ri) / 2 * ti ^ 2 =
      (3 / (2 * (1 - ri))) * x ^ 2 - ((1 - ri) / 2) * (ti - x / (1 - ri)) ^ 2 +
        x * (ti - x / (1 - ri)) := by
    field_simp
    ring
  have hdiff_abs : |ti - x / (1 - ri)| ≤ Mt := by
    rw [abs_le]
    dsimp only [Mt]
    constructor <;> linarith only [hti_le, hti_ge]
  have hlin_err : |x * (ti - x / (1 - ri))| ≤ Mt * x := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hx₁] : 0 ≤ x)]
    nlinarith only [hdiff_abs, hx₁]
  have hlin_b := abs_le.1 hlin_err
  have hdiff_sq : (ti - x / (1 - ri)) ^ 2 ≤ Mt ^ 2 := by
    nlinarith [sq_abs (ti - x / (1 - ri)), abs_nonneg (ti - x / (1 - ri)), hdiff_abs]
  have hquad_err_nn : 0 ≤ ((1 - ri) / 2) * (ti - x / (1 - ri)) ^ 2 := by positivity
  have hquad_err_le : ((1 - ri) / 2) * (ti - x / (1 - ri)) ^ 2 ≤ ((1 - ri) / 2) * Mt ^ 2 * x := by
    calc ((1 - ri) / 2) * (ti - x / (1 - ri)) ^ 2
        ≤ ((1 - ri) / 2) * Mt ^ 2 := mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
      _ ≤ ((1 - ri) / 2) * Mt ^ 2 * x := le_mul_of_one_le_right (by positivity) hx₁
  have hret_nn : 0 ≤ (ri / γi) * (ti - (1 - Real.exp (-γi * ti)) / γi) := by
    have h1 : (1 - Real.exp (-γi * ti)) / γi ≤ ti := by
      rw [div_le_iff₀ hγi]
      have h0 := Real.one_sub_le_exp_neg (γi * ti)
      rw [← neg_mul] at h0
      linarith
    exact mul_nonneg (div_nonneg hri₀.le hγi.le) (sub_nonneg.2 h1)
  have hret_le :
      (ri / γi) * (ti - (1 - Real.exp (-γi * ti)) / γi) ≤ (ri / ((1 - ri) * γi)) * x := by
    have h1 : ti - (1 - Real.exp (-γi * ti)) / γi ≤ x / (1 - ri) := by
      have h0 : 0 ≤ (1 - Real.exp (-γi * ti)) / γi :=
        div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))) hγi.le
      linarith only [hti_le, h0]
    calc (ri / γi) * (ti - (1 - Real.exp (-γi * ti)) / γi)
        ≤ (ri / γi) * (x / (1 - ri)) := mul_le_mul_of_nonneg_left h1 (div_nonneg hri₀.le hγi.le)
      _ = (ri / ((1 - ri) * γi)) * x := by field_simp
  dsimp only
  rw [hcostA_div, hsq_id, abs_le]
  constructor
  · linarith only [hquad_err_le, hret_le, hlin_b.1]
  · linarith only [hquad_err_nn, hret_nn, hlin_b.2,
      (by positivity : 0 ≤ (((1 - ri) / 2) * Mt ^ 2 + ri / ((1 - ri) * γi)) * x)]

private lemma stageB_large_load_cost_bound {ri rj γi γj μ : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hrj₀ : 0 < rj) (hrj₁ : rj < 1)
    (hγi : 0 < γi) (hγj : 0 < γj) (hμ : 0 < μ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {eps ti Δj : ℝ}, 0 ≤ ti → 0 ≤ Δj →
      eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))) →
      (let lami : ℝ := (1 - ri) * γi
       let ai : ℝ := ri * (1 - Real.exp (-γi * ti))
       Δj - (ai / lami) * (1 - Real.exp (-lami * Δj)) =
         (eps - (rj * μ / γj * (1 - Real.exp (-γj * Δj)) -
           rj * μ * ai * resonantReturnIntegral γj lami Δj)) / ((1 - rj) * μ)) →
      1 ≤ eps / μ →
      let x : ℝ := eps / μ
      let lami : ℝ := (1 - ri) * γi
      let ai : ℝ := ri * (1 - Real.exp (-γi * ti))
      let costB : ℝ := eps * Δj - (1 - rj) * μ / 2 * Δj ^ 2 +
        (1 - rj) * μ * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) -
        rj * μ / γj * (Δj + (Real.exp (-γj * Δj) - 1) / γj) +
        rj * μ * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s
      |costB / μ - (1 / (2 * (1 - rj))) * x ^ 2| ≤ K * x := by
  have h1mri : 0 < 1 - ri := sub_pos.2 hri₁
  have h1mrj : 0 < 1 - rj := sub_pos.2 hrj₁
  let MΔ : ℝ := max (rj / ((1 - rj) * γj)) (ri / ((1 - ri) * γi))
  let Dinf : ℝ := 1 / (1 - rj) + MΔ
  let Kval : ℝ := ((1 - rj) / 2) * MΔ ^ 2 +
    ((1 - rj) * ri / ((1 - ri) * γi) + rj / γj + rj * ri / γj) * Dinf
  refine ⟨Kval, by positivity, fun {eps ti Δj} hti hΔj hti_eq hΔj_eq hx₁ ↦ ?_⟩
  intro x lami ai costB
  have hlami : 0 < lami := mul_pos h1mri hγi
  obtain ⟨hai_nn, _, _, _, hΔj_ge, hΔj_le⟩ :=
    stageB_duration_linear_bound hri₀ hri₁ hrj₀ hrj₁ hγi hγj hμ hti hΔj hti_eq hΔj_eq
  change 0 ≤ ai at hai_nn
  change x / (1 - rj) - rj / ((1 - rj) * γj) ≤ Δj at hΔj_ge
  change Δj ≤ x / (1 - rj) + ri / lami at hΔj_le
  have hai_le_ri : ai ≤ ri := by
    dsimp only [ai]
    calc ri * (1 - Real.exp (-γi * ti)) ≤ ri * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) hri₀.le
      _ = ri := mul_one ri
  have hdiff_abs : |Δj - x / (1 - rj)| ≤ MΔ := by
    rw [abs_le]
    have hm1 : rj / ((1 - rj) * γj) ≤ MΔ := le_max_left _ _
    have hm2 : ri / lami ≤ MΔ := le_max_right _ _
    constructor <;> linarith only [hΔj_ge, hΔj_le, hm1, hm2]
  have hdiff_sq : (Δj - x / (1 - rj)) ^ 2 ≤ MΔ ^ 2 := by
    nlinarith [sq_abs (Δj - x / (1 - rj)), abs_nonneg (Δj - x / (1 - rj)), hdiff_abs]
  have hΔj_le_Dinf : Δj ≤ Dinf * x := by
    have hm2 : ri / lami ≤ MΔ := le_max_right _ _
    have hM_le : MΔ ≤ MΔ * x := le_mul_of_one_le_right (by positivity) hx₁
    dsimp only [Dinf]
    linarith only [hΔj_le, hm2, hM_le,
      (by ring : (1 / (1 - rj) + MΔ) * x = x / (1 - rj) + MΔ * x)]
  have hμne : μ ≠ 0 := hμ.ne'
  have hlne : lami ≠ 0 := hlami.ne'
  have hγjne : γj ≠ 0 := hγj.ne'
  have h1mrjne : 1 - rj ≠ 0 := h1mrj.ne'
  have hcostB_div : costB / μ =
      x * Δj - (1 - rj) / 2 * Δj ^ 2 +
      (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) -
      rj / γj * (Δj + (Real.exp (-γj * Δj) - 1) / γj) +
      rj * ai * (∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s) := by
    dsimp only [costB, x]
    field_simp
  have hsq_id : x * Δj - (1 - rj) / 2 * Δj ^ 2 =
      (1 / (2 * (1 - rj))) * x ^ 2 - ((1 - rj) / 2) * (Δj - x / (1 - rj)) ^ 2 := by
    field_simp
    ring
  have hquad_err_nn : 0 ≤ ((1 - rj) / 2) * (Δj - x / (1 - rj)) ^ 2 := by positivity
  have hquad_err_le : ((1 - rj) / 2) * (Δj - x / (1 - rj)) ^ 2 ≤ ((1 - rj) / 2) * MΔ ^ 2 * x := by
    calc ((1 - rj) / 2) * (Δj - x / (1 - rj)) ^ 2
        ≤ ((1 - rj) / 2) * MΔ ^ 2 := mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
      _ ≤ ((1 - rj) / 2) * MΔ ^ 2 * x := le_mul_of_one_le_right (by positivity) hx₁
  have hlam_ge : 0 ≤ Δj + (Real.exp (-lami * Δj) - 1) / lami := by
    have h0 := Real.one_sub_le_exp_neg (lami * Δj)
    rw [← neg_mul] at h0
    have hdiv : (-lami * Δj + lami * Δj) / lami ≤
        (Real.exp (-lami * Δj) - 1 + lami * Δj) / lami :=
      div_le_div_of_nonneg_right (by linarith) hlami.le
    have hL : (-lami * Δj + lami * Δj) / lami = 0 := by field_simp; ring
    have hR : (Real.exp (-lami * Δj) - 1 + lami * Δj) / lami =
        Δj + (Real.exp (-lami * Δj) - 1) / lami := by field_simp; ring
    linarith only [hdiv, hL, hR]
  have ht1_nn : 0 ≤ (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) :=
    mul_nonneg (by positivity) hlam_ge
  have ht1_le : (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) ≤
      ((1 - rj) * ri / lami) * (Dinf * x) := by
    have h1 : Δj + (Real.exp (-lami * Δj) - 1) / lami ≤ Δj := by
      have hexp1 : Real.exp (-lami * Δj) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h0 : (Real.exp (-lami * Δj) - 1) / lami ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hexp1) hlami.le
      linarith
    have hmul : (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) ≤
        ((1 - rj) * ri / lami) * (Dinf * x) := by
      gcongr
      exact h1.trans hΔj_le_Dinf
    exact hmul
  have ht2_nonpos : (rj / γj) * (Δj + (Real.exp (-γj * Δj) - 1) / γj) ≤ (rj / γj) * (Dinf * x) := by
    have h1 : Δj + (Real.exp (-γj * Δj) - 1) / γj ≤ Δj := by
      have hexp1 : Real.exp (-γj * Δj) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h0 : (Real.exp (-γj * Δj) - 1) / γj ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hexp1) hγj.le
      linarith
    exact mul_le_mul_of_nonneg_left (h1.trans hΔj_le_Dinf) (div_nonneg hrj₀.le hγj.le)
  have ht2_ge : 0 ≤ (rj / γj) * (Δj + (Real.exp (-γj * Δj) - 1) / γj) := by
    have h0 := Real.one_sub_le_exp_neg (γj * Δj)
    rw [← neg_mul] at h0
    have hdiv : (-γj * Δj + γj * Δj) / γj ≤ (Real.exp (-γj * Δj) - 1 + γj * Δj) / γj :=
      div_le_div_of_nonneg_right (by linarith) hγj.le
    have hL : (-γj * Δj + γj * Δj) / γj = 0 := by field_simp; ring
    have hR : (Real.exp (-γj * Δj) - 1 + γj * Δj) / γj =
        Δj + (Real.exp (-γj * Δj) - 1) / γj := by field_simp; ring
    exact mul_nonneg (div_nonneg hrj₀.le hγj.le) (by linarith only [hdiv, hL, hR])
  have ht3_nn : 0 ≤ rj * ai * (∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s) :=
    mul_nonneg (mul_nonneg hrj₀.le hai_nn)
      (intervalIntegral.integral_nonneg hΔj fun s hs ↦ resonantReturnIntegral_nonneg hs.1)
  have ht3_le : rj * ai * (∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s) ≤
      (rj * ri / γj) * (Dinf * x) := by
    have hint_le : (∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s) ≤ Dinf * x / γj := by
      have hmono : (∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s) ≤
          ∫ _ in (0 : ℝ)..Δj, (1 / γj : ℝ) :=
        intervalIntegral.integral_mono_on hΔj
          ((continuous_resonantReturnIntegral γj lami).intervalIntegrable 0 Δj)
          (Continuous.intervalIntegrable continuous_const 0 Δj)
          fun s hs ↦ resonantReturnIntegral_le_inv hγj hlami.le hs.1
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have h1 : Δj * (1 / γj) ≤ Dinf * x / γj := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hΔj_le_Dinf hγj.le
      exact hmono.trans h1
    have hmul : rj * ai * (∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s) ≤
        (rj * ri) * (Dinf * x / γj) := by
      gcongr
      exact intervalIntegral.integral_nonneg hΔj fun s hs ↦ resonantReturnIntegral_nonneg hs.1
    exact hmul.trans_eq (by ring)
  have hM_nn : 0 ≤ ((1 - rj) / 2) * MΔ ^ 2 * x := by positivity
  have hA_nn : 0 ≤ ((1 - rj) * ri / lami) * (Dinf * x) := by positivity
  have hB_nn : 0 ≤ (rj / γj) * (Dinf * x) := by positivity
  have hC_nn : 0 ≤ (rj * ri / γj) * (Dinf * x) := by positivity
  have hK_dist : Kval * x =
      ((1 - rj) / 2) * MΔ ^ 2 * x + ((1 - rj) * ri / lami) * (Dinf * x) +
        (rj / γj) * (Dinf * x) + (rj * ri / γj) * (Dinf * x) := by
    dsimp only [Kval, lami]
    ring
  generalize ((1 - rj) / 2) * (Δj - x / (1 - rj)) ^ 2 = Q at hsq_id hquad_err_nn hquad_err_le
  generalize (1 - rj) * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) = T1
    at hcostB_div ht1_nn ht1_le
  generalize (rj / γj) * (Δj + (Real.exp (-γj * Δj) - 1) / γj) = T2
    at hcostB_div ht2_nonpos ht2_ge
  generalize rj * ai * (∫ s in (0 : ℝ)..Δj, resonantReturnIntegral γj lami s) = T3
    at hcostB_div ht3_nn ht3_le
  rw [abs_le]
  constructor
  · linarith only [hcostB_div, hsq_id, hquad_err_le, ht1_nn, ht2_nonpos, ht3_nn,
      hK_dist, hA_nn, hC_nn]
  · linarith only [hcostB_div, hsq_id, hquad_err_nn, ht1_le, ht2_ge, ht3_le,
      hK_dist, hM_nn, hB_nn]

/-- Strict large-load holding-cost advantage of prioritizing class `0` (`i = 0`) over class `1`
(`i = 1`) when $0 < r_0 < r_1 < 1$: for all sufficiently large initial loads $\varepsilon \ge
\varepsilon_0$, $C_0^{(A)} + C_0^{(B)} < C_1^{(A)} + C_1^{(B)}$
(`\label{subsec:proof_opt_policy_SDP}`, Appendix A.2.2, `\eqref{eq:Delta_j_inf}`). -/
theorem large_load_stageAB_cost_lt {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 < r k) (hr_lt : r 0 < r 1) (hr₁ : r 1 < 1)
    (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧ ∀ {eps : ℝ}, eps₀ ≤ eps →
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
        holdingCost (t₀ + Δ₁) q₀ < holdingCost (t₁ + Δ₀) q₁ := by
  have hr₀_1 : r 0 < 1 := hr_lt.trans hr₁
  obtain ⟨KA0, hKA0, hA0⟩ := stageA_large_load_cost_bound (hr₀ 0) hr₀_1 (hγ 0) hμ
  obtain ⟨KA1, hKA1, hA1⟩ := stageA_large_load_cost_bound (hr₀ 1) hr₁ (hγ 1) hμ
  obtain ⟨KB0, hKB0, hB0⟩ :=
    stageB_large_load_cost_bound (hr₀ 0) hr₀_1 (hr₀ 1) hr₁ (hγ 0) (hγ 1) hμ
  obtain ⟨KB1, hKB1, hB1⟩ :=
    stageB_large_load_cost_bound (hr₀ 1) hr₁ (hr₀ 0) hr₀_1 (hγ 1) (hγ 0) hμ
  have h1mr0 : 0 < 1 - r 0 := sub_pos.2 hr₀_1
  have h1mr1 : 0 < 1 - r 1 := sub_pos.2 hr₁
  have hgap_pos : 0 < 1 / (1 - r 1) - 1 / (1 - r 0) :=
    sub_pos.2 (one_div_lt_one_div_of_lt h1mr1 (by linarith))
  let x₀ : ℝ := max 1 ((KA0 + KB0 + KA1 + KB1 + 1) / (1 / (1 - r 1) - 1 / (1 - r 0)))
  have hx₀_ge1 : 1 ≤ x₀ := le_max_left _ _
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le hx₀_ge1
  refine ⟨μ * x₀, mul_pos hμ hx₀_pos,
    fun {eps} heps_ge {t₀ Δ₁ t₁ Δ₀ q₀ q₁ u₀ u₁} hf₀ hf₁ ↦ ?_⟩
  rcases hf₀ with ⟨ht₀, hΔ₁, _, _, ht₀_eq, hΔ₁_eq, hcost₀⟩
  rcases hf₁ with ⟨ht₁, hΔ₀, _, _, ht₁_eq, hΔ₀_eq, hcost₁⟩
  set x : ℝ := eps / μ
  have hx_ge_x₀ : x₀ ≤ x := (le_div_iff₀' hμ).2 heps_ge
  have hx_ge1 : 1 ≤ x := hx₀_ge1.trans hx_ge_x₀
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have bA0 := abs_le.1 (hA0 ht₀.le ht₀_eq hx_ge1)
  have bA1 := abs_le.1 (hA1 ht₁.le ht₁_eq hx_ge1)
  have bB0 := abs_le.1 (hB0 ht₀.le hΔ₁.le ht₀_eq hΔ₁_eq hx_ge1)
  have bB1 := abs_le.1 (hB1 ht₁.le hΔ₀.le ht₁_eq hΔ₀_eq hx_ge1)
  have hdiv_lt : holdingCost (t₀ + Δ₁) q₀ / μ < holdingCost (t₁ + Δ₀) q₁ / μ := by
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
    have hx_ge_gap : (KA0 + KB0 + KA1 + KB1 + 1) / (1 / (1 - r 1) - 1 / (1 - r 0)) ≤ x :=
      (le_max_right _ _).trans hx_ge_x₀
    have hK_lt : (KA0 + KB0 + KA1 + KB1) * x <
        (1 / (1 - r 1) - 1 / (1 - r 0)) * x ^ 2 := by
      have h1 : KA0 + KB0 + KA1 + KB1 + 1 ≤ (1 / (1 - r 1) - 1 / (1 - r 0)) * x := by
        rw [div_le_iff₀ hgap_pos] at hx_ge_gap
        linarith
      have h2 : KA0 + KB0 + KA1 + KB1 < (1 / (1 - r 1) - 1 / (1 - r 0)) * x := by linarith
      calc (KA0 + KB0 + KA1 + KB1) * x
          < ((1 / (1 - r 1) - 1 / (1 - r 0)) * x) * x := mul_lt_mul_of_pos_right h2 hx_pos
        _ = (1 / (1 - r 1) - 1 / (1 - r 0)) * x ^ 2 := by ring
    have hlead_eq :
        ((3 / (2 * (1 - r 1)) + 1 / (2 * (1 - r 0))) -
          (3 / (2 * (1 - r 0)) + 1 / (2 * (1 - r 1)))) * x ^ 2 =
        (1 / (1 - r 1) - 1 / (1 - r 0)) * x ^ 2 := by
      field_simp
      ring
    linarith only [hsplit₀, hsplit₁, bA0.2, bB0.2, bA1.1, bB1.1, hK_lt, hlead_eq]
  exact (div_lt_div_iff_of_pos_right hμ).1 hdiv_lt

end Papers.arxiv_2509_11383
