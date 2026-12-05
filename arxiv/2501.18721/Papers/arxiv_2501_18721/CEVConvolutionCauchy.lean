module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_18721.CEVConvolutionPDE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# CEV Convolution Cauchy Verification ($\alpha \ne 1$) and Ekström--Tysk Theorem 4.1

Formalization of joint continuity at $t = 0^+$, classical Cauchy verification of `\eqref{SolE}`
for $\alpha \ne 1$, boundary decay at $x \to 0^+$ for $\alpha > 1$, the closed-half-line call
convolution solution `cevConvolutionClosedCall`, and Ekström--Tysk $o(x^\lambda)$ growth
(Theorem 4.1) from Sections 2 and 5.3 of Ekaterina A. Ladykova and Olga S. Rozanova,
*On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`).

## Main declarations

- `Papers.arxiv_2501_18721.cevConvolutionCauchy_isCEVCauchySol`: classical CEV Cauchy
  verification of `\eqref{SolE}` ($\alpha \ne 1$).
- `Papers.arxiv_2501_18721.tendsto_cevConvolutionSol_nhdsGT_zero_of_one_lt_of_zero_growth`,
  `Papers.arxiv_2501_18721.tendsto_cevConvolutionCauchy_nhdsGT_zero_of_one_lt_of_zero_growth`:
  boundary limit at $x = 0^+$ for $\alpha > 1$ and $O(\eta)$ initial data.
- `Papers.arxiv_2501_18721.cevConvolutionClosedCall`,
  `Papers.arxiv_2501_18721.cevConvolutionClosedCall_isCEVClosedCauchySol`: closed-half-line
  call convolution solution ($\alpha > 1$).
- `Papers.arxiv_2501_18721.tendsto_cevConvolutionSol_div_rpow_atTop_of_one_lt`: Ekström--Tysk
  Theorem 4.1 ($o(x^\lambda)$ growth for $\alpha > 1$).

## Source correspondence

- `\eqref{SolE}` (Section 2, `main.tex` L265--269):
  `Papers.arxiv_2501_18721.cevConvolutionCauchy_isCEVCauchySol`,
  `Papers.arxiv_2501_18721.cevConvolutionClosedCall_isCEVClosedCauchySol`.
- Theorem 4.1 (Section 5.3, `main.tex` L380--395):
  `Papers.arxiv_2501_18721.tendsto_cevConvolutionSol_div_rpow_atTop_of_one_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter MeasureTheory Set

private lemma continuousAt_fellerCoord {σ α x : ℝ} (hx : 0 < x) :
    ContinuousAt (fellerCoord σ α) x := by
  rw [show fellerCoord σ α = fun z ↦ z ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) from
    funext fun z ↦ fellerCoord_def σ α z]
  exact (continuousAt_id.rpow_const (Or.inl hx.ne')).div_const _

private lemma continuousWithinAt_inter_eq {f : ℝ × ℝ → ℝ} {S₁ S₂ U : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hU : U ∈ 𝓝 p) (hEq : S₂ ∩ U = S₁) :
    ContinuousWithinAt f S₁ p ↔ ContinuousWithinAt f S₂ p := by
  rw [← hEq]; exact continuousWithinAt_inter hU

private lemma ici_prod_ioi_eq_union :
    Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) =
      ({(0 : ℝ)} ×ˢ Set.Ioi 0) ∪ (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  ext ⟨s, z⟩
  exact ⟨fun ⟨hs, hz⟩ ↦ (Set.mem_Ici.mp hs).eq_or_lt.elim
    (fun h ↦ Or.inl ⟨h.symm, hz⟩) (fun h ↦ Or.inr ⟨h, hz⟩),
    fun h ↦ h.elim (fun ⟨hs, hz⟩ ↦ ⟨hs.ge, hz⟩) fun ⟨hs, hz⟩ ↦ ⟨hs.le, hz⟩⟩

private lemma continuousAt_fellerInvCoord {σ α y : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (hy : 0 < y) :
    ContinuousAt (fellerInvCoord σ α) y := by
  have hA : 0 < σ ^ 2 * (1 - α) ^ 2 :=
    mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hα.symm))
  rw [show fellerInvCoord σ α = fun ξ ↦ (σ ^ 2 * (1 - α) ^ 2 * ξ) ^ (1 / (2 * (1 - α))) from
    funext fun ξ ↦ fellerInvCoord_def σ α ξ]
  exact (continuousAt_const.mul continuousAt_id).rpow_const (Or.inl (mul_pos hA hy).ne')

private lemma continuousOn_fellerConvolution_Ioi {σ α A B : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    ContinuousOn (Function.uncurry fun t y ↦
      ∫ ξ in Set.Ioi 0, Φ (fellerInvCoord σ α ξ) * fellerFundSol α t ξ y)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  set ψ := fun ξ ↦ Φ (fellerInvCoord σ α ξ); have hψ := aemeas_psi hσ hα hΦ_cont
  intro ⟨t₀, y₀⟩ ⟨(ht₀ : 0 < t₀), (hy₀ : 0 < y₀)⟩
  obtain ⟨_, hbd_int, hbd_le⟩ := box_dom_fellerFundSol hσ hα (half_pos ht₀)
    (by linarith : t₀ / 2 ≤ 2 * t₀) (half_pos hy₀) (by linarith : y₀ / 2 ≤ 2 * y₀) hΦ_bound
  refine ContinuousAt.continuousWithinAt <| MeasureTheory.continuousAt_of_dominated
    (F := fun p : ℝ × ℝ ↦ fun ξ ↦ ψ ξ * fellerFundSol α p.1 ξ p.2)
    (Eventually.of_forall fun p ↦ hψ.mul (meas_fellerFundSol_swap α p.1 p.2).aestronglyMeasurable)
    ?_ hbd_int ?_
  · filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨half_lt_self ht₀, lt_two_mul_self ht₀⟩, ⟨half_lt_self hy₀, lt_two_mul_self hy₀⟩⟩] with
      ⟨t, y⟩ ⟨ht, hy⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    exact hbd_le t ⟨ht.1.le, ht.2.le⟩ y ⟨hy.1.le, hy.2.le⟩ ξ hξ
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    have hz_ne : Real.sqrt (ξ * y₀) / t₀ ≠ 0 :=
      (div_pos (Real.sqrt_pos.mpr (mul_pos hξ hy₀)) ht₀).ne'
    have hbessel : ContinuousAt
        (fun p : ℝ × ℝ ↦ Real.besselI |fellerNu α| (Real.sqrt (ξ * p.2) / p.1)) (t₀, y₀) :=
      ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ Real.besselI q.1 q.2) (x := (t₀, y₀))
        (Real.continuousAt_besselI (Or.inl hz_ne))
        ((continuousAt_const (y := |fellerNu α|)).prodMk
          (((continuousAt_const.mul continuousAt_snd).sqrt).div
            (continuousAt_fst (p := (t₀, y₀))) ht₀.ne'))
    have hker : ContinuousAt (fun p : ℝ × ℝ ↦ fellerFundSol α p.1 ξ p.2) (t₀, y₀) := by
      rw [show (fun p : ℝ × ℝ ↦ fellerFundSol α p.1 ξ p.2) = fun p : ℝ × ℝ ↦
          (1 / (2 * p.1)) * (ξ / p.2) ^ (fellerNu α / 2) *
            Real.exp (-(ξ + p.2) / (2 * p.1)) *
            Real.besselI |fellerNu α| (Real.sqrt (ξ * p.2) / p.1) from
        funext fun p ↦ fellerFundSol_def α p.1 ξ p.2]
      exact (((continuousAt_const.div (continuousAt_const.mul continuousAt_fst)
        (mul_pos two_pos ht₀).ne').mul
        ((continuousAt_const.div continuousAt_snd hy₀.ne').rpow_const
          (Or.inl (div_pos hξ hy₀).ne'))).mul
        (Real.continuous_exp.continuousAt.comp (((continuousAt_const.add continuousAt_snd).neg).div
          (continuousAt_const.mul continuousAt_fst) (mul_pos two_pos ht₀).ne'))).mul hbessel
    exact continuousAt_const.mul hker

private lemma tendsto_rpow_neg_mul_exp_neg_div_nhdsGT {m c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t ^ (-m) * Real.exp (-c / t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge m
  have hu : Tendsto (fun t : ℝ ↦ c / t) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hu).const_mul (c ^ (-m)))
    (eventually_nhdsWithin_of_forall fun _ (ht : 0 < _) ↦ by positivity) ?_
  filter_upwards [hu.eventually_ge_atTop 1, self_mem_nhdsWithin] with t ht1 (ht : 0 < t)
  have hsplit : t ^ (-m) = c ^ (-m) * (c / t) ^ m := by
    conv_lhs => rw [show t = c * (c / t)⁻¹ by field_simp [hc.ne', ht.ne']]
    rw [Real.mul_rpow hc.le (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_neg]
  rw [hsplit, mul_assoc, show -c / t = -(c / t) by ring]
  gcongr; exact (Real.rpow_le_rpow_of_exponent_le ht1 hn).trans_eq (Real.rpow_natCast _ n)

private lemma fellerFundSol_integral_eq_cevFundSol {α t y : ℝ} (hα : α ≠ 1) (hy : 0 < y) :
    (∫ ξ in Set.Ioi 0, fellerFundSol α t ξ y) =
      ∫ η in Set.Ioi 0, cevFundSol 1 α t (fellerInvCoord 1 α y) η := by
  have hxy := fellerCoord_fellerInvCoord one_pos hα hy
  rw [← integral_comp_fellerCoord_mul_abs_deriv one_pos hα]
  exact setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ by rw [cevFundSol_def, hxy]

private lemma fellerFundSol_integral_mass {α t y : ℝ} (hα : α ≠ 1) (ht : 0 < t) (hy : 0 < y) :
    IntegrableOn (fun ξ ↦ fellerFundSol α t ξ y) (Set.Ioi 0) ∧
      0 ≤ (∫ ξ in Set.Ioi 0, fellerFundSol α t ξ y) ∧
      (∫ ξ in Set.Ioi 0, fellerFundSol α t ξ y) ≤ 1 := by
  set x₁ := fellerInvCoord 1 α y; have hx₁ := fellerInvCoord_pos one_pos hα hy
  refine ⟨?_,
    setIntegral_nonneg measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ (fellerFundSol_pos ht hξ hy).le,
    (fellerFundSol_integral_eq_cevFundSol hα hy).trans_le
      (integral_cevFundSol_Ioi_eta_le_one one_pos hα ht hx₁)⟩
  rw [← integrableOn_comp_fellerCoord_mul_abs_deriv_iff one_pos hα]
  exact (integrableOn_cevFundSol_eta one_pos hα ht hx₁).congr_fun
    (fun η _ ↦ by dsimp only; rw [cevFundSol_def, fellerCoord_fellerInvCoord one_pos hα hy])
    measurableSet_Ioi

private lemma tendsto_fellerFundSol_integral_nhds_zero {α y₀ : ℝ} (hα : α ≠ 1) (hy₀ : 0 < y₀) :
    Tendsto (fun pr : ℝ × ℝ ↦ ∫ ξ in Set.Ioi 0, fellerFundSol α pr.1 ξ pr.2)
      (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, y₀)) (𝓝 1) := by
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · have hden : Tendsto (fun pr : ℝ × ℝ ↦ (2 * pr.1)⁻¹)
        (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, y₀)) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuousAt_fst (p := ((0, y₀) : ℝ × ℝ))).const_mul
            (2 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds,
         eventually_nhdsWithin_of_forall fun _ hp ↦ mul_pos two_pos hp.1⟩)
    have harg : Tendsto (fun pr : ℝ × ℝ ↦ pr.2 / (2 * pr.1))
        (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, y₀)) atTop :=
      (continuousAt_snd.continuousWithinAt.tendsto.pos_mul_atTop hy₀ hden).congr
        fun pr ↦ (div_eq_mul_inv _ _).symm
    refine ((TauCeti.tendsto_regularizedGamma_atTop (neg_pos.mpr (fellerNu_neg hlt))).comp
      harg).congr' (eventually_nhdsWithin_of_forall fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [fellerFundSol_integral_eq_cevFundSol hα hy,
      integral_cevFundSol_Ioi_eta_of_lt_one one_pos hlt ht (fellerInvCoord_pos one_pos hα hy),
      fellerCoord_fellerInvCoord one_pos hα hy]
  · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ⟨t, y⟩ ⟨ht, hy⟩ ↦ ?_)
    dsimp only; rw [fellerFundSol_integral_eq_cevFundSol hα hy,
      integral_cevFundSol_Ioi_eta_of_one_lt one_pos hgt ht (fellerInvCoord_pos one_pos hα hy)]

private lemma sqrt_diff_sq_ge_of_outside_ball {y₀ δ t y ξ : ℝ}
    (hy₀ : 0 < y₀) (hδ_half : δ ≤ y₀ / 2)
    (ht : 0 < t) (ht1 : t ≤ 1) (hy : 0 < y) (hy_dist : |y - y₀| < δ / 2)
    (hξ : 0 < ξ) (hξ_ge : δ ≤ |ξ - y₀|) :
    min ((δ / 2) ^ 2 / (16 * y₀)) (y₀ / 4) ≤ (Real.sqrt ξ - Real.sqrt y) ^ 2 ∧
      -(Real.sqrt ξ - Real.sqrt y) ^ 2 / (4 * t) ≤ y₀ / 16 - ξ / 64 := by
  have hy_upper : y ≤ (3 / 2 : ℝ) * y₀ := by have := (abs_lt.mp hy_dist).2; linarith
  have hξ_y_ge : δ / 2 ≤ |ξ - y| := by
    have : |ξ - y₀| ≤ |ξ - y| + |y - y₀| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (ξ - y) (y - y₀)
    linarith
  rcases le_or_gt (4 * y₀) ξ with hξ4 | hξ4
  · have hrt : Real.sqrt y ≤ (3 / 4 : ℝ) * Real.sqrt ξ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hξ.le]; linarith⟩
    have hsq : ξ / 16 ≤ (Real.sqrt ξ - Real.sqrt y) ^ 2 := by
      calc ξ / 16 = ((1 / 4 : ℝ) * Real.sqrt ξ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hξ.le]; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hdiv : ξ / 64 ≤ (Real.sqrt ξ - Real.sqrt y) ^ 2 / (4 * t) :=
      (show ξ / 64 = (ξ / 16) / 4 by ring).trans_le
        ((div_le_div_of_nonneg_right hsq (by positivity)).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)))
    exact ⟨(min_le_right _ _).trans (by linarith), by rw [neg_div]; linarith [hy₀.le]⟩
  · have h1 : Real.sqrt ξ ≤ 2 * Real.sqrt y₀ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hy₀.le]; linarith⟩
    have h2 : Real.sqrt y ≤ 2 * Real.sqrt y₀ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hy₀.le]; linarith⟩
    have hdiff_sq : (Real.sqrt ξ - Real.sqrt y) * (Real.sqrt ξ + Real.sqrt y) = ξ - y := by
      nlinarith [Real.sq_sqrt hξ.le, Real.sq_sqrt hy.le]
    have hprod : |ξ - y| ≤ |Real.sqrt ξ - Real.sqrt y| * (4 * Real.sqrt y₀) := by
      rw [← hdiff_sq, abs_mul, abs_of_pos (add_pos (Real.sqrt_pos.mpr hξ) (Real.sqrt_pos.mpr hy))]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hdiv : (δ / 2) / (4 * Real.sqrt y₀) ≤ |Real.sqrt ξ - Real.sqrt y| :=
      (div_le_iff₀ (by positivity)).mpr (hξ_y_ge.trans hprod)
    have hδ_nn : 0 ≤ δ := by linarith [abs_nonneg (y - y₀)]
    have hsq : (δ / 2) ^ 2 / (16 * y₀) ≤ (Real.sqrt ξ - Real.sqrt y) ^ 2 := by
      calc (δ / 2) ^ 2 / (16 * y₀) = ((δ / 2) / (4 * Real.sqrt y₀)) ^ 2 := by
            rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hy₀.le]; ring
        _ ≤ |Real.sqrt ξ - Real.sqrt y| ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
        _ = _ := sq_abs _
    exact ⟨(min_le_left _ _).trans hsq, by
      have : -(Real.sqrt ξ - Real.sqrt y) ^ 2 / (4 * t) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      linarith⟩

private lemma fellerFundSol_tail_bound {α y₀ δ t y ξ : ℝ}
    (hy₀ : 0 < y₀) (hδ_half : δ ≤ y₀ / 2)
    (ht : 0 < t) (ht1 : t ≤ 1) (hy : 0 < y) (hy_dist : |y - y₀| < δ / 2)
    (hξ : 0 < ξ) (hξ_ge : δ ≤ |ξ - y₀|) :
    let m := |fellerNu α|; let p := (m - fellerNu α) / 2; let q := (m + fellerNu α) / 2
    let c₀ := min ((δ / 2) ^ 2 / (16 * y₀)) (y₀ / 4)
    let C_const := (2 ^ (-(m + 1)) / Real.Gamma (m + 1)) * ((3 / 2 : ℝ) * y₀) ^ p *
      Real.exp (y₀ / 16)
    fellerFundSol α t ξ y ≤
      (t ^ (-(m + 1)) * Real.exp (-c₀ / (4 * t))) * C_const * ξ ^ q * Real.exp (-ξ / 64) := by
  intro m p q c₀ C_const
  have hm : 0 ≤ m := abs_nonneg _
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr (le_abs_self _)) zero_le_two
  have hy_upper : y ≤ (3 / 2 : ℝ) * y₀ := by have := (abs_lt.mp hy_dist).2; linarith
  obtain ⟨hsq_c₀, hsq_exp2⟩ :=
    sqrt_diff_sq_ge_of_outside_ball hy₀ hδ_half ht ht1 hy hy_dist hξ hξ_ge
  rw [fellerFundSol_swap_eq_fellerNormBessel ht hy hξ, fellerSwapPref_def]
  have hnb_nn := fellerNormBessel_nonneg hm (div_pos (Real.sqrt_pos.mpr (mul_pos hy hξ)) ht)
  have hnb := fellerNormBessel_le hm (div_pos (Real.sqrt_pos.mpr (mul_pos hy hξ)) ht)
  have hexp_id : -(y + ξ) / (2 * t) + Real.sqrt (y * ξ) / t =
      -(Real.sqrt ξ - Real.sqrt y) ^ 2 / (4 * t) + -(Real.sqrt ξ - Real.sqrt y) ^ 2 / (4 * t) := by
    have hmul : Real.sqrt (y * ξ) = Real.sqrt y * Real.sqrt ξ := Real.sqrt_mul hy.le ξ
    have h1 : -(y + ξ) / (2 * t) + Real.sqrt (y * ξ) / t =
        -(Real.sqrt ξ - Real.sqrt y) ^ 2 / (2 * t) := by
      field_simp [ht.ne']; nlinarith [Real.sq_sqrt hξ.le, Real.sq_sqrt hy.le, hmul]
    rw [h1]; ring
  have hexp_bd : Real.exp (-(y + ξ) / (2 * t)) * Real.exp (Real.sqrt (y * ξ) / t) ≤
      Real.exp (-c₀ / (4 * t)) * (Real.exp (y₀ / 16) * Real.exp (-ξ / 64)) := by
    rw [← Real.exp_add, hexp_id, Real.exp_add, show Real.exp (y₀ / 16) * Real.exp (-ξ / 64) =
      Real.exp (y₀ / 16 - ξ / 64) by rw [← Real.exp_add, neg_div, ← sub_eq_add_neg]]
    exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq_c₀)
      (by positivity))) (Real.exp_le_exp.mpr hsq_exp2) (Real.exp_pos _).le (Real.exp_pos _).le
  have hy_pow : y ^ p ≤ ((3 / 2 : ℝ) * y₀) ^ p := Real.rpow_le_rpow hy.le hy_upper hp
  have hgam : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
  calc 2 ^ (-(m + 1)) * ξ ^ q * t ^ (-(m + 1)) * y ^ p * Real.exp (-(y + ξ) / (2 * t)) *
        fellerNormBessel m (Real.sqrt (y * ξ) / t)
      ≤ 2 ^ (-(m + 1)) * ξ ^ q * t ^ (-(m + 1)) * ((3 / 2 : ℝ) * y₀) ^ p *
          Real.exp (-(y + ξ) / (2 * t)) *
          (Real.exp (Real.sqrt (y * ξ) / t) / Real.Gamma (m + 1)) := by gcongr
    _ = (2 ^ (-(m + 1)) / Real.Gamma (m + 1)) * ((3 / 2 : ℝ) * y₀) ^ p * t ^ (-(m + 1)) * ξ ^ q *
          (Real.exp (-(y + ξ) / (2 * t)) * Real.exp (Real.sqrt (y * ξ) / t)) := by ring
    _ ≤ (2 ^ (-(m + 1)) / Real.Gamma (m + 1)) * ((3 / 2 : ℝ) * y₀) ^ p * t ^ (-(m + 1)) * ξ ^ q *
          (Real.exp (-c₀ / (4 * t)) * (Real.exp (y₀ / 16) * Real.exp (-ξ / 64))) := by gcongr
    _ = _ := by dsimp only [C_const]; ring

private lemma tendsto_fellerConvolution_nhds_zero {σ α A B y₀ : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (hy₀ : 0 < y₀) (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    Tendsto (Function.uncurry fun t y ↦
      ∫ ξ in Set.Ioi 0, Φ (fellerInvCoord σ α ξ) * fellerFundSol α t ξ y)
      (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, y₀)) (𝓝 (Φ (fellerInvCoord σ α y₀))) := by
  set ν := fellerNu α; set m := |ν|; set p := (m - ν) / 2; set q := (m + ν) / 2
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr (le_abs_self ν)) zero_le_two
  have hq : 0 ≤ q := div_nonneg (by dsimp only [m]; linarith [neg_le_abs ν]) zero_le_two
  have hgam : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
  obtain ⟨hA_nn, hB_nn⟩ := nonneg_of_abs_le_linear_sub hΦ_bound
  set ψ := fun ξ ↦ Φ (fellerInvCoord σ α ξ); have hψ_meas := aemeas_psi hσ hα hΦ_cont
  have hψ_cont : ContinuousAt ψ y₀ :=
    (hΦ_cont.continuousAt (Ioi_mem_nhds (fellerInvCoord_pos hσ hα hy₀))).comp
      (continuousAt_fellerInvCoord hσ hα hy₀)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hψ_bd⟩ := Metric.continuousAt_iff.mp hψ_cont (ε / 4) (by positivity)
  set δ := min δ₀ (y₀ / 2); have hδ : 0 < δ := lt_min hδ₀ (half_pos hy₀)
  obtain ⟨η₁, hη₁, hmass_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_fellerFundSol_integral_nhds_zero (α := α) hα hy₀) (ε / (4 * (|ψ y₀| + 1)))
    (by positivity)
  set c₀ := min ((δ / 2) ^ 2 / (16 * y₀)) (y₀ / 4)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  set B' := B * (σ ^ 2 / (4 * ν ^ 2)) ^ (-ν)
  set C_const :=
    (2 ^ (-(m + 1)) / Real.Gamma (m + 1)) * ((3 / 2 : ℝ) * y₀) ^ p * Real.exp (y₀ / 16)
  have hC_nn : 0 ≤ C_const := by positivity
  set bound₂ : ℝ → ℝ := fun ξ ↦ (C_const * (A + |ψ y₀|)) * (ξ ^ q * Real.exp (-ξ / 64)) +
    (C_const * B') * (ξ ^ p * Real.exp (-ξ / 64))
  have hbd₂_int : IntegrableOn bound₂ (Set.Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_div hq (by norm_num)).const_mul _).add
      ((integrableOn_rpow_mul_exp_neg_div hp (by norm_num)).const_mul _)
  have hbd₂_nn : ∀ ξ > 0, 0 ≤ bound₂ ξ := fun ξ hξ ↦ by dsimp only [bound₂]; positivity
  set M₂ := ∫ ξ in Set.Ioi 0, bound₂ ξ
  have hM₂_nn : 0 ≤ M₂ := setIntegral_nonneg measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ hbd₂_nn ξ hξ
  have ht_lim : Tendsto (fun t : ℝ ↦ t ^ (-(m + 1)) * Real.exp (-c₀ / (4 * t))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_mul_exp_neg_div_nhdsGT (m := m + 1) (c := c₀ / 4) (by positivity)).congr
      fun t ↦ by rw [show -(c₀ / 4) / t = -c₀ / (4 * t) by ring]
  obtain ⟨η₂, hη₂, ht_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht_lim
    (ε / (4 * (M₂ + 1))) (by positivity)
  refine ⟨min (min (δ / 2) η₁) (min η₂ 1),
    lt_min (lt_min (by positivity) hη₁) (lt_min hη₂ one_pos),
    fun ⟨t, y⟩ ⟨(ht_pos : 0 < t), (hy_pos : 0 < y)⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have ht_lt_η₂ : dist t 0 < η₂ := hdist.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht_le_1 : t ≤ 1 := by
    have h1 := hdist.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at h1; exact h1.le
  have hy_dist : |y - y₀| < δ / 2 := by
    simpa [Real.dist_eq] using hdist.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hmass_dist := hmass_bd (x := (t, y)) ⟨ht_pos, hy_pos⟩ (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hdist.1.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      hdist.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩)
  obtain ⟨hm_int, _, hm_le1⟩ := fellerFundSol_integral_mass hα ht_pos hy_pos
  obtain ⟨_, hb0_int, hb0_bd⟩ := box_dom_fellerFundSol hσ hα ht_pos le_rfl hy_pos le_rfl hΦ_bound
  have hu_int : IntegrableOn (fun ξ ↦ ψ ξ * fellerFundSol α t ξ y) (Set.Ioi 0) :=
    hb0_int.mono' (hψ_meas.mul (meas_fellerFundSol_swap α t y).aestronglyMeasurable)
      (ae_restrict_mem measurableSet_Ioi |>.mono fun ξ (hξ : 0 < ξ) ↦
        hb0_bd t ⟨le_rfl, le_rfl⟩ y ⟨le_rfl, le_rfl⟩ ξ hξ)
  have hdiff_int : IntegrableOn (fun ξ ↦ (ψ ξ - ψ y₀) * fellerFundSol α t ξ y) (Set.Ioi 0) := by
    simp_rw [sub_mul]; exact hu_int.sub (hm_int.const_mul (ψ y₀))
  have hsplit : (∫ ξ in Set.Ioi 0, ψ ξ * fellerFundSol α t ξ y) - ψ y₀ =
      (∫ ξ in Set.Ioi 0, (ψ ξ - ψ y₀) * fellerFundSol α t ξ y) +
        ψ y₀ * ((∫ ξ in Set.Ioi 0, fellerFundSol α t ξ y) - 1) := by
    have h1 : ∫ ξ in Set.Ioi 0, (ψ ξ - ψ y₀) * fellerFundSol α t ξ y =
        (∫ ξ in Set.Ioi 0, ψ ξ * fellerFundSol α t ξ y) -
          ψ y₀ * ∫ ξ in Set.Ioi 0, fellerFundSol α t ξ y := by
      simp_rw [sub_mul]; rw [integral_sub hu_int (hm_int.const_mul (ψ y₀)), integral_const_mul]
    rw [h1]; ring
  set S₁ := Set.Ioi 0 ∩ Metric.ball y₀ δ; set S₂ := Set.Ioi 0 \ Metric.ball y₀ δ
  have hS : ∫ ξ in Set.Ioi 0, (ψ ξ - ψ y₀) * fellerFundSol α t ξ y =
      (∫ ξ in S₁, (ψ ξ - ψ y₀) * fellerFundSol α t ξ y) +
        (∫ ξ in S₂, (ψ ξ - ψ y₀) * fellerFundSol α t ξ y) := by
    rw [← Set.inter_union_sdiff (Set.Ioi 0) (Metric.ball y₀ δ), setIntegral_union
      (by rw [Set.disjoint_left]; rintro _ ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1)
      (measurableSet_Ioi.diff measurableSet_ball)
      (hdiff_int.mono_set Set.inter_subset_left) (hdiff_int.mono_set Set.sdiff_subset)]
  have hterm₁ : |∫ ξ in S₁, (ψ ξ - ψ y₀) * fellerFundSol α t ξ y| ≤ ε / 4 := by
    calc _ ≤ ∫ ξ in S₁, ‖(ψ ξ - ψ y₀) * fellerFundSol α t ξ y‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ ξ in S₁, (ε / 4) * fellerFundSol α t ξ y :=
          setIntegral_mono_on (hdiff_int.mono_set Set.inter_subset_left).norm
            ((hm_int.mono_set Set.inter_subset_left).const_mul (ε / 4))
            (measurableSet_Ioi.inter measurableSet_ball) fun ξ hξ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (fellerFundSol_pos ht_pos hξ.1 hy_pos)]
            exact mul_le_mul_of_nonneg_right
              (hψ_bd ((Metric.mem_ball.mp hξ.2).trans_le (min_le_left _ _))).le
              (fellerFundSol_pos ht_pos hξ.1 hy_pos).le
      _ = (ε / 4) * ∫ ξ in S₁, fellerFundSol α t ξ y := integral_const_mul _ _
      _ ≤ (ε / 4) * ∫ ξ in Set.Ioi 0, fellerFundSol α t ξ y := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hm_int (ae_restrict_mem measurableSet_Ioi |>.mono fun ξ hξ ↦
            (fellerFundSol_pos ht_pos hξ hy_pos).le) Set.inter_subset_left.eventuallySubset)
          (by positivity)
      _ ≤ ε / 4 := by nlinarith
  have hterm₂ : |∫ ξ in S₂, (ψ ξ - ψ y₀) * fellerFundSol α t ξ y| < ε / 4 := by
    set s_t := t ^ (-(m + 1)) * Real.exp (-c₀ / (4 * t))
    have hs_t_nn : 0 ≤ s_t := by positivity
    have hs_t_lt : s_t < ε / (4 * (M₂ + 1)) := by
      have hd := ht_bd ht_pos ht_lt_η₂
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hs_t_nn] at hd
    have hmono₂ : ∫ ξ in S₂, ‖(ψ ξ - ψ y₀) * fellerFundSol α t ξ y‖ ≤ ∫ ξ in S₂, s_t * bound₂ ξ :=
      setIntegral_mono_on (hdiff_int.mono_set Set.sdiff_subset).norm
        ((hbd₂_int.mono_set Set.sdiff_subset).const_mul s_t)
        (measurableSet_Ioi.diff measurableSet_ball) fun ξ ⟨(hξ : 0 < ξ), hξ_out⟩ ↦ by
          rw [Metric.mem_ball, not_lt, Real.dist_eq] at hξ_out
          have hfd := fellerFundSol_tail_bound (α := α) hy₀ (min_le_right _ _) ht_pos ht_le_1
            hy_pos hy_dist hξ hξ_out
          have hgr := feller_growth_mul_rpow (Φ := fun η ↦ Φ η - ψ y₀) (A := A + |ψ y₀|) (B := B)
            hσ hα hξ fun η hη ↦ (abs_sub _ _).trans (by linarith [hΦ_bound η hη])
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (fellerFundSol_pos ht_pos hξ hy_pos)]
          calc |ψ ξ - ψ y₀| * fellerFundSol α t ξ y
              ≤ (s_t * C_const) * (|Φ (fellerInvCoord σ α ξ) - ψ y₀| * ξ ^ q) *
                  Real.exp (-ξ / 64) :=
                (mul_le_mul_of_nonneg_left hfd (abs_nonneg _)).trans_eq (by ring)
            _ ≤ (s_t * C_const) * ((A + |ψ y₀|) * ξ ^ q + B' * ξ ^ p) * Real.exp (-ξ / 64) := by
                gcongr
            _ = s_t * bound₂ ξ := by dsimp only [bound₂, B']; ring
    have hS₂_le : ∫ ξ in S₂, bound₂ ξ ≤ M₂ := setIntegral_mono_set hbd₂_int
      (ae_restrict_mem measurableSet_Ioi |>.mono fun ξ hξ ↦ hbd₂_nn ξ hξ)
      Set.sdiff_subset.eventuallySubset
    calc _ ≤ ∫ ξ in S₂, ‖(ψ ξ - ψ y₀) * fellerFundSol α t ξ y‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ s_t * ∫ ξ in S₂, bound₂ ξ := hmono₂.trans_eq (integral_const_mul _ _)
      _ ≤ (ε / (4 * (M₂ + 1))) * M₂ :=
          (mul_le_mul_of_nonneg_left hS₂_le hs_t_nn).trans
            (mul_le_mul_of_nonneg_right hs_t_lt.le hM₂_nn)
      _ = (ε / 4) * (M₂ / (M₂ + 1)) := by field_simp
      _ < (ε / 4) * 1 :=
          mul_lt_mul_of_pos_left (by rw [div_lt_one (by linarith)]; linarith) (by positivity)
      _ = ε / 4 := mul_one _
  have hterm₃ : |ψ y₀ * ((∫ ξ in Set.Ioi 0, fellerFundSol α t ξ y) - 1)| < ε / 4 := by
    rw [abs_mul, ← Real.dist_eq]
    calc |ψ y₀| * dist (∫ ξ in Set.Ioi 0, fellerFundSol α t ξ y) 1
        ≤ |ψ y₀| * (ε / (4 * (|ψ y₀| + 1))) :=
          mul_le_mul_of_nonneg_left hmass_dist.le (abs_nonneg _)
      _ = (ε / 4) * (|ψ y₀| / (|ψ y₀| + 1)) := by field_simp
      _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left
          (by rw [div_lt_one (by linarith [abs_nonneg (ψ y₀)])]; linarith) (by positivity)
      _ = ε / 4 := mul_one _
  rw [Real.dist_eq]; dsimp only [Function.uncurry]; rw [hsplit, hS]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt (by linarith)

/-- For $\sigma > 0$, $\alpha \ne 1$, and continuous linearly growing initial data $\Phi$ on
$(0, \infty)$, `cevConvolutionCauchy σ α Φ` is a classical CEV Cauchy solution
`IsCEVCauchySol σ α T Φ (cevConvolutionCauchy σ α Φ)` on $[0, T] \times (0, \infty)$. -/
theorem cevConvolutionCauchy_isCEVCauchySol {σ α A B : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (T : ℝ) (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    IsCEVCauchySol σ α T Φ (cevConvolutionCauchy σ α Φ) := by
  refine isCEVCauchySol_iff.mpr ⟨?_, ?_, fun x _ ↦ cevConvolutionCauchy_of_nonpos σ α Φ le_rfl x⟩
  · refine ContinuousOn.mono ?_ (Set.prod_mono Set.Icc_subset_Ici_self le_rfl)
    intro ⟨t₀, x₀⟩ ⟨ht₀, (hx₀ : 0 < x₀)⟩
    rcases (Set.mem_Ici.mp ht₀).eq_or_lt with rfl | ht₀_pos
    · have hbot : ContinuousWithinAt (Function.uncurry (cevConvolutionCauchy σ α Φ))
          ({(0 : ℝ)} ×ˢ Set.Ioi 0) (0, x₀) :=
        ((hΦ_cont.continuousAt (Ioi_mem_nhds hx₀)).comp_continuousWithinAt
          continuousAt_snd.continuousWithinAt).congr
          (fun ⟨t, x⟩ ⟨ht, _⟩ ↦
            cevConvolutionCauchy_of_nonpos σ α Φ (Set.mem_singleton_iff.mp ht).le x)
          (cevConvolutionCauchy_of_nonpos σ α Φ le_rfl x₀)
      have htop : ContinuousWithinAt (Function.uncurry (cevConvolutionCauchy σ α Φ))
          (Set.Ioi 0 ×ˢ Set.Ioi 0) (0, x₀) := by
        have hmap : Tendsto (fun p : ℝ × ℝ ↦ (p.1, fellerCoord σ α p.2))
            (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x₀))
            (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, fellerCoord σ α x₀)) :=
          tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_fst.prodMk ((continuousAt_fellerCoord hx₀).comp
            continuousAt_snd)).continuousWithinAt.tendsto,
            eventually_nhdsWithin_of_forall fun ⟨_, x⟩ ⟨ht, hx⟩ ↦ ⟨ht, fellerCoord_pos hσ hα hx⟩⟩
        have hlim := (tendsto_fellerConvolution_nhds_zero hσ hα (fellerCoord_pos hσ hα hx₀)
          hΦ_cont hΦ_bound).comp hmap
        rw [fellerInvCoord_fellerCoord hσ hα hx₀] at hlim
        rw [ContinuousWithinAt]; dsimp only [Function.uncurry]
        rw [cevConvolutionCauchy_of_nonpos σ α Φ le_rfl x₀]
        exact hlim.congr' (eventually_nhdsWithin_of_forall fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ by
          dsimp only [Function.comp_def, Function.uncurry]
          rw [cevConvolutionCauchy_of_pos σ α Φ ht x,
            cevConvolutionSol_eq_fellerIntegral hσ hα Φ t hx])
      rw [ici_prod_ioi_eq_union]; exact hbot.union htop
    · have hinter : ContinuousWithinAt (Function.uncurry (cevConvolutionCauchy σ α Φ))
          (Set.Ioi 0 ×ˢ Set.Ioi 0) (t₀, x₀) ↔
          ContinuousWithinAt (Function.uncurry (cevConvolutionCauchy σ α Φ))
            (Set.Ici 0 ×ˢ Set.Ioi 0) (t₀, x₀) :=
        continuousWithinAt_inter_eq ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ht₀_pos, hx₀⟩)
          (by ext ⟨a, b⟩; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h.1.le, h.2⟩, h⟩⟩)
      rw [← hinter]
      have hcomp := (continuousOn_fellerConvolution_Ioi hσ hα hΦ_cont hΦ_bound).comp
        (show ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, fellerCoord σ α p.2))
            (Set.Ioi 0 ×ˢ Set.Ioi 0) from
          continuousOn_fst.prodMk fun p hp ↦
            ((continuousAt_fellerCoord hp.2).comp continuousAt_snd).continuousWithinAt)
        fun p hp ↦ ⟨hp.1, fellerCoord_pos hσ hα hp.2⟩
      exact (hcomp (t₀, x₀) ⟨ht₀_pos, hx₀⟩).congr
        (fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ by
          dsimp only [Function.comp_def, Function.uncurry]
          rw [cevConvolutionCauchy_of_pos σ α Φ ht x,
            cevConvolutionSol_eq_fellerIntegral hσ hα Φ t hx])
        (by dsimp only [Function.comp_def, Function.uncurry]
            rw [cevConvolutionCauchy_of_pos σ α Φ ht₀_pos x₀,
              cevConvolutionSol_eq_fellerIntegral hσ hα Φ t₀ hx₀])
  · have hpde := (cevConvolutionSol_solvesCEVPDEOn hσ hα hΦ_cont hΦ_bound).mono
      (Set.Ioo_subset_Ioi_self : Set.Ioo (0 : ℝ) T ⊆ Set.Ioi 0)
    rw [solvesCEVPDEOn_iff] at hpde ⊢
    intro t ht x hx
    obtain ⟨hdt, hdx, hdxx, hEq⟩ := hpde t ht x hx
    have ht_nhds : (fun s ↦ cevConvolutionCauchy σ α Φ s x) =ᶠ[𝓝 t]
        fun s ↦ cevConvolutionSol σ α Φ s x :=
      Eventually.mono (Ioi_mem_nhds ht.1) fun s hs ↦ cevConvolutionCauchy_of_pos σ α Φ hs x
    have hx_eq : cevConvolutionCauchy σ α Φ t = cevConvolutionSol σ α Φ t :=
      funext fun y ↦ cevConvolutionCauchy_of_pos σ α Φ ht.1 y
    exact ⟨hdt.congr_of_eventuallyEq ht_nhds, hx_eq ▸ hdx, hx_eq ▸ hdxx,
      by rw [ht_nhds.deriv_eq, hx_eq, hEq]⟩

/-- For $\sigma > 0$, $\alpha > 1$, $t > 0$, and measurable data $\Phi$ satisfying
$|\Phi(\eta)| \le B\eta$ on $(0, \infty)$, `cevConvolutionSol σ α Φ t x → 0` as $x \to 0^+$. -/
theorem tendsto_cevConvolutionSol_nhdsGT_zero_of_one_lt_of_zero_growth
    {σ α t B : ℝ} {Φ : ℝ → ℝ} (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Set.Ioi 0)))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ B * η) :
    Tendsto (cevConvolutionSol σ α Φ t) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using ((continuousAt_id (x := (0 : ℝ))).const_mul B).tendsto))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.norm_eq_abs]
  simpa only [zero_add] using abs_cevConvolutionSol_le_of_linearGrowth (A := 0) (B := B)
    hσ hα.ne' ht hx hΦ_meas (fun η hη ↦ by simpa only [zero_add] using hΦ_bound η hη)

/-- For $\sigma > 0$, $\alpha > 1$, $t > 0$, and measurable data $\Phi$ satisfying
$|\Phi(\eta)| \le B\eta$ on $(0, \infty)$, `cevConvolutionCauchy σ α Φ t x → 0` as $x \to 0^+$. -/
theorem tendsto_cevConvolutionCauchy_nhdsGT_zero_of_one_lt_of_zero_growth
    {σ α t B : ℝ} {Φ : ℝ → ℝ} (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Set.Ioi 0)))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ B * η) :
    Tendsto (cevConvolutionCauchy σ α Φ t) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_cevConvolutionSol_nhdsGT_zero_of_one_lt_of_zero_growth hσ hα ht hΦ_meas
    hΦ_bound).congr' (eventually_nhdsWithin_of_forall fun x _ ↦
      (cevConvolutionCauchy_of_pos σ α Φ ht x).symm)

/-- Closed-half-line extension of the CEV convolution solution with European call payoff
$\Phi(x) = \max(0, x - K)$, extended continuously by $0$ at $x = 0$ for $t > 0$. -/
def cevConvolutionClosedCall (σ α K t x : ℝ) : ℝ :=
  if t ≤ 0 then callPayoff K x
  else if x ≤ 0 then 0
  else cevConvolutionSol σ α (callPayoff K) t x

/-- Unfolding formula for `cevConvolutionClosedCall`. -/
theorem cevConvolutionClosedCall_def (σ α K t x : ℝ) :
    cevConvolutionClosedCall σ α K t x =
      if t ≤ 0 then callPayoff K x
      else if x ≤ 0 then 0
      else cevConvolutionSol σ α (callPayoff K) t x := by rfl

/-- Simp/grind unfolding formula for `cevConvolutionClosedCall`. -/
@[simp, grind =]
theorem cevConvolutionClosedCall_apply (σ α K t x : ℝ) :
    cevConvolutionClosedCall σ α K t x =
      if t ≤ 0 then callPayoff K x
      else if x ≤ 0 then 0
      else cevConvolutionSol σ α (callPayoff K) t x := by rfl

/-- For $\sigma > 0$, $\alpha > 1$, and strike $K \ge 0$, `cevConvolutionClosedCall σ α K` is a
closed-half-line classical CEV Cauchy solution `IsCEVClosedCauchySol σ α T (callPayoff K)` on
$[0, T] \times [0, \infty)$. -/
theorem cevConvolutionClosedCall_isCEVClosedCauchySol {σ α K : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (hK : 0 ≤ K) (T : ℝ) :
    IsCEVClosedCauchySol σ α T (callPayoff K) (cevConvolutionClosedCall σ α K) := by
  have hΦ_cont : ContinuousOn (callPayoff K) (Set.Ioi 0) := (continuous_callPayoff K).continuousOn
  have hΦ_meas : AEStronglyMeasurable (callPayoff K) (volume.restrict (Set.Ioi 0)) :=
    hΦ_cont.aestronglyMeasurable measurableSet_Ioi
  have hΦ_bd : ∀ η > 0, |callPayoff K η| ≤ 0 + 1 * η := fun η hη ↦ by
    simpa only [zero_add, one_mul] using abs_callPayoff_le_self hK hη.le
  obtain ⟨hc_cont, hc_pde, _⟩ :=
    isCEVCauchySol_iff.mp (cevConvolutionCauchy_isCEVCauchySol hσ hα.ne' T hΦ_cont hΦ_bd)
  refine isCEVClosedCauchySol_iff.mpr ⟨?_, ?_, fun x _ ↦ by simp⟩
  · intro ⟨t, x⟩ ⟨ht, hx⟩
    rcases hx.eq_or_lt with rfl | hx_pos
    · have h0 : cevConvolutionClosedCall σ α K t 0 = 0 := by
        by_cases htle : t ≤ 0
        · simp only [cevConvolutionClosedCall_apply, htle, ↓reduceIte]
          exact callPayoff_zero_right hK
        · simp [htle]
      rw [ContinuousWithinAt]; dsimp only [Function.uncurry]; rw [h0]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (continuousAt_snd.continuousWithinAt.tendsto :
          Tendsto (fun p : ℝ × ℝ ↦ p.2) (𝓝[Set.Icc 0 T ×ˢ Set.Ici 0] (t, 0)) (𝓝 0))
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_nhdsWithin_of_forall ?_))
      rintro ⟨s, z⟩ ⟨_, (hz : 0 ≤ z)⟩
      rw [Real.norm_eq_abs]; dsimp only [Function.uncurry]
      by_cases hs : s ≤ 0
      · simp only [cevConvolutionClosedCall_apply, hs, ↓reduceIte]
        exact abs_callPayoff_le_self hK hz
      · rcases hz.eq_or_lt with rfl | hz_pos
        · simp [hs]
        · simp only [cevConvolutionClosedCall_apply, hs, ↓reduceIte, not_le.mpr hz_pos]
          simpa only [zero_add, one_mul] using
            abs_cevConvolutionSol_le_of_linearGrowth hσ hα.ne' (not_le.mp hs) hz_pos hΦ_meas hΦ_bd
    · have hinter : ContinuousWithinAt (Function.uncurry (cevConvolutionClosedCall σ α K))
          (Set.Icc 0 T ×ˢ Set.Ioi 0) (t, x) ↔
          ContinuousWithinAt (Function.uncurry (cevConvolutionClosedCall σ α K))
            (Set.Icc 0 T ×ˢ Set.Ici 0) (t, x) :=
        continuousWithinAt_inter_eq ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hx_pos⟩)
          (by ext ⟨s, z⟩; exact ⟨fun ⟨⟨hs, _⟩, _, hz⟩ ↦ ⟨hs, hz⟩,
            fun ⟨hs, hz⟩ ↦ ⟨⟨hs, hz.le⟩, trivial, hz⟩⟩)
      rw [← hinter]
      exact (hc_cont (t, x) ⟨ht, hx_pos⟩).congr
        (fun ⟨s, z⟩ ⟨_, hz⟩ ↦ by
          dsimp only [Function.uncurry]; by_cases hs : s ≤ 0 <;> simp [hs, not_le.mpr hz])
        (by dsimp only [Function.uncurry]
            by_cases ht_le : t ≤ 0 <;> simp [ht_le, not_le.mpr hx_pos])
  · rw [solvesCEVPDEOn_iff] at hc_pde ⊢
    intro t ht x hx
    obtain ⟨hdt, hdx, hdxx, hpde⟩ := hc_pde t ht x hx
    have ht_nhds : (fun s ↦ cevConvolutionClosedCall σ α K s x) =ᶠ[𝓝 t]
        fun s ↦ cevConvolutionCauchy σ α (callPayoff K) s x :=
      Eventually.mono (Ioi_mem_nhds ht.1) fun s hs ↦ by simp [not_le.mpr hs, not_le.mpr hx]
    have hx_nhds : cevConvolutionClosedCall σ α K t =ᶠ[𝓝 x]
        cevConvolutionCauchy σ α (callPayoff K) t :=
      Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ by simp [not_le.mpr ht.1, not_le.mpr hy]
    refine ⟨hdt.congr_of_eventuallyEq ht_nhds, hdx.congr_of_eventuallyEq hx_nhds,
      hdxx.congr_of_eventuallyEq hx_nhds.deriv, ?_⟩
    rw [ht_nhds.deriv_eq, hpde, cevOp_def, cevOp_def, hx_nhds.deriv.deriv_eq]

/-- **Ekström--Tysk Theorem 4.1**: For $\sigma > 0$, $\alpha > 1$, $\lambda > 0$, $t > 0$, and
continuous linearly growing data $\Phi$ on $(0, \infty)$, the convolution solution
`cevConvolutionSol σ α Φ t x` satisfies $U(t, x) / x^\lambda \to 0$ as $x \to +\infty$. -/
theorem tendsto_cevConvolutionSol_div_rpow_atTop_of_one_lt
    {σ α t lam A B : ℝ} {Φ : ℝ → ℝ} (hσ : 0 < σ) (hα : 1 < α) (hlam : 0 < lam) (ht : 0 < t)
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0)) (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    Tendsto (fun x ↦ cevConvolutionSol σ α Φ t x / x ^ lam) atTop (𝓝 0) := by
  set C := A + B * ((2 * fellerNu α ^ 2 / (σ ^ 2 * t)) ^ fellerNu α / Real.Gamma (fellerNu α + 1))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hlam).const_mul C)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hx lam), div_eq_mul_inv,
    ← Real.rpow_neg hx.le]
  exact mul_le_mul_of_nonneg_right (cevConvolutionSol_bdd_of_one_lt hσ hα ht hx
    (hΦ_cont.aestronglyMeasurable measurableSet_Ioi) hΦ_bound) (Real.rpow_nonneg hx.le _)

end Papers.arxiv_2501_18721

end
