module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Zhang, Sara Algeri, "A New Class of
   Asymptotically Distribution-Free Smooth Tests", arXiv:2508.01973,
   https://arxiv.org/abs/2508.01973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymmetric Laplace Density and Maximum-Likelihood Estimating Equation

Probability density function and maximum-likelihood score estimating equation for the asymmetric
Laplace distribution with unknown asymmetry parameter $\beta > 0$ (Section 3.1 of Xiangyu Zhang and
Sara Algeri, *A New Class of Asymptotically Distribution-Free Smooth Tests*, `arXiv:2508.01973`).

## Main declarations

- `Papers.arxiv_2508_01973.asymmetricLaplacePDF`,
  `Papers.arxiv_2508_01973.asymmetricLaplacePDF_nonneg`,
  `Papers.arxiv_2508_01973.integral_asymmetricLaplacePDF_eq_one`: asymmetric Laplace PDF
  (`\eqref{eqn:den}`), nonnegativity, and unit total mass on $\mathbb{R}$.
- `Papers.arxiv_2508_01973.asymmetricLaplaceScoreEq`,
  `Papers.arxiv_2508_01973.hasDerivAt_sum_log_asymmetricLaplacePDF`: maximum-likelihood
  estimating equation (`\eqref{eq:solve}`) and exact log-likelihood derivative with respect to
  $\beta > 0$.

## Source correspondence

Source: `main.tex` (`arXiv:2508.01973`):

- `\label{sec:3.1}`, `\eqref{eqn:den}`: `asymmetricLaplacePDF`, `asymmetricLaplacePDF_def`,
  `asymmetricLaplacePDF_nonneg`, `integral_asymmetricLaplacePDF_eq_one`.
- `\eqref{eq:solve}`: `asymmetricLaplaceScoreEq`, `asymmetricLaplaceScoreEq_def`,
  `hasDerivAt_sum_log_asymmetricLaplacePDF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_01973

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 3.1: Asymmetric Laplace Distribution and MLE Score Equation -/

section AsymmetricLaplaceModel

/-- Asymmetric Laplace probability density function (`\eqref{eqn:den}`) with asymmetry parameter
$\beta > 0$, scale $\sigma > 0$, and location $\theta \in \mathbb{R}$. -/
noncomputable def asymmetricLaplacePDF (β σ θ x : ℝ) : ℝ :=
  if θ ≤ x then
    (Real.sqrt 2 / σ) * (β / (1 + β ^ 2)) * Real.exp (-(Real.sqrt 2 * β / σ) * (x - θ))
  else
    (Real.sqrt 2 / σ) * (β / (1 + β ^ 2)) * Real.exp ((Real.sqrt 2 / (σ * β)) * (x - θ))

lemma asymmetricLaplacePDF_def (β σ θ x : ℝ) :
    asymmetricLaplacePDF β σ θ x =
      if θ ≤ x then
        (Real.sqrt 2 / σ) * (β / (1 + β ^ 2)) * Real.exp (-(Real.sqrt 2 * β / σ) * (x - θ))
      else
        (Real.sqrt 2 / σ) * (β / (1 + β ^ 2)) * Real.exp ((Real.sqrt 2 / (σ * β)) * (x - θ)) :=
  rfl

/-- Pointwise nonnegativity of `asymmetricLaplacePDF` for $\beta > 0$ and $\sigma > 0$. -/
theorem asymmetricLaplacePDF_nonneg {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (θ x : ℝ) :
    0 ≤ asymmetricLaplacePDF β σ θ x := by
  rw [asymmetricLaplacePDF_def]
  split_ifs <;> positivity

private lemma integrableOn_and_integral_exp_right {c a : ℝ} (ha : 0 < a) (θ : ℝ) :
    IntegrableOn (fun x ↦ c * Real.exp (-a * (x - θ))) (Ioi θ) ∧
      ∫ x in Ioi θ, c * Real.exp (-a * (x - θ)) = c / a := by
  let F : ℝ → ℝ := fun x ↦ -(c / a) * Real.exp (-a * (x - θ))
  have hderiv : ∀ x ∈ Ici θ, HasDerivAt F (c * Real.exp (-a * (x - θ))) x := by
    intro x _
    have hd_lin : HasDerivAt (fun t ↦ -a * (t - θ)) (-a * 1) x :=
      ((hasDerivAt_id x).sub_const θ).const_mul (-a)
    have hd := (hd_lin.exp).const_mul (-(c / a))
    refine hd.congr_deriv ?_
    field_simp [ha.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ x - θ) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-θ) tendsto_id
    have hlin : Tendsto (fun x : ℝ ↦ -a * (x - θ)) atTop atBot :=
      hsub.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
    simpa [F] using (Real.tendsto_exp_atBot.comp hlin).const_mul (-(c / a))
  have hint_pos : IntegrableOn (fun x ↦ |c| * Real.exp (-a * (x - θ))) (Ioi θ) := by
    have hderiv' : ∀ x ∈ Ici θ,
        HasDerivAt (fun t ↦ -(|c| / a) * Real.exp (-a * (t - θ)))
          (|c| * Real.exp (-a * (x - θ))) x := by
      intro x _
      have hd_lin : HasDerivAt (fun t ↦ -a * (t - θ)) (-a * 1) x :=
        ((hasDerivAt_id x).sub_const θ).const_mul (-a)
      have hd := (hd_lin.exp).const_mul (-(|c| / a))
      refine hd.congr_deriv ?_
      field_simp [ha.ne']
    have htend' : Tendsto (fun t ↦ -(|c| / a) * Real.exp (-a * (t - θ))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ x - θ) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-θ) tendsto_id
      have hlin : Tendsto (fun x : ℝ ↦ -a * (x - θ)) atTop atBot :=
        hsub.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-(|c| / a))
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv'
      (fun x _ ↦ mul_nonneg (abs_nonneg c) (Real.exp_nonneg _)) htend'
  have hint : IntegrableOn (fun x ↦ c * Real.exp (-a * (x - θ))) (Ioi θ) := by
    refine hint_pos.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · fun_prop
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  refine ⟨hint, ?_⟩
  rw [hval]
  dsimp only [F]
  simp [sub_self]

private lemma integrableOn_and_integral_exp_left {c a : ℝ} (ha : 0 < a) (θ : ℝ) :
    IntegrableOn (fun x ↦ c * Real.exp (a * (x - θ))) (Iic θ) ∧
      ∫ x in Iic θ, c * Real.exp (a * (x - θ)) = c / a := by
  obtain ⟨hint_r, hval_r⟩ := integrableOn_and_integral_exp_right (c := c) ha (-θ)
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume := Measure.measurePreserving_neg _
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi (-θ) = Iio θ := by ext x; simp
  have hint_io : IntegrableOn (fun x ↦ c * Real.exp (a * (x - θ))) (Iio θ) := by
    have h1 : IntegrableOn (fun x ↦ c * Real.exp (-a * (-x - -θ))) (Iio θ) := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_r
    refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    ring_nf
  have hval_io : ∫ x in Iio θ, c * Real.exp (a * (x - θ)) = c / a := by
    have h1 : (∫ x in Iio θ, c * Real.exp (a * (x - θ))) =
        ∫ x in (fun x : ℝ ↦ -x) ⁻¹' Ioi (-θ), c * Real.exp (-a * (-x - -θ)) := by
      rw [hpre]
      refine setIntegral_congr_fun measurableSet_Iio fun x _ ↦ ?_
      ring_nf
    rw [h1, hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x ↦ c * Real.exp (-a * (x - -θ))) (Ioi (-θ)), hval_r]
  rw [integrableOn_Iic_iff_integrableOn_Iio, integral_Iic_eq_integral_Iio]
  exact ⟨hint_io, hval_io⟩

/-- Unit total mass $\int_{-\infty}^\infty g_\beta(x)\,\mathrm{d}x = 1$ of the asymmetric Laplace
density for all $\beta > 0$, $\sigma > 0$, and $\theta \in \mathbb{R}$. -/
theorem integral_asymmetricLaplacePDF_eq_one {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (θ : ℝ) :
    ∫ x, asymmetricLaplacePDF β σ θ x = 1 := by
  let c : ℝ := (Real.sqrt 2 / σ) * (β / (1 + β ^ 2))
  let a₁ : ℝ := Real.sqrt 2 * β / σ
  let a₂ : ℝ := Real.sqrt 2 / (σ * β)
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  obtain ⟨hright, hint_right_val⟩ := integrableOn_and_integral_exp_right (c := c) ha₁ θ
  obtain ⟨hleft, hint_left_val⟩ := integrableOn_and_integral_exp_left (c := c) ha₂ θ
  have h_ae_right : EqOn (asymmetricLaplacePDF β σ θ)
      (fun x ↦ c * Real.exp (-a₁ * (x - θ))) (Ioi θ) := by
    intro x hx
    simp only [asymmetricLaplacePDF_def, le_of_lt hx, ↓reduceIte, c, a₁]
  have h_ae_left : EqOn (asymmetricLaplacePDF β σ θ)
      (fun x ↦ c * Real.exp (a₂ * (x - θ))) (Iic θ) := by
    intro x hx
    by_cases hxeq : x = θ
    · subst hxeq
      simp only [asymmetricLaplacePDF_def, le_rfl, ↓reduceIte, sub_self, mul_zero, Real.exp_zero,
        mul_one, c]
    · have hnotle : ¬ θ ≤ x := not_le.mpr (lt_of_le_of_ne hx hxeq)
      simp only [asymmetricLaplacePDF_def, hnotle, ↓reduceIte, c, a₂]
  have hright' : IntegrableOn (asymmetricLaplacePDF β σ θ) (Ioi θ) :=
    hright.congr_fun h_ae_right.symm measurableSet_Ioi
  have hleft' : IntegrableOn (asymmetricLaplacePDF β σ θ) (Iic θ) :=
    hleft.congr_fun h_ae_left.symm measurableSet_Iic
  rw [← setIntegral_univ, ← Iic_union_Ioi,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hleft' hright',
    setIntegral_congr_fun measurableSet_Iic h_ae_left,
    setIntegral_congr_fun measurableSet_Ioi h_ae_right,
    hint_left_val, hint_right_val]
  dsimp only [c, a₁, a₂]
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1b : 1 + β ^ 2 ≠ 0 := by positivity
  field_simp [hβ.ne', hσ.ne', hs2.ne', h1b]
  ring

/-- Left-hand side of the asymmetric Laplace maximum-likelihood estimating equation
(`\eqref{eq:solve}`). -/
noncomputable def asymmetricLaplaceScoreEq (β σ θ : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  1 - (2 * β ^ 2) / (1 + β ^ 2) + (Real.sqrt 2 / σ) *
    (((n : ℝ) * β)⁻¹ * (∑ j : Fin n, -min 0 (x j - θ)) -
      (β / (n : ℝ)) * (∑ j : Fin n, max 0 (x j - θ)))

lemma asymmetricLaplaceScoreEq_def (β σ θ : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    asymmetricLaplaceScoreEq β σ θ x =
      1 - (2 * β ^ 2) / (1 + β ^ 2) + (Real.sqrt 2 / σ) *
        (((n : ℝ) * β)⁻¹ * (∑ j : Fin n, -min 0 (x j - θ)) -
          (β / (n : ℝ)) * (∑ j : Fin n, max 0 (x j - θ))) := rfl

/-- Exact derivative of the asymmetric Laplace log-likelihood $\sum_{j=0}^{n-1} \ln g_\beta(x_j)$
with respect to $\beta > 0$, matching `(n / β) * asymmetricLaplaceScoreEq β σ θ x`
(`\eqref{eq:solve}`). -/
theorem hasDerivAt_sum_log_asymmetricLaplacePDF {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (θ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    HasDerivAt (fun b ↦ ∑ j : Fin n, Real.log (asymmetricLaplacePDF b σ θ (x j)))
      (((n : ℝ) / β) * asymmetricLaplaceScoreEq β σ θ x) β := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hterm (j : Fin n) : HasDerivAt (fun b ↦ Real.log (asymmetricLaplacePDF b σ θ (x j)))
      ((1 / β) * (1 - (2 * β ^ 2) / (1 + β ^ 2) + (Real.sqrt 2 / σ) *
        (β⁻¹ * (-min 0 (x j - θ)) - β * max 0 (x j - θ)))) β := by
    by_cases hxj : θ ≤ x j
    · have hmin : min 0 (x j - θ) = 0 := min_eq_left (sub_nonneg.mpr hxj)
      have hmax : max 0 (x j - θ) = x j - θ := max_eq_right (sub_nonneg.mpr hxj)
      have hev : (fun b ↦ Real.log (asymmetricLaplacePDF b σ θ (x j))) =ᶠ[𝓝 β]
          fun b ↦ Real.log (Real.sqrt 2 / σ) + Real.log b - Real.log (1 + b ^ 2) -
            (Real.sqrt 2 * b / σ) * (x j - θ) := by
        filter_upwards [eventually_gt_nhds hβ] with b hb
        have h1b : 0 < 1 + b ^ 2 := by positivity
        simp only [asymmetricLaplacePDF_def, hxj, ↓reduceIte]
        rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
          Real.log_mul (by positivity) (by positivity),
          Real.log_div hb.ne' h1b.ne', Real.log_exp]
        ring
      have h1b_pos : (0 : ℝ) < 1 + β ^ 2 := by positivity
      have hd_log_b : HasDerivAt (fun b : ℝ ↦ Real.log b) β⁻¹ β := Real.hasDerivAt_log hβ.ne'
      have hd_poly : HasDerivAt (fun b : ℝ ↦ 1 + b ^ 2) (0 + 2 * β ^ (2 - 1)) β :=
        (hasDerivAt_const β (1 : ℝ)).add (hasDerivAt_pow 2 β)
      have hd_log_poly : HasDerivAt (fun b : ℝ ↦ Real.log (1 + b ^ 2))
          ((2 * β) / (1 + β ^ 2)) β := by
        simpa [div_eq_mul_inv, mul_comm] using hd_poly.log h1b_pos.ne'
      have hd_lin : HasDerivAt (fun b : ℝ ↦ (Real.sqrt 2 * b / σ) * (x j - θ))
          ((Real.sqrt 2 * 1 / σ) * (x j - θ)) β :=
        (((hasDerivAt_id β).const_mul (Real.sqrt 2)).div_const σ).mul_const (x j - θ)
      have hd_all := ((((hasDerivAt_const β (Real.log (Real.sqrt 2 / σ))).add hd_log_b).sub
        hd_log_poly).sub hd_lin).congr_of_eventuallyEq hev
      refine hd_all.congr_deriv ?_
      rw [hmin, hmax]
      have h1b_ne : 1 + β ^ 2 ≠ 0 := h1b_pos.ne'
      field_simp [hβ.ne', hσ.ne', h1b_ne]
      ring
    · push Not at hxj
      have hmin : min 0 (x j - θ) = x j - θ := min_eq_right (sub_nonpos.mpr hxj.le)
      have hmax : max 0 (x j - θ) = 0 := max_eq_left (sub_nonpos.mpr hxj.le)
      have hev : (fun b ↦ Real.log (asymmetricLaplacePDF b σ θ (x j))) =ᶠ[𝓝 β]
          fun b ↦ Real.log (Real.sqrt 2 / σ) + Real.log b - Real.log (1 + b ^ 2) +
            ((Real.sqrt 2 / σ) * (x j - θ)) * b⁻¹ := by
        filter_upwards [eventually_gt_nhds hβ] with b hb
        have h1b : 0 < 1 + b ^ 2 := by positivity
        simp only [asymmetricLaplacePDF_def, not_le.mpr hxj, ↓reduceIte]
        rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
          Real.log_mul (by positivity) (by positivity),
          Real.log_div hb.ne' h1b.ne', Real.log_exp]
        field_simp [hb.ne', hσ.ne']
        ring
      have h1b_pos : (0 : ℝ) < 1 + β ^ 2 := by positivity
      have hd_log_b : HasDerivAt (fun b : ℝ ↦ Real.log b) β⁻¹ β := Real.hasDerivAt_log hβ.ne'
      have hd_poly : HasDerivAt (fun b : ℝ ↦ 1 + b ^ 2) (0 + 2 * β ^ (2 - 1)) β :=
        (hasDerivAt_const β (1 : ℝ)).add (hasDerivAt_pow 2 β)
      have hd_log_poly : HasDerivAt (fun b : ℝ ↦ Real.log (1 + b ^ 2))
          ((2 * β) / (1 + β ^ 2)) β := by
        simpa [div_eq_mul_inv, mul_comm] using hd_poly.log h1b_pos.ne'
      have hd_inv : HasDerivAt (fun b : ℝ ↦ ((Real.sqrt 2 / σ) * (x j - θ)) * b⁻¹)
          (((Real.sqrt 2 / σ) * (x j - θ)) * (-(β ^ 2)⁻¹)) β :=
        (hasDerivAt_inv hβ.ne').const_mul ((Real.sqrt 2 / σ) * (x j - θ))
      have hd_all := ((((hasDerivAt_const β (Real.log (Real.sqrt 2 / σ))).add hd_log_b).sub
        hd_log_poly).add hd_inv).congr_of_eventuallyEq hev
      refine hd_all.congr_deriv ?_
      rw [hmin, hmax]
      have h1b_ne : 1 + β ^ 2 ≠ 0 := h1b_pos.ne'
      field_simp [hβ.ne', hσ.ne', h1b_ne]
      ring
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦ hterm j
  refine hsum.congr_deriv ?_
  rw [asymmetricLaplaceScoreEq_def]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have h1b_ne : 1 + β ^ 2 ≠ 0 := by positivity
  field_simp [hβ.ne', hσ.ne', hn_pos.ne', h1b_ne]

end AsymmetricLaplaceModel

end Papers.arxiv_2508_01973
