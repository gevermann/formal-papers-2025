module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.NExtremal

/-!
# Stieltjes Formula at Zero, $\mu[v_0]$, and Nevanlinna Zero Sets $Z(F)_{v_0}$

This module formalizes `eq:Npar0`, the N-extremal measure $\mu[v_0]$ (`eq:supp`, `eq:N-ext`),
the zero-set parametrization for $B(\cdot, v_0)$, and the real-zero localization
$Z(F)_{v_0} \subseteq \mathbb{R}$ for $F \in \{A, B, C, D\}$ from Sections 1–3 of
`arXiv:2510.04690` (`besz10.tex:196-217, 314-317, 378-387`):

1. `integral_inv_nExtremalMeasure_some` (`eq:Npar0`): $\int_{\mathbb{R}} x^{-1}\,d\mu_r(x) = r$
   for $r \in \mathbb{R}$.
2. `muAt` ($\mu[v_0] = \mu_t$ for $t = -B(v_0)/D(v_0)$, `eq:N-ext`), `support_muAt_eq` (`eq:supp`),
   and `muAt_singleton`.
3. `paramBAt` and `support_nExtremalMeasure_paramBAt_eq`: support description of
   $\{u \in \mathbb{R} \mid B(u, v_0) = 0\}$ (`besz10.tex:378-387`).
4. Localization of complex zeros of `nevA`, `nevB`, `nevC`, `nevD` to $\mathbb{R}$, countability of
   $Z(F)_{v_0}$ for all four functions, and infinitude for `nevB` and `nevD`.

## Main declarations

* `Papers.arxiv_2510_04690.integral_inv_nExtremalMeasure_some`: `eq:Npar0`.
* `Papers.arxiv_2510_04690.muAt`, `Papers.arxiv_2510_04690.support_muAt_eq`,
  `Papers.arxiv_2510_04690.muAt_singleton`: $\mu[v_0]$ (`eq:supp`, `eq:N-ext`).
* `Papers.arxiv_2510_04690.paramBAt`,
  `Papers.arxiv_2510_04690.support_nExtremalMeasure_paramBAt_eq`: zero set of $B(\cdot, v_0)$.
* `Papers.arxiv_2510_04690.nevA_ne_zero_of_im_ne_zero`,
  `Papers.arxiv_2510_04690.nevB_ne_zero_of_im_ne_zero`,
  `Papers.arxiv_2510_04690.nevC_ne_zero_of_im_ne_zero`,
  `Papers.arxiv_2510_04690.nevD_ne_zero_of_im_ne_zero`: $Z(F)_{v_0} \subseteq \mathbb{R}$.

## Source correspondence

Corresponds to `besz10.tex` (`arXiv:2510.04690`):
* Section 1 (`besz10.tex:196-217`): $Z(F)_{v_0} \subseteq \mathbb{R}$, `eq:supp`, `eq:N-ext`.
* Section 2 (`besz10.tex:314-317`): `eq:Npar0`.
* Section 3 (`besz10.tex:378-387`): `paramBAt`, `support_nExtremalMeasure_paramBAt_eq`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter
open scoped ENNReal InnerProductSpace LinearPMap Topology

/-! ### Stieltjes Formula at $z = 0$ (`eq:Npar0`, `besz10.tex:314-317`) -/

theorem zero_mem_support_nExtremalMeasure_none (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) :
    (0 : ℝ) ∈ (nExtremalMeasure a b ha hind none).support := by
  rw [support_nExtremalMeasure_eq_zeroSet]
  simp

theorem zero_notMem_support_nExtremalMeasure_some (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (r : ℝ) :
    (0 : ℝ) ∉ (nExtremalMeasure a b ha hind (some r)).support := by
  rw [support_nExtremalMeasure_eq_zeroSet]
  simp

/-- **Stieltjes inversion value at zero** `eq:Npar0` (`besz10.tex:314-317`):
$\int_{\mathbb{R}} x^{-1}\,d\mu_r(x) = r$ for every $r \in \mathbb{R}$. -/
theorem integral_inv_nExtremalMeasure_some (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (r : ℝ) :
    ∫ x : ℝ, x⁻¹ ∂(nExtremalMeasure a b ha hind (some r)) = r := by
  let μ := nExtremalMeasure a b ha hind (some r)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_nExtremalMeasure a b ha hind (some r)
  have h0 : (0 : ℝ) ∉ μ.support := zero_notMem_support_nExtremalMeasure_some a b ha hind r
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp Measure.isOpen_compl_support 0 h0
  have hδ_bound : ∀ x ∈ μ.support, δ ≤ |x| := fun x hx ↦ by
    by_contra hlt
    exact hδ_sub (by simpa [Metric.mem_ball, dist_zero_right] using not_le.mp hlt) hx
  let z : ℕ → ℂ := fun n ↦ Complex.I / (((n : ℝ) + 1 : ℝ) : ℂ)
  have hz_im : ∀ n : ℕ, (z n).im ≠ 0 := fun n ↦ by
    have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [z, Complex.div_ofReal_im, Complex.I_im, one_div]
    exact inv_ne_zero hden
  have hz_tend : Tendsto z atTop (𝓝 (0 : ℂ)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hnorm : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1) : ℂ) * Complex.I) atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hdiv).mul_const Complex.I
    refine hnorm.congr fun n ↦ ?_
    simp only [z, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  let F : ℕ → ℝ → ℂ := fun n x ↦ ((x : ℂ) - z n)⁻¹
  let F₀ : ℝ → ℂ := fun x ↦ ((x : ℂ))⁻¹
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦
    ((Complex.continuous_ofReal.sub continuous_const).inv₀ fun x h ↦
      hz_im n (by have h' : (x : ℂ) = z n := sub_eq_zero.mp h; rw [← h']; simp))
      |>.measurable.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ δ⁻¹ := fun n ↦ by
    filter_upwards [Measure.support_mem_ae] with x hx
    rw [norm_inv]
    refine inv_anti₀ hδ_pos ?_
    have hzr : (z n).re = 0 := by
      simp only [z, Complex.div_ofReal_re, Complex.I_re, zero_div]
    have hre : ((x : ℂ) - z n).re = x := by simp [hzr]
    calc δ ≤ |x| := hδ_bound x hx
      _ = |((x : ℂ) - z n).re| := by rw [hre]
      _ ≤ ‖(x : ℂ) - z n‖ := Complex.abs_re_le_norm _
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 (F₀ x)) := by
    filter_upwards [Measure.support_mem_ae] with x hx
    have hx0 : (x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ_pos.trans_le (hδ_bound x hx)))
    have hsub : Tendsto (fun n : ℕ ↦ (x : ℂ) - z n) atTop (𝓝 (x : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (x : ℂ))).sub hz_tend
    exact hsub.inv₀ hx0
  have hDCT : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, F n x ∂μ) atTop (𝓝 (∫ x : ℝ, F₀ x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ δ⁻¹) hF_meas (integrable_const _)
      hF_bound hF_lim
  have hRHS_val : ∀ n : ℕ, ∫ x : ℝ, F n x ∂μ =
      -((nevA1 a b ha hind (z n) + (r : ℂ) * nevC1 a b ha hind (z n)) /
        (nevB1 a b ha hind (z n) + (r : ℂ) * nevD1 a b ha hind (z n))) := fun n ↦
    integral_inv_sub_nExtremalMeasure a b ha hind (some r) (hz_im n)
  have hRHS_lim : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, F n x ∂μ) atTop (𝓝 (r : ℂ)) := by
    simp_rw [hRHS_val]
    have hnum_at : ContinuousAt
        (fun w : ℂ ↦ nevA1 a b ha hind w + (r : ℂ) * nevC1 a b ha hind w) 0 :=
      ((differentiable_nevA1 a b ha hind).continuous.add
        ((differentiable_nevC1 a b ha hind).continuous.const_mul (r : ℂ))).continuousAt
    have hden_at : ContinuousAt
        (fun w : ℂ ↦ nevB1 a b ha hind w + (r : ℂ) * nevD1 a b ha hind w) 0 :=
      ((differentiable_nevB1 a b ha hind).continuous.add
        ((differentiable_nevD1 a b ha hind).continuous.const_mul (r : ℂ))).continuousAt
    have hcomp : ContinuousAt (fun w : ℂ ↦
        -((nevA1 a b ha hind w + (r : ℂ) * nevC1 a b ha hind w) /
          (nevB1 a b ha hind w + (r : ℂ) * nevD1 a b ha hind w))) 0 :=
      (hnum_at.div hden_at (by simp)).neg
    have hval0 : -((nevA1 a b ha hind 0 + (r : ℂ) * nevC1 a b ha hind 0) /
        (nevB1 a b ha hind 0 + (r : ℂ) * nevD1 a b ha hind 0)) = (r : ℂ) := by
      simp [div_neg]
    have hlim0 : Tendsto (fun w ↦
        -((nevA1 a b ha hind w + (r : ℂ) * nevC1 a b ha hind w) /
          (nevB1 a b ha hind w + (r : ℂ) * nevD1 a b ha hind w))) (𝓝 0) (𝓝 (r : ℂ)) :=
      hcomp.tendsto.mono_right (le_of_eq (congrArg 𝓝 hval0))
    exact hlim0.comp hz_tend
  have hC_eq : ∫ x : ℝ, F₀ x ∂μ = (r : ℂ) := tendsto_nhds_unique hDCT hRHS_lim
  have hint_real : Integrable (fun x : ℝ ↦ x⁻¹) μ := by
    refine Integrable.mono' (integrable_const δ⁻¹) measurable_inv.aestronglyMeasurable ?_
    filter_upwards [Measure.support_mem_ae] with x hx
    rw [Real.norm_eq_abs, abs_inv]
    exact inv_anti₀ hδ_pos (hδ_bound x hx)
  have hF₀_eq : F₀ = fun x : ℝ ↦ Complex.ofRealCLM (x⁻¹) := by
    ext x
    simp [F₀, Complex.ofReal_inv]
  rw [hF₀_eq, Complex.ofRealCLM.integral_comp_comm hint_real] at hC_eq
  exact Complex.ofReal_injective hC_eq

/-! ### The N-Extremal Measure $\mu[v_0]$ (`eq:supp`, `eq:N-ext`) -/

/-- The unique N-extremal measure $\mu[v_0] = \mu_t$ ($t = -B(v_0)/D(v_0)$) containing $v_0$
in its support (`eq:N-ext`, `besz10.tex:202-217`). -/
def muAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) : Measure ℝ :=
  nExtremalMeasure a b ha hind (paramAt a b ha hind v₀)

lemma muAt_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) :
    muAt a b ha hind v₀ = nExtremalMeasure a b ha hind (paramAt a b ha hind v₀) := by rfl

theorem muAt_mem_momentSet (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) : muAt a b ha hind v₀ ∈ momentSet a b :=
  nExtremalMeasure_mem_momentSet a b ha hind _

theorem isProbabilityMeasure_muAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) : IsProbabilityMeasure (muAt a b ha hind v₀) :=
  isProbabilityMeasure_nExtremalMeasure a b ha hind _

theorem mem_support_muAt_self (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) : v₀ ∈ (muAt a b ha hind v₀).support :=
  (mem_support_nExtremalMeasure_iff_eq_paramAt a b ha hind _ v₀).mpr rfl

/-- Exact support of $\mu[v_0]$ (`eq:supp`, `besz10.tex:205`):
$\mathrm{supp}(\mu[v_0]) = \{u \in \mathbb{R} \mid D(u, v_0) = 0\}$. -/
theorem support_muAt_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) :
    (muAt a b ha hind v₀).support = {u : ℝ | nevD a b ha hind (u : ℂ) (v₀ : ℂ) = 0} := by
  rw [muAt_def, support_nExtremalMeasure_eq_zeroSet]
  ext u
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, nevD_eq_nevB1_mul_nevD1_sub]
  by_cases hD : nevD1 a b ha hind (v₀ : ℂ) = 0
  · rw [paramAt_of_nevD1_eq_zero hD, extCharFn_none, hD, mul_zero, zero_sub, neg_eq_zero]
    have hB : nevB1 a b ha hind (v₀ : ℂ) ≠ 0 := by
      intro hB0
      have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (v₀ : ℂ)
      rw [hD, hB0, mul_zero, zero_mul, sub_zero] at hdet
      exact zero_ne_one hdet
    exact ⟨fun h ↦ by rw [h, zero_mul], fun h ↦ (mul_eq_zero.mp h).resolve_right hB⟩
  · rw [paramAt_of_nevD1_ne_zero hD, extCharFn_some]
    have hB_im : (nevB1 a b ha hind (v₀ : ℂ)).im = 0 := nevB1_real_im a b ha hind v₀
    have hD_im : (nevD1 a b ha hind (v₀ : ℂ)).im = 0 := nevD1_real_im a b ha hind v₀
    have hdiv_im : (nevB1 a b ha hind (v₀ : ℂ) / nevD1 a b ha hind (v₀ : ℂ)).im = 0 := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re, hB_im, hD_im]
      ring
    have hreal : ((-((nevB1 a b ha hind (v₀ : ℂ) / nevD1 a b ha hind (v₀ : ℂ)).re) : ℝ) : ℂ) =
        -(nevB1 a b ha hind (v₀ : ℂ) / nevD1 a b ha hind (v₀ : ℂ)) := by
      rw [Complex.ofReal_neg]
      exact congrArg Neg.neg (Complex.ext rfl hdiv_im.symm)
    have hfac : nevB1 a b ha hind (u : ℂ) * nevD1 a b ha hind (v₀ : ℂ) -
        nevD1 a b ha hind (u : ℂ) * nevB1 a b ha hind (v₀ : ℂ) =
        (nevB1 a b ha hind (u : ℂ) +
          (-((nevB1 a b ha hind (v₀ : ℂ) / nevD1 a b ha hind (v₀ : ℂ)).re) : ℝ) *
            nevD1 a b ha hind (u : ℂ)) *
          nevD1 a b ha hind (v₀ : ℂ) := by
      rw [hreal]; field_simp [hD]; ring
    rw [hfac]
    exact ⟨fun h ↦ by rw [h, zero_mul], fun h ↦ (mul_eq_zero.mp h).resolve_right hD⟩

theorem muAt_singleton (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) {u : ℝ} (hu : u ∈ (muAt a b ha hind v₀).support) :
    muAt a b ha hind v₀ {u} = ENNReal.ofReal ((‖vecP a b ha hind (u : ℂ)‖ ^ 2)⁻¹) :=
  nExtremalMeasure_singleton a b ha hind (paramAt a b ha hind v₀) hu

theorem muAt_real_singleton (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v₀ : ℝ) {u : ℝ} (hu : u ∈ (muAt a b ha hind v₀).support) :
    (muAt a b ha hind v₀).real {u} = (‖vecP a b ha hind (u : ℂ)‖ ^ 2)⁻¹ :=
  nExtremalMeasure_real_singleton a b ha hind (paramAt a b ha hind v₀) hu

/-- Unique N-extremal parameter `t₀` such that $\mathrm{supp}(\mu_{t_0}) =
\{u \in \mathbb{R} \mid B(u, v_0) = 0\}$ (`besz10.tex:378-387`). -/
def paramBAt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (v₀ : ℝ) :
    Option ℝ :=
  if nevC1 a b ha hind (v₀ : ℂ) = 0 then none
  else some (-((nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).re))

theorem paramBAt_of_nevC1_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n} {hind : IsIndeterminate a b}
    {v₀ : ℝ} (hC : nevC1 a b ha hind (v₀ : ℂ) = 0) :
    paramBAt a b ha hind v₀ = none := by
  simp [paramBAt, hC]

theorem paramBAt_of_nevC1_ne_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n} {hind : IsIndeterminate a b}
    {v₀ : ℝ} (hC : nevC1 a b ha hind (v₀ : ℂ) ≠ 0) :
    paramBAt a b ha hind v₀ =
      some (-((nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).re)) := by
  simp [paramBAt, hC]

/-- Support characterization $\{u \in \mathbb{R} \mid B(u, v_0) = 0\} =
\mathrm{supp}(\mu_{t_0})$ (`besz10.tex:378-387`). -/
theorem support_nExtremalMeasure_paramBAt_eq (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    (nExtremalMeasure a b ha hind (paramBAt a b ha hind v₀)).support =
      {u : ℝ | nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0} := by
  rw [support_nExtremalMeasure_eq_zeroSet]
  ext u
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, nevB_eq_nevB1_mul_nevC1_sub]
  by_cases hC : nevC1 a b ha hind (v₀ : ℂ) = 0
  · rw [paramBAt_of_nevC1_eq_zero hC, extCharFn_none, hC, mul_zero, zero_sub, neg_eq_zero]
    have hA : nevA1 a b ha hind (v₀ : ℂ) ≠ 0 := by
      intro hA0
      have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (v₀ : ℂ)
      rw [hC, hA0, zero_mul, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    exact ⟨fun h ↦ by rw [h, zero_mul], fun h ↦ (mul_eq_zero.mp h).resolve_right hA⟩
  · rw [paramBAt_of_nevC1_ne_zero hC, extCharFn_some]
    have hA_im : (nevA1 a b ha hind (v₀ : ℂ)).im = 0 := nevA1_real_im a b ha hind v₀
    have hC_im : (nevC1 a b ha hind (v₀ : ℂ)).im = 0 := nevC1_real_im a b ha hind v₀
    have hdiv_im : (nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).im = 0 := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re, hA_im, hC_im]
      ring
    have hreal : ((-((nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).re) : ℝ) : ℂ) =
        -(nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)) := by
      rw [Complex.ofReal_neg]
      exact congrArg Neg.neg (Complex.ext rfl hdiv_im.symm)
    have hfac : nevB1 a b ha hind (u : ℂ) * nevC1 a b ha hind (v₀ : ℂ) -
        nevD1 a b ha hind (u : ℂ) * nevA1 a b ha hind (v₀ : ℂ) =
        (nevB1 a b ha hind (u : ℂ) +
          (-((nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).re) : ℝ) *
            nevD1 a b ha hind (u : ℂ)) *
          nevC1 a b ha hind (v₀ : ℂ) := by
      rw [hreal]; field_simp [hC]; ring
    rw [hfac]
    exact ⟨fun h ↦ by rw [h, zero_mul], fun h ↦ (mul_eq_zero.mp h).resolve_right hC⟩

/-! ### Complex Zero Localization and Zero-Set Structure for `nevA`–`nevD` -/

theorem nevD_ne_zero_of_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) {u : ℂ} (hu : u.im ≠ 0) :
    nevD a b ha hind u (v₀ : ℂ) ≠ 0 := by
  rw [nevD_eq_nevB1_mul_nevD1_sub]
  by_cases hD : nevD1 a b ha hind (v₀ : ℂ) = 0
  · rw [hD, mul_zero, zero_sub, neg_ne_zero]
    have hB : nevB1 a b ha hind (v₀ : ℂ) ≠ 0 := by
      intro h0
      have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (v₀ : ℂ)
      rw [hD, h0, mul_zero, zero_mul, sub_zero] at hdet
      exact zero_ne_one hdet
    exact mul_ne_zero (nevD1_ne_zero_of_im_ne_zero a b ha hind hu) hB
  · have hB_im : (nevB1 a b ha hind (v₀ : ℂ)).im = 0 := nevB1_real_im a b ha hind v₀
    have hD_im : (nevD1 a b ha hind (v₀ : ℂ)).im = 0 := nevD1_real_im a b ha hind v₀
    have hdiv_im : (nevB1 a b ha hind (v₀ : ℂ) / nevD1 a b ha hind (v₀ : ℂ)).im = 0 := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re, hB_im, hD_im]
      ring
    let r : ℝ := -((nevB1 a b ha hind (v₀ : ℂ) / nevD1 a b ha hind (v₀ : ℂ)).re)
    have hreal : (r : ℂ) = -(nevB1 a b ha hind (v₀ : ℂ) / nevD1 a b ha hind (v₀ : ℂ)) := by
      dsimp only [r]; rw [Complex.ofReal_neg]
      exact congrArg Neg.neg (Complex.ext rfl hdiv_im.symm)
    have hfac : nevB1 a b ha hind u * nevD1 a b ha hind (v₀ : ℂ) -
        nevD1 a b ha hind u * nevB1 a b ha hind (v₀ : ℂ) =
        (nevB1 a b ha hind u + (r : ℂ) * nevD1 a b ha hind u) * nevD1 a b ha hind (v₀ : ℂ) := by
      rw [hreal]; field_simp [hD]; ring
    rw [hfac]
    exact mul_ne_zero (nevB1_add_mul_nevD1_ne_zero_of_im_ne_zero a b ha hind r hu) hD

theorem nevB_ne_zero_of_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) {u : ℂ} (hu : u.im ≠ 0) :
    nevB a b ha hind u (v₀ : ℂ) ≠ 0 := by
  rw [nevB_eq_nevB1_mul_nevC1_sub]
  by_cases hC : nevC1 a b ha hind (v₀ : ℂ) = 0
  · rw [hC, mul_zero, zero_sub, neg_ne_zero]
    have hA : nevA1 a b ha hind (v₀ : ℂ) ≠ 0 := by
      intro h0
      have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (v₀ : ℂ)
      rw [hC, h0, zero_mul, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    exact mul_ne_zero (nevD1_ne_zero_of_im_ne_zero a b ha hind hu) hA
  · have hA_im : (nevA1 a b ha hind (v₀ : ℂ)).im = 0 := nevA1_real_im a b ha hind v₀
    have hC_im : (nevC1 a b ha hind (v₀ : ℂ)).im = 0 := nevC1_real_im a b ha hind v₀
    have hdiv_im : (nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).im = 0 := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re, hA_im, hC_im]
      ring
    let r : ℝ := -((nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).re)
    have hreal : (r : ℂ) = -(nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)) := by
      dsimp only [r]; rw [Complex.ofReal_neg]
      exact congrArg Neg.neg (Complex.ext rfl hdiv_im.symm)
    have hfac : nevB1 a b ha hind u * nevC1 a b ha hind (v₀ : ℂ) -
        nevD1 a b ha hind u * nevA1 a b ha hind (v₀ : ℂ) =
        (nevB1 a b ha hind u + (r : ℂ) * nevD1 a b ha hind u) * nevC1 a b ha hind (v₀ : ℂ) := by
      rw [hreal]; field_simp [hC]; ring
    rw [hfac]
    exact mul_ne_zero (nevB1_add_mul_nevD1_ne_zero_of_im_ne_zero a b ha hind r hu) hC

private lemma integral_inv_sub_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂(nExtremalMeasure a b ha hind t)).im ≠ 0 := by
  let μ := nExtremalMeasure a b ha hind t
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_nExtremalMeasure a b ha hind t
  let f : ℝ → ℂ := fun x ↦ ((x : ℂ) - z)⁻¹
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ fun x h ↦
      hz (by simpa [sub_eq_zero] using congrArg Complex.im h.symm)
  have hf_bound : ∀ x : ℝ, ‖f x‖ ≤ |z.im|⁻¹ := fun x ↦ by
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.mpr hz) (by simpa using Complex.abs_im_le_norm ((x : ℂ) - z))
  have hf_int : Integrable f μ :=
    Integrable.mono' (integrable_const |z.im|⁻¹) hf_cont.measurable.aestronglyMeasurable
      (ae_of_all μ fun x ↦ hf_bound x)
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hf_int]
  have him_eq : ∀ x : ℝ, (Complex.imCLM (f x)) = z.im / Complex.normSq ((x : ℂ) - z) := fun x ↦ by
    change (f x).im = _
    simp only [f, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
  have hnorm_pos : ∀ x : ℝ, 0 < Complex.normSq ((x : ℂ) - z) := fun x ↦
    Complex.normSq_pos.mpr fun h ↦ hz (by simpa [sub_eq_zero] using congrArg Complex.im h.symm)
  have hint_im : Integrable (fun x : ℝ ↦ Complex.imCLM (f x)) μ :=
    Complex.imCLM.integrable_comp hf_int
  intro hint0
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hpos : ∀ x : ℝ, 0 < -Complex.imCLM (f x) := fun x ↦ by
      rw [him_eq x, ← neg_div]
      exact div_pos (neg_pos.mpr hlt) (hnorm_pos x)
    have h0' : ∫ x : ℝ, (-Complex.imCLM (f x)) ∂μ = 0 := by
      rw [integral_neg, hint0, neg_zero]
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ (hpos x).le) hint_im.neg).mp h0'
    have hnull : μ Set.univ = 0 := by
      have hset : {x : ℝ | -Complex.imCLM (f x) ≠ 0} = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun x ↦ (hpos x).ne'
      rw [← hset]
      exact ae_iff.mp hae
    exact one_ne_zero (measure_univ (μ := μ) ▸ hnull)
  · have hpos : ∀ x : ℝ, 0 < Complex.imCLM (f x) := fun x ↦ by
      rw [him_eq x]
      exact div_pos hgt (hnorm_pos x)
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ (hpos x).le) hint_im).mp hint0
    have hnull : μ Set.univ = 0 := by
      have hset : {x : ℝ | Complex.imCLM (f x) ≠ 0} = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun x ↦ (hpos x).ne'
      rw [← hset]
      exact ae_iff.mp hae
    exact one_ne_zero (measure_univ (μ := μ) ▸ hnull)

theorem nevC1_ne_zero_of_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {z : ℂ} (hz : z.im ≠ 0) :
    nevC1 a b ha hind z ≠ 0 := by
  intro h0
  have him := integral_inv_sub_im_ne_zero a b ha hind none hz
  have hval := integral_inv_sub_nExtremalMeasure a b ha hind none hz
  rw [hval] at him
  simp [h0] at him

theorem nevA1_add_mul_nevC1_ne_zero_of_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (r : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    nevA1 a b ha hind z + (r : ℂ) * nevC1 a b ha hind z ≠ 0 := by
  intro h0
  have him := integral_inv_sub_im_ne_zero a b ha hind (some r) hz
  have hval := integral_inv_sub_nExtremalMeasure a b ha hind (some r) hz
  rw [hval] at him
  simp [h0] at him

theorem nevA_ne_zero_of_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) {u : ℂ} (hu : u.im ≠ 0) :
    nevA a b ha hind u (v₀ : ℂ) ≠ 0 := by
  rw [nevA_eq_nevA1_mul_nevC1_sub]
  by_cases hC : nevC1 a b ha hind (v₀ : ℂ) = 0
  · rw [hC, mul_zero, zero_sub, neg_ne_zero]
    have hA : nevA1 a b ha hind (v₀ : ℂ) ≠ 0 := by
      intro h0
      have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (v₀ : ℂ)
      rw [hC, h0, zero_mul, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    exact mul_ne_zero (nevC1_ne_zero_of_im_ne_zero a b ha hind hu) hA
  · have hA_im : (nevA1 a b ha hind (v₀ : ℂ)).im = 0 := nevA1_real_im a b ha hind v₀
    have hC_im : (nevC1 a b ha hind (v₀ : ℂ)).im = 0 := nevC1_real_im a b ha hind v₀
    have hdiv_im : (nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).im = 0 := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re, hA_im, hC_im]
      ring
    let r : ℝ := -((nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)).re)
    have hreal : (r : ℂ) = -(nevA1 a b ha hind (v₀ : ℂ) / nevC1 a b ha hind (v₀ : ℂ)) := by
      dsimp only [r]; rw [Complex.ofReal_neg]
      exact congrArg Neg.neg (Complex.ext rfl hdiv_im.symm)
    have hfac : nevA1 a b ha hind u * nevC1 a b ha hind (v₀ : ℂ) -
        nevC1 a b ha hind u * nevA1 a b ha hind (v₀ : ℂ) =
        (nevA1 a b ha hind u + (r : ℂ) * nevC1 a b ha hind u) * nevC1 a b ha hind (v₀ : ℂ) := by
      rw [hreal]; field_simp [hC]; ring
    rw [hfac]
    exact mul_ne_zero (nevA1_add_mul_nevC1_ne_zero_of_im_ne_zero a b ha hind r hu) hC

theorem nevC_ne_zero_of_im_ne_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) {u : ℂ} (hu : u.im ≠ 0) :
    nevC a b ha hind u (v₀ : ℂ) ≠ 0 := by
  rw [nevC_eq_nevA1_mul_nevD1_sub]
  by_cases hD : nevD1 a b ha hind (v₀ : ℂ) = 0
  · rw [hD, mul_zero, zero_sub, neg_ne_zero]
    have hB : nevB1 a b ha hind (v₀ : ℂ) ≠ 0 := by
      intro h0
      have hdet := nevA1_mul_nevD1_sub_nevB1_mul_nevC1 a b ha hind (v₀ : ℂ)
      rw [hD, h0, mul_zero, zero_mul, sub_zero] at hdet
      exact zero_ne_one hdet
    exact mul_ne_zero (nevC1_ne_zero_of_im_ne_zero a b ha hind hu) hB
  · have hB_im : (nevB1 a b ha hind (v₀ : ℂ)).im = 0 := nevB1_real_im a b ha hind v₀
    have hD_im : (nevD1 a b ha hind (v₀ : ℂ)).im = 0 := nevD1_real_im a b ha hind v₀
    have hdiv_im : (nevB1 a b ha hind (v₀ : ℂ) / nevD1 a b ha hind (v₀ : ℂ)).im = 0 := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re, hB_im, hD_im]
      ring
    let r : ℝ := -((nevB1 a b ha hind (v₀ : ℂ) / nevD1 a b ha hind (v₀ : ℂ)).re)
    have hreal : (r : ℂ) = -(nevB1 a b ha hind (v₀ : ℂ) / nevD1 a b ha hind (v₀ : ℂ)) := by
      dsimp only [r]; rw [Complex.ofReal_neg]
      exact congrArg Neg.neg (Complex.ext rfl hdiv_im.symm)
    have hfac : nevA1 a b ha hind u * nevD1 a b ha hind (v₀ : ℂ) -
        nevC1 a b ha hind u * nevB1 a b ha hind (v₀ : ℂ) =
        (nevA1 a b ha hind u + (r : ℂ) * nevC1 a b ha hind u) * nevD1 a b ha hind (v₀ : ℂ) := by
      rw [hreal]; field_simp [hD]; ring
    rw [hfac]
    exact mul_ne_zero (nevA1_add_mul_nevC1_ne_zero_of_im_ne_zero a b ha hind r hu) hD

theorem nevA_eq_zero_im_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {v₀ : ℝ} {u : ℂ}
    (hu : nevA a b ha hind u (v₀ : ℂ) = 0) : u.im = 0 := by
  by_contra him; exact nevA_ne_zero_of_im_ne_zero a b ha hind v₀ him hu

theorem nevB_eq_zero_im_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {v₀ : ℝ} {u : ℂ}
    (hu : nevB a b ha hind u (v₀ : ℂ) = 0) : u.im = 0 := by
  by_contra him; exact nevB_ne_zero_of_im_ne_zero a b ha hind v₀ him hu

theorem nevC_eq_zero_im_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {v₀ : ℝ} {u : ℂ}
    (hu : nevC a b ha hind u (v₀ : ℂ) = 0) : u.im = 0 := by
  by_contra him; exact nevC_ne_zero_of_im_ne_zero a b ha hind v₀ him hu

theorem nevD_eq_zero_im_eq_zero {a b : ℕ → ℝ} {ha : ∀ n, 0 < a n}
    {hind : IsIndeterminate a b} {v₀ : ℝ} {u : ℂ}
    (hu : nevD a b ha hind u (v₀ : ℂ) = 0) : u.im = 0 := by
  by_contra him; exact nevD_ne_zero_of_im_ne_zero a b ha hind v₀ him hu

theorem countable_real_zeros_nevA (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    {u : ℝ | nevA a b ha hind (u : ℂ) (v₀ : ℂ) = 0}.Countable :=
  countable_realZeroSet_of_analyticOnNhd (analyticOnNhd_nevA_fst a b ha hind (v₀ : ℂ))
    (nevA_ne_zero_of_im_ne_zero a b ha hind v₀ (by simp : Complex.I.im ≠ 0))

theorem countable_real_zeros_nevB (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    {u : ℝ | nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0}.Countable :=
  countable_realZeroSet_of_analyticOnNhd (analyticOnNhd_nevB_fst a b ha hind (v₀ : ℂ))
    (nevB_ne_zero_of_im_ne_zero a b ha hind v₀ (by simp : Complex.I.im ≠ 0))

theorem countable_real_zeros_nevC (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    {u : ℝ | nevC a b ha hind (u : ℂ) (v₀ : ℂ) = 0}.Countable :=
  countable_realZeroSet_of_analyticOnNhd (analyticOnNhd_nevC_fst a b ha hind (v₀ : ℂ))
    (nevC_ne_zero_of_im_ne_zero a b ha hind v₀ (by simp : Complex.I.im ≠ 0))

theorem countable_real_zeros_nevD (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    {u : ℝ | nevD a b ha hind (u : ℂ) (v₀ : ℂ) = 0}.Countable :=
  countable_realZeroSet_of_analyticOnNhd (analyticOnNhd_nevD_fst a b ha hind (v₀ : ℂ))
    (nevD_ne_zero_of_im_ne_zero a b ha hind v₀ (by simp : Complex.I.im ≠ 0))

theorem infinite_real_zeros_nevD (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    {u : ℝ | nevD a b ha hind (u : ℂ) (v₀ : ℂ) = 0}.Infinite := by
  rw [← support_muAt_eq a b ha hind v₀]
  exact infinite_support_nExtremalMeasure a b ha hind _

theorem infinite_real_zeros_nevB (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (v₀ : ℝ) :
    {u : ℝ | nevB a b ha hind (u : ℂ) (v₀ : ℂ) = 0}.Infinite := by
  rw [← support_nExtremalMeasure_paramBAt_eq a b ha hind v₀]
  exact infinite_support_nExtremalMeasure a b ha hind _

end Papers.arxiv_2510_04690

end
