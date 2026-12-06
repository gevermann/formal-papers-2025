module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The modified odd Burr XII-G family of distributions: Properties and Applications",
   arXiv:2510.17567 (v1), https://arxiv.org/abs/2510.17567. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17567.Family

/-!
# Quantile Function, Bowley Skewness, and Moors Kurtosis of the MOBXII-G Family

This module formalizes Section 3.2 ("Quantile function", lines 237–270 of `artigo_MOBXII-G.tex`)
of Ferreira and Cordeiro (`arXiv:2510.17567v1`):

* `mobxiiLinkQuantile`: the closed-form MOBXII link quantile function
  $q_{\text{MOBXII}}(\tau, \lambda, u) = -\frac{1}{2} - w + \frac{1}{2}\sqrt{(1 + 2w)^2 + 8}$
  with $w = [(1 - u)^{-1/\lambda} - 1]^{-1/\tau}$;
* `mobxiiQuantile`: the MOBXII-G quantile function
  $Q_X(u) = Q_G(q_{\text{MOBXII}}(\tau, \lambda, u))$;
* `mobxiiLinkQuantile_mem_Ioo`, `mobxiiLink_mobxiiLinkQuantile`,
  `mobxiiOuterLink_mobxiiLinkQuantile`, `mobxiiLinkQuantile_mobxiiOuterLink`: range bounds,
  link evaluation, and two-sided inverse identities on $(0, 1)$;
* `genInvCdf_mobxiiCdf`, `mobxiiCdf_mobxiiQuantile_of_continuous`,
  `mobxiiQuantile_mobxiiCdf_of_strictMono`: exact generalized inverse composition theorem
  $\mathrm{genInvCdf}(F_{\text{MOBXII-G}}) = Q_G \circ q_{\text{MOBXII}}(\tau, \lambda, \cdot)$
  and right/left inverse identities under continuity and strict monotonicity of $G$;
* `bowleySkewness`, `moorsKurtosis`: percentile-based Bowley skewness $\mathcal{B}$ and Moors
  kurtosis $\mathcal{M}$, together with boundedness $|\mathcal{B}| \le 1$, nonnegativity
  $\mathcal{M} \ge 0$, and positive-affine invariance.

## Main declarations

* `mobxiiLinkQuantile`, `mobxiiQuantile`: closed-form link and family quantile functions.
* `mobxiiLinkQuantile_mem_Ioo`, `mobxiiLink_mobxiiLinkQuantile`,
  `mobxiiLink_mobxiiLinkQuantile_inv`: open-unit-interval range and modified odd link
  evaluation of `mobxiiLinkQuantile`.
* `mobxiiOuterLink_mobxiiLinkQuantile`, `mobxiiLinkQuantile_mobxiiOuterLink`: two-sided inverse
  relations between `mobxiiOuterLink` and `mobxiiLinkQuantile` on $(0, 1)$.
* `genInvCdf_mobxiiCdf`: composition formula for `ProbabilityTheory.genInvCdf` applied to
  `mobxiiCdf`.
* `bowleySkewness`, `moorsKurtosis`: Bowley skewness and Moors kurtosis functionals with bounds
  and positive-affine invariance.

## Source correspondence

* Section 3.2, Equation 13 (lines 238–243) in
  `artigo_MOBXII-G.tex`: `mobxiiLinkQuantile`, `mobxiiQuantile`,
  `mobxiiOuterLink_mobxiiLinkQuantile`, `mobxiiLinkQuantile_mobxiiOuterLink`,
  `genInvCdf_mobxiiCdf`.
* Section 3.2 (unlabelled displays for $\mathcal{B}$ and $\mathcal{M}$, lines 244–250) in
  `artigo_MOBXII-G.tex`: `bowleySkewness`, `moorsKurtosis`,
  `abs_bowleySkewness_le_one`, `moorsKurtosis_nonneg`, `bowleySkewness_affine`,
  `moorsKurtosis_affine`.

-/

public section

open ProbabilityTheory Set

namespace Papers.arxiv_2510_17567

/-! ### Closed-form MOBXII link quantile and MOBXII-G quantile function -/

/-- Closed-form MOBXII link quantile function $q_{\text{MOBXII}}(\tau, \lambda, u)$:
$$q_{\text{MOBXII}}(\tau, \lambda, u) = -\frac{1}{2} - w + \frac{1}{2}\sqrt{(1 + 2w)^2 + 8}, \quad
w = \left[(1 - u)^{-1/\lambda} - 1\right]^{-1/\tau}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiLinkQuantile (τ lam u : ℝ) : ℝ :=
  let w := ((1 - u) ^ (-1 / lam) - 1) ^ (-1 / τ);
  -(1 / 2) - w + (1 / 2) * Real.sqrt ((1 + 2 * w) ^ 2 + 8)

/-- Unfolding lemma for `mobxiiLinkQuantile`. -/
theorem mobxiiLinkQuantile_def (τ lam u : ℝ) :
    mobxiiLinkQuantile τ lam u =
      -(1 / 2) - ((1 - u) ^ (-1 / lam) - 1) ^ (-1 / τ) +
        (1 / 2) * Real.sqrt ((1 + 2 * ((1 - u) ^ (-1 / lam) - 1) ^ (-1 / τ)) ^ 2 + 8) := by
  rw [mobxiiLinkQuantile]

/-- MOBXII-G quantile function: for baseline quantile function $Q_G : \mathbb{R} \to \mathbb{R}$
and parameters $\tau, \lambda > 0$,
$Q_X(u) = Q_G(q_{\text{MOBXII}}(\tau, \lambda, u))$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiQuantile (QG : ℝ → ℝ) (τ lam u : ℝ) : ℝ :=
  QG (mobxiiLinkQuantile τ lam u)

/-- Pointwise evaluation of `mobxiiQuantile`. -/
@[simp]
theorem mobxiiQuantile_apply (QG : ℝ → ℝ) (τ lam u : ℝ) :
    mobxiiQuantile QG τ lam u = QG (mobxiiLinkQuantile τ lam u) := by
  rw [mobxiiQuantile]

/-! ### Quadratic root inversion of $W(p) = w^{-1}$ and two-sided inverse properties -/

/-- For $w > 0$, the quadratic root $-\frac{1}{2} - w + \frac{1}{2}\sqrt{(1 + 2w)^2 + 8}$ is
strictly positive. -/
private lemma linkQuadRoot_pos {w : ℝ} (hw : 0 < w) :
    0 < -(1 / 2) - w + (1 / 2) * Real.sqrt ((1 + 2 * w) ^ 2 + 8) := by
  have hs_nonneg : 0 ≤ Real.sqrt ((1 + 2 * w) ^ 2 + 8) := Real.sqrt_nonneg _
  have hs_sq : Real.sqrt ((1 + 2 * w) ^ 2 + 8) ^ 2 = (1 + 2 * w) ^ 2 + 8 :=
    Real.sq_sqrt (by positivity)
  have hs_gt : 1 + 2 * w < Real.sqrt ((1 + 2 * w) ^ 2 + 8) := by
    by_contra! hle
    have hpow : Real.sqrt ((1 + 2 * w) ^ 2 + 8) ^ 2 ≤ (1 + 2 * w) ^ 2 :=
      pow_le_pow_left₀ hs_nonneg hle 2
    linarith
  linarith

/-- For $w > 0$, the quadratic root $-\frac{1}{2} - w + \frac{1}{2}\sqrt{(1 + 2w)^2 + 8}$ is
strictly less than $1$. -/
private lemma linkQuadRoot_lt_one {w : ℝ} (hw : 0 < w) :
    -(1 / 2) - w + (1 / 2) * Real.sqrt ((1 + 2 * w) ^ 2 + 8) < 1 := by
  have hs_sq : Real.sqrt ((1 + 2 * w) ^ 2 + 8) ^ 2 = (1 + 2 * w) ^ 2 + 8 :=
    Real.sq_sqrt (by positivity)
  have hs_lt : Real.sqrt ((1 + 2 * w) ^ 2 + 8) < 3 + 2 * w := by
    by_contra! hle
    have hpow : (3 + 2 * w) ^ 2 ≤ Real.sqrt ((1 + 2 * w) ^ 2 + 8) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hle 2
    nlinarith
  linarith

/-- Evaluating `mobxiiLink` at $-\frac{1}{2} - w + \frac{1}{2}\sqrt{(1 + 2w)^2 + 8}$ yields
$w^{-1}$ whenever $w > 0$. -/
private lemma mobxiiLink_linkQuadRoot {w : ℝ} (hw : 0 < w) :
    mobxiiLink (-(1 / 2) - w + (1 / 2) * Real.sqrt ((1 + 2 * w) ^ 2 + 8)) = w⁻¹ := by
  set p := -(1 / 2) - w + (1 / 2) * Real.sqrt ((1 + 2 * w) ^ 2 + 8)
  have hp₀ : 0 < p := linkQuadRoot_pos hw
  have hp₁ : p < 1 := linkQuadRoot_lt_one hw
  have hden : 0 < 2 - p * (1 + p) := two_sub_mul_one_add_pos (by linarith) hp₁
  have hs_sq : Real.sqrt ((1 + 2 * w) ^ 2 + 8) ^ 2 = (1 + 2 * w) ^ 2 + 8 :=
    Real.sq_sqrt (by positivity)
  have hp_eq : 2 * p + 2 * w + 1 = Real.sqrt ((1 + 2 * w) ^ 2 + 8) := by
    dsimp only [p]
    ring
  have hquad : (2 * p + 2 * w + 1) ^ 2 = (1 + 2 * w) ^ 2 + 8 := by
    rw [hp_eq, hs_sq]
  have hpw : 2 * p * w = 2 - p * (1 + p) := by
    have hdiff : 4 * (2 * p * w - (2 - p * (1 + p))) =
        (2 * p + 2 * w + 1) ^ 2 - ((1 + 2 * w) ^ 2 + 8) := by
      ring
    linarith
  rw [mobxiiLink_def, div_eq_iff hden.ne', eq_inv_mul_iff_mul_eq₀ hw.ne']
  linarith

/-- Evaluating $-\frac{1}{2} - w + \frac{1}{2}\sqrt{(1 + 2w)^2 + 8}$ at
$w = (\mathrm{mobxiiLink}(p))^{-1}$ recovers $p$ for every $p \in (0, 1)$. -/
private lemma linkQuadRoot_inv_mobxiiLink {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    -(1 / 2) - (mobxiiLink p)⁻¹ + (1 / 2) * Real.sqrt ((1 + 2 * (mobxiiLink p)⁻¹) ^ 2 + 8) =
      p := by
  set w := (mobxiiLink p)⁻¹
  have hw_pos : 0 < w := inv_pos.mpr (mobxiiLink_pos hp₀ hp₁)
  have hw_eq : w = (2 - p * (1 + p)) / (2 * p) := by
    dsimp only [w]
    rw [mobxiiLink_def, inv_div]
  have hpw : 2 * p * w = 2 - p * (1 + p) := by
    rw [hw_eq]
    exact mul_div_cancel₀ _ (by linarith : 2 * p ≠ 0)
  have hrad : (1 + 2 * w) ^ 2 + 8 = (2 * p + 2 * w + 1) ^ 2 := by
    have hdiff : (2 * p + 2 * w + 1) ^ 2 - ((1 + 2 * w) ^ 2 + 8) =
        4 * (2 * p * w - (2 - p * (1 + p))) := by
      ring
    linarith
  rw [hrad, Real.sqrt_sq (by linarith)]
  ring

/-- For $\lambda > 0$ and $u \in (0, 1)$, $(1 - u)^{-1/\lambda} - 1 > 0$. -/
private lemma rpow_neg_one_div_sub_one_pos {lam u : ℝ} (hlam : 0 < lam)
    (hu₀ : 0 < u) (hu₁ : u < 1) :
    0 < (1 - u) ^ (-1 / lam) - 1 := by
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_lt : 1 - u < 1 := by linarith
  have hexp_pos : 0 < 1 / lam := div_pos zero_lt_one hlam
  have hp_pos : 0 < (1 - u) ^ (1 / lam) := Real.rpow_pos_of_pos h1u_pos (1 / lam)
  have hp_lt : (1 - u) ^ (1 / lam) < 1 := Real.rpow_lt_one h1u_pos.le h1u_lt hexp_pos
  have hneg : (1 - u) ^ (-1 / lam) = ((1 - u) ^ (1 / lam))⁻¹ := by
    rw [neg_div, Real.rpow_neg h1u_pos.le]
  have hgt : 1 < (1 - u) ^ (-1 / lam) := by
    rw [hneg]
    exact (one_lt_inv₀ hp_pos).mpr hp_lt
  linarith

/-- For $\lambda > 0$ and $u \in (0, 1)$, $w = [(1 - u)^{-1/\lambda} - 1]^{-1/\tau} > 0$. -/
private lemma inner_rpow_pos {τ lam u : ℝ} (hlam : 0 < lam) (hu₀ : 0 < u) (hu₁ : u < 1) :
    0 < ((1 - u) ^ (-1 / lam) - 1) ^ (-1 / τ) :=
  Real.rpow_pos_of_pos (rpow_neg_one_div_sub_one_pos hlam hu₀ hu₁) (-1 / τ)

/-- For $\lambda > 0$, $\tau \in \mathbb{R}$, and $u \in (0, 1)$, `mobxiiLinkQuantile τ lam u`
lies in $(0, 1)$. -/
theorem mobxiiLinkQuantile_mem_Ioo (τ : ℝ) {lam u : ℝ} (hlam : 0 < lam)
    (hu : u ∈ Set.Ioo 0 1) :
    mobxiiLinkQuantile τ lam u ∈ Set.Ioo 0 1 := by
  rw [mobxiiLinkQuantile_def]
  have hw := inner_rpow_pos (τ := τ) hlam hu.1 hu.2
  exact ⟨linkQuadRoot_pos hw, linkQuadRoot_lt_one hw⟩

/-- Evaluating `mobxiiLink` at `mobxiiLinkQuantile τ lam u` yields
$[(1 - u)^{-1/\lambda} - 1]^{1/\tau}$ for $\lambda > 0$, $\tau \in \mathbb{R}$, and
$u \in (0, 1)$. -/
theorem mobxiiLink_mobxiiLinkQuantile (τ : ℝ) {lam u : ℝ} (hlam : 0 < lam)
    (hu : u ∈ Set.Ioo 0 1) :
    mobxiiLink (mobxiiLinkQuantile τ lam u) = ((1 - u) ^ (-1 / lam) - 1) ^ (1 / τ) := by
  rw [mobxiiLinkQuantile_def, mobxiiLink_linkQuadRoot (inner_rpow_pos (τ := τ) hlam hu.1 hu.2)]
  have hy_pos : 0 < (1 - u) ^ (-1 / lam) - 1 := rpow_neg_one_div_sub_one_pos hlam hu.1 hu.2
  have hexp : (-1 : ℝ) / τ = -(1 / τ) := by ring
  rw [hexp, Real.rpow_neg hy_pos.le, inv_inv]

/-- Reciprocal form of `mobxiiLink_mobxiiLinkQuantile`:
$(\mathrm{mobxiiLink}(\mathrm{mobxiiLinkQuantile}(\tau, \lambda, u)))^{-1} =
[(1 - u)^{-1/\lambda} - 1]^{-1/\tau}$. -/
theorem mobxiiLink_mobxiiLinkQuantile_inv (τ : ℝ) {lam u : ℝ} (hlam : 0 < lam)
    (hu : u ∈ Set.Ioo 0 1) :
    (mobxiiLink (mobxiiLinkQuantile τ lam u))⁻¹ = ((1 - u) ^ (-1 / lam) - 1) ^ (-1 / τ) := by
  rw [mobxiiLink_mobxiiLinkQuantile τ hlam hu]
  have hy_pos : 0 < (1 - u) ^ (-1 / lam) - 1 := rpow_neg_one_div_sub_one_pos hlam hu.1 hu.2
  have hexp : (-1 : ℝ) / τ = -(1 / τ) := by ring
  rw [hexp, Real.rpow_neg hy_pos.le]

/-- Left inverse on $(0, 1)$: for $\tau, \lambda > 0$ and $u \in (0, 1)$,
`mobxiiOuterLink τ lam (mobxiiLinkQuantile τ lam u) = u`. -/
theorem mobxiiOuterLink_mobxiiLinkQuantile {τ lam u : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hu : u ∈ Set.Ioo 0 1) :
    mobxiiOuterLink τ lam (mobxiiLinkQuantile τ lam u) = u := by
  have hp := mobxiiLinkQuantile_mem_Ioo τ hlam hu
  rw [mobxiiOuterLink_of_mem_Ioo hp.1 hp.2, mobxiiLink_mobxiiLinkQuantile τ hlam hu]
  have hy_pos : 0 < (1 - u) ^ (-1 / lam) - 1 := rpow_neg_one_div_sub_one_pos hlam hu.1 hu.2
  have hwt : (((1 - u) ^ (-1 / lam) - 1) ^ (1 / τ)) ^ τ = (1 - u) ^ (-1 / lam) - 1 := by
    rw [← Real.rpow_mul hy_pos.le, one_div_mul_cancel hτ.ne', Real.rpow_one]
  rw [hwt, add_sub_cancel]
  have h1u_pos : 0 < 1 - u := by linarith [hu.2]
  have hlam_eq : (-1 / lam) * (-lam) = 1 := by
    field_simp [hlam.ne']
  rw [← Real.rpow_mul h1u_pos.le, hlam_eq, Real.rpow_one]
  ring

/-- Right inverse on $(0, 1)$: for $\tau, \lambda > 0$ and $p \in (0, 1)$,
`mobxiiLinkQuantile τ lam (mobxiiOuterLink τ lam p) = p`. -/
theorem mobxiiLinkQuantile_mobxiiOuterLink {τ lam p : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hp : p ∈ Set.Ioo 0 1) :
    mobxiiLinkQuantile τ lam (mobxiiOuterLink τ lam p) = p := by
  rw [mobxiiLinkQuantile_def, mobxiiOuterLink_of_mem_Ioo hp.1 hp.2]
  have hw_pos : 0 < mobxiiLink p := mobxiiLink_pos hp.1 hp.2
  have hb_pos : 0 < 1 + (mobxiiLink p) ^ τ := by
    linarith [Real.rpow_pos_of_pos hw_pos τ]
  have h1_sub : 1 - (1 - (1 + (mobxiiLink p) ^ τ) ^ (-lam)) =
      (1 + (mobxiiLink p) ^ τ) ^ (-lam) := by
    ring
  have hlam_eq : (-lam) * (-1 / lam) = 1 := by
    field_simp [hlam.ne']
  have htau_eq : τ * (-1 / τ) = -1 := by
    field_simp [hτ.ne']
  have hinner : ((1 - (1 - (1 + (mobxiiLink p) ^ τ) ^ (-lam))) ^ (-1 / lam) - 1) ^ (-1 / τ) =
      (mobxiiLink p)⁻¹ := by
    rw [h1_sub, ← Real.rpow_mul hb_pos.le, hlam_eq, Real.rpow_one, add_sub_cancel_left,
      ← Real.rpow_mul hw_pos.le, htau_eq, Real.rpow_neg_one]
  rw [hinner]
  exact linkQuadRoot_inv_mobxiiLink hp.1 hp.2

/-- Strict monotonicity of `mobxiiLinkQuantile τ lam` on $(0, 1)$ for $\tau, \lambda > 0$. -/
theorem strictMonoOn_mobxiiLinkQuantile_Ioo {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    StrictMonoOn (mobxiiLinkQuantile τ lam) (Set.Ioo 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra! hle
  have hp₁ := mobxiiLinkQuantile_mem_Ioo τ hlam hu₁
  have hp₂ := mobxiiLinkQuantile_mem_Ioo τ hlam hu₂
  have hout := (strictMonoOn_mobxiiOuterLink_Icc hτ hlam).monotoneOn
    ⟨hp₂.1.le, hp₂.2.le⟩ ⟨hp₁.1.le, hp₁.2.le⟩ hle
  rw [mobxiiOuterLink_mobxiiLinkQuantile hτ hlam hu₂,
    mobxiiOuterLink_mobxiiLinkQuantile hτ hlam hu₁] at hout
  exact hlt.not_ge hout

/-! ### Generalized inverse composition and inverse identities for MOBXII-G -/

/-- Order reflection for `mobxiiOuterLink τ lam` at interior points $p \in (0, 1)$:
$H_{\tau,\lambda}(p) \le H_{\tau,\lambda}(y) \iff p \le y$ for all $y \in \mathbb{R}$. -/
private lemma mobxiiOuterLink_le_iff_of_mem_Ioo {τ lam p y : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hp : p ∈ Set.Ioo 0 1) :
    mobxiiOuterLink τ lam p ≤ mobxiiOuterLink τ lam y ↔ p ≤ y := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ monotone_mobxiiOuterLink hτ hlam hle⟩
  by_contra! hy
  by_cases hy₀ : y ≤ 0
  · rw [mobxiiOuterLink_of_le_zero hy₀] at hle
    exact (mobxiiOuterLink_mem_Ioo hlam hp.1 hp.2).1.not_ge hle
  · push Not at hy₀
    have hlt := strictMonoOn_mobxiiOuterLink_Icc hτ hlam
      ⟨hy₀.le, (hy.trans hp.2).le⟩ ⟨hp.1.le, hp.2.le⟩ hy
    exact hlt.not_ge hle

/-- Generalized inverse composition theorem for MOBXII-G: for any baseline CDF `G`
(`ProbabilityTheory.IsCdf G`), shape parameters $\tau, \lambda > 0$, and interior level
$u \in (0, 1)$, the lower generalized inverse of `mobxiiCdf G τ lam` equals
`mobxiiQuantile (genInvCdf G) τ lam u`. -/
theorem genInvCdf_mobxiiCdf {G : ℝ → ℝ} (hG : IsCdf G) {τ lam u : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (hu : u ∈ Set.Ioo 0 1) :
    genInvCdf (mobxiiCdf G τ lam) u = mobxiiQuantile (genInvCdf G) τ lam u := by
  have hF : IsCdf (mobxiiCdf G τ lam) := isCdf_mobxiiCdf hG hτ hlam
  have hp : mobxiiLinkQuantile τ lam u ∈ Set.Ioo 0 1 :=
    mobxiiLinkQuantile_mem_Ioo τ hlam hu
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [hF.genInvCdf_le_iff hu.1 hu.2, mobxiiCdf_eq_mobxiiOuterLink]
  conv_lhs => rw [← mobxiiOuterLink_mobxiiLinkQuantile hτ hlam hu]
  rw [mobxiiOuterLink_le_iff_of_mem_Ioo hτ hlam hp,
    ← hG.genInvCdf_le_iff hp.1 hp.2, mobxiiQuantile_apply]

/-- Right inverse on $(0, 1)$ for continuous baseline CDF: if `G` is a continuous CDF and
$\tau, \lambda > 0$, then `mobxiiCdf G τ lam (mobxiiQuantile (genInvCdf G) τ lam u) = u` for all
$u \in (0, 1)$. -/
theorem mobxiiCdf_mobxiiQuantile_of_continuous {G : ℝ → ℝ} (hG : IsCdf G)
    (hG_cont : Continuous G) {τ lam u : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hu : u ∈ Set.Ioo 0 1) :
    mobxiiCdf G τ lam (mobxiiQuantile (genInvCdf G) τ lam u) = u := by
  have hp := mobxiiLinkQuantile_mem_Ioo τ hlam hu
  rw [mobxiiQuantile_apply, mobxiiCdf_eq_mobxiiOuterLink,
    hG.apply_genInvCdf hG_cont hp.1 hp.2,
    mobxiiOuterLink_mobxiiLinkQuantile hτ hlam hu]

/-- Left inverse on $\mathbb{R}$ for strictly increasing baseline CDF: if `G` is a strictly
increasing CDF and $\tau, \lambda > 0$, then
`mobxiiQuantile (genInvCdf G) τ lam (mobxiiCdf G τ lam x) = x` for all $x \in \mathbb{R}$. -/
theorem mobxiiQuantile_mobxiiCdf_of_strictMono {G : ℝ → ℝ} (hG : IsCdf G)
    (hG_strict : StrictMono G) {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (x : ℝ) :
    mobxiiQuantile (genInvCdf G) τ lam (mobxiiCdf G τ lam x) = x := by
  have hGx : G x ∈ Set.Ioo 0 1 :=
    ⟨hG.pos_of_strictMono hG_strict x, hG.lt_one_of_strictMono hG_strict x⟩
  rw [mobxiiQuantile_apply, mobxiiCdf_eq_mobxiiOuterLink,
    mobxiiLinkQuantile_mobxiiOuterLink hτ hlam hGx,
    hG.genInvCdf_apply_self_of_strictMono hG_strict x]

/-! ### Bowley skewness and Moors kurtosis -/

/-- Bowley quartile skewness functional:
$$\mathcal{B} = \frac{Q(3/4) + Q(1/4) - 2 Q(1/2)}{Q(3/4) - Q(1/4)}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def bowleySkewness (Q : ℝ → ℝ) : ℝ :=
  (Q (3 / 4) + Q (1 / 4) - 2 * Q (1 / 2)) / (Q (3 / 4) - Q (1 / 4))

/-- Unfolding lemma for `bowleySkewness`. -/
theorem bowleySkewness_def (Q : ℝ → ℝ) :
    bowleySkewness Q = (Q (3 / 4) + Q (1 / 4) - 2 * Q (1 / 2)) / (Q (3 / 4) - Q (1 / 4)) := by
  rw [bowleySkewness]

/-- Moors octile kurtosis functional:
$$\mathcal{M} = \frac{Q(7/8) - Q(5/8) + Q(3/8) - Q(1/8)}{Q(6/8) - Q(2/8)}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def moorsKurtosis (Q : ℝ → ℝ) : ℝ :=
  (Q (7 / 8) - Q (5 / 8) + Q (3 / 8) - Q (1 / 8)) / (Q (6 / 8) - Q (2 / 8))

/-- Unfolding lemma for `moorsKurtosis`. -/
theorem moorsKurtosis_def (Q : ℝ → ℝ) :
    moorsKurtosis Q =
      (Q (7 / 8) - Q (5 / 8) + Q (3 / 8) - Q (1 / 8)) / (Q (6 / 8) - Q (2 / 8)) := by
  rw [moorsKurtosis]

/-- **Boundedness of Bowley skewness**: For any quantile function `Q` that is monotone on
$(0, 1)$ with positive interquartile range $Q(1/4) < Q(3/4)$, $|\mathcal{B}(Q)| \le 1$. -/
theorem abs_bowleySkewness_le_one {Q : ℝ → ℝ} (hQ : MonotoneOn Q (Set.Ioo 0 1))
    (hlt : Q (1 / 4) < Q (3 / 4)) :
    |bowleySkewness Q| ≤ 1 := by
  have h12 : Q (1 / 4) ≤ Q (1 / 2) :=
    hQ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h23 : Q (1 / 2) ≤ Q (3 / 4) :=
    hQ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hd : 0 < Q (3 / 4) - Q (1 / 4) := sub_pos.mpr hlt
  rw [bowleySkewness_def, abs_div, abs_of_pos hd, div_le_one hd, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Nonnegativity of Moors kurtosis**: For any quantile function `Q` that is monotone on
$(0, 1)$ with $Q(2/8) < Q(6/8)$, $\mathcal{M}(Q) \ge 0$. -/
theorem moorsKurtosis_nonneg {Q : ℝ → ℝ} (hQ : MonotoneOn Q (Set.Ioo 0 1))
    (hlt : Q (2 / 8) < Q (6 / 8)) :
    0 ≤ moorsKurtosis Q := by
  have h13 : Q (1 / 8) ≤ Q (3 / 8) :=
    hQ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h57 : Q (5 / 8) ≤ Q (7 / 8) :=
    hQ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hd : 0 < Q (6 / 8) - Q (2 / 8) := sub_pos.mpr hlt
  rw [moorsKurtosis_def]
  exact div_nonneg (by linarith) hd.le

/-- **Location-scale invariance of Bowley skewness**: For $a > 0$ and $b \in \mathbb{R}$,
$\mathcal{B}(u \mapsto a Q(u) + b) = \mathcal{B}(Q)$. -/
theorem bowleySkewness_affine (Q : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    bowleySkewness (fun u ↦ a * Q u + b) = bowleySkewness Q := by
  simp only [bowleySkewness]
  have hnum : (a * Q (3 / 4) + b) + (a * Q (1 / 4) + b) - 2 * (a * Q (1 / 2) + b) =
      a * (Q (3 / 4) + Q (1 / 4) - 2 * Q (1 / 2)) := by
    ring
  have hden : (a * Q (3 / 4) + b) - (a * Q (1 / 4) + b) = a * (Q (3 / 4) - Q (1 / 4)) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ ha.ne']

/-- **Location-scale invariance of Moors kurtosis**: For $a > 0$ and $b \in \mathbb{R}$,
$\mathcal{M}(u \mapsto a Q(u) + b) = \mathcal{M}(Q)$. -/
theorem moorsKurtosis_affine (Q : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    moorsKurtosis (fun u ↦ a * Q u + b) = moorsKurtosis Q := by
  simp only [moorsKurtosis]
  have hnum : (a * Q (7 / 8) + b) - (a * Q (5 / 8) + b) +
      (a * Q (3 / 8) + b) - (a * Q (1 / 8) + b) =
      a * (Q (7 / 8) - Q (5 / 8) + Q (3 / 8) - Q (1 / 8)) := by
    ring
  have hden : (a * Q (6 / 8) + b) - (a * Q (2 / 8) + b) = a * (Q (6 / 8) - Q (2 / 8)) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ ha.ne']

/-- Boundedness of Bowley skewness for the generalized inverse quantile function of any
$\text{MOBXII-G}(\tau, \lambda)$ distribution with positive interquartile range. -/
theorem abs_bowleySkewness_genInvCdf_mobxiiCdf_le_one {G : ℝ → ℝ} (hG : IsCdf G)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hlt : mobxiiQuantile (genInvCdf G) τ lam (1 / 4) <
      mobxiiQuantile (genInvCdf G) τ lam (3 / 4)) :
    |bowleySkewness (genInvCdf (mobxiiCdf G τ lam))| ≤ 1 := by
  refine abs_bowleySkewness_le_one (isCdf_mobxiiCdf hG hτ hlam).monotoneOn_genInvCdf ?_
  rwa [genInvCdf_mobxiiCdf hG hτ hlam ⟨by norm_num, by norm_num⟩,
    genInvCdf_mobxiiCdf hG hτ hlam ⟨by norm_num, by norm_num⟩]

/-- Nonnegativity of Moors kurtosis for the generalized inverse quantile function of any
$\text{MOBXII-G}(\tau, \lambda)$ distribution with $Q_X(2/8) < Q_X(6/8)$. -/
theorem moorsKurtosis_genInvCdf_mobxiiCdf_nonneg {G : ℝ → ℝ} (hG : IsCdf G)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hlt : mobxiiQuantile (genInvCdf G) τ lam (2 / 8) <
      mobxiiQuantile (genInvCdf G) τ lam (6 / 8)) :
    0 ≤ moorsKurtosis (genInvCdf (mobxiiCdf G τ lam)) := by
  refine moorsKurtosis_nonneg (isCdf_mobxiiCdf hG hτ hlam).monotoneOn_genInvCdf ?_
  rwa [genInvCdf_mobxiiCdf hG hτ hlam ⟨by norm_num, by norm_num⟩,
    genInvCdf_mobxiiCdf hG hτ hlam ⟨by norm_num, by norm_num⟩]

end Papers.arxiv_2510_17567
