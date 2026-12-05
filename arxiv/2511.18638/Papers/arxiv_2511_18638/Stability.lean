module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chidi Elijah Nwakpa, Chinedu Izuchukwu,
   Chibueze Christian Okeke, "Forward-Backward-Forward Dynamical System for Solving Mixed
   Variational Inequality Problems", arXiv:2511.18638, https://arxiv.org/abs/2511.18638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18638.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Uniqueness and Global Exponential Stability (Theorem 3.7)

Formalization of Theorem 3.7 of Nwakpa, Izuchukwu, and Okeke (`arXiv:2511.18638`):
when $\mathcal{T}$ is $h$-strongly pseudomonotone on $\mathcal{C}$ with modulus $\mu > 0$ and
$\beta$-Lipschitz continuous, the MVI solution $\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$
is unique and is a globally exponentially stable equilibrium point of the FBF dynamical system
`\eqref{DS MVI}` for every $0 < \lambda < \frac{1}{1 + \beta^2}$.

## Main declarations

* `mviSolutionSet_subsingleton_of_hStronglyPseudomonotone`: uniqueness of the MVI solution.
* `norm_sub_fbfAuxMap_ge_of_hStronglyPseudomonotone`: key residual lower bound Eq. `\eqref{T27}`.
* `norm_sub_sq_le_exp_of_hStronglyPseudomonotone`: exponential squared-norm decay
  $\|x(t) - \bar{c}\|^2 \le \|x(0) - \bar{c}\|^2 e^{-\alpha t}$ for strong global solutions.
* `isGloballyExponentiallyStable_fbfVectorField`: Theorem 3.7 (global exponential stability).

## Source correspondence

- `Dynamical_system_for_MVIP.tex` (`arXiv:2511.18638`), Section 3,
  Theorem 3.7:
  - Uniqueness: `mviSolutionSet_subsingleton_of_hStronglyPseudomonotone`.
  - Residual bound Eq. `\eqref{T27}`: `norm_sub_fbfAuxMap_ge_of_hStronglyPseudomonotone`.
  - Exponential decay & stability: `norm_sub_sq_le_exp_of_hStronglyPseudomonotone`,
    `isGloballyExponentiallyStable_fbfVectorField`.

## Formalization Notes

- In Theorem 3.7, existence of a solution $\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$ is
  assumed explicitly (matching `(C_1)` and the proof's opening choice of $\bar{c}$), and
  uniqueness of $\bar{c}$ is proved from $h$-strong pseudomonotonicity.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2511_18638

section GlobalExponentialStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Uniqueness of the solution to MVI `\eqref{MVI1}` when $\mathcal{T}$ is $h$-strongly
pseudomonotone on $\mathcal{C}$ with modulus $\mu > 0$. -/
theorem mviSolutionSet_subsingleton_of_hStronglyPseudomonotone {C : Set H} {h : H → EReal}
    {μ : ℝ} {T : H → H} (hsp : IsHStronglyPseudomonotoneOnSet C h μ T) :
    (mviSolutionSet T h C).Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  have hmvi1 := hc₁.2.2.2 c₂ hc₂.1 hc₂.2.1 hc₂.2.2.1
  have hmvi2 := hc₂.2.2.2 c₁ hc₁.1 hc₁.2.1 hc₁.2.2.1
  have hstrong := hsp.2 c₁ hc₁.1 c₂ hc₂.1 hc₁.2.1 hc₁.2.2.1 hc₂.2.1 hc₂.2.2.1 hmvi1
  have hneg : ⟪T c₂, c₁ - c₂⟫_ℝ = -⟪T c₂, c₂ - c₁⟫_ℝ := by
    rw [← inner_neg_right]; congr 1; abel
  have hzero : ‖c₁ - c₂‖ = 0 := by
    have hsq_le : μ * ‖c₁ - c₂‖ ^ 2 ≤ 0 := by linarith
    have hsq_nonpos : ‖c₁ - c₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le hsp.1
    nlinarith [norm_nonneg (c₁ - c₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Key residual lower bound (Eq. `\eqref{T27}`): Under $h$-strong pseudomonotonicity with
modulus $\mu > 0$ and $\beta$-Lipschitz continuity, every $x \in \mathcal{H}$ and
$\bar{c} \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$ satisfy
$\frac{\lambda \mu}{1 + \lambda(\mu + \beta)} \|x - \bar{c}\| \le \|x - y(x)\|$. -/
theorem norm_sub_fbfAuxMap_ge_of_hStronglyPseudomonotone {C : Set H} {h : H → EReal}
    {T : H → H} {β μ : ℝ}
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hdom : ∀ x, h x ≠ ⊤ → x ∈ C)
    (hβ : 0 < β) (hT_lip : LipschitzWith (Real.toNNReal β) T)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {cBar : H} (hcBar : cBar ∈ mviSolutionSet T h C) (x : H) :
    ((lam : ℝ) * μ / (1 + (lam : ℝ) * (μ + β))) * ‖x - cBar‖ ≤
      ‖x - fbfAuxMap h T lam x‖ := by
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hμ : 0 < μ := hsp.1
  set y : H := fbfAuxMap h T lam x
  have hy_top : h y ≠ ⊤ :=
    VariationalAnalysis.apply_proximalOp_ne_top hh_prop hh_conv hh_lsc hlam _
  have hy_bot : h y ≠ ⊥ := hh_prop.ne_bot y
  have hy_C : y ∈ C := hdom y hy_top
  have hmvi := hcBar.2.2.2 y hy_C hy_bot hy_top
  have hstrong := hsp.2 cBar hcBar.1 y hy_C hcBar.2.1 hcBar.2.2.1 hy_bot hy_top hmvi
  rw [norm_sub_rev] at hstrong
  have hprox := inner_sub_proximalOp_le hh_prop hh_conv hh_lsc hlam
    (x - (lam : ℝ) • T x) hcBar.2.2.1
  change ⟪x - (lam : ℝ) • T x - y, cBar - y⟫_ℝ ≤
    (lam : ℝ) * ((h cBar).toReal - (h y).toReal) at hprox
  have hinner_Tx : ⟪T x, cBar - y⟫_ℝ ≤
      β * ‖x - y‖ * ‖y - cBar‖ + ((h y).toReal - (h cBar).toReal) - μ * ‖y - cBar‖ ^ 2 := by
    have hsplit : ⟪T x, cBar - y⟫_ℝ = ⟪T x - T y, cBar - y⟫_ℝ - ⟪T y, y - cBar⟫_ℝ := by
      have hcy : cBar - y = -(y - cBar) := by abel
      rw [inner_sub_left, hcy, inner_neg_right, inner_neg_right]
      ring
    have hcs : ⟪T x - T y, cBar - y⟫_ℝ ≤ ‖T x - T y‖ * ‖y - cBar‖ := by
      rw [show cBar - y = -(y - cBar) by abel, inner_neg_right]
      exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hlip : ‖T x - T y‖ ≤ β * ‖x - y‖ := by
      have := hT_lip.dist_le_mul x y
      simpa [dist_eq_norm, Real.coe_toNNReal β hβ.le] using this
    have hmul : ‖T x - T y‖ * ‖y - cBar‖ ≤ (β * ‖x - y‖) * ‖y - cBar‖ :=
      mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
    linarith
  have hlam_Tx : (lam : ℝ) * ⟪T x, cBar - y⟫_ℝ ≤
      (lam : ℝ) * β * ‖x - y‖ * ‖y - cBar‖ +
        (lam : ℝ) * ((h y).toReal - (h cBar).toReal) - (lam : ℝ) * μ * ‖y - cBar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hinner_Tx hlam_pos.le
    linarith
  have hprox_split : ⟪x - y, cBar - y⟫_ℝ - (lam : ℝ) * ⟪T x, cBar - y⟫_ℝ ≤
      (lam : ℝ) * ((h cBar).toReal - (h y).toReal) := by
    have hvec : x - (lam : ℝ) • T x - y = (x - y) - (lam : ℝ) • T x := by module
    rwa [hvec, inner_sub_left, real_inner_smul_left] at hprox
  have hquad : (lam : ℝ) * μ * ‖y - cBar‖ ^ 2 ≤
      (1 + (lam : ℝ) * β) * ‖x - y‖ * ‖y - cBar‖ := by
    have hcs2 : ⟪x - y, y - cBar⟫_ℝ ≤ ‖x - y‖ * ‖y - cBar‖ := real_inner_le_norm _ _
    have hneg2 : ⟪x - y, cBar - y⟫_ℝ = -⟪x - y, y - cBar⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    linarith
  have hy_bound : ‖y - cBar‖ ≤ ((1 + (lam : ℝ) * β) / ((lam : ℝ) * μ)) * ‖x - y‖ := by
    rcases eq_or_ne ‖y - cBar‖ 0 with hy0 | hy_ne
    · rw [hy0]
      exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (norm_nonneg _)
    · have hy_pos : 0 < ‖y - cBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy_ne)
      have hlin : (lam : ℝ) * μ * ‖y - cBar‖ ≤ (1 + (lam : ℝ) * β) * ‖x - y‖ := by
        nlinarith
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀' (mul_pos hlam_pos hμ)).mpr hlin
  have hx_tri : ‖x - cBar‖ ≤ ((1 + (lam : ℝ) * (μ + β)) / ((lam : ℝ) * μ)) * ‖x - y‖ := by
    have htri : ‖x - cBar‖ ≤ ‖x - y‖ + ‖y - cBar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - cBar)
    have hsum : ‖x - y‖ + ((1 + (lam : ℝ) * β) / ((lam : ℝ) * μ)) * ‖x - y‖ =
        ((1 + (lam : ℝ) * (μ + β)) / ((lam : ℝ) * μ)) * ‖x - y‖ := by
      field_simp [(mul_pos hlam_pos hμ).ne']
      ring
    linarith
  have hden_pos : 0 < 1 + (lam : ℝ) * (μ + β) := by positivity
  have hnum_pos : 0 < (lam : ℝ) * μ := mul_pos hlam_pos hμ
  rw [div_mul_eq_mul_div] at hx_tri
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have h1 := (le_div_iff₀' hnum_pos).mp hx_tri
  linarith

omit [CompleteSpace H] in
private lemma locallyAC_trajectory_sub_const_stab {h : H → EReal} {T : H → H} {lam : ℝ≥0} {x₀ : H}
    {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) (cBar : H) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t - cBar) a b := by
  have hρ : 0 < b + 1 := by linarith
  have hx_ab : AbsolutelyContinuousOnInterval x a b := by
    refine (hx.1 (b + 1) hρ).mono ?_
    rw [uIcc_of_le hab, uIcc_of_le hρ.le]
    exact Icc_subset_Icc ha (by linarith)
  have hc_ab : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ cBar) a b :=
    (LipschitzWith.const cBar).lipschitzOnWith.absolutelyContinuousOnInterval
  exact hx_ab.sub hc_ab

private lemma ae_deriv_norm_sub_sq_le_stab {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVILyapunovAssumptions C h T β)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {cBar : H} (hcBar : cBar ∈ mviSolutionSet T h C)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      deriv (fun s ↦ ‖x s - cBar‖ ^ 2) t ≤
        -2 * (1 - (lam : ℝ) * (1 + β ^ 2)) * ‖x t - fbfAuxMap h T lam (x t)‖ ^ 2 := by
  filter_upwards [hx.2.1] with t ht
  have hsub : HasDerivAt (fun s ↦ x s - cBar) (fbfVectorField h T lam (x t)) t := by
    simpa using ht.sub_const cBar
  have hnorm_sq : HasDerivAt (fun s ↦ ‖x s - cBar‖ ^ 2)
      (2 * ⟪fbfVectorField h T lam (x t), x t - cBar⟫_ℝ) t := by
    have hinner := HasDerivAt.inner ℝ hsub hsub
    have hrewrite : (fun s ↦ ⟪x s - cBar, x s - cBar⟫_ℝ) = (fun s ↦ ‖x s - cBar‖ ^ 2) :=
      funext fun s ↦ real_inner_self_eq_norm_sq _
    rw [hrewrite, real_inner_comm] at hinner
    convert hinner using 1
    ring
  rw [hnorm_sq.deriv]
  have hdiss := inner_fbfVectorField_sub_le hA hlam hcBar (x t)
  linarith

/-- Theorem 3.7 (Exponential squared-norm decay): Under $h$-strong pseudomonotonicity with
modulus $\mu > 0$, $\beta$-Lipschitz continuity, and $0 < \lambda < \frac{1}{1 + \beta^2}$, every
strong global solution $x(t)$ satisfies
$\|x(t) - \bar{c}\|^2 \le \|x(0) - \bar{c}\|^2 e^{-\alpha t}$ for all $t \ge 0$, where
$\alpha = 2[1 - \lambda(1 + \beta^2)]
\left(\frac{\lambda \mu}{1 + \lambda(\mu + \beta)}\right)^2$. -/
theorem norm_sub_sq_le_exp_of_hStronglyPseudomonotone {C : Set H} {h : H → EReal}
    {T : H → H} {β μ : ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hdom : ∀ x, h x ≠ ⊤ → x ∈ C)
    (hfin : ∀ x ∈ C, h x ≠ ⊤)
    (hβ : 0 < β) (hT_lip : LipschitzWith (Real.toNNReal β) T)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {cBar : H} (hcBar : cBar ∈ mviSolutionSet T h C)
    {x₀ : H} {x : ℝ → H} (hx : IsStrongGlobalFBFSol h T lam x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - cBar‖ ^ 2 ≤ ‖x₀ - cBar‖ ^ 2 * Real.exp
      (-(2 * (1 - (lam : ℝ) * (1 + β ^ 2)) *
        ((lam : ℝ) * μ / (1 + (lam : ℝ) * (μ + β))) ^ 2) * t) := by
  have hLyap : HasMVILyapunovAssumptions C h T β :=
    ⟨hC_ne, hC_cl, hC_conv, ⟨cBar, hcBar⟩, hβ, hT_lip, hh_prop, hh_conv, hh_lsc, hdom, hfin,
      hsp.isHPseudomonotoneOnSet.hasGeneralMonotonicityOn⟩
  have hcoeff_pos : 0 < 1 - (lam : ℝ) * (1 + β ^ 2) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 1 + β ^ 2)).mp hlam_lt
    linarith
  set κ : ℝ := (lam : ℝ) * μ / (1 + (lam : ℝ) * (μ + β))
  set α : ℝ := 2 * (1 - (lam : ℝ) * (1 + β ^ 2)) * κ ^ 2
  have hκ_pos : 0 < κ := by
    have hμ : 0 < μ := hsp.1
    dsimp only [κ]; positivity
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hφ_ac : ∀ a b, 0 ≤ a → a ≤ b →
      AbsolutelyContinuousOnInterval (fun s ↦ ‖x s - cBar‖ ^ 2) a b :=
    fun a b ha hab ↦
      locallyAC_norm_sq (locallyAC_trajectory_sub_const_stab hx cBar) a b ha hab
  have hderiv : ∀ᵐ s ∂volume.restrict (Set.Ici 0),
      deriv (fun u ↦ ‖x u - cBar‖ ^ 2) s ≤ -α * ‖x s - cBar‖ ^ 2 + 0 := by
    filter_upwards [ae_deriv_norm_sub_sq_le_stab hLyap hlam hcBar hx] with s hs
    have hres_ge := norm_sub_fbfAuxMap_ge_of_hStronglyPseudomonotone hh_prop hh_conv hh_lsc
      hdom hβ hT_lip hsp hlam hcBar (x s)
    have hsq_ge : κ ^ 2 * ‖x s - cBar‖ ^ 2 ≤ ‖x s - fbfAuxMap h T lam (x s)‖ ^ 2 := by
      have hmul := mul_self_le_mul_self (mul_nonneg hκ_pos.le (norm_nonneg _)) hres_ge
      nlinarith
    have hmul2 : α * ‖x s - cBar‖ ^ 2 ≤
        2 * (1 - (lam : ℝ) * (1 + β ^ 2)) * ‖x s - fbfAuxMap h T lam (x s)‖ ^ 2 := by
      have hnonneg : 0 ≤ 2 * (1 - (lam : ℝ) * (1 + β ^ 2)) := by positivity
      calc α * ‖x s - cBar‖ ^ 2
          = (2 * (1 - (lam : ℝ) * (1 + β ^ 2))) * (κ ^ 2 * ‖x s - cBar‖ ^ 2) := by
            dsimp only [α]; ring
        _ ≤ (2 * (1 - (lam : ℝ) * (1 + β ^ 2))) * ‖x s - fbfAuxMap h T lam (x s)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge hnonneg
    linarith
  have hgron := le_mul_exp_add_div_of_ae_deriv_le hφ_ac hα_pos le_rfl hderiv ht
  rw [hx.2.2, zero_div, add_zero] at hgron
  exact hgron

/-- Theorem 3.7 (Global exponential stability of the unique MVI solution): Under $h$-strong
pseudomonotonicity with modulus $\mu > 0$, $\beta$-Lipschitz continuity, and
$0 < \lambda < \frac{1}{1 + \beta^2}$, the unique solution $\bar{c}$ of MVI `\eqref{MVI1}` is a
globally exponentially stable equilibrium point of the FBF dynamical system `\eqref{DS MVI}`. -/
theorem isGloballyExponentiallyStable_fbfVectorField {C : Set H} {h : H → EReal}
    {T : H → H} {β μ : ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hdom : ∀ x, h x ≠ ⊤ → x ∈ C)
    (hfin : ∀ x ∈ C, h x ≠ ⊤)
    (hβ : 0 < β) (hT_lip : LipschitzWith (Real.toNNReal β) T)
    (hsp : IsHStronglyPseudomonotoneOnSet C h μ T)
    {lam : ℝ≥0} (hlam : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / (1 + β ^ 2))
    {cBar : H} (hcBar : cBar ∈ mviSolutionSet T h C) :
    IsGloballyExponentiallyStable (fbfVectorField h T lam) cBar := by
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hlamβ : (lam : ℝ) * (Real.toNNReal β : ℝ) < 1 := by
    rw [Real.coe_toNNReal β hβ.le]
    have h1 := (lt_div_iff₀ (by positivity : 0 < 1 + β ^ 2)).mp hlam_lt
    nlinarith [sq_nonneg (β - 1)]
  have heq : IsEquilibriumPoint (fbfVectorField h T lam) cBar :=
    (mem_mviSolutionSet_iff_fbfVectorField_eq_zero hh_prop hh_conv hh_lsc hdom hlam hT_lip
      hlamβ cBar).mp hcBar
  set α : ℝ := 2 * (1 - (lam : ℝ) * (1 + β ^ 2)) *
    ((lam : ℝ) * μ / (1 + (lam : ℝ) * (μ + β))) ^ 2
  have hcoeff_pos : 0 < 1 - (lam : ℝ) * (1 + β ^ 2) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 1 + β ^ 2)).mp hlam_lt
    linarith
  have hμ : 0 < μ := hsp.1
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  refine ⟨heq, 1, α / 2, zero_lt_one, half_pos hα_pos, fun ω hω t ht ↦ ?_⟩
  have hstrong_sol := isStrongGlobalFBFSol_of_isAutonomousFlowSol hh_prop hh_conv hh_lsc hlam
    hT_lip hω
  have hsq := norm_sub_sq_le_exp_of_hStronglyPseudomonotone hC_ne hC_cl hC_conv hh_prop hh_conv
    hh_lsc hdom hfin hβ hT_lip hsp hlam hlam_lt hcBar hstrong_sol ht
  have hrhs_eq : ‖ω 0 - cBar‖ ^ 2 * Real.exp (-α * t) =
      (1 * ‖ω 0 - cBar‖ * Real.exp (-(α / 2) * t)) ^ 2 := by
    have hexp_sq : Real.exp (-α * t) = (Real.exp (-(α / 2) * t)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [hexp_sq]; ring
  rw [hrhs_eq] at hsq
  have hnonneg : 0 ≤ 1 * ‖ω 0 - cBar‖ * Real.exp (-(α / 2) * t) := by positivity
  nlinarith [norm_nonneg (ω t - cBar)]

end GlobalExponentialStability

end Papers.arxiv_2511_18638
