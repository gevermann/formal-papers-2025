module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.HeatKernelBounds
public import PaperLib.Analysis.HeisenbergHeat.HeatKernelEquation
public import PaperLib.Analysis.HeisenbergHeat.LpSemigroup
public import PaperLib.Analysis.HeisenbergHeat.SchwartzSemigroup
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2507_16411.Exponents
public import Papers.arxiv_2507_16411.HeatGenerator
public import Papers.arxiv_2507_16411.HeatRegularity
public import Papers.arxiv_2507_16411.HorizontalIntegration

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riemann–Liouville Integral, Integration by Parts, and Heisenberg Heat Semigroup

Formalizes the left-sided Riemann–Liouville fractional integral on the canonical
`MeasureTheory.riemannLiouvilleIntegral` carrier (Definition 2.5), horizontal integration by
parts for $X_j, Y_j, \Delta_{\mathbf{H}}$, full free-heat Cauchy problem and semigroup generator /
uniqueness characterizations (Propositions 2.1–2.2), $L^p$–$L^q$ dispersive bounds (Lemma 2.3),
small-time vanishing estimates (Lemma 2.4), and an explicit counterexample documenting the
convolution-order erratum on non-abelian $\mathbf{H}_n$ (`arXiv:2507.16411`, Section 2).

## Main declarations

* `Papers.arxiv_2507_16411.riemannLiouvilleIntegral_eq_intervalIntegral`,
  `Papers.arxiv_2507_16411.gamma_smul_riemannLiouvilleIntegral`,
  `Papers.arxiv_2507_16411.gamma_mul_riemannLiouvilleIntegral`.
* `Papers.arxiv_2507_16411.integral_leftFieldX_mul_eq`,
  `Papers.arxiv_2507_16411.integral_leftFieldY_mul_eq`,
  `Papers.arxiv_2507_16411.integral_subLaplacian_mul_eq`.
* `Papers.arxiv_2507_16411.exists_heisenbergConv_heatKernel_comm_ne`,
  `Papers.arxiv_2507_16411.heisenbergHeatKernel_inv`,
  `Papers.arxiv_2507_16411.heisenbergHeatKernel_dilation`,
  `Papers.arxiv_2507_16411.heisenbergFreeHeat_properties`,
  `Papers.arxiv_2507_16411.heisenbergHeatSemigroup_properties`,
  `Papers.arxiv_2507_16411.heisenbergHeatSemigroup_lp_lq`,
  `Papers.arxiv_2507_16411.tendsto_heisenbergHeatSemigroup_small_time_zero`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 2.1 (`\eqref{40}`, lines 284–298): `integral_leftFieldX_mul_eq`,
  `integral_leftFieldY_mul_eq`, `integral_subLaplacian_mul_eq`.
* Proposition 2.1 (`\label{Heat}`, lines 305–318): `heisenbergFreeHeat_properties`.
* Proposition 2.2 (`\label{properties}`, lines 320–334): `heisenbergHeatSemigroup_properties`.
* Lemma 2.3 (`\label{Lp-Lqestimate,semigroup}`, lines 335–340): `heisenbergHeatSemigroup_lp_lq`.
* Lemma 2.4 (`\label{lemmaSg}`, lines 341–358): `tendsto_heisenbergHeatSemigroup_small_time_zero`.
* Definition 2.5 (`\label{I1}`, lines 359–365): `MeasureTheory.riemannLiouvilleIntegral`,
  `riemannLiouvilleIntegral_eq_intervalIntegral`, `gamma_mul_riemannLiouvilleIntegral`.

## Formalization Notes

* **Non-abelian convolution order in Propositions 2.1 and 2.2(iv)**: `FK22072025.tex` line 283
  defines $(f *_{\mathbf{H}_n} g)(\eta) = \int f(\eta \xi^{-1}) g(\xi)\,d\xi =
  \int f(\xi) g(\xi^{-1} \eta)\,d\xi$, and Proposition 2.1 (line 315) and Proposition 2.2(iv)
  (line 326) write $u(\cdot, t) = h_t *_{\mathbf{H}_n} u_0$ and $S_{\mathbf{H}}(t) f =
  h_t *_{\mathbf{H}_n} f$. Because $\mathbf{H}_n$ ($n \ge 1$) is non-abelian and
  $\Delta_{\mathbf{H}}$ is left-invariant, the free heat flow is $u_0 *_{\mathbf{H}_n} h_t$, not
  $h_t *_{\mathbf{H}_n} u_0$; see `exists_heisenbergConv_heatKernel_comm_ne` for an explicit
  compactly supported $C_0 \cap L^p$ counterexample on $\mathbf{H}_1$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

/-! ### 1. Left-Sided Riemann–Liouville Fractional Integral (Definition 2.5) -/

section FractionalIntegral

/-- Equivalence between `MeasureTheory.riemannLiouvilleIntegral` (over `Ioo c t`) and the
interval integral $\frac{1}{\Gamma(\alpha)} \int_c^t (t - s)^{-(1 - \alpha)} f(s)\,ds$ for
$\alpha > 0$ and $c \le t$ (`FK22072025.tex`, Definition 2.5). -/
theorem riemannLiouvilleIntegral_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α c t : ℝ} (_hα : 0 < α) (hct : c ≤ t)
    (f : ℝ → E) :
    MeasureTheory.riemannLiouvilleIntegral α c f t =
      (Real.Gamma α)⁻¹ • ∫ s in c..t, ((t - s) ^ (-(1 - α))) • f s := by
  rw [MeasureTheory.riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hct,
    integral_Ioc_eq_integral_Ioo, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [smul_smul, show (Real.Gamma α)⁻¹ * (t - s) ^ (-(1 - α)) = (t - s) ^ (α - 1) / Real.Gamma α
    by rw [div_eq_mul_inv, mul_comm]; congr 1; ring_nf]

/-- Cancellation of the Euler Gamma prefactor in
$\Gamma(1 - \gamma) I_{0|s}^{1 - \gamma} f(s) = \int_0^s (s - \tau)^{-\gamma} f(\tau)\,d\tau$
for $\gamma < 1$ and $0 \le s$ (`FK22072025.tex`, `\eqref{IE}` and `\eqref{lambdafg}`). -/
theorem gamma_smul_riemannLiouvilleIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ} (hγ : γ < 1)
    (f : ℝ → E) {s : ℝ} (hs : 0 ≤ s) :
    Real.Gamma (1 - γ) • MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 f s =
      ∫ τ in (0 : ℝ)..s, ((s - τ) ^ (-γ)) • f τ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hΓ : Real.Gamma (1 - γ) ≠ 0 := (Real.Gamma_pos_of_pos h1γ).ne'
  rw [riemannLiouvilleIntegral_eq_intervalIntegral h1γ hs f, smul_smul,
    mul_inv_cancel₀ hΓ, one_smul]
  exact intervalIntegral.integral_congr fun τ _ ↦ by
    congr 2; ring

/-- Real scalar form of `gamma_smul_riemannLiouvilleIntegral` for $\gamma < 1$ and $0 \le s$. -/
theorem gamma_mul_riemannLiouvilleIntegral {γ : ℝ} (hγ : γ < 1)
    (f : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Real.Gamma (1 - γ) * MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 f s =
      ∫ τ in (0 : ℝ)..s, (s - τ) ^ (-γ) * f τ := by
  simpa [smul_eq_mul] using gamma_smul_riemannLiouvilleIntegral hγ f hs

end FractionalIntegral

/-! ### 2. Heat Kernel Symmetries, Convolution Counterexample, and Semigroup Properties -/

section HeatPreliminaries

/-- Inversion symmetry $h_t(\eta^{-1}) = h_t(\eta)$ of the Gaveau–Hulanicki heat kernel on
$\mathbf{H}_n$ (`FK22072025.tex`, Proposition 2.2(viii)). -/
theorem heisenbergHeatKernel_inv {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (_ht : 0 < t)
    (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η⁻¹ = heisenbergHeatKernel n t η :=
  HeisenbergGroupN.heisenbergHeatKernel_inv hn t η

/-- Parabolic dilation scaling $h_{r^2 t}(\delta_r \eta) = r^{-Q} h_t(\eta)$ for $r, t > 0$
(`FK22072025.tex`, Proposition 2.1 and Proposition 2.2(vii)). -/
theorem heisenbergHeatKernel_dilation {n : ℕ} (_hn : 1 ≤ n) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n (r ^ 2 * t) (dilation r η) =
      r ^ (-homDim n) * heisenbergHeatKernel n t η := by
  have hs := HeisenbergGroupN.heisenbergHeatKernel_scaling n ht hr η
  have hrp : r ^ (-homDim n) * r ^ (2 * n + 2) = 1 := by
    rw [homDim_def, ← Real.rpow_natCast r (2 * n + 2), ← Real.rpow_add hr]; push_cast; simp
  calc heisenbergHeatKernel n (r ^ 2 * t) (dilation r η)
      = r ^ (-homDim n) *
          (r ^ (2 * n + 2) * heisenbergHeatKernel n (r ^ 2 * t) (dilation r η)) := by
        rw [← mul_assoc, hrp, one_mul]
    _ = r ^ (-homDim n) * heisenbergHeatKernel n t η := by rw [← hs]

/-- **Erratum counterexample for Propositions 2.1 and 2.2(iv)**: on the non-abelian Heisenberg
group $\mathbf{H}_1$, left convolution $h_1 *_{\mathbf{H}_1} f$ does not equal right convolution
$f *_{\mathbf{H}_1} h_1$ even for nonnegative compactly supported $f \in C_0(\mathbf{H}_1) \cap
\bigcap_{p \ge 1} L^p(\mathbf{H}_1)$. Thus the free heat flow $S_{\mathbf{H}}(t) u_0$ is
$u_0 *_{\mathbf{H}_n} h_t$, not $h_t *_{\mathbf{H}_n} u_0$ as printed in `FK22072025.tex` lines
315 and 326. -/
theorem exists_heisenbergConv_heatKernel_comm_ne :
    ∃ f : C₀(HeisenbergGroupN 1, ℝ),
      (∀ ξ : HeisenbergGroupN 1, 0 ≤ f ξ) ∧ (∃ ξ₀ : HeisenbergGroupN 1, 0 < f ξ₀) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → MemLp (f : HeisenbergGroupN 1 → ℝ) p volume) ∧
      ∃ η : HeisenbergGroupN 1,
        heisenbergConv (heisenbergHeatKernel 1 1) (f : HeisenbergGroupN 1 → ℝ) η <
          heisenbergConv (f : HeisenbergGroupN 1 → ℝ) (heisenbergHeatKernel 1 1) η := by
  have hn : (1 : ℕ) ≤ 1 := le_rfl
  have : IsFiniteMeasureOnCompacts (volume : Measure (HeisenbergGroupN 1)) := by
    rw [← haarMeasure_eq_volume]; infer_instance
  have : Measure.IsOpenPosMeasure (volume : Measure (HeisenbergGroupN 1)) := by
    rw [← haarMeasure_eq_volume]; infer_instance
  let h₁ : HeisenbergGroupN 1 → ℝ := heisenbergHeatKernel 1 1
  have hh₁_cont : Continuous h₁ := continuous_heisenbergHeatKernel hn zero_lt_one
  let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let ζ₀ : HeisenbergGroupN 1 := ⟨0, y₀, 0⟩
  let c₀ : ℝ := h₁ ζ₀
  have hc₀ : 0 < c₀ := heisenbergHeatKernel_pos hn zero_lt_one ζ₀
  obtain ⟨δ₀, hδ₀, hδ₀_bd⟩ :=
    Metric.continuousAt_iff.mp hh₁_cont.continuousAt (c₀ / 2) (half_pos hc₀)
  have hconj_cont : ContinuousAt (fun u : HeisenbergGroupN 1 ↦ u⁻¹ * ζ₀) 1 :=
    (continuous_inv.mul continuous_const).continuousAt
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp hconj_cont δ₀ hδ₀
  let δ₁ : ℝ := min (δ₂ / 2) (1 / 4)
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ₂) (by norm_num)
  have hδ₁_le_quarter : δ₁ ≤ 1 / 4 := min_le_right _ _
  have hlow : ∀ u : HeisenbergGroupN 1, koranyiNorm u ≤ δ₁ → c₀ / 2 ≤ h₁ (u⁻¹ * ζ₀) := by
    intro u hu
    have hdu : dist u 1 < δ₂ := by
      rw [HeisenbergGroupN.dist_eq, inv_one, one_mul]
      exact hu.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₂))
    have hdz := hδ₀_bd (hδ₂_bd (by simpa using hdu))
    rw [Real.dist_eq, inv_one, one_mul] at hdz
    linarith [(abs_sub_lt_iff.mp hdz).2]
  obtain ⟨c₁, C₁, hc₁, hC₁, hbounds⟩ := exists_heisenbergHeatKernel_two_sided_rpow_bounds hn
  let R : ℝ := max 1 ((Real.log (2 * C₁ / c₀ + 1) + 1) / (2 * c₁))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hupp_const : C₁ * Real.exp (-c₁ * (2 * R)) < c₀ / 2 := by
    have hlog : Real.log (2 * C₁ / c₀) < 2 * c₁ * R := by
      have h1 : Real.log (2 * C₁ / c₀) < Real.log (2 * C₁ / c₀ + 1) + 1 := by
        linarith [Real.log_lt_log (by positivity) (by linarith : 2 * C₁ / c₀ < 2 * C₁ / c₀ + 1)]
      have h2 : (Real.log (2 * C₁ / c₀ + 1) + 1) / (2 * c₁) ≤ R := le_max_right _ _
      exact h1.trans_le (by
        calc Real.log (2 * C₁ / c₀ + 1) + 1
            = 2 * c₁ * ((Real.log (2 * C₁ / c₀ + 1) + 1) / (2 * c₁)) := by
              field_simp [hc₁.ne']
          _ ≤ 2 * c₁ * R := mul_le_mul_of_nonneg_left h2 (by positivity))
    have hexp : 2 * C₁ / c₀ < Real.exp (2 * c₁ * R) := by
      simpa [Real.exp_log (by positivity : 0 < 2 * C₁ / c₀)] using Real.exp_lt_exp.mpr hlog
    have hC1_lt : C₁ < (c₀ / 2) * Real.exp (2 * c₁ * R) := by
      have hmul : C₁ = (c₀ / 2) * (2 * C₁ / c₀) := by field_simp [hc₀.ne']
      rw [hmul]; exact mul_lt_mul_of_pos_left hexp (half_pos hc₀)
    have hinv_pos : 0 < (Real.exp (2 * c₁ * R))⁻¹ := inv_pos.mpr (Real.exp_pos _)
    rw [show -c₁ * (2 * R) = -(2 * c₁ * R) by ring, Real.exp_neg]
    calc C₁ * (Real.exp (2 * c₁ * R))⁻¹
        < ((c₀ / 2) * Real.exp (2 * c₁ * R)) * (Real.exp (2 * c₁ * R))⁻¹ :=
          mul_lt_mul_of_pos_right hC1_lt hinv_pos
      _ = c₀ / 2 := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  let xη : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 R
  let η : HeisenbergGroupN 1 := ⟨xη, 0, 0⟩
  let ξ₀ : HeisenbergGroupN 1 := η * ζ₀⁻¹
  let fFun : HeisenbergGroupN 1 → ℝ :=
    fun ξ ↦ Real.smoothTransition (2 - 2 * koranyiNorm (ξ₀⁻¹ * ξ) / δ₁)
  have hf_cont : Continuous fFun :=
    Real.smoothTransition.continuous.comp
      (continuous_const.sub ((continuous_const.mul
        (continuous_koranyiNorm.comp (continuous_const.mul continuous_id))).div_const δ₁))
  have hf_supp : HasCompactSupport fFun := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall_one (n := 1) (koranyiNorm ξ₀ + δ₁)) fun ξ hξ ↦ ?_
    rw [Function.mem_support] at hξ
    by_contra hnot
    have hgt : koranyiNorm ξ₀ + δ₁ < koranyiNorm ξ := by
      simpa [mem_closedBall, HeisenbergGroupN.dist_eq, inv_one, one_mul, not_le] using hnot
    have hk : δ₁ < koranyiNorm (ξ₀⁻¹ * ξ) := by
      have htri := koranyiNorm_mul_le ξ₀ (ξ₀⁻¹ * ξ)
      rw [mul_inv_cancel_left] at htri; linarith
    have hle0 : 2 - 2 * koranyiNorm (ξ₀⁻¹ * ξ) / δ₁ ≤ 0 := by
      have hgt1 : 1 < koranyiNorm (ξ₀⁻¹ * ξ) / δ₁ := (one_lt_div hδ₁).mpr hk
      rw [mul_div_assoc]; linarith
    exact hξ (Real.smoothTransition.zero_of_nonpos hle0)
  have hf_cocomp : Tendsto fFun (cocompact (HeisenbergGroupN 1)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    refine mem_cocompact.mpr ⟨closedBall 1 (koranyiNorm ξ₀ + δ₁),
      isCompact_closedBall_one (koranyiNorm ξ₀ + δ₁), fun ξ hξ ↦ ?_⟩
    have hnot_supp : ξ ∉ tsupport fFun := fun hmem ↦ hξ (by
      have hsub : tsupport fFun ⊆ closedBall (1 : HeisenbergGroupN 1) (koranyiNorm ξ₀ + δ₁) := by
        refine closure_minimal (fun ζ hζ ↦ ?_) isClosed_closedBall
        by_contra hnot
        have hgt : koranyiNorm ξ₀ + δ₁ < koranyiNorm ζ := by
          simpa [mem_closedBall, HeisenbergGroupN.dist_eq, inv_one, one_mul, not_le] using hnot
        have hk : δ₁ < koranyiNorm (ξ₀⁻¹ * ζ) := by
          have htri := koranyiNorm_mul_le ξ₀ (ξ₀⁻¹ * ζ)
          rw [mul_inv_cancel_left] at htri; linarith
        exact hζ (Real.smoothTransition.zero_of_nonpos (by
          have hgt1 : 1 < koranyiNorm (ξ₀⁻¹ * ζ) / δ₁ := (one_lt_div hδ₁).mpr hk
          rw [mul_div_assoc]; linarith))
      exact hsub hmem)
    change dist (fFun ξ) 0 < ε
    rw [image_eq_zero_of_notMem_tsupport hnot_supp, Real.dist_eq, sub_zero, abs_zero]
    exact hε
  let f : C₀(HeisenbergGroupN 1, ℝ) := ⟨⟨fFun, hf_cont⟩, hf_cocomp⟩
  have hf_nn : ∀ ξ : HeisenbergGroupN 1, 0 ≤ f ξ := fun _ ↦ Real.smoothTransition.nonneg _
  have hf_ξ₀ : f ξ₀ = 1 :=
    Real.smoothTransition.one_of_one_le (by simp [koranyiNorm_one])
  have hf_memlp : ∀ p : ℝ≥0∞, 1 ≤ p → MemLp (f : HeisenbergGroupN 1 → ℝ) p volume :=
    fun _ _ ↦ hf_cont.memLp_of_hasCompactSupport hf_supp
  refine ⟨f, hf_nn, ⟨ξ₀, by rw [hf_ξ₀]; exact zero_lt_one⟩, hf_memlp, η, ?_⟩
  have hint_R : Integrable (fun ξ : HeisenbergGroupN 1 ↦ fFun ξ * h₁ (ξ⁻¹ * η)) :=
    (hf_cont.mul (hh₁_cont.comp
      (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport hf_supp.mul_right
  have hint_L : Integrable (fun ξ : HeisenbergGroupN 1 ↦ fFun ξ * h₁ (η * ξ⁻¹)) :=
    (hf_cont.mul (hh₁_cont.comp
      (continuous_const.mul continuous_inv))).integrable_of_hasCompactSupport hf_supp.mul_right
  have hdiff_eq : heisenbergConv (f : HeisenbergGroupN 1 → ℝ) h₁ η -
      heisenbergConv h₁ (f : HeisenbergGroupN 1 → ℝ) η =
      ∫ ξ : HeisenbergGroupN 1, fFun ξ * (h₁ (ξ⁻¹ * η) - h₁ (η * ξ⁻¹)) := by
    change heisenbergConv fFun h₁ η - heisenbergConv h₁ fFun η = _
    rw [heisenbergConv_eq_right, heisenbergConv_def]
    have hL_eq : (∫ ξ : HeisenbergGroupN 1, h₁ (η * ξ⁻¹) * fFun ξ) =
        ∫ ξ : HeisenbergGroupN 1, fFun ξ * h₁ (η * ξ⁻¹) :=
      integral_congr_ae (Eventually.of_forall fun ξ ↦ mul_comm _ _)
    rw [hL_eq, ← integral_sub hint_R hint_L]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only; ring
  have hpt_bd : ∀ ξ : HeisenbergGroupN 1, koranyiNorm (ξ₀⁻¹ * ξ) ≤ δ₁ →
      h₁ (η * ξ⁻¹) < c₀ / 2 ∧ c₀ / 2 ≤ h₁ (ξ⁻¹ * η) := by
    intro ξ hξ
    let u : HeisenbergGroupN 1 := ξ₀⁻¹ * ξ
    have hξ_eq : ξ = ξ₀ * u := (mul_inv_cancel_left ξ₀ ξ).symm
    have hinv_eq : ξ⁻¹ * η = u⁻¹ * ζ₀ := by
      rw [hξ_eq, mul_inv_rev, mul_assoc]
      have hξ₀_inv : ξ₀⁻¹ * η = ζ₀ := by
        dsimp [ξ₀]; rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      rw [hξ₀_inv]
    have hlower : c₀ / 2 ≤ h₁ (ξ⁻¹ * η) := hinv_eq ▸ hlow u hξ
    have hinner_xy : inner ℝ xη y₀ = R := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
      simp [xη, y₀]
    have hξ₀x : ξ₀.x = xη := by simp [ξ₀, η, ζ₀]
    have hξ₀y : ξ₀.y = -y₀ := by simp [ξ₀, η, ζ₀]
    have hξ₀τ : ξ₀.τ = -2 * R := by
      change (η * ζ₀⁻¹).τ = -2 * R
      rw [mul_τ, inv_τ, inv_x, inv_y]
      have h1 : inner ℝ xη (-y₀) = -R := by rw [inner_neg_right, hinner_xy]
      simp [η, ζ₀, h1]
    have hξy : ξ.y = -y₀ + u.y := by rw [hξ_eq, mul_y, hξ₀y]
    have hξτ : ξ.τ = -2 * R + u.τ + 2 * (inner ℝ xη u.y + inner ℝ u.x y₀) := by
      rw [hξ_eq, mul_τ, hξ₀τ, hξ₀x, hξ₀y, inner_neg_right]; ring
    have hηξτ : (η * ξ⁻¹).τ =
        4 * R - u.τ - 4 * inner ℝ xη u.y - 2 * inner ℝ u.x y₀ := by
      rw [mul_τ, inv_τ, inv_x, inv_y, hξτ, hξy]
      have h1 : inner ℝ xη (-(-y₀ + u.y)) = R - inner ℝ xη u.y := by
        rw [neg_add, neg_neg, inner_add_right, inner_neg_right, hinner_xy]; ring
      simp only [η, zero_add, inner_zero_right, sub_zero, h1]; ring
    have hix : |inner ℝ xη u.y| ≤ R * δ₁ := by
      refine (abs_real_inner_le_norm xη u.y).trans ?_
      have hnx : ‖xη‖ = R := by
        dsimp [xη]; rw [PiLp.norm_single, Real.norm_of_nonneg hR_pos.le]
      rw [hnx]
      exact mul_le_mul_of_nonneg_left ((norm_y_le_koranyiNorm u).trans hξ) hR_pos.le
    have hiy : |inner ℝ u.x y₀| ≤ δ₁ := by
      refine (abs_real_inner_le_norm u.x y₀).trans ?_
      have hny : ‖y₀‖ = 1 := by dsimp [y₀]; rw [PiLp.norm_single, norm_one]
      rw [hny, mul_one]; exact (norm_x_le_koranyiNorm u).trans hξ
    have huτ : |u.τ| ≤ δ₁ := by
      have hsq : u.τ ^ 2 ≤ δ₁ ^ 2 := by
        have h1 := abs_τ_le_koranyiNorm_sq u
        have hku2 : koranyiNorm u ^ 2 ≤ δ₁ ^ 2 := by nlinarith [koranyiNorm_nonneg u, hξ]
        have hδ2_le1 : δ₁ ^ 2 ≤ 1 := by nlinarith [hδ₁.le, hδ₁_le_quarter]
        calc u.τ ^ 2 = |u.τ| ^ 2 := (sq_abs u.τ).symm
          _ ≤ (koranyiNorm u ^ 2) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg u.τ) h1 2
          _ ≤ (δ₁ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hku2 2
          _ = δ₁ ^ 2 * δ₁ ^ 2 := sq _
          _ ≤ δ₁ ^ 2 * 1 := mul_le_mul_of_nonneg_left hδ2_le1 (sq_nonneg _)
          _ = δ₁ ^ 2 := mul_one _
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hδ₁.le)
    have hτ_ge : 2 * R ≤ (η * ξ⁻¹).τ := by
      have hRδ : R * δ₁ ≤ R * (1 / 4) := mul_le_mul_of_nonneg_left hδ₁_le_quarter hR_pos.le
      linarith [hR_ge1, hRδ, hδ₁_le_quarter, (abs_le.mp hix).2, (abs_le.mp hiy).2,
        (abs_le.mp huτ).2]
    have hkn_sq : 2 * R ≤ koranyiNorm (η * ξ⁻¹) ^ 2 :=
      hτ_ge.trans ((le_abs_self _).trans (abs_τ_le_koranyiNorm_sq (η * ξ⁻¹)))
    have hupp : h₁ (η * ξ⁻¹) ≤ C₁ * Real.exp (-c₁ * (2 * R)) := by
      have hb := (hbounds zero_lt_one (η * ξ⁻¹)).2
      rw [Real.one_rpow, mul_one, div_one] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁.le)
      nlinarith [hc₁.le]
    exact ⟨hupp.trans_lt hupp_const, hlower⟩
  have hdiff_nn : ∀ ξ : HeisenbergGroupN 1, 0 ≤ fFun ξ * (h₁ (ξ⁻¹ * η) - h₁ (η * ξ⁻¹)) := by
    intro ξ
    by_cases hξ : koranyiNorm (ξ₀⁻¹ * ξ) ≤ δ₁
    · obtain ⟨hL, hR⟩ := hpt_bd ξ hξ
      exact mul_nonneg (hf_nn ξ) (sub_nonneg.mpr (hL.le.trans hR))
    · have hf0 : fFun ξ = 0 := Real.smoothTransition.zero_of_nonpos (by
        have hgt1 : 1 < koranyiNorm (ξ₀⁻¹ * ξ) / δ₁ := (one_lt_div hδ₁).mpr (lt_of_not_ge hξ)
        rw [mul_div_assoc]; linarith)
      rw [hf0, zero_mul]
  have hdiff_int :
      Integrable (fun ξ : HeisenbergGroupN 1 ↦ fFun ξ * (h₁ (ξ⁻¹ * η) - h₁ (η * ξ⁻¹))) :=
    (hint_R.sub hint_L).congr (Eventually.of_forall fun ξ ↦ by
      change fFun ξ * h₁ (ξ⁻¹ * η) - fFun ξ * h₁ (η * ξ⁻¹) = _; ring)
  have hdiff_pos_at : 0 < fFun ξ₀ * (h₁ (ξ₀⁻¹ * η) - h₁ (η * ξ₀⁻¹)) := by
    obtain ⟨hL, hR⟩ := hpt_bd ξ₀ (by simp [koranyiNorm_one, hδ₁.le])
    have hf1 : fFun ξ₀ = 1 := hf_ξ₀
    rw [hf1, one_mul]; exact sub_pos.mpr (hL.trans_le hR)
  have hdiff_cont :
      Continuous (fun ξ : HeisenbergGroupN 1 ↦ fFun ξ * (h₁ (ξ⁻¹ * η) - h₁ (η * ξ⁻¹))) :=
    hf_cont.mul ((hh₁_cont.comp (continuous_inv.mul continuous_const)).sub
      (hh₁_cont.comp (continuous_const.mul continuous_inv)))
  have hpos_int : 0 < ∫ ξ : HeisenbergGroupN 1, fFun ξ * (h₁ (ξ⁻¹ * η) - h₁ (η * ξ⁻¹)) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hdiff_nn hdiff_int]
    have hopen : IsOpen (Function.support
        (fun ξ : HeisenbergGroupN 1 ↦ fFun ξ * (h₁ (ξ⁻¹ * η) - h₁ (η * ξ⁻¹)))) := by
      have : Function.support
          (fun ξ : HeisenbergGroupN 1 ↦ fFun ξ * (h₁ (ξ⁻¹ * η) - h₁ (η * ξ⁻¹))) =
          (fun ξ : HeisenbergGroupN 1 ↦ fFun ξ * (h₁ (ξ⁻¹ * η) - h₁ (η * ξ⁻¹))) ⁻¹' Ioi 0 := by
        ext ξ; simp only [Function.mem_support]
        exact ⟨fun hne ↦ lt_of_le_of_ne (hdiff_nn ξ) hne.symm, ne_of_gt⟩
      rw [this]; exact isOpen_Ioi.preimage hdiff_cont
    exact hopen.measure_pos volume ⟨ξ₀, ne_of_gt hdiff_pos_at⟩
  linarith

/-- **Proposition 2.1**: Existence of $h \in \mathcal{S}(\mathbf{H}_n)$ giving
the heat kernel $h_t(\eta) = t^{-(n+1)} h(\delta_{t^{-1/2}} \eta)$, exact heat equation
$\partial_t h_t = \Delta_{\mathrm{H}} h_t$, and for every initial datum
$u_0 \in C_0(\mathbf{H}_n)$, the free heat flow $u(\cdot, t) = u_0 *_{\mathbf{H}_n} h_t$ is
continuous at $t = 0$ with $u(\cdot, 0) = u_0$, solves $\partial_t u - \Delta_{\mathrm{H}} u = 0$
on $(0, \infty) \times \mathbf{H}_n$, and is unique in $C([0, T], C_0(\mathbf{H}_n))$
(`FK22072025.tex`, lines 305–318; see `README.md#formalization-notes` for convolution order). -/
theorem heisenbergFreeHeat_properties {n : ℕ} (hn : 1 ≤ n) :
    (∃ h : SchwartzMap (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ℝ,
      ∀ p, h p = heisenbergHeatKernel n 1 (equivProd.symm p)) ∧
    (∀ t > 0, ∀ η : HeisenbergGroupN n,
      deriv (fun s : ℝ ↦ heisenbergHeatKernel n s η) t =
        subLaplacian (heisenbergHeatKernel n t) η) ∧
    (∀ t > 0, ∀ η : HeisenbergGroupN n,
      heisenbergHeatKernel n t η =
        t ^ (-(n + 1 : ℤ)) * heisenbergHeatKernel n 1 (dilation (t ^ (-(1 / 2 : ℝ))) η)) ∧
    (∀ u₀ : C₀(HeisenbergGroupN n, ℝ),
      let u : ℝ → C₀(HeisenbergGroupN n, ℝ) :=
        fun t ↦ heisenbergHeatSemigroupZeroAtInfty n hn t u₀
      Continuous u ∧ u 0 = u₀ ∧
      ∀ t > 0,
        (∀ η : HeisenbergGroupN n, u t η = heisenbergConv u₀ (heisenbergHeatKernel n t) η) ∧
        ContDiff ℝ 2 ((u t : HeisenbergGroupN n → ℝ) ∘ equivProd.symm) ∧
        ∀ η : HeisenbergGroupN n,
          deriv (fun s : ℝ ↦ u s η) t - subLaplacian (u t) η = 0) ∧
    (∀ {T : ℝ}, 0 < T → ∀ {v : ℝ → C₀(HeisenbergGroupN n, ℝ)},
      ContinuousOn v (Icc 0 T) →
      (∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
        ContDiffAt ℝ 2 (v t ∘ equivProd.symm) (equivProd η)) →
      (∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
        DifferentiableAt ℝ (fun s ↦ v s η) t) →
      (∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
        deriv (fun s ↦ v s η) t - subLaplacian (v t) η = 0) →
      ∀ t ∈ Icc 0 T, v t = heisenbergHeatSemigroupZeroAtInfty n hn t (v 0)) := by
  refine ⟨⟨heisenbergHeatSchwartz hn, heisenbergHeatSchwartz_apply hn⟩,
    fun _ ht η ↦ heatEq_heisenbergHeatKernel hn ht η,
    fun t ht η ↦ ?_,
    fun u₀ ↦ ⟨continuous_heisenbergHeatSemigroupZeroAtInfty n hn u₀,
      heisenbergHeatSemigroupZeroAtInfty_zero hn u₀, fun t ht ↦ ⟨fun η ↦ ?_, ?_, fun η ↦ ?_⟩⟩,
    fun {T} hT {v} hv_cont hvc2 hv_diff hv_eq ↦
      c0_uniqueness_of_heatEq hn hT hv_cont hvc2 hv_diff hv_eq⟩
  · have hrt : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
    have hsq : (t ^ (-(1 / 2 : ℝ))) ^ 2 * t = 1 := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
        Real.rpow_neg_one, inv_mul_cancel₀ ht.ne']
    have hdil := heisenbergHeatKernel_dilation hn hrt ht η
    rw [hsq] at hdil
    have hpow : t ^ (-(n + 1 : ℤ)) = (t ^ (-(1 / 2 : ℝ))) ^ (homDim n) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul ht.le, homDim_def]
      push_cast; congr 1; ring
    rw [hpow, hdil, ← mul_assoc, ← Real.rpow_add hrt, add_neg_cancel, Real.rpow_zero, one_mul]
  · rw [heisenbergHeatSemigroupZeroAtInfty_apply, heisenbergHeatSemigroup_eq_heisenbergConv ht]
  · have heq : (heisenbergHeatSemigroupZeroAtInfty n hn t u₀ : HeisenbergGroupN n → ℝ) =
        heisenbergHeatSemigroup n t u₀ :=
      funext fun ζ ↦ heisenbergHeatSemigroupZeroAtInfty_apply n hn t u₀ ζ
    rw [heq]; exact (contDiff_heisenbergHeatSemigroup_space hn ht u₀ 1).1
  · exact sub_eq_zero.mpr (hasDerivAt_heisenbergHeatSemigroup hn ht u₀ η).deriv

/-- **Proposition 2.2**: Generation by $\Delta_{\mathrm{H}}$, uniqueness,
and properties (i)–(ix) of the Heisenberg heat semigroup $(S_{\mathbf{H}}(t))_{t \ge 0}$ and heat
kernel $h_t$ (`FK22072025.tex`, lines 320–334; see `README.md#formalization-notes` for convolution
order in (iv)).
-/
theorem heisenbergHeatSemigroup_properties {n : ℕ} (hn : 1 ≤ n) :
    (∀ {w Δw : C₀(HeisenbergGroupN n, ℝ)},
      ContDiff ℝ 2 (w ∘ equivProd.symm) → (∀ η : HeisenbergGroupN n, Δw η = subLaplacian w η) →
      HasDerivWithinAt (fun t : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn t w) Δw (Ici 0) 0) ∧
    (∀ (T : ℝ → (C₀(HeisenbergGroupN n, ℝ) →L[ℝ] C₀(HeisenbergGroupN n, ℝ))),
      (∀ v, T 0 v = v) → (∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ v, T s (T t v) = T (s + t) v) →
      (∀ v, ContinuousOn (fun t : ℝ ↦ T t v) (Ici 0)) →
      (∀ (w Δw : C₀(HeisenbergGroupN n, ℝ)), ContDiff ℝ 2 (w ∘ equivProd.symm) →
        (∀ η, Δw η = subLaplacian w η) → HasDerivWithinAt (fun t : ℝ ↦ T t w) Δw (Ici 0) 0) →
      ∀ {t : ℝ}, 0 ≤ t → ∀ v, T t v = heisenbergHeatSemigroupZeroAtInfty n hn t v) ∧
    (∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)],
      heisenbergHeatSemigroupLp n hn p 0 =
        ContinuousLinearMap.id ℝ (Lp ℝ p (volume : Measure (HeisenbergGroupN n))) ∧
      (∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
        heisenbergHeatSemigroupLp n hn p (s + t) =
          (heisenbergHeatSemigroupLp n hn p s).comp (heisenbergHeatSemigroupLp n hn p t)) ∧
      (∀ t : ℝ, ‖heisenbergHeatSemigroupLp n hn p t‖ ≤ 1) ∧
      (p ≠ ⊤ → ∀ φ : Lp ℝ p (volume : Measure (HeisenbergGroupN n)),
        Continuous (fun t : ℝ ↦ heisenbergHeatSemigroupLp n hn p t φ))) ∧
    (∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {f : HeisenbergGroupN n → ℝ}, MemLp f p volume →
      (∀ t : ℝ, MemLp (heisenbergHeatSemigroup n t f) p volume ∧
        eLpNorm (heisenbergHeatSemigroup n t f) p volume ≤ eLpNorm f p volume) ∧
      ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ η : HeisenbergGroupN n,
        heisenbergHeatSemigroup n s (heisenbergHeatSemigroup n t f) η =
          heisenbergHeatSemigroup n (s + t) f η) ∧
    (∀ v : C₀(HeisenbergGroupN n, ℝ),
      heisenbergHeatSemigroupZeroAtInfty n hn 0 v = v ∧
      (∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
        heisenbergHeatSemigroupZeroAtInfty n hn s (heisenbergHeatSemigroupZeroAtInfty n hn t v) =
          heisenbergHeatSemigroupZeroAtInfty n hn (s + t) v) ∧
      (∀ t : ℝ, ‖heisenbergHeatSemigroupZeroAtInfty n hn t‖ ≤ 1) ∧
      Continuous (fun t : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn t v)) ∧
    (∀ t > 0, ∀ f : HeisenbergGroupN n → ℝ, ∀ η : HeisenbergGroupN n,
      heisenbergHeatSemigroup n t f η = heisenbergConv f (heisenbergHeatKernel n t) η) ∧
    (∀ t > 0, ∫ η : HeisenbergGroupN n, heisenbergHeatKernel n t η = 1) ∧
    ((∀ t : ℝ, ∀ {v : C₀(HeisenbergGroupN n, ℝ)},
      (∀ η, 0 ≤ v η) → ∀ η, 0 ≤ heisenbergHeatSemigroupZeroAtInfty n hn t v η) ∧
     (∀ t : ℝ, ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {f : HeisenbergGroupN n → ℝ}, MemLp f p volume →
      (∀ η, 0 ≤ f η) → ∀ η, 0 ≤ heisenbergHeatSemigroup n t f η) ∧
     (∀ t > 0, ∀ η : HeisenbergGroupN n, 0 < heisenbergHeatKernel n t η)) ∧
    (∀ r > 0, ∀ t > 0, ∀ η : HeisenbergGroupN n,
      heisenbergHeatKernel n (r ^ 2 * t) (dilation r η) =
        r ^ (-homDim n) * heisenbergHeatKernel n t η) ∧
    (∀ t > 0, ∀ η : HeisenbergGroupN n,
      heisenbergHeatKernel n t η⁻¹ = heisenbergHeatKernel n t η) ∧
    (∀ s > 0, ∀ t > 0, ∀ η : HeisenbergGroupN n,
      heisenbergConv (heisenbergHeatKernel n t) (heisenbergHeatKernel n s) η =
        heisenbergHeatKernel n (t + s) η) :=
  ⟨fun hw hΔw ↦ hasDerivWithinAt_heisenbergHeatSemigroupZeroAtInfty_zero hn hw hΔw,
   fun T hT0 hT_add hT_cont hT_gen {t} ht v ↦
     heisenbergHeatSemigroupZeroAtInfty_unique hn T hT0 hT_add hT_cont hT_gen ht v,
   fun p _ ↦
     ⟨heisenbergHeatSemigroupLp_of_nonpos hn p le_rfl,
      fun hs ht ↦ heisenbergHeatSemigroupLp_add hn p hs ht,
      fun t ↦ norm_heisenbergHeatSemigroupLp_le hn p t,
      fun hptop φ ↦ continuous_heisenbergHeatSemigroupLp hn hptop φ⟩,
   fun {p} hp {f} hf ↦
     ⟨fun t ↦ ⟨hf.heisenbergHeatSemigroup hn hp t, eLpNorm_heisenbergHeatSemigroup_le hn hp hf t⟩,
      fun hs ht η ↦ heisenbergHeatSemigroup_heisenbergHeatSemigroup_of_memLp hn hp hf hs ht η⟩,
   fun v ↦
     ⟨heisenbergHeatSemigroupZeroAtInfty_zero hn v,
      fun hs ht ↦ heisenbergHeatSemigroupZeroAtInfty_add hn hs ht v,
      fun t ↦ opNorm_heisenbergHeatSemigroupZeroAtInfty_le n hn t,
      continuous_heisenbergHeatSemigroupZeroAtInfty n hn v⟩,
   fun _ ht f η ↦ heisenbergHeatSemigroup_eq_heisenbergConv ht f η,
   fun _ ht ↦ integral_heisenbergHeatKernel hn ht,
   ⟨fun t _ hv η ↦ heisenbergHeatSemigroupZeroAtInfty_nonneg hn t hv η,
    fun t {p} hp {f} hf hf_nn η ↦ by
      have h0 : heisenbergHeatSemigroup n t (fun _ ↦ (0 : ℝ)) η = 0 := by
        calc heisenbergHeatSemigroup n t (fun _ ↦ (0 : ℝ)) η
            = heisenbergHeatSemigroup n t (fun _ ↦ (0 : ℝ) * 0) η := by
              congr 1; ext _; ring
          _ = 0 * heisenbergHeatSemigroup n t (fun _ ↦ (0 : ℝ)) η :=
              heisenbergHeatSemigroup_const_mul 0 (fun _ ↦ (0 : ℝ)) t η
          _ = 0 := zero_mul _
      have hm := heisenbergHeatSemigroup_mono_of_memLp hn hp
        (MemLp.zero : MemLp 0 _ volume) hf hf_nn t η
      simpa [Pi.zero_def, h0] using hm,
    fun _ ht η ↦ heisenbergHeatKernel_pos hn ht η⟩,
   fun _ hr _ ht η ↦ heisenbergHeatKernel_dilation hn hr ht η,
   fun _ ht η ↦ heisenbergHeatKernel_inv hn ht η,
   fun _ hs _ ht η ↦ heisenbergHeatKernel_heisenbergConv hn hs ht η⟩

/-- **Lemma 2.3**: Ultracontractive $L^p$–$L^q$ dispersive
decay estimate for $1 \le p \le q \le \infty$ (`FK22072025.tex`, lines 335–340). -/
theorem heisenbergHeatSemigroup_lp_lq {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {p q : ℝ≥0∞}, 1 ≤ p → p ≤ q →
      ∀ {f : HeisenbergGroupN n → ℝ}, MemLp f p volume → ∀ {t : ℝ}, 0 < t →
        MemLp (heisenbergHeatSemigroup n t f) q volume ∧
        eLpNorm (heisenbergHeatSemigroup n t f) q volume ≤
          ENNReal.ofReal
              (C * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p.toReal - 1 / q.toReal))) *
            eLpNorm f p volume := by
  obtain ⟨C, hC, hdisp⟩ := exists_eLpNorm_heisenbergHeatSemigroup_ennreal_le hn
  exact ⟨C, hC, fun {p q} hp hpq {f} hf {t} ht ↦ ⟨(hdisp hp hpq hf ht).1, (hdisp hp hpq hf ht).2.1⟩⟩

/-- **Lemma 2.4**: Small-time asymptotic vanishing
$\lim_{t \to 0^+} t^{\frac{Q}{2}(\frac{1}{q} - \frac{1}{r})} \|S_{\mathbf{H}}(t)\varphi\|_{L^r}
= 0$ for $1 \le q < r < \infty$ (`FK22072025.tex`, lines 341–358). -/
theorem tendsto_heisenbergHeatSemigroup_small_time_zero {n : ℕ} (hn : 1 ≤ n)
    {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r) {φ : HeisenbergGroupN n → ℝ}
    (hφ : MemLp φ (ENNReal.ofReal q) volume) :
    Tendsto (fun t : ℝ ↦
      t ^ (((homDimNat n : ℝ) / 2) * (1 / q - 1 / r)) *
        (eLpNorm (heisenbergHeatSemigroup n t φ) (ENNReal.ofReal r) volume).toReal)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_rpow_mul_eLpNorm_heisenbergHeatSemigroup_zero hn hq hqr hφ

end HeatPreliminaries

end Papers.arxiv_2507_16411
