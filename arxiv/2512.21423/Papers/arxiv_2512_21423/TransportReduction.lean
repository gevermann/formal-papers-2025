module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabir Narayanan, Abigail Perryman, A. Shadi
   Tahvildar-Zadeh, "Asymptotic Momentum of Dirac Particles in One Space Dimension",
   arXiv:2512.21423 (v2), https://arxiv.org/abs/2512.21423v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21423.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport-Term Cancellation for the 1D Free Dirac Bessel Representation

Formalization of Lemma 3.1 (`\label{lem:trans}`, `nptz_arxiv.tex:388–435`, under the §3 standing
assumptions `nptz_arxiv.tex:323–375`) and the Appendix A spherical polar cutoff angle
(`nptz_arxiv.tex:677–690`) in `arXiv:2512.21423v2`: first zero `besselFirstZero` of $J_0$, strict
antitonicity on $[0, j_0]$, cutoff `transportBeta` and polar angle enclosure in $(0, \pi)$, exact
closed-form identity and $O((w t)^{-2})$ bound for `transportKernelA`, exact decomposition
`psiPlus_sub_tildePsiPlus_eq`, uniform three-term bound `psiPlus_sub_tildePsiPlus_le`,
semiclassical specialization `psiPlus_sub_tildePsiPlus_lt_semiclassical`, and existential Lemma 3.1
estimate `lemma_trans_semiclassical`.

## Main declarations

- `Papers.arxiv_2512_21423.strictAntiOn_besselJ_zero_Icc`,
  `Papers.arxiv_2512_21423.besselZeroInv`, `Papers.arxiv_2512_21423.transportBeta`,
  `Papers.arxiv_2512_21423.arccos_two_mul_transportBeta_one_sub_one_mem_Ioo`
- `Papers.arxiv_2512_21423.transportKernelA`,
  `Papers.arxiv_2512_21423.transportKernelA_eq_sub_besselJ_add`,
  `Papers.arxiv_2512_21423.abs_transportKernelA_transportBeta_sub_lt`
- `Papers.arxiv_2512_21423.psiPlus_sub_tildePsiPlus_eq`,
  `Papers.arxiv_2512_21423.psiPlus_sub_tildePsiPlus_le`,
  `Papers.arxiv_2512_21423.exists_psiPlus_sub_tildePsiPlus_le`,
  `Papers.arxiv_2512_21423.psiPlus_sub_tildePsiPlus_lt_semiclassical`,
  `Papers.arxiv_2512_21423.lemma_trans_semiclassical`
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex Filter MeasureTheory Real Set
open scoped ContDiff Real Topology

private def diracIntegrand (w p₀ σ t s σ' : ℝ) : ℂ :=
  ((Real.besselJ 1 (w * Real.sqrt (t ^ 2 - (s - σ') ^ 2)) /
      Real.sqrt (t ^ 2 - (s - σ') ^ 2) * (t - (s - σ')) : ℝ) : ℂ) *
    (gaussianAmp σ σ' : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (σ' : ℂ))

private def kernelTau (w t τ : ℝ) : ℝ :=
  Real.besselJ 1 (w * Real.sqrt (2 * t * τ - τ ^ 2)) / Real.sqrt (2 * t * τ - τ ^ 2) * (2 * t - τ)

private def smoothKernelTau (w t τ : ℝ) : ℝ :=
  (w / 2) * Real.besselJReduced 1 (w ^ 2 * (2 * t * τ - τ ^ 2)) * (2 * t - τ)

private lemma psiPlus_eq (w p₀ σ t s : ℝ) : psiPlus w p₀ σ t s =
    Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * ((s + t : ℝ) : ℂ)) * (gaussianAmp σ (s + t) : ℂ) -
      ((w / 2 : ℝ) : ℂ) * ∫ σ' in (s - t)..(s + t), diracIntegrand w p₀ σ t s σ' := rfl

private lemma tildePsiPlus_eq (α β w p₀ σ t s : ℝ) : tildePsiPlus α β w p₀ σ t s =
    ((1 - α : ℝ) : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * ((t + s : ℝ) : ℂ)) *
        (gaussianAmp σ (t + s) : ℂ) - ((w / 2 : ℝ) : ℂ) *
      ∫ σ' in (s - t)..(s + t - 2 * t * β), diracIntegrand w p₀ σ t s σ' := rfl

/-! ### 1. First Zero `besselFirstZero`, Monotonicity of $J_0$, and Cutoff `transportBeta` -/

private lemma besselFirstZero_eq_orderZero : besselFirstZero = Real.besselJOrderZero 0 1 := by
  rw [besselFirstZero_def, Real.besselJOrderZero_zero_one_eq_besselJZero]

/-- Lower bound $2 < j_0$ on the first positive zero of $J_0$. -/
theorem two_lt_besselFirstZero : 2 < besselFirstZero :=
  besselFirstZero_eq_orderZero ▸ Real.two_lt_besselJOrderZero_zero_one

/-- Upper bound $j_0 < 5 / 2$ on the first positive zero of $J_0$. -/
theorem besselFirstZero_lt_five_div_two : besselFirstZero < 5 / 2 :=
  besselFirstZero_eq_orderZero ▸ Real.besselJOrderZero_zero_one_lt_five_div_two

/-- Strict positivity of `besselFirstZero`. -/
theorem besselFirstZero_pos : 0 < besselFirstZero := by linarith [two_lt_besselFirstZero]

/-- Vanishing of $J_0$ at `besselFirstZero`. -/
theorem besselJ_zero_besselFirstZero : Real.besselJ 0 besselFirstZero = 0 :=
  besselFirstZero_def ▸ Real.besselJ_besselJZero le_rfl

private lemma continuous_besselJ_zero : Continuous (Real.besselJ 0) := by
  simpa using (Real.contDiff_besselJ_natCast 0).continuous

/-- Strict antitonicity of $J_0$ on $[0, j_0]$. -/
theorem strictAntiOn_besselJ_zero_Icc :
    StrictAntiOn (Real.besselJ 0) (Set.Icc 0 besselFirstZero) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 besselFirstZero)
    continuous_besselJ_zero.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hinter := (Real.besselJOrderZero_lt_add_one_lt_succ (by norm_num : (-1 : ℝ) < 0) le_rfl).1
  rw [zero_add, ← besselFirstZero_eq_orderZero] at hinter
  rw [Real.deriv_besselJ_zero]
  exact neg_lt_zero.mpr
    (Real.besselJ_pos_of_pos_of_lt_first_zero (by norm_num) hx.1 (hx.2.trans hinter))

private lemma strictMonoOn_one_sub_besselJ :
    StrictMonoOn (fun x ↦ 1 - Real.besselJ 0 x) (Set.Icc 0 besselFirstZero) :=
  fun _ hx _ hy hxy ↦ sub_lt_sub_left (strictAntiOn_besselJ_zero_Icc hx hy hxy) 1

private lemma bijOn_one_sub_besselJ :
    Set.BijOn (fun x ↦ 1 - Real.besselJ 0 x) (Set.Icc 0 besselFirstZero) (Set.Icc 0 1) := by
  have h0 : 1 - Real.besselJ 0 0 = 0 := by simp
  have hj : 1 - Real.besselJ 0 besselFirstZero = 1 := by simp [besselJ_zero_besselFirstZero]
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, strictMonoOn_one_sub_besselJ.injOn, fun α hα ↦ ?_⟩
  · linarith [h0, strictMonoOn_one_sub_besselJ.monotoneOn ⟨le_rfl, besselFirstZero_pos.le⟩ hx hx.1]
  · linarith [hj, strictMonoOn_one_sub_besselJ.monotoneOn hx ⟨besselFirstZero_pos.le, le_rfl⟩ hx.2]
  · have hα' : α ∈ Set.Icc (1 - Real.besselJ 0 0) (1 - Real.besselJ 0 besselFirstZero) := by
      rwa [h0, hj]
    exact intermediate_value_Icc besselFirstZero_pos.le
      (continuous_const.sub continuous_besselJ_zero).continuousOn hα'

/-- Inverse on $[0, 1]$ of $x \mapsto 1 - J_0(x)$ restricted to $[0, j_0]$. -/
@[expose] def besselZeroInv (α : ℝ) : ℝ :=
  Function.invFunOn (fun x ↦ 1 - Real.besselJ 0 x) (Set.Icc 0 besselFirstZero) α

private lemma besselZeroInv_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    besselZeroInv α ∈ Set.Icc 0 besselFirstZero :=
  Function.invFunOn_mem (bijOn_one_sub_besselJ.surjOn hα)

private lemma one_sub_besselJ_besselZeroInv {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    1 - Real.besselJ 0 (besselZeroInv α) = α := bijOn_one_sub_besselJ.invOn_invFunOn.2 hα

private lemma besselZeroInv_one_sub_besselJ {x : ℝ} (hx : x ∈ Set.Icc 0 besselFirstZero) :
    besselZeroInv (1 - Real.besselJ 0 x) = x := bijOn_one_sub_besselJ.invOn_invFunOn.1 hx

@[simp, grind =] lemma besselZeroInv_zero : besselZeroInv 0 = 0 := by
  simpa using besselZeroInv_one_sub_besselJ ⟨le_rfl, besselFirstZero_pos.le⟩

@[simp, grind =] lemma besselZeroInv_one : besselZeroInv 1 = besselFirstZero := by
  simpa [besselJ_zero_besselFirstZero] using
    besselZeroInv_one_sub_besselJ ⟨besselFirstZero_pos.le, le_rfl⟩

private lemma strictMonoOn_besselZeroInv : StrictMonoOn besselZeroInv (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt; by_contra! hle
  linarith [one_sub_besselJ_besselZeroInv hα₁, one_sub_besselJ_besselZeroInv hα₂,
    strictMonoOn_one_sub_besselJ.monotoneOn
      (besselZeroInv_mem_Icc hα₂) (besselZeroInv_mem_Icc hα₁) hle]

private lemma continuousOn_besselZeroInv : ContinuousOn besselZeroInv (Set.Icc 0 1) := by
  rw [continuousOn_iff_isClosed]
  refine fun C hC ↦ ⟨(fun x ↦ 1 - Real.besselJ 0 x) '' (C ∩ Set.Icc 0 besselFirstZero),
    ((isCompact_Icc.inter_left hC).image
      (continuous_const.sub continuous_besselJ_zero)).isClosed, Set.ext fun α ↦
      ⟨fun ⟨hmem, hα⟩ ↦ ⟨⟨besselZeroInv α, ⟨hmem, besselZeroInv_mem_Icc hα⟩,
        one_sub_besselJ_besselZeroInv hα⟩, hα⟩, ?_⟩⟩
  rintro ⟨⟨x, ⟨hxC, hxI⟩, rfl⟩, hα⟩
  exact ⟨by simpa [besselZeroInv_one_sub_besselJ hxI] using hxC, hα⟩

/-- Transport cutoff $\beta(w, t, \alpha) = \mathrm{besselZeroInv}(\alpha)^2 / (4 (w t)^2)$. -/
@[expose] def transportBeta (w t α : ℝ) : ℝ := besselZeroInv α ^ 2 / (4 * (w * t) ^ 2)

@[simp, grind =] lemma transportBeta_zero (w t : ℝ) : transportBeta w t 0 = 0 := by
  simp [transportBeta]

@[simp, grind =] lemma transportBeta_one (w t : ℝ) :
    transportBeta w t 1 = besselFirstZero ^ 2 / (4 * (w * t) ^ 2) := by simp [transportBeta]

private lemma transportBeta_nonneg (w t α : ℝ) : 0 ≤ transportBeta w t α := by
  rw [transportBeta]; positivity

private lemma strictMonoOn_transportBeta_of_ne {w t : ℝ} (hwt : w * t ≠ 0) :
    StrictMonoOn (transportBeta w t) (Set.Icc 0 1) := fun _ hα₁ _ hα₂ hlt ↦ by
  have h1 := (besselZeroInv_mem_Icc hα₁).1; have h12 := strictMonoOn_besselZeroInv hα₁ hα₂ hlt
  exact div_lt_div_of_pos_right (by nlinarith) (by positivity)

/-- Continuity of `transportBeta w t` on $[0, 1]$. -/
theorem continuousOn_transportBeta (w t : ℝ) : ContinuousOn (transportBeta w t) (Set.Icc 0 1) :=
  (continuousOn_besselZeroInv.pow 2).div_const (4 * (w * t) ^ 2)

/-- Monotonicity of `transportBeta w t` on $[0, 1]$ for all $w, t \in \mathbb{R}$. -/
theorem monotoneOn_transportBeta (w t : ℝ) :
    MonotoneOn (transportBeta w t) (Set.Icc 0 1) := fun _ hα₁ _ hα₂ hle ↦ by
  have h1 := (besselZeroInv_mem_Icc hα₁).1
  have h12 := strictMonoOn_besselZeroInv.monotoneOn hα₁ hα₂ hle
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- Strict monotonicity of `transportBeta w t` on $[0, 1]$ when $w > 0$ and $t > 0$. -/
theorem strictMonoOn_transportBeta {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    StrictMonoOn (transportBeta w t) (Set.Icc 0 1) :=
  strictMonoOn_transportBeta_of_ne (mul_pos hw ht).ne'

/-- Defining Bessel cancellation equation $1 - J_0(2 w t \sqrt{\beta(w, t, \alpha)}) = \alpha$. -/
theorem one_sub_besselJ_transportBeta {w t α : ℝ} (hw : 0 < w) (ht : 0 < t)
    (hα : α ∈ Set.Icc 0 1) :
    1 - Real.besselJ 0 (2 * w * t * Real.sqrt (transportBeta w t α)) = α := by
  have hpos : 0 < 2 * w * t := by positivity
  rw [transportBeta, show 4 * (w * t) ^ 2 = (2 * w * t) ^ 2 by ring, ← div_pow,
    Real.sqrt_sq (div_nonneg (besselZeroInv_mem_Icc hα).1 hpos.le), mul_div_cancel₀ _ hpos.ne',
    one_sub_besselJ_besselZeroInv hα]

/-- For $w t > j_0 / 2$ and $\alpha \in (0, 1]$, $\beta \in (0, j_0^2 / (4 (w t)^2)]$. -/
theorem transportBeta_mem_Ioc {w t α : ℝ} (hwt : besselFirstZero / 2 < w * t)
    (hα : α ∈ Set.Ioc 0 1) :
    transportBeta w t α ∈ Set.Ioc 0 (besselFirstZero ^ 2 / (4 * (w * t) ^ 2)) := by
  have hne : w * t ≠ 0 := (lt_trans (half_pos besselFirstZero_pos) hwt).ne'
  exact ⟨transportBeta_zero w t ▸ strictMonoOn_transportBeta_of_ne hne ⟨le_rfl, zero_le_one⟩
      ⟨hα.1.le, hα.2⟩ hα.1,
    transportBeta_one w t ▸ monotoneOn_transportBeta w t ⟨hα.1.le, hα.2⟩ ⟨zero_le_one, le_rfl⟩ hα.2⟩

/-- For $w t > j_0 / 2$ and $\alpha \in [0, 1]$, `transportBeta w t α < 1`. -/
theorem transportBeta_lt_one {w t α : ℝ} (hwt : besselFirstZero / 2 < w * t)
    (hα : α ∈ Set.Icc 0 1) : transportBeta w t α < 1 := by
  have hb := besselZeroInv_mem_Icc hα
  have hpos : 0 < 2 * (w * t) := lt_trans besselFirstZero_pos (by linarith)
  rw [transportBeta, div_lt_one (by nlinarith)]; nlinarith [hb.1, hb.2, besselFirstZero_pos]

/-- For $w t > j_0 / 2$ and $\alpha \in (0, 1)$, $\beta \in (0, j_0^2 / (4 (w t)^2))$. -/
theorem transportBeta_mem_Ioo {w t α : ℝ} (hwt : besselFirstZero / 2 < w * t)
    (hα : α ∈ Set.Ioo 0 1) :
    transportBeta w t α ∈ Set.Ioo 0 (besselFirstZero ^ 2 / (4 * (w * t) ^ 2)) := by
  have hne : w * t ≠ 0 := (lt_trans (half_pos besselFirstZero_pos) hwt).ne'
  exact ⟨(transportBeta_mem_Ioc hwt ⟨hα.1, hα.2.le⟩).1,
    transportBeta_one w t ▸ strictMonoOn_transportBeta_of_ne hne ⟨hα.1.le, hα.2.le⟩
      ⟨zero_le_one, le_rfl⟩ hα.2⟩

/-- Polar cutoff angle $\arccos(2 \beta(w, t, 1) - 1) \in (0, \pi)$ for $w t > j_0 / 2$. -/
theorem arccos_two_mul_transportBeta_one_sub_one_mem_Ioo {w t : ℝ}
    (hwt : besselFirstZero / 2 < w * t) :
    Real.arccos (2 * transportBeta w t 1 - 1) ∈ Set.Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr (by linarith [transportBeta_lt_one hwt ⟨zero_le_one, le_rfl⟩]),
    Real.arccos_lt_pi.mpr (by linarith [(transportBeta_mem_Ioc hwt ⟨zero_lt_one, le_rfl⟩).1])⟩

private lemma mul_sq_transportBeta_lt {w t α : ℝ} (hw : 0 < w) (ht : 0 < t)
    (hα : α ∈ Set.Icc 0 1) :
    (w * t) ^ 2 * transportBeta w t α ^ 2 < (625 / 256) / (w * t) ^ 2 := by
  have hβ_ub : transportBeta w t α ≤ besselFirstZero ^ 2 / (4 * (w * t) ^ 2) :=
    transportBeta_one w t ▸ monotoneOn_transportBeta w t hα ⟨zero_le_one, le_rfl⟩ hα.2
  have hj2 : besselFirstZero ^ 2 < (5 / 2) ^ 2 := by
    nlinarith [besselFirstZero_pos, besselFirstZero_lt_five_div_two]
  calc _ ≤ (w * t) ^ 2 * (besselFirstZero ^ 2 / (4 * (w * t) ^ 2)) ^ 2 := by
        have := transportBeta_nonneg w t α; gcongr
    _ = (besselFirstZero ^ 4 / 16) / (w * t) ^ 2 := by
        have hne : w * t ≠ 0 := (mul_pos hw ht).ne'; field_simp [hne]; ring
    _ < (625 / 256) / (w * t) ^ 2 := div_lt_div_of_pos_right (by nlinarith) (by positivity)

/-! ### 2. Smooth Reduced-Bessel Representation and Exact Kernel Identity for $A(\beta)$ -/

private lemma besselJ_zero_mul_sqrt {c u : ℝ} (hu : 0 ≤ u) :
    Real.besselJ 0 (c * Real.sqrt u) = Real.besselJReduced 0 (c ^ 2 * u) := by
  simpa [mul_pow, Real.sq_sqrt hu] using
    Real.besselJ_natCast_eq_pow_mul_besselJReduced 0 (c * Real.sqrt u)

private lemma hasDerivAt_besselJReduced_zero (y : ℝ) :
    HasDerivAt (Real.besselJReduced 0) (-Real.besselJReduced 1 y / 4) y := by
  have hq : HasDerivAt (fun z : ℝ ↦ -z / 4) (-1 / 4) y := by
    simpa [neg_div] using ((hasDerivAt_id' y).neg.div_const 4)
  refine (((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 1 (-y / 4)).comp y hq
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_apply]; rw [Real.besselJReduced_def]
    exact congrArg Complex.re (congrArg₂ _ (by simp) (by push_cast; ring))
  · rw [Real.besselJReduced_def, show ((-y / 4 : ℝ) : ℂ) = -(y : ℂ) / 4 by push_cast; ring]
    norm_num; ring

private lemma abs_besselJReduced_one_le_one {y : ℝ} (hy : 0 ≤ y) :
    |Real.besselJReduced 1 y| ≤ 1 := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [Real.besselJReduced_zero]
  · have hr : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have hfac : Real.besselJ 1 (Real.sqrt y) = (Real.sqrt y / 2) * Real.besselJReduced 1 y := by
      simpa [Real.sq_sqrt hy] using Real.besselJ_natCast_eq_pow_mul_besselJReduced 1 (Real.sqrt y)
    have hb := Real.abs_besselJ_le_div_Gamma (by norm_num : (-1 / 2 : ℝ) < 1) hr
    rw [Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one, hfac, abs_mul,
      abs_of_pos (half_pos hr)] at hb
    exact le_of_mul_le_mul_left (by simpa using hb) (half_pos hr)

private lemma besselJ_one_div_sqrt_eq {w u : ℝ} (hu : 0 < u) :
    Real.besselJ 1 (w * Real.sqrt u) / Real.sqrt u =
      (w / 2) * Real.besselJReduced 1 (w ^ 2 * u) := by
  have h := Real.besselJ_natCast_eq_pow_mul_besselJReduced 1 (w * Real.sqrt u)
  rw [Nat.cast_one, pow_one, mul_pow, Real.sq_sqrt hu.le] at h
  rw [h]; field_simp [(Real.sqrt_pos.mpr hu).ne']

private lemma abs_besselJ_one_div_sqrt_le (w u : ℝ) :
    |Real.besselJ 1 (w * Real.sqrt u) / Real.sqrt u| ≤ |w| / 2 := by
  rcases le_or_gt u 0 with hu | hu
  · rw [Real.sqrt_eq_zero_of_nonpos hu, div_zero, abs_zero]; positivity
  · rw [besselJ_one_div_sqrt_eq hu, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_of_le_one_right (by positivity)
      (abs_besselJReduced_one_le_one (mul_nonneg (sq_nonneg w) hu.le))

private lemma kernelTau_eq_smooth {w t β τ : ℝ} (ht : 0 ≤ t) (hβ : β ≤ 1)
    (hτ : τ ∈ Set.Ioo 0 (2 * β * t)) : kernelTau w t τ = smoothKernelTau w t τ := by
  have h2t : τ < 2 * t := lt_of_lt_of_le hτ.2 (by nlinarith [ht, hβ])
  dsimp [kernelTau, smoothKernelTau]; rw [besselJ_one_div_sqrt_eq (by nlinarith [hτ.1, h2t])]

private lemma ae_uIoc_mem_Ioo {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc a b → x ∈ Set.Ioo a b := by
  filter_upwards [show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b by rw [ae_iff]; simp] with x hx hmem
  rw [Set.uIoc_of_le hab] at hmem; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_mem_Ioo hab] with x hx hmem using hfg x (hx hmem)

private lemma intervalIntegrable_of_eq_on_Ioo {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : Continuous g)
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) : IntervalIntegrable f volume a b := by
  refine (hg.intervalIntegrable (μ := volume) a b).congr_ae
    ((ae_restrict_iff' (s := Set.uIoc a b) measurableSet_uIoc).mpr ?_)
  filter_upwards [ae_uIoc_mem_Ioo hab] with x hx hmem using (hfg x (hx hmem)).symm

private lemma continuous_smoothKernelTau (w t : ℝ) : Continuous (smoothKernelTau w t) := by
  unfold smoothKernelTau; fun_prop

private lemma integral_tau_two_mul (β t : ℝ) :
    (∫ τ in (0 : ℝ)..(2 * β * t), τ) = 2 * β ^ 2 * t ^ 2 := by
  linarith [integral_id (a := (0 : ℝ)) (b := 2 * β * t),
    show ((2 * β * t) ^ 2 - 0 ^ 2) / 2 = 2 * β ^ 2 * t ^ 2 by ring]

/-- Kernel integral $A(w, t, \beta)$ on $[0, 2\beta t]$. -/
@[expose] def transportKernelA (w t β : ℝ) : ℝ :=
  (w / 2) * ∫ τ in (0 : ℝ)..(2 * β * t),
    Real.besselJ 1 (w * Real.sqrt (2 * t * τ - τ ^ 2)) /
      Real.sqrt (2 * t * τ - τ ^ 2) * (2 * t - τ)

/-- Exact calculus decomposition of `transportKernelA` isolating
$1 - J_0(2 w t \sqrt{\beta(1 - \beta)})$ plus a smooth $O((w t)^2 \beta^2)$ remainder integral. -/
theorem transportKernelA_eq_sub_besselJ_add {w t β : ℝ} (ht : 0 ≤ t) (hβ : β ∈ Set.Icc 0 1) :
    transportKernelA w t β =
      1 - Real.besselJ 0 (2 * w * t * Real.sqrt (β * (1 - β))) +
        (w ^ 2 / 4) * ∫ τ in (0 : ℝ)..(2 * β * t),
          Real.besselJReduced 1 (w ^ 2 * (2 * t * τ - τ ^ 2)) * τ := by
  have hab : 0 ≤ 2 * β * t := mul_nonneg (mul_nonneg zero_le_two hβ.1) ht
  have hker : transportKernelA w t β = (w / 2) * ∫ τ in (0 : ℝ)..(2 * β * t), kernelTau w t τ := rfl
  rw [hker, intervalIntegral_congr_Ioo hab fun τ hτ ↦ kernelTau_eq_smooth ht hβ.2 hτ,
    ← intervalIntegral.integral_const_mul]
  have hc1 : Continuous (fun τ : ℝ ↦
      (w ^ 2 / 4) * Real.besselJReduced 1 (w ^ 2 * (2 * t * τ - τ ^ 2)) * (2 * t - 2 * τ)) := by
    fun_prop
  have hc2 : Continuous (fun τ : ℝ ↦
      (w ^ 2 / 4) * (Real.besselJReduced 1 (w ^ 2 * (2 * t * τ - τ ^ 2)) * τ)) := by fun_prop
  rw [(intervalIntegral.integral_congr fun τ _ ↦ show (w / 2) * smoothKernelTau w t τ =
      (w ^ 2 / 4) * Real.besselJReduced 1 (w ^ 2 * (2 * t * τ - τ ^ 2)) * (2 * t - 2 * τ) +
      (w ^ 2 / 4) * (Real.besselJReduced 1 (w ^ 2 * (2 * t * τ - τ ^ 2)) * τ) by
        dsimp [smoothKernelTau]; ring).trans
      (intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) _ _)
        (hc2.intervalIntegrable (μ := volume) _ _)), intervalIntegral.integral_const_mul]
  congr 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ ↦ -Real.besselJReduced 0 (w ^ 2 * (2 * t * τ - τ ^ 2)))
    (f' := fun τ : ℝ ↦
      (w ^ 2 / 4) * Real.besselJReduced 1 (w ^ 2 * (2 * t * τ - τ ^ 2)) * (2 * t - 2 * τ))
    (a := (0 : ℝ)) (b := 2 * β * t) (fun τ _ ↦ by
      have hpoly : HasDerivAt (fun τ' : ℝ ↦ w ^ 2 * (2 * t * τ' - τ' ^ 2))
          (w ^ 2 * (2 * t - 2 * τ)) τ :=
        ((((hasDerivAt_id' τ).const_mul (2 * t)).sub (hasDerivAt_pow 2 τ)).const_mul
          (w ^ 2)).congr_deriv (by ring)
      exact (((hasDerivAt_besselJReduced_zero _).comp τ hpoly).neg).congr_deriv (by ring))
    (hc1.intervalIntegrable (μ := volume) _ _)
  rw [hftc, besselJ_zero_mul_sqrt (mul_nonneg hβ.1 (sub_nonneg.mpr hβ.2)),
    show (2 * w * t) ^ 2 * (β * (1 - β)) = w ^ 2 * (2 * t * (2 * β * t) - (2 * β * t) ^ 2) by ring,
    show w ^ 2 * (2 * t * 0 - 0 ^ 2) = 0 by ring, Real.besselJReduced_zero]; norm_num; ring

private lemma abs_transportKernelA_sub_one_sub_besselJ_le {w t β : ℝ} (ht : 0 ≤ t)
    (hβ : β ∈ Set.Icc 0 1) :
    |transportKernelA w t β - (1 - Real.besselJ 0 (2 * w * t * Real.sqrt β))| ≤
      (3 / 2) * (w * t) ^ 2 * β ^ 2 := by
  rw [transportKernelA_eq_sub_besselJ_add ht hβ,
    besselJ_zero_mul_sqrt (mul_nonneg hβ.1 (sub_nonneg.mpr hβ.2)), besselJ_zero_mul_sqrt hβ.1]
  set a := (2 * w * t) ^ 2 * (β * (1 - β)); set b := (2 * w * t) ^ 2 * β
  set rem := (w ^ 2 / 4) * ∫ τ in (0 : ℝ)..(2 * β * t),
    Real.besselJReduced 1 (w ^ 2 * (2 * t * τ - τ ^ 2)) * τ
  have ha_nn : 0 ≤ a := mul_nonneg (sq_nonneg _) (mul_nonneg hβ.1 (sub_nonneg.mpr hβ.2))
  have hb_nn : 0 ≤ b := mul_nonneg (sq_nonneg (2 * w * t)) hβ.1
  have hab_diff : b - a = 4 * (w * t) ^ 2 * β ^ 2 := by dsimp [a, b]; ring
  have hlip : |Real.besselJReduced 0 b - Real.besselJReduced 0 a| ≤ (w * t) ^ 2 * β ^ 2 := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.Ici (0 : ℝ))
      (f := Real.besselJReduced 0) (C := 1 / 4)
      (fun y _ ↦ (hasDerivAt_besselJReduced_zero y).differentiableAt) (fun y hy ↦ by
        rw [(hasDerivAt_besselJReduced_zero y).deriv, Real.norm_eq_abs, abs_div, abs_neg,
          show |(4 : ℝ)| = 4 by norm_num]
        linarith [abs_besselJReduced_one_le_one hy]) (convex_Ici 0) ha_nn hb_nn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hab_diff,
      abs_of_nonneg (by positivity : 0 ≤ 4 * (w * t) ^ 2 * β ^ 2)] at hmvt
    linarith
  have h2βt : 0 ≤ 2 * β * t := mul_nonneg (mul_nonneg zero_le_two hβ.1) ht
  have hint : |rem| ≤ (1 / 2) * (w * t) ^ 2 * β ^ 2 := by
    dsimp only [rem]
    have hle : |∫ τ in (0 : ℝ)..(2 * β * t),
        Real.besselJReduced 1 (w ^ 2 * (2 * t * τ - τ ^ 2)) * τ| ≤ ∫ τ in (0 : ℝ)..(2 * β * t), τ :=
      (intervalIntegral.abs_integral_le_integral_abs h2βt).trans
        (intervalIntegral.integral_mono_on h2βt
          (Continuous.intervalIntegrable (by fun_prop) (μ := volume) _ _)
          (continuous_id.intervalIntegrable (μ := volume) _ _) fun τ hτ ↦ by
          have hτ2t : τ ≤ 2 * t := hτ.2.trans (by nlinarith [hβ.2])
          rw [abs_mul, abs_of_nonneg hτ.1]
          exact mul_le_of_le_one_left hτ.1
            (abs_besselJReduced_one_le_one (mul_nonneg (sq_nonneg w) (by nlinarith [hτ.1, hτ2t]))))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 / 4)]
    exact (mul_le_mul_of_nonneg_left (hle.trans_eq (integral_tau_two_mul β t))
      (by positivity)).trans_eq (by ring)
  rw [show 1 - Real.besselJReduced 0 a + rem - (1 - Real.besselJReduced 0 b) =
      (Real.besselJReduced 0 b - Real.besselJReduced 0 a) + rem by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Numerical bound $|A(w, t, \mathrm{transportBeta}(w, t, \alpha)) - \alpha| < 4 / (w t)^2$. -/
theorem abs_transportKernelA_transportBeta_sub_lt {w t α : ℝ} (hw : 0 < w) (ht : 0 < t)
    (hwt : besselFirstZero / 2 < w * t) (hα : α ∈ Set.Icc 0 1) :
    |transportKernelA w t (transportBeta w t α) - α| < 4 / (w * t) ^ 2 := by
  have h1 := abs_transportKernelA_sub_one_sub_besselJ_le (w := w) ht.le
    ⟨transportBeta_nonneg w t α, (transportBeta_lt_one hwt hα).le⟩
  rw [one_sub_besselJ_transportBeta hw ht hα] at h1
  calc |transportKernelA w t (transportBeta w t α) - α|
      ≤ (3 / 2) * ((w * t) ^ 2 * transportBeta w t α ^ 2) := by linarith
    _ < (3 / 2) * ((625 / 256) / (w * t) ^ 2) :=
        mul_lt_mul_of_pos_left (mul_sq_transportBeta_lt hw ht hα) (by norm_num)
    _ < 4 / (w * t) ^ 2 := by
        rw [show (3 / 2 : ℝ) * ((625 / 256) / (w * t) ^ 2) = (1875 / 512) / (w * t) ^ 2 by ring]
        exact div_lt_div_of_pos_right (by norm_num) (by positivity)

/-! ### 3. Wave-Packet Profile Bounds, Exact Decomposition, and Transport-Cancellation Estimate -/

/-- Oscillatory Gaussian wave-packet profile $\phi(x) = f_\sigma(x) e^{i p_0 w x}$. -/
@[expose] def transportProfile (w p₀ σ x : ℝ) : ℂ :=
  (gaussianAmp σ x : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (x : ℂ))

/-- Remainder integral $B(\beta, w, p_0, \sigma, t, s)$ in $\psi_+ - \tilde{\psi}_+$. -/
@[expose] def transportRemainderB (β w p₀ σ t s : ℝ) : ℂ :=
  -((w / 2 : ℝ) : ℂ) * ∫ τ in (0 : ℝ)..(2 * β * t),
    ((Real.besselJ 1 (w * Real.sqrt (2 * t * τ - τ ^ 2)) /
        Real.sqrt (2 * t * τ - τ ^ 2) * (2 * t - τ) : ℝ) : ℂ) *
      (transportProfile w p₀ σ (s + t - τ) - transportProfile w p₀ σ (s + t))

private lemma continuous_gaussianAmp (σ : ℝ) : Continuous (gaussianAmp σ) := by
  rw [funext (gaussianAmp_def σ)]; fun_prop

private lemma continuous_transportProfile (w p₀ σ : ℝ) : Continuous (transportProfile w p₀ σ) := by
  unfold transportProfile
  exact (Complex.continuous_ofReal.comp (continuous_gaussianAmp σ)).mul (by fun_prop)

private lemma intervalIntegrable_diracIntegrand {w p₀ σ t s a b : ℝ}
    (ha : s - t ≤ a) (hab : a ≤ b) (hb : b ≤ s + t) :
    IntervalIntegrable (diracIntegrand w p₀ σ t s) volume a b :=
  intervalIntegrable_of_eq_on_Ioo hab
    (g := fun σ' ↦ (smoothKernelTau w t (s + t - σ') : ℂ) * transportProfile w p₀ σ σ')
    ((Complex.continuous_ofReal.comp ((continuous_smoothKernelTau w t).comp
      (continuous_const.sub continuous_id))).mul (continuous_transportProfile w p₀ σ))
    fun σ' hσ' ↦ by
      have h1 := lt_of_le_of_lt ha hσ'.1; have h2 := lt_of_lt_of_le hσ'.2 hb
      dsimp [diracIntegrand, smoothKernelTau, transportProfile]
      rw [show 2 * t * (s + t - σ') - (s + t - σ') ^ 2 = t ^ 2 - (s - σ') ^ 2 by ring,
        show 2 * t - (s + t - σ') = t - (s - σ') by ring,
        besselJ_one_div_sqrt_eq (by nlinarith), mul_assoc]

private lemma intervalIntegrable_kernelTau_mul {w t β : ℝ} (ht : 0 ≤ t) (hβ : β ∈ Set.Icc 0 1)
    {g : ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable (fun τ ↦ (kernelTau w t τ : ℂ) * g τ) volume 0 (2 * β * t) :=
  intervalIntegrable_of_eq_on_Ioo (mul_nonneg (mul_nonneg zero_le_two hβ.1) ht)
    ((Complex.continuous_ofReal.comp (continuous_smoothKernelTau w t)).mul hg)
    fun _ hτ ↦ by rw [kernelTau_eq_smooth ht hβ.2 hτ]; rfl

/-- Exact decomposition $\psi_+ - \tilde{\psi}_+ = (\alpha - A(w, t, \beta)) \phi(s + t) + B$. -/
theorem psiPlus_sub_tildePsiPlus_eq {w p₀ σ t s α β : ℝ} (ht : 0 ≤ t) (hβ : β ∈ Set.Icc 0 1) :
    psiPlus w p₀ σ t s - tildePsiPlus α β w p₀ σ t s =
      ((α - transportKernelA w t β : ℝ) : ℂ) * transportProfile w p₀ σ (s + t) +
        transportRemainderB β w p₀ σ t s := by
  set c := s + t - 2 * t * β
  have h1 : s - t ≤ c := by dsimp [c]; nlinarith [hβ.2, ht]
  have h2 : c ≤ s + t := by dsimp [c]; nlinarith [hβ.1, ht]
  rw [psiPlus_eq, tildePsiPlus_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_diracIntegrand le_rfl h1 h2)
    (intervalIntegrable_diracIntegrand h1 h2 le_rfl)]
  have hsub := intervalIntegral.integral_comp_sub_left (diracIntegrand w p₀ σ t s)
    (s + t) (a := (0 : ℝ)) (b := 2 * β * t)
  rw [show s + t - 2 * β * t = c by dsimp [c]; ring, sub_zero] at hsub
  have hcov : (∫ σ' in c..(s + t), diracIntegrand w p₀ σ t s σ') =
      (∫ τ in (0 : ℝ)..(2 * β * t), (kernelTau w t τ : ℂ) *
        (transportProfile w p₀ σ (s + t - τ) - transportProfile w p₀ σ (s + t))) +
      ((∫ τ in (0 : ℝ)..(2 * β * t), kernelTau w t τ : ℝ) : ℂ) *
        transportProfile w p₀ σ (s + t) := by
    rw [← hsub, (intervalIntegral.integral_congr fun τ _ ↦ show
        diracIntegrand w p₀ σ t s (s + t - τ) =
          (kernelTau w t τ : ℂ) *
            (transportProfile w p₀ σ (s + t - τ) - transportProfile w p₀ σ (s + t)) +
          (kernelTau w t τ : ℂ) * transportProfile w p₀ σ (s + t) by
        dsimp [diracIntegrand, kernelTau, transportProfile]
        rw [show t ^ 2 - (s - (s + t - τ)) ^ 2 = 2 * t * τ - τ ^ 2 by ring,
          show t - (s - (s + t - τ)) = 2 * t - τ by ring]; ring).trans
      (intervalIntegral.integral_add (intervalIntegrable_kernelTau_mul ht hβ
          (((continuous_transportProfile w p₀ σ).comp
            (continuous_const.sub continuous_id)).sub continuous_const))
        (intervalIntegrable_kernelTau_mul ht hβ continuous_const)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  have hc_eq : s + t - 2 * t * β = c := rfl
  rw [hc_eq, add_comm t s, hcov]
  dsimp only [transportRemainderB, transportKernelA, kernelTau, transportProfile]; push_cast; ring

private lemma gaussianAmp_prefactor_le {σ : ℝ} (hσ : 0 < σ) :
    (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) ≤ 1 / Real.sqrt σ := by
  have h2 : (2 * Real.pi) ^ (-(1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le,
    show ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 4) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hσ.le,
    ← Real.sqrt_eq_rpow, one_div]
  exact mul_le_of_le_one_left (by positivity) h2

private lemma gaussianAmp_nonneg {σ : ℝ} (x : ℝ) : 0 ≤ gaussianAmp σ x := by
  rw [gaussianAmp_def]; positivity

private lemma gaussianAmp_le_inv_sqrt {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianAmp σ x ≤ 1 / Real.sqrt σ := by
  rw [gaussianAmp_def]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)))).trans
    (gaussianAmp_prefactor_le hσ)

private lemma norm_exp_phase (w p₀ x : ℝ) :
    ‖Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show I * (p₀ : ℂ) * (w : ℂ) * (x : ℂ) = ((p₀ * w * x : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_transportProfile_eq (w p₀ σ x : ℝ) :
    ‖transportProfile w p₀ σ x‖ = gaussianAmp σ x := by
  rw [transportProfile, norm_mul, norm_exp_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (gaussianAmp_nonneg x)]

private lemma hasDerivAt_transportProfile {w p₀ σ : ℝ} (x : ℝ) :
    HasDerivAt (transportProfile w p₀ σ)
      (((-x / (2 * σ ^ 2) * gaussianAmp σ x : ℝ) : ℂ) *
          Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (x : ℂ)) +
        (gaussianAmp σ x : ℂ) *
          (I * (p₀ : ℂ) * (w : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (x : ℂ)))) x := by
  have hq : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (4 * σ ^ 2)) (-x / (2 * σ ^ 2)) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const (4 * σ ^ 2)) using 1; ring
  have hg : HasDerivAt (gaussianAmp σ) (-x / (2 * σ ^ 2) * gaussianAmp σ x) x :=
    ((((Real.hasDerivAt_exp _).comp x hq).const_mul
      ((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (gaussianAmp_def σ y).symm)).congr_deriv
      (by rw [gaussianAmp_def]; ring)
  have hl : HasDerivAt (fun y : ℝ ↦ I * (p₀ : ℂ) * (w : ℂ) * (y : ℂ))
      (I * (p₀ : ℂ) * (w : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I * (p₀ : ℂ) * (w : ℂ))
  exact hg.ofReal_comp.mul (((Complex.hasDerivAt_exp _).comp x hl).congr_deriv (by ring))

private lemma norm_deriv_transportProfile_le_div {w p₀ σ : ℝ} (hσ : 0 < σ) (hw : 0 ≤ w) (x : ℝ) :
    ‖deriv (transportProfile w p₀ σ) x‖ ≤
      1 / (σ * Real.sqrt σ) + w * |p₀| / Real.sqrt σ := by
  rw [(hasDerivAt_transportProfile x).deriv]
  have h1 : ‖((-x / (2 * σ ^ 2) * gaussianAmp σ x : ℝ) : ℂ) *
      Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (x : ℂ))‖ ≤ 1 / (σ * Real.sqrt σ) := by
    rw [norm_mul, norm_exp_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
      abs_neg, abs_of_pos (by positivity : 0 < 2 * σ ^ 2), abs_of_nonneg (gaussianAmp_nonneg x),
      gaussianAmp_def]
    set u := |x| / (2 * σ)
    have hue : u * Real.exp (-x ^ 2 / (4 * σ ^ 2)) ≤ 1 := by
      rw [show -x ^ 2 / (4 * σ ^ 2) = -(u ^ 2) by dsimp [u]; rw [div_pow, sq_abs]; ring,
        Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith [sq_nonneg (u - 1), Real.add_one_le_exp (u ^ 2), show 0 ≤ u by positivity]
    rw [show |x| / (2 * σ ^ 2) * ((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) *
          Real.exp (-x ^ 2 / (4 * σ ^ 2))) =
        (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) * (1 / σ) *
          (u * Real.exp (-x ^ 2 / (4 * σ ^ 2))) by dsimp [u]; field_simp [hσ.ne']]
    exact ((by gcongr; exact gaussianAmp_prefactor_le hσ :
      _ ≤ (1 / Real.sqrt σ) * (1 / σ) * 1)).trans_eq (by ring)
  have h2 : ‖(gaussianAmp σ x : ℂ) *
      (I * (p₀ : ℂ) * (w : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (x : ℂ)))‖ ≤
      w * |p₀| / Real.sqrt σ := by
    simp only [norm_mul, norm_exp_phase, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (gaussianAmp_nonneg x), abs_of_nonneg hw, one_mul, mul_one]
    exact (mul_le_mul_of_nonneg_right (gaussianAmp_le_inv_sqrt hσ x) (by positivity)).trans_eq
      (by ring)
  exact (norm_add_le _ _).trans (by linarith)

/-- Uniform global derivative bound $\|\phi'(x)\| \le \sigma^{-3/2} + w |p_0| \sigma^{-1/2}$. -/
theorem norm_deriv_transportProfile_le {w p₀ σ : ℝ} (hσ : 0 < σ) (hw : 0 ≤ w) (x : ℝ) :
    ‖deriv (transportProfile w p₀ σ) x‖ ≤
      σ ^ (-(3 / 2 : ℝ)) + w * |p₀| * σ ^ (-(1 / 2 : ℝ)) := by
  have h1 : σ ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt σ := by
    rw [Real.rpow_neg hσ.le, ← Real.sqrt_eq_rpow, one_div]
  have h3 : σ ^ (-(3 / 2 : ℝ)) = 1 / (σ * Real.sqrt σ) := by
    rw [show (-(3 / 2 : ℝ)) = -1 + -(1 / 2 : ℝ) by ring, Real.rpow_add hσ, Real.rpow_neg_one, h1]
    field_simp [hσ.ne']
  exact (norm_deriv_transportProfile_le_div hσ hw x).trans_eq (by rw [h3, h1]; ring)

/-- Uniform bound $\|B\| \le t (\frac{1}{\sigma \sqrt{\sigma}} + \frac{w |p_0|}{\sqrt{\sigma}})
(w t)^2 \beta^2$ for $w \ge 0$, $\sigma > 0$, $t \ge 0$, and $\beta \in [0, 1]$. -/
theorem norm_transportRemainderB_le {β w p₀ σ t : ℝ} (hw : 0 ≤ w) (hσ : 0 < σ) (ht : 0 ≤ t)
    (hβ : β ∈ Set.Icc 0 1) (s : ℝ) :
    ‖transportRemainderB β w p₀ σ t s‖ ≤
      t * (1 / (σ * Real.sqrt σ) + w * |p₀| / Real.sqrt σ) * (w * t) ^ 2 * β ^ 2 := by
  set M := 1 / (σ * Real.sqrt σ) + w * |p₀| / Real.sqrt σ
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have h2βt : 0 ≤ 2 * β * t := mul_nonneg (mul_nonneg zero_le_two hβ.1) ht
  have hB : transportRemainderB β w p₀ σ t s = -((w / 2 : ℝ) : ℂ) * ∫ τ in (0 : ℝ)..(2 * β * t),
      (kernelTau w t τ : ℂ) *
        (transportProfile w p₀ σ (s + t - τ) - transportProfile w p₀ σ (s + t)) := rfl
  rw [hB, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hint : ‖∫ τ in (0 : ℝ)..(2 * β * t), (kernelTau w t τ : ℂ) *
        (transportProfile w p₀ σ (s + t - τ) - transportProfile w p₀ σ (s + t))‖ ≤
      ∫ τ in (0 : ℝ)..(2 * β * t), (w * t * M) * τ := by
    refine intervalIntegral.norm_integral_le_of_norm_le h2βt ?_
      ((continuous_id.const_mul _).intervalIntegrable (μ := volume) _ _)
    filter_upwards with τ hτ
    have hτ2t : τ ≤ 2 * t := hτ.2.trans (by nlinarith [hβ.2])
    have hlip : ‖transportProfile w p₀ σ (s + t - τ) - transportProfile w p₀ σ (s + t)‖ ≤
        M * τ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hτ.1.le] using
        Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (s := Set.univ) (f := transportProfile w p₀ σ) (C := M)
          (fun x _ ↦ (hasDerivAt_transportProfile x).differentiableAt)
          (fun x _ ↦ norm_deriv_transportProfile_le_div hσ hw x)
          convex_univ (Set.mem_univ (s + t)) (Set.mem_univ (s + t - τ))
    have hker : |kernelTau w t τ| ≤ w * t := by
      dsimp [kernelTau]; rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * t - τ)]
      have hb := abs_besselJ_one_div_sqrt_le w (2 * t * τ - τ ^ 2); rw [abs_of_nonneg hw] at hb
      exact ((by gcongr; linarith [hτ.1] : _ ≤ (w / 2) * (2 * t))).trans_eq (by ring)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact ((by gcongr : _ ≤ (w * t) * (M * τ))).trans_eq (by ring)
  rw [intervalIntegral.integral_const_mul, integral_tau_two_mul] at hint
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)

private lemma psiPlus_sub_tildePsiPlus_lt_four {α w p₀ σ t : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hσ : 0 < σ) (hw : 0 < w) (ht : 0 < t) (hwt : besselFirstZero / 2 < w * t) (s : ℝ) :
    ‖psiPlus w p₀ σ t s - tildePsiPlus α (transportBeta w t α) w p₀ σ t s‖ <
      4 * (1 / (Real.sqrt σ * (w * t) ^ 2) + 1 / (σ * Real.sqrt σ * w ^ 2 * t) +
        |p₀| / (Real.sqrt σ * w * t)) := by
  set β := transportBeta w t α
  have hβ : β ∈ Set.Icc 0 1 := ⟨transportBeta_nonneg w t α, (transportBeta_lt_one hwt hα).le⟩
  rw [psiPlus_sub_tildePsiPlus_eq ht.le hβ]
  have hA_lt : ‖((α - transportKernelA w t β : ℝ) : ℂ) * transportProfile w p₀ σ (s + t)‖ <
      4 / (Real.sqrt σ * (w * t) ^ 2) := by
    rw [norm_mul, norm_transportProfile_eq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hlt := abs_transportKernelA_transportBeta_sub_lt hw ht hwt hα
    have hprof := gaussianAmp_le_inv_sqrt hσ (s + t)
    exact ((by gcongr : _ ≤ |transportKernelA w t β - α| * (1 / Real.sqrt σ)).trans_lt
      (mul_lt_mul_of_pos_right hlt (by positivity))).trans_eq (by ring)
  have hB_le : ‖transportRemainderB β w p₀ σ t s‖ ≤
      4 / (σ * Real.sqrt σ * w ^ 2 * t) + 4 * |p₀| / (Real.sqrt σ * w * t) := by
    have hb0 := norm_transportRemainderB_le (p₀ := p₀) hw.le hσ ht.le hβ s
    have hβ2 : (w * t) ^ 2 * β ^ 2 ≤ 4 / (w * t) ^ 2 :=
      (mul_sq_transportBeta_lt hw ht hα).le.trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    rw [mul_assoc] at hb0
    refine (hb0.trans (mul_le_mul_of_nonneg_left hβ2 (by positivity))).trans_eq ?_
    have hrt : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
    field_simp [hσ.ne', hrt, hw.ne', ht.ne']
  refine (norm_add_le _ _).trans_lt ?_
  linarith [show 4 * (1 / (Real.sqrt σ * (w * t) ^ 2) + 1 / (σ * Real.sqrt σ * w ^ 2 * t) +
      |p₀| / (Real.sqrt σ * w * t)) = 4 / (Real.sqrt σ * (w * t) ^ 2) +
      4 / (σ * Real.sqrt σ * w ^ 2 * t) + 4 * |p₀| / (Real.sqrt σ * w * t) by ring]

/-- Uniform three-term transport-cancellation bound for $\alpha \in (0, 1]$ and $w t > j_0 / 2$. -/
theorem psiPlus_sub_tildePsiPlus_le {α w p₀ σ t : ℝ} (hα : α ∈ Set.Ioc 0 1) (hσ : 0 < σ)
    (hw : 0 < w) (ht : 0 < t) (hwt : besselFirstZero / 2 < w * t) (s : ℝ) :
    ‖psiPlus w p₀ σ t s - tildePsiPlus α (transportBeta w t α) w p₀ σ t s‖ ≤
      4 * (1 / (Real.sqrt σ * (w * t) ^ 2) + 1 / (σ * Real.sqrt σ * w ^ 2 * t) +
        |p₀| / (Real.sqrt σ * w * t)) :=
  (psiPlus_sub_tildePsiPlus_lt_four ⟨hα.1.le, hα.2⟩ hσ hw ht hwt s).le

/-- Existential form of the uniform three-term transport-cancellation estimate. -/
theorem exists_psiPlus_sub_tildePsiPlus_le :
    ∃ C > 0, ∀ α ∈ Set.Ioc 0 1, ∀ σ > 0, ∀ p₀ s : ℝ, ∀ w > 0, ∀ t > 0,
      besselFirstZero / 2 < w * t →
        ‖psiPlus w p₀ σ t s - tildePsiPlus α (transportBeta w t α) w p₀ σ t s‖ ≤
          C * (1 / (Real.sqrt σ * (w * t) ^ 2) + 1 / (σ * Real.sqrt σ * w ^ 2 * t) +
            |p₀| / (Real.sqrt σ * w * t)) :=
  ⟨4, by norm_num, fun _ hα _ hσ p₀ s _ hw _ ht hwt ↦
    psiPlus_sub_tildePsiPlus_le (p₀ := p₀) hα hσ hw ht hwt s⟩

/-- Semiclassical transport-cancellation estimate: under
$1 \le w |p_0| \sigma$ and $1 \le |p_0| w t$,
$\|\psi_+ - \tilde{\psi}_+\| < 12 \frac{|p_0| / \sqrt{\sigma}}{w t}$. -/
theorem psiPlus_sub_tildePsiPlus_lt_semiclassical {α w p₀ σ t : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hσ : 0 < σ) (hw : 0 < w) (ht : 0 < t) (hwt : besselFirstZero / 2 < w * t)
    (hwpσ : 1 ≤ w * |p₀| * σ) (hwpt : 1 ≤ |p₀| * w * t) (s : ℝ) :
    ‖psiPlus w p₀ σ t s - tildePsiPlus α (transportBeta w t α) w p₀ σ t s‖ <
      12 * (|p₀| / Real.sqrt σ) / (w * t) := by
  have hlt := psiPlus_sub_tildePsiPlus_lt_four (p₀ := p₀) ⟨hα.1.le, hα.2⟩ hσ hw ht hwt s
  have hrt : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have h1 : 1 / (Real.sqrt σ * (w * t) ^ 2) ≤ |p₀| / (Real.sqrt σ * w * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [le_mul_of_one_le_left (by positivity : 0 ≤ Real.sqrt σ * w * t) hwpt,
      show (|p₀| * w * t) * (Real.sqrt σ * w * t) = |p₀| * (Real.sqrt σ * (w * t) ^ 2) by ring]
  have h2 : 1 / (σ * Real.sqrt σ * w ^ 2 * t) ≤ |p₀| / (Real.sqrt σ * w * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [le_mul_of_one_le_left (by positivity : 0 ≤ Real.sqrt σ * w * t) hwpσ,
      show (w * |p₀| * σ) * (Real.sqrt σ * w * t) = |p₀| * (σ * Real.sqrt σ * w ^ 2 * t) by ring]
  refine hlt.trans_le ?_
  rw [show 12 * (|p₀| / Real.sqrt σ) / (w * t) = 12 * (|p₀| / (Real.sqrt σ * w * t)) by ring]
  linarith

/-- Existential form of Lemma 3.1 in the semiclassical regime
($1 \le w |p_0| \sigma$ and $1 \le |p_0| w t$). -/
theorem lemma_trans_semiclassical :
    ∃ C > 0, ∀ {α σ p₀ s w t : ℝ}, α ∈ Set.Ioc 0 1 → 0 < σ → 0 < w → 0 < t →
      besselFirstZero / 2 < w * t → 1 ≤ w * |p₀| * σ → 1 ≤ |p₀| * w * t →
        ‖psiPlus w p₀ σ t s - tildePsiPlus α (transportBeta w t α) w p₀ σ t s‖ <
          C * (|p₀| / Real.sqrt σ) / (w * t) :=
  ⟨12, by norm_num, fun {_ _ _ s _ _} hα hσ hw ht hwt hwpσ hwpt ↦
    psiPlus_sub_tildePsiPlus_lt_semiclassical hα hσ hw ht hwt hwpσ hwpt s⟩

private lemma transportKernelA_le_of_nonneg {w t β : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hβ : β ∈ Set.Icc 0 1) :
    transportKernelA w t β ≤ (w * t) ^ 2 * β * (1 - β / 2) := by
  have hab : 0 ≤ 2 * β * t := mul_nonneg (mul_nonneg zero_le_two hβ.1) ht
  have hint_ker : IntervalIntegrable (kernelTau w t) volume 0 (2 * β * t) :=
    intervalIntegrable_of_eq_on_Ioo hab (continuous_smoothKernelTau w t) fun τ hτ ↦
      kernelTau_eq_smooth ht hβ.2 hτ
  have hint_ub : IntervalIntegrable (fun τ : ℝ ↦ (w / 2) * (2 * t - τ)) volume 0 (2 * β * t) :=
    ((continuous_const.sub continuous_id).const_mul (w / 2)).intervalIntegrable (μ := volume) _ _
  have hmono : (∫ τ in (0 : ℝ)..(2 * β * t), kernelTau w t τ) ≤
      ∫ τ in (0 : ℝ)..(2 * β * t), (w / 2) * (2 * t - τ) := by
    refine intervalIntegral.integral_mono_on hab hint_ker hint_ub fun τ hτ ↦ ?_
    have hτ2t : 0 ≤ 2 * t - τ := by nlinarith [hτ.2, hβ.2, ht]
    dsimp only [kernelTau]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg hτ2t]
    have hb := abs_besselJ_one_div_sqrt_le w (2 * t * τ - τ ^ 2)
    rw [abs_of_nonneg hw] at hb
    exact mul_le_mul_of_nonneg_right hb hτ2t
  have heval : (∫ τ in (0 : ℝ)..(2 * β * t), (w / 2) * (2 * t - τ)) =
      (w / 2) * (2 * t * (2 * β * t) - (2 * β * t) ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ ↦ 2 * t * τ - τ ^ 2 / 2) (f' := fun τ : ℝ ↦ 2 * t - τ)
      (fun τ _ ↦ ((((hasDerivAt_id' τ).const_mul (2 * t)).sub
        ((hasDerivAt_pow 2 τ).div_const 2)).congr_deriv (by ring)))
      ((continuous_const.sub continuous_id).intervalIntegrable _ _) |>.trans (by ring)
  change (w / 2) * ∫ τ in (0 : ℝ)..(2 * β * t), kernelTau w t τ ≤ _
  exact (mul_le_mul_of_nonneg_left (hmono.trans_eq heval) (by positivity)).trans_eq (by ring)

private lemma one_sub_transportKernelA_gt_of_thirteen_tenths {w t β : ℝ} (hw : 0 < w)
    (hwt : w * t = 13 / 10)
    (hβ : β ∈ Set.Ioc 0 (besselFirstZero ^ 2 / (4 * (w * t) ^ 2))) :
    1 / 8 < 1 - transportKernelA w t β := by
  have ht : 0 < t := by nlinarith
  have hj2 : besselFirstZero ^ 2 < (5 / 2) ^ 2 := by
    nlinarith [besselFirstZero_pos, besselFirstZero_lt_five_div_two]
  have hβ_ub : β < 625 / 676 := by
    refine hβ.2.trans_lt ?_
    rw [hwt]
    exact (div_lt_div_of_pos_right hj2 (by norm_num)).trans_eq (by norm_num)
  have hβ_Icc : β ∈ Set.Icc 0 1 := ⟨hβ.1.le, by linarith⟩
  have hA := transportKernelA_le_of_nonneg hw.le ht.le hβ_Icc
  rw [hwt] at hA
  have hquad : β * (1 - β / 2) ≤ (625 / 676) * (1 - (625 / 676) / 2) := by
    nlinarith [hβ.1, hβ_ub]
  have hnum : (13 / 10 : ℝ) ^ 2 * ((625 / 676) * (1 - (625 / 676) / 2)) < 7 / 8 := by norm_num
  linarith

/-- Case-1 refutation of the literal unguarded universal 1-term bound in Lemma 3.1
(`\label{lem:trans}`, `nptz_arxiv.tex:388–396`): even under all §3 standing assumptions (`w > Ω`
arbitrarily large, `p₀ ≠ 0`, `σ ∈ (0, 1)`, `1 ≤ w * |p₀| * σ`, `besselFirstZero / 2 < w * t`, and
`α = 1 ∈ (0, 1]`), without the omitted semiclassical lower bound `1 ≤ |p₀| * w * t` (as well as
`1 ≤ w * |p₀| * σ`), no universal constant `C > 0` satisfies the 1-term estimate for any
`β ∈ (0, j₀² / (4 (w t)²)]` (and note `transportBeta w t 1` attains the right endpoint
`j₀² / (4 (w t)²)`). -/
theorem not_exists_literal_lemma_trans_of_missing_wpt :
    ¬ ∃ C > 0, ∃ Ω > 0, ∀ {α σ p₀ s w t : ℝ}, α ∈ Set.Ioc 0 1 → σ ∈ Set.Ioo 0 1 →
      Ω < w → 0 < t → p₀ ≠ 0 → 1 ≤ w * |p₀| * σ → besselFirstZero / 2 < w * t →
      ∃ β ∈ Set.Ioc 0 (besselFirstZero ^ 2 / (4 * (w * t) ^ 2)),
        ‖psiPlus w p₀ σ t s - tildePsiPlus α β w p₀ σ t s‖ <
          C * (|p₀| / Real.sqrt σ) / (w * t) := by
  rintro ⟨C, hC, Ω, hΩ, hbd⟩
  let σ : ℝ := 1 / 2
  have hσ_mem : σ ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hσ : 0 < σ := hσ_mem.1
  have hg₀_pos : 0 < gaussianAmp σ 0 := by rw [gaussianAmp_def]; positivity
  let M₀ : ℝ := (13 / 10) * (1 / (σ * Real.sqrt σ) + 2 / Real.sqrt σ) * (13 / 10) ^ 2
  let R₀ : ℝ := C * (2 / Real.sqrt σ) / (13 / 10)
  let w : ℝ := max (max 1 (Ω + 1)) ((M₀ + R₀ + 1) / ((1 / 8) * gaussianAmp σ 0))
  have hw_gt_Ω : Ω < w :=
    lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one Ω) (le_max_right 1 _)) (le_max_left _ _)
  have hw_pos : 0 < w := hΩ.trans hw_gt_Ω
  have hw_big : (M₀ + R₀ + 1) / ((1 / 8) * gaussianAmp σ 0) ≤ w := le_max_right _ _
  let t : ℝ := 13 / (10 * w)
  have ht_pos : 0 < t := by positivity
  let p₀ : ℝ := 2 / w
  have hp₀_ne : p₀ ≠ 0 := by positivity
  have hp₀_abs : |p₀| = 2 / w := abs_of_pos (by positivity)
  have hwpσ : 1 ≤ w * |p₀| * σ := by
    rw [hp₀_abs]; dsimp [σ]; field_simp [hw_pos.ne']; norm_num
  have hwt_eq : w * t = 13 / 10 := by dsimp [t]; field_simp [hw_pos.ne']
  have hwt : besselFirstZero / 2 < w * t := by
    rw [hwt_eq]; linarith [besselFirstZero_lt_five_div_two]
  obtain ⟨β, hβ, hlt⟩ := hbd (α := 1) ⟨zero_lt_one, le_rfl⟩ hσ_mem hw_gt_Ω ht_pos hp₀_ne hwpσ hwt
    (s := -t)
  have hβ_ub : β < 1 := hβ.2.trans_lt (by
    have hj2 : besselFirstZero ^ 2 < (5 / 2) ^ 2 := by
      nlinarith [besselFirstZero_pos, besselFirstZero_lt_five_div_two]
    rw [hwt_eq]; exact (div_lt_div_of_pos_right hj2 (by norm_num)).trans (by norm_num))
  have hβ_Icc : β ∈ Set.Icc 0 1 := ⟨hβ.1.le, hβ_ub.le⟩
  have hde := psiPlus_sub_tildePsiPlus_eq (w := w) (p₀ := p₀) (σ := σ) (t := t) (s := -t)
    (α := 1) ht_pos.le hβ_Icc
  have hprof : ‖((1 - transportKernelA w t β : ℝ) : ℂ) *
      transportProfile w p₀ σ (-t + t)‖ = |1 - transportKernelA w t β| * gaussianAmp σ 0 := by
    rw [neg_add_cancel, norm_mul, norm_transportProfile_eq, Complex.norm_real, Real.norm_eq_abs]
  have h1A := one_sub_transportKernelA_gt_of_thirteen_tenths hw_pos hwt_eq hβ
  have hmain_lb : (1 / 8) * gaussianAmp σ 0 <
      ‖((1 - transportKernelA w t β : ℝ) : ℂ) * transportProfile w p₀ σ (-t + t)‖ := by
    rw [hprof, abs_of_pos (by linarith)]
    exact mul_lt_mul_of_pos_right h1A hg₀_pos
  have hB : ‖transportRemainderB β w p₀ σ t (-t)‖ ≤ M₀ / w := by
    have hb0 := norm_transportRemainderB_le (p₀ := p₀) hw_pos.le hσ ht_pos.le hβ_Icc (-t)
    have hwp : w * |p₀| = 2 := by rw [hp₀_abs]; field_simp [hw_pos.ne']
    have hβ2 : β ^ 2 ≤ 1 := by nlinarith [hβ.1, hβ_ub]
    have ht_eq : t = (13 / 10) / w := by dsimp [t]; ring
    refine hb0.trans ?_
    rw [hwp, hwt_eq, ht_eq]
    calc (13 / 10) / w * (1 / (σ * Real.sqrt σ) + 2 / Real.sqrt σ) * (13 / 10) ^ 2 * β ^ 2
        ≤ (13 / 10) / w * (1 / (σ * Real.sqrt σ) + 2 / Real.sqrt σ) * (13 / 10) ^ 2 * 1 := by
          gcongr
      _ = M₀ / w := by dsimp [M₀]; ring
  have hR_eq : C * (|p₀| / Real.sqrt σ) / (w * t) = R₀ / w := by
    rw [hp₀_abs, hwt_eq]; dsimp [R₀]; ring
  have hnorm_lb : ‖((1 - transportKernelA w t β : ℝ) : ℂ) *
      transportProfile w p₀ σ (-t + t)‖ - ‖transportRemainderB β w p₀ σ t (-t)‖ ≤
      ‖psiPlus w p₀ σ t (-t) - tildePsiPlus 1 β w p₀ σ t (-t)‖ := by
    have hsub := norm_sub_norm_le
      (((1 - transportKernelA w t β : ℝ) : ℂ) * transportProfile w p₀ σ (-t + t))
      (-transportRemainderB β w p₀ σ t (-t))
    rwa [sub_neg_eq_add, norm_neg, ← hde] at hsub
  have hsum_lt : M₀ + R₀ < (1 / 8) * gaussianAmp σ 0 * w := by
    have h1 := (div_le_iff₀ (by positivity : 0 < (1 / 8) * gaussianAmp σ 0)).mp hw_big
    linarith
  have hdiv_lt : M₀ / w + R₀ / w < (1 / 8) * gaussianAmp σ 0 := by
    rw [← add_div, div_lt_iff₀ hw_pos]
    exact hsum_lt
  rw [hR_eq] at hlt
  linarith

end Papers.arxiv_2512_21423
