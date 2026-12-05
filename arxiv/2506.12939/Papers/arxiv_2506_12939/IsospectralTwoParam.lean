module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "Multi-parameter isospectral
   Fokker-Planck equations", arXiv:2506.12939 (v1), https://arxiv.org/abs/2506.12939. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12939.IsospectralVirtual

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Parameter Virtual States and Gram-Determinant Representation

Formalizes the two-parameter virtual-state Gram-determinant formula and nonvanishing criterion
from Section IV.B (`\ref{2-para}`, lines 252–286) of Choon-Lin Ho,
"Multi-parameter isospectral Fokker-Planck equations" (`arXiv:2506.12939v1`):

- `twoParamVirtualZero_eq_gramDet`: under Sturm–Liouville boundary conditions at `c₁`, the
  two-parameter virtual state `Φ₀(x; λ₀, λ₁) = B₁†(λ₁) A^(1) Φ₀(x; λ₀)` equals
  `-(ε₁ - ε₀) * ((I₀(x) + λ₀)((ε₁ - ε₀) J₁(x) + λ₁) - (ε₁ - ε₀)(∫_{c₁}^x φ₀ φ₁)^2) /
    ((I₁(x) + λ₁) φ₀(x))`;
- `twoParamVirtualZero_ne_zero_of_notMem_Icc`: nonvanishing of `Φ₀(x; λ₀, λ₁)` on `(c₁, c₂)`
  for all parameters `λ₀ ∉ [-I₀(c₂), 0]` and `λ₁ ∉ [-I₁(c₂), 0]`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_12939

private lemma hasDerivAt_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt

private lemma intervalIntegral_mul_sq_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ y in a..b, f y * g y) ^ 2 ≤ (∫ y in a..b, f y ^ 2) * (∫ y in a..b, g y ^ 2) := by
  let A : ℝ := ∫ y in a..b, f y ^ 2
  let B : ℝ := ∫ y in a..b, g y ^ 2
  let C : ℝ := ∫ y in a..b, f y * g y
  have hf_int : IntervalIntegrable (fun y ↦ f y ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hg_int : IntervalIntegrable (fun y ↦ g y ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hfg_int : IntervalIntegrable (fun y ↦ f y * g y) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc (μ := volume) hab
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab fun y _ ↦ sq_nonneg (g y)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ y in a..b, (f y - t * g y) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun y _ ↦ sq_nonneg (f y - t * g y)
    have hexp : (fun y ↦ (f y - t * g y) ^ 2) =
        fun y ↦ f y ^ 2 - 2 * t * (f y * g y) + t ^ 2 * g y ^ 2 := funext fun y ↦ by ring
    rw [hexp, intervalIntegral.integral_add (hf_int.sub (hfg_int.const_mul (2 * t)))
      (hg_int.const_mul (t ^ 2)),
      intervalIntegral.integral_sub hf_int (hfg_int.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  change C ^ 2 ≤ A * B
  rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
  · have hC0 : C = 0 := by
      by_contra hC
      have hq := hquad ((A + 1) / (2 * C))
      rw [← hB0] at hq
      have hsimpl : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by
        field_simp [mul_ne_zero two_ne_zero hC]
      linarith
    rw [hC0, ← hB0]
    norm_num
  · have hq := hquad (C / B)
    have h1 : 2 * (C / B) * C = 2 * C ^ 2 / B := by ring
    have h2 : (C / B) ^ 2 * B = C ^ 2 / B := by field_simp [hBpos.ne']
    rw [h1, h2] at hq
    have hmul := mul_nonneg hq hBpos.le
    have h3 : (A - 2 * C ^ 2 / B + C ^ 2 / B) * B = A * B - C ^ 2 := by
      field_simp [hBpos.ne']
      ring
    linarith

private lemma tendsto_integral_Ioi {f : ℝ → ℝ} {c₁ x : ℝ} (hcx : c₁ < x)
    (hint : IntervalIntegrable f volume c₁ x) :
    Filter.Tendsto (fun a ↦ ∫ y in a..x, f y) (𝓝[>] c₁) (𝓝 (∫ y in c₁..x, f y)) := by
  have hprim : ContinuousOn (fun a ↦ ∫ y in c₁..a, f y) (Set.Icc c₁ x) :=
    (Set.uIcc_of_le hcx.le) ▸
      (intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc)
  have hca := hprim c₁ ⟨le_rfl, hcx.le⟩
  have h0 : (∫ y in c₁..c₁, f y) = 0 := intervalIntegral.integral_same
  change Filter.Tendsto (fun a ↦ ∫ y in c₁..a, f y) (𝓝[Set.Icc c₁ x] c₁)
    (𝓝 (∫ y in c₁..c₁, f y)) at hca
  rw [h0] at hca
  have htend : Filter.Tendsto (fun a ↦ ∫ y in c₁..a, f y) (𝓝[>] c₁) (𝓝 0) :=
    hca.mono_left ((nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hcx)).trans
      (nhdsWithin_mono c₁ Set.Ioo_subset_Icc_self))
  have heq : ∀ᶠ a in 𝓝[>] c₁,
      (∫ y in a..x, f y) = (∫ y in c₁..x, f y) - (∫ y in c₁..a, f y) := by
    filter_upwards [Ioo_mem_nhdsGT hcx] with a ha
    have hau : a ∈ Set.uIcc c₁ x := Set.uIcc_of_le hcx.le ▸ ⟨ha.1.le, ha.2.le⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left hau))
      (hint.mono_set (Set.uIcc_subset_uIcc_right hau))]
  simpa using (tendsto_const_nhds.sub htend).congr' (EventuallyEq.symm heq)

private lemma tendsto_integral_Iio {f : ℝ → ℝ} {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (hint : IntervalIntegrable f volume c₁ c₂) :
    Filter.Tendsto (fun y ↦ ∫ z in c₁..y, f z) (𝓝[<] c₂) (𝓝 (∫ z in c₁..c₂, f z)) := by
  have hprim : ContinuousOn (fun y ↦ ∫ z in c₁..y, f z) (Set.Icc c₁ c₂) :=
    (Set.uIcc_of_le hc.le) ▸
      (intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc)
  exact (hprim c₂ ⟨hc.le, le_rfl⟩).tendsto.mono_left
    ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hc)).trans
      (nhdsWithin_mono c₂ Set.Ioo_subset_Icc_self))

private lemma intervalIntegral_sub_left_of_cont {f : ℝ → ℝ} {c₁ x c₂ : ℝ}
    (hcx : c₁ ≤ x) (hxc : x ≤ c₂) (hf : ContinuousOn f (Set.Icc c₁ c₂)) :
    (∫ y in c₁..c₂, f y) - (∫ y in c₁..x, f y) = ∫ y in x..c₂, f y := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((hf.mono (Set.Icc_subset_Icc_right hxc)).intervalIntegrable_of_Icc (μ := volume) hcx)
    ((hf.mono (Set.Icc_subset_Icc_left hcx)).intervalIntegrable_of_Icc (μ := volume) hxc)
  linarith

private lemma hasDerivAt_cumulativeSqFinite_of_mem_Ioo {f : ℝ → ℝ} {c₁ c₂ y : ℝ}
    (hy : y ∈ Set.Ioo c₁ c₂) (hf : ContinuousOn f (Set.Ioo c₁ c₂))
    (hint : IntervalIntegrable (fun w ↦ f w ^ 2) volume c₁ c₂) :
    HasDerivAt (cumulativeSqFinite f c₁) (f y ^ 2) y := by
  have hyu : y ∈ Set.uIcc c₁ c₂ :=
    (Set.uIcc_of_le (lt_trans hy.1 hy.2).le).symm ▸ Set.Ioo_subset_Icc_self hy
  have hsm : StronglyMeasurableAtFilter (fun w ↦ f w ^ 2) (𝓝 y) := by
    have h1 : StronglyMeasurableAtFilter (fun w ↦ f w ^ 2) (𝓝[Set.Ioo c₁ c₂] y) :=
      (hf.pow 2).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioo y
    rwa [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hy.1 hy.2)] at h1
  rw [show cumulativeSqFinite f c₁ = fun z ↦ ∫ w in c₁..z, f w ^ 2 from
    funext (cumulativeSqFinite_def f c₁)]
  exact intervalIntegral.integral_hasDerivAt_right
    (hint.mono_set (Set.uIcc_subset_uIcc_left hyu))
    hsm ((hf y hy).continuousAt (Ioo_mem_nhds hy.1 hy.2) |>.pow 2)

private lemma twoParam_wronskian_eq_integral {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    {c₁ c₂ x : ℝ} (hx : x ∈ Set.Ioo c₁ c₂)
    (hφ₀ : ∀ y ∈ Set.Icc c₁ c₂, ContDiffAt ℝ 3 (φ 0) y)
    (hφ₁ : ∀ y ∈ Set.Icc c₁ c₂, ContDiffAt ℝ 3 (φ 1) y)
    (heig₀ : ∀ y ∈ Set.Ioo c₁ c₂, ODE.schrodingerOp U (φ 0) =ᶠ[𝓝 y] fun z ↦ ε 0 * φ 0 z)
    (heig₁ : ∀ y ∈ Set.Ioo c₁ c₂, ODE.schrodingerOp U (φ 1) =ᶠ[𝓝 y] fun z ↦ ε 1 * φ 1 z)
    (hbc_W : Filter.Tendsto (ODE.analyticWronskian ![φ 0, φ 1]) (𝓝[>] c₁) (𝓝 0)) :
    ODE.analyticWronskian ![φ 0, φ 1] x = -(ε 1 - ε 0) * ∫ y in c₁..x, φ 0 y * φ 1 y := by
  let W : ℝ → ℝ := ODE.analyticWronskian ![φ 0, φ 1]
  have hW_eq : W = fun y ↦ φ 0 y * deriv (φ 1) y - deriv (φ 0) y * φ 1 y :=
    funext (ODE.analyticWronskian_pair (φ 0) (φ 1))
  have hφ₀_cont : ContinuousOn (φ 0) (Set.Icc c₁ c₂) :=
    fun y hy ↦ (hφ₀ y hy).continuousAt.continuousWithinAt
  have hφ₁_cont : ContinuousOn (φ 1) (Set.Icc c₁ c₂) :=
    fun y hy ↦ (hφ₁ y hy).continuousAt.continuousWithinAt
  have hW_deriv : ∀ y ∈ Set.Ioo c₁ c₂, HasDerivAt W (-(ε 1 - ε 0) * (φ 0 y * φ 1 y)) y := by
    intro y hy
    have h0 := (hφ₀ y (Set.Ioo_subset_Icc_self hy)).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
    have h1 := (hφ₁ y (Set.Ioo_subset_Icc_self hy)).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
    have hd := ((hasDerivAt_of_two h0).fun_mul (hasDerivAt_deriv_of_two h1)).fun_sub
      ((hasDerivAt_deriv_of_two h0).fun_mul (hasDerivAt_of_two h1))
    rw [← hW_eq] at hd
    have he0 := (heig₀ y hy).eq_of_nhds
    have he1 := (heig₁ y hy).eq_of_nhds
    rw [ODE.schrodingerOp_def] at he0 he1
    refine hd.congr_deriv ?_
    have hdd0 : deriv (deriv (φ 0)) y = (U y - ε 0) * φ 0 y := by linarith
    have hdd1 : deriv (deriv (φ 1)) y = (U y - ε 1) * φ 1 y := by linarith
    rw [hdd0, hdd1]
    ring
  have hint_cx : IntervalIntegrable (fun y ↦ φ 0 y * φ 1 y) volume c₁ x :=
    ((hφ₀_cont.mul hφ₁_cont).mono (Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc
      (μ := volume) hx.1.le
  have h_ev : ∀ᶠ a in 𝓝[>] c₁, W x - W a = -(ε 1 - ε 0) * ∫ y in a..x, φ 0 y * φ 1 y := by
    filter_upwards [Ioo_mem_nhdsGT hx.1] with a ha
    have hau : a ∈ Set.uIcc c₁ x := Set.uIcc_of_le hx.1.le ▸ ⟨ha.1.le, ha.2.le⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hW_deriv y ⟨lt_of_lt_of_le ha.1 (Set.uIcc_of_le ha.2.le ▸ hy).1,
        lt_of_le_of_lt (Set.uIcc_of_le ha.2.le ▸ hy).2 hx.2⟩)
      ((hint_cx.mono_set (Set.uIcc_subset_uIcc_right hau)).const_mul (-(ε 1 - ε 0)))
    rw [intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  have huniq := tendsto_nhds_unique ((tendsto_const_nhds.sub hbc_W).congr' h_ev)
    (tendsto_const_nhds.mul (tendsto_integral_Ioi hx.1 hint_cx))
  simpa using huniq

private lemma twoParam_deriv_darbouxOne {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {y : ℝ}
    (hφ₀ : ContDiffAt ℝ 3 (φ 0) y) (hφ₁ : ContDiffAt ℝ 3 (φ 1) y)
    (heig₀ : ODE.schrodingerOp U (φ 0) =ᶠ[𝓝 y] fun z ↦ ε 0 * φ 0 z)
    (heig₁ : ODE.schrodingerOp U (φ 1) =ᶠ[𝓝 y] fun z ↦ ε 1 * φ 1 z)
    (hW₀ : φ 0 y ≠ 0) :
    HasDerivAt (darbouxEigenstate φ 1 1)
      (-(ε 1 - ε 0) * φ 1 y - (deriv (φ 0) y / φ 0 y) * darbouxEigenstate φ 1 1 y) y := by
  have hfn : darbouxEigenstate φ 1 1 =
      fun z ↦ deriv (φ 1) z - (deriv (φ 0) z / φ 0 z) * φ 1 z := funext fun z ↦ by
    rw [darbouxEigenstate_succ, logDarbouxLower_def]
    rfl
  have h0_2 := hφ₀.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have h1_2 := hφ₁.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hquot : HasDerivAt (fun z ↦ deriv (φ 0) z / φ 0 z)
      ((deriv (deriv (φ 0)) y * φ 0 y - (deriv (φ 0) y) ^ 2) / (φ 0 y) ^ 2) y :=
    ((hasDerivAt_deriv_of_two h0_2).fun_div (hasDerivAt_of_two h0_2) hW₀).congr_deriv (by ring)
  have hd := (hasDerivAt_deriv_of_two h1_2).fun_sub (hquot.fun_mul (hasDerivAt_of_two h1_2))
  rw [← hfn] at hd
  have he0 := heig₀.eq_of_nhds
  have he1 := heig₁.eq_of_nhds
  rw [ODE.schrodingerOp_def] at he0 he1
  have hdd0 : deriv (deriv (φ 0)) y = (U y - ε 0) * φ 0 y := by linarith
  have hdd1 : deriv (deriv (φ 1)) y = (U y - ε 1) * φ 1 y := by linarith
  refine hd.congr_deriv ?_
  rw [hdd0, hdd1, darbouxEigenstate_succ, logDarbouxLower_def]
  change (U y - ε 1) * φ 1 y -
      (((U y - ε 0) * φ 0 y * φ 0 y - deriv (φ 0) y ^ 2) / φ 0 y ^ 2 * φ 1 y +
        deriv (φ 0) y / φ 0 y * deriv (φ 1) y) =
    -(ε 1 - ε 0) * φ 1 y - deriv (φ 0) y / φ 0 y * (deriv (φ 1) y - deriv (φ 0) y / φ 0 y * φ 1 y)
  field_simp
  ring

private lemma twoParam_I1_sub_prod_eq {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    {c₁ c₂ x : ℝ} (hx : x ∈ Set.Ioo c₁ c₂)
    (hφ₀ : ∀ y ∈ Set.Icc c₁ c₂, ContDiffAt ℝ 3 (φ 0) y)
    (hφ₁ : ∀ y ∈ Set.Icc c₁ c₂, ContDiffAt ℝ 3 (φ 1) y)
    (heig₀ : ∀ y ∈ Set.Ioo c₁ c₂, ODE.schrodingerOp U (φ 0) =ᶠ[𝓝 y] fun z ↦ ε 0 * φ 0 z)
    (heig₁ : ∀ y ∈ Set.Ioo c₁ c₂, ODE.schrodingerOp U (φ 1) =ᶠ[𝓝 y] fun z ↦ ε 1 * φ 1 z)
    (hW₀ : ∀ y ∈ Set.Ioo c₁ c₂, φ 0 y ≠ 0)
    (hψ₁_int : IntervalIntegrable (fun y ↦ darbouxEigenstate φ 1 1 y ^ 2) volume c₁ c₂)
    (hbc_prod : Filter.Tendsto (fun y ↦ darbouxEigenstate φ 1 1 y * φ 1 y) (𝓝[>] c₁) (𝓝 0)) :
    cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁ x -
        darbouxEigenstate φ 1 1 x * φ 1 x =
      (ε 1 - ε 0) * cumulativeSqFinite (φ 1) c₁ x := by
  have hc : c₁ ≤ c₂ := (lt_trans hx.1 hx.2).le
  have hφ₁_cont : ContinuousOn (φ 1) (Set.Icc c₁ c₂) :=
    fun y hy ↦ (hφ₁ y hy).continuousAt.continuousWithinAt
  have hint_φ₁ : IntervalIntegrable (fun y ↦ φ 1 y ^ 2) volume c₁ c₂ :=
    (hφ₁_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hc
  have hderiv : ∀ y ∈ Set.Ioo c₁ c₂,
      HasDerivAt (fun z ↦ darbouxEigenstate φ 1 1 z * φ 1 z +
        (ε 1 - ε 0) * cumulativeSqFinite (φ 1) c₁ z) (darbouxEigenstate φ 1 1 y ^ 2) y := by
    intro y hy
    have hyIcc := Set.Ioo_subset_Icc_self hy
    have hdψ := twoParam_deriv_darbouxOne (hφ₀ y hyIcc) (hφ₁ y hyIcc)
      (heig₀ y hy) (heig₁ y hy) (hW₀ y hy)
    have hdφ₁ := hasDerivAt_of_two ((hφ₁ y hyIcc).of_le (by norm_num))
    have hdJ := hasDerivAt_cumulativeSqFinite_of_mem_Ioo hy
      (hφ₁_cont.mono Set.Ioo_subset_Icc_self) hint_φ₁
    refine ((hdψ.fun_mul hdφ₁).fun_add (hdJ.const_mul (ε 1 - ε 0))).congr_deriv ?_
    rw [darbouxEigenstate_succ, logDarbouxLower_def]
    change (-(ε 1 - ε 0) * φ 1 y -
          deriv (φ 0) y / φ 0 y * (deriv (φ 1) y - deriv (φ 0) y / φ 0 y * φ 1 y)) * φ 1 y +
        (deriv (φ 1) y - deriv (φ 0) y / φ 0 y * φ 1 y) * deriv (φ 1) y +
      (ε 1 - ε 0) * φ 1 y ^ 2 = (deriv (φ 1) y - deriv (φ 0) y / φ 0 y * φ 1 y) ^ 2
    ring
  have hxu : x ∈ Set.uIcc c₁ c₂ := (Set.uIcc_of_le hc).symm ▸ Set.Ioo_subset_Icc_self hx
  have hint_cx : IntervalIntegrable (fun y ↦ darbouxEigenstate φ 1 1 y ^ 2) volume c₁ x :=
    hψ₁_int.mono_set (Set.uIcc_subset_uIcc_left hxu)
  have hftc_sub : ∀ᶠ a in 𝓝[>] c₁,
      (∫ y in a..x, darbouxEigenstate φ 1 1 y ^ 2) =
        (darbouxEigenstate φ 1 1 x * φ 1 x + (ε 1 - ε 0) * cumulativeSqFinite (φ 1) c₁ x) -
        (darbouxEigenstate φ 1 1 a * φ 1 a + (ε 1 - ε 0) * cumulativeSqFinite (φ 1) c₁ a) := by
    filter_upwards [Ioo_mem_nhdsGT hx.1] with a ha
    have hau : a ∈ Set.uIcc c₁ x := Set.uIcc_of_le hx.1.le ▸ ⟨ha.1.le, ha.2.le⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hderiv y ⟨lt_of_lt_of_le ha.1 (Set.uIcc_of_le ha.2.le ▸ hy).1,
        lt_of_le_of_lt (Set.uIcc_of_le ha.2.le ▸ hy).2 hx.2⟩)
      (hint_cx.mono_set (Set.uIcc_subset_uIcc_right hau))
  have hprim1_tend : Filter.Tendsto (cumulativeSqFinite (φ 1) c₁) (𝓝[>] c₁) (𝓝 0) := by
    have hint_φ₁_cx : IntervalIntegrable (fun y ↦ φ 1 y ^ 2) volume c₁ x :=
      hint_φ₁.mono_set (Set.uIcc_subset_uIcc_left hxu)
    have hprim : ContinuousOn (fun a ↦ ∫ y in c₁..a, φ 1 y ^ 2) (Set.Icc c₁ x) :=
      (Set.uIcc_of_le hx.1.le) ▸
        (intervalIntegral.continuousOn_primitive_interval' hint_φ₁_cx Set.left_mem_uIcc)
    have hca := hprim c₁ ⟨le_rfl, hx.1.le⟩
    have h0 : (∫ y in c₁..c₁, φ 1 y ^ 2) = 0 := intervalIntegral.integral_same
    change Filter.Tendsto (fun a ↦ ∫ y in c₁..a, φ 1 y ^ 2) (𝓝[Set.Icc c₁ x] c₁)
      (𝓝 (∫ y in c₁..c₁, φ 1 y ^ 2)) at hca
    rw [h0] at hca
    have hcongr : (fun a ↦ ∫ y in c₁..a, φ 1 y ^ 2) =ᶠ[𝓝[Set.Icc c₁ x] c₁]
        cumulativeSqFinite (φ 1) c₁ :=
      Eventually.of_forall fun a ↦ (cumulativeSqFinite_def (φ 1) c₁ a).symm
    exact (hca.congr' hcongr).mono_left
      ((nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hx.1)).trans
        (nhdsWithin_mono c₁ Set.Ioo_subset_Icc_self))
  have hR : Filter.Tendsto
      (fun a ↦ (darbouxEigenstate φ 1 1 x * φ 1 x + (ε 1 - ε 0) * cumulativeSqFinite (φ 1) c₁ x) -
        (darbouxEigenstate φ 1 1 a * φ 1 a + (ε 1 - ε 0) * cumulativeSqFinite (φ 1) c₁ a))
      (𝓝[>] c₁)
      (𝓝 ((darbouxEigenstate φ 1 1 x * φ 1 x + (ε 1 - ε 0) * cumulativeSqFinite (φ 1) c₁ x) -
        (0 + (ε 1 - ε 0) * 0))) :=
    tendsto_const_nhds.sub (hbc_prod.add (tendsto_const_nhds.mul hprim1_tend))
  have huniq := tendsto_nhds_unique ((tendsto_integral_Ioi hx.1 hint_cx).congr' hftc_sub) hR
  rw [cumulativeSqFinite_def]
  linarith

/-- Two-parameter virtual state Gram-determinant formula on `(c₁, c₂)` under Sturm–Liouville
boundary conditions at `c₁`. -/
theorem twoParamVirtualZero_eq_gramDet {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    {I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {c₁ c₂ x : ℝ} (hx : x ∈ Set.Ioo c₁ c₂)
    (hφ₀ : ∀ y ∈ Set.Icc c₁ c₂, ContDiffAt ℝ 3 (φ 0) y)
    (hφ₁ : ∀ y ∈ Set.Icc c₁ c₂, ContDiffAt ℝ 3 (φ 1) y)
    (heig₀ : ∀ y ∈ Set.Ioo c₁ c₂, ODE.schrodingerOp U (φ 0) =ᶠ[𝓝 y] fun z ↦ ε 0 * φ 0 z)
    (heig₁ : ∀ y ∈ Set.Ioo c₁ c₂, ODE.schrodingerOp U (φ 1) =ᶠ[𝓝 y] fun z ↦ ε 1 * φ 1 z)
    (hW₀ : ∀ y ∈ Set.Ioo c₁ c₂, φ 0 y ≠ 0)
    (hW₁ : ∀ y ∈ Set.Ioo c₁ c₂, darbouxEigenstate φ 1 1 y ≠ 0)
    (hI₀ : I 0 = cumulativeSqFinite (darbouxEigenstate φ 0 0) c₁)
    (hI₁ : I 1 = cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁)
    (hlam₁ : ∀ y ∈ Set.Ioo c₁ c₂, I 1 y + lam 1 ≠ 0)
    (hψ₁_int : IntervalIntegrable (fun y ↦ darbouxEigenstate φ 1 1 y ^ 2) volume c₁ c₂)
    (hbc_W : Filter.Tendsto (ODE.analyticWronskian ![φ 0, φ 1]) (𝓝[>] c₁) (𝓝 0))
    (hbc_prod : Filter.Tendsto (fun y ↦ darbouxEigenstate φ 1 1 y * φ 1 y) (𝓝[>] c₁) (𝓝 0)) :
    isoVirtualState φ I lam 0 1 x =
      -(ε 1 - ε 0) *
        ((cumulativeSqFinite (φ 0) c₁ x + lam 0) *
          ((ε 1 - ε 0) * cumulativeSqFinite (φ 1) c₁ x + lam 1) -
          (ε 1 - ε 0) * (∫ y in c₁..x, φ 0 y * φ 1 y) ^ 2) /
        ((I 1 x + lam 1) * φ 0 x) := by
  have hc : c₁ ≤ c₂ := (lt_trans hx.1 hx.2).le
  have hxIcc := Set.Ioo_subset_Icc_self hx
  have hφ₀_cont : ContinuousOn (φ 0) (Set.Icc c₁ c₂) :=
    fun y hy ↦ (hφ₀ y hy).continuousAt.continuousWithinAt
  have hint_φ₀ : IntervalIntegrable (fun w ↦ φ 0 w ^ 2) volume c₁ c₂ :=
    (hφ₀_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hc
  have hI₀_deriv : ∀ y ∈ Set.Ioo c₁ c₂, HasDerivAt (I 0) (φ 0 y ^ 2) y := fun y hy ↦ by
    rw [hI₀]
    exact hasDerivAt_cumulativeSqFinite_of_mem_Ioo hy (hφ₀_cont.mono Set.Ioo_subset_Icc_self)
      hint_φ₀
  have hΦ₀_deriv : ∀ y ∈ Set.Ioo c₁ c₂,
      HasDerivAt (virtualStateSingle φ I lam 0)
        (φ 0 y - (deriv (φ 0) y / φ 0 y) * virtualStateSingle φ I lam 0 y) y := by
    intro y hy
    rw [show virtualStateSingle φ I lam 0 = fun z ↦ (I 0 z + lam 0) / φ 0 z from funext fun z ↦ by
      rw [virtualStateSingle_def, darbouxEigenstate_zero]]
    have hd := ((hI₀_deriv y hy).add_const (lam 0)).div
      (hasDerivAt_of_two ((hφ₀ y (Set.Ioo_subset_Icc_self hy)).of_le (by norm_num))) (hW₀ y hy)
    refine hd.congr_deriv ?_
    dsimp only
    obtain ⟨u0, hu0⟩ : ∃ u0, u0 = φ 0 y := ⟨_, rfl⟩
    have hu0_ne : u0 ≠ 0 := hu0 ▸ hW₀ y hy
    rw [← hu0]
    field_simp [hu0_ne]
  have hg_ev : logDarbouxLower (darbouxEigenstate φ 1 1) (virtualStateSingle φ I lam 0) =ᶠ[𝓝 x]
      fun y ↦ φ 0 y + (ε 1 - ε 0) * (φ 1 y / darbouxEigenstate φ 1 1 y) *
        virtualStateSingle φ I lam 0 y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hyIcc := Set.Ioo_subset_Icc_self hy
    have hdψ := twoParam_deriv_darbouxOne (hφ₀ y hyIcc) (hφ₁ y hyIcc)
      (heig₀ y hy) (heig₁ y hy) (hW₀ y hy)
    rw [logDarbouxLower_def, (hΦ₀_deriv y hy).deriv, hdψ.deriv]
    obtain ⟨u0, hu0⟩ : ∃ u0, u0 = φ 0 y := ⟨_, rfl⟩
    obtain ⟨p1, hp1⟩ : ∃ p1, p1 = darbouxEigenstate φ 1 1 y := ⟨_, rfl⟩
    have hu0_ne : u0 ≠ 0 := hu0 ▸ hW₀ y hy
    have hp1_ne : p1 ≠ 0 := hp1 ▸ hW₁ y hy
    rw [← hu0, ← hp1]
    field_simp [hu0_ne, hp1_ne]
    ring
  have hψ₁_eq : darbouxEigenstate φ 1 1 =
      fun y ↦ deriv (φ 1) y - (deriv (φ 0) y / φ 0 y) * φ 1 y := funext fun y ↦ by
    rw [darbouxEigenstate_succ, logDarbouxLower_def]
    rfl
  have hψ₁_cd2 : ContDiffAt ℝ 2 (darbouxEigenstate φ 1 1) x := by
    rw [hψ₁_eq]
    exact ((hφ₁ x hxIcc).derivWithin (m := 2) (by norm_num)).sub
      ((((hφ₀ x hxIcc).derivWithin (m := 2) (by norm_num)).div
        ((hφ₀ x hxIcc).of_le (by norm_num)) (hW₀ x hx)).mul
        ((hφ₁ x hxIcc).of_le (by norm_num)))
  have hψ₁_cont_ioo : ContinuousOn (darbouxEigenstate φ 1 1) (Set.Ioo c₁ c₂) := by
    intro y hy
    have hyIcc := Set.Ioo_subset_Icc_self hy
    have h0 := (hφ₀ y hyIcc).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
    have h1 := (hφ₁ y hyIcc).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
    rw [hψ₁_eq]
    exact ((hasDerivAt_deriv_of_two h1).continuousAt.sub
      (((hasDerivAt_deriv_of_two h0).continuousAt.div h0.continuousAt (hW₀ y hy)).mul
        h1.continuousAt)).continuousWithinAt
  have hI₁_deriv : HasDerivAt (I 1) (darbouxEigenstate φ 1 1 x ^ 2) x := by
    rw [hI₁]
    exact hasDerivAt_cumulativeSqFinite_of_mem_Ioo hx hψ₁_cont_ioo hψ₁_int
  have hΦ₁_deriv : HasDerivAt (virtualStateSingle φ I lam 1)
      ((darbouxEigenstate φ 1 1 x ^ 2 * darbouxEigenstate φ 1 1 x -
        (I 1 x + lam 1) * deriv (darbouxEigenstate φ 1 1) x) /
        darbouxEigenstate φ 1 1 x ^ 2) x := by
    rw [show virtualStateSingle φ I lam 1 =
      fun z ↦ (I 1 z + lam 1) / darbouxEigenstate φ 1 1 z from
      funext (virtualStateSingle_def φ I lam 1)]
    exact (hI₁_deriv.add_const (lam 1)).div (hasDerivAt_of_two hψ₁_cd2) (hW₁ x hx)
  have hdψ₁_x := twoParam_deriv_darbouxOne (hφ₀ x hxIcc) (hφ₁ x hxIcc)
    (heig₀ x hx) (heig₁ x hx) (hW₀ x hx)
  have hd_g_rhs : HasDerivAt
      (fun y ↦ φ 0 y + (ε 1 - ε 0) * (φ 1 y / darbouxEigenstate φ 1 1 y) *
        virtualStateSingle φ I lam 0 y)
      (deriv (φ 0) x + (ε 1 - ε 0) *
        ((deriv (φ 1) x * darbouxEigenstate φ 1 1 x -
          φ 1 x * deriv (darbouxEigenstate φ 1 1) x) / darbouxEigenstate φ 1 1 x ^ 2 *
          virtualStateSingle φ I lam 0 x +
        (φ 1 x / darbouxEigenstate φ 1 1 x) *
          (φ 0 x - (deriv (φ 0) x / φ 0 x) * virtualStateSingle φ I lam 0 x))) x := by
    have hdu := hasDerivAt_of_two ((hφ₀ x hxIcc).of_le (by norm_num))
    have hdv := hasDerivAt_of_two ((hφ₁ x hxIcc).of_le (by norm_num))
    have hdψ := hasDerivAt_of_two hψ₁_cd2
    refine (hdu.add (((hdv.div hdψ (hW₁ x hx)).const_mul (ε 1 - ε 0)).mul
      (hΦ₀_deriv x hx))).congr_deriv ?_
    simp only [Pi.div_apply]
    ring
  have hdg := (hd_g_rhs.congr_of_eventuallyEq hg_ev).deriv
  have hΦ₁_ne : virtualStateSingle φ I lam 1 x ≠ 0 := by
    rw [virtualStateSingle_def]
    exact div_ne_zero (hlam₁ x hx) (hW₁ x hx)
  have hΦ₁_inv_deriv : deriv (fun y ↦ (virtualStateSingle φ I lam 1 y)⁻¹) x =
      -((darbouxEigenstate φ 1 1 x ^ 2 * darbouxEigenstate φ 1 1 x -
        (I 1 x + lam 1) * deriv (darbouxEigenstate φ 1 1) x) /
        darbouxEigenstate φ 1 1 x ^ 2) / virtualStateSingle φ I lam 1 x ^ 2 :=
    (hΦ₁_deriv.inv hΦ₁_ne).deriv
  have hiso_eq : isoVirtualState φ I lam 0 1 x =
      reverseDarbouxAdjoint (virtualStateSingle φ I lam 1)
        (logDarbouxLower (darbouxEigenstate φ 1 1) (virtualStateSingle φ I lam 0)) x := by
    rw [isoVirtualState_succ]
    simp [Fin.foldl_succ, forwardDarbouxFrom_succ, forwardDarbouxFrom_zero]
  have hrev : isoVirtualState φ I lam 0 1 x =
      ((darbouxEigenstate φ 1 1 x * φ 0 x) ^ 2 -
        (ε 1 - ε 0) * (I 0 x + lam 0) *
          (I 1 x + lam 1 - darbouxEigenstate φ 1 1 x * φ 1 x)) /
        ((I 1 x + lam 1) * φ 0 x) := by
    have hdv_eq : deriv (φ 1) x =
        darbouxEigenstate φ 1 1 x + (deriv (φ 0) x / φ 0 x) * φ 1 x := by
      have h := congr_fun hψ₁_eq x
      linarith
    rw [hiso_eq, reverseDarbouxAdjoint_def, logDarbouxRaise_def, hΦ₁_inv_deriv, hdg,
      hg_ev.eq_of_nhds, virtualStateSingle_def, virtualStateSingle_def, darbouxEigenstate_zero,
      hdv_eq, hdψ₁_x.deriv]
    obtain ⟨u0, hu0⟩ : ∃ u0, u0 = φ 0 x := ⟨_, rfl⟩
    obtain ⟨p1, hp1⟩ : ∃ p1, p1 = darbouxEigenstate φ 1 1 x := ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = I 1 x + lam 1 := ⟨_, rfl⟩
    have hu0_ne : u0 ≠ 0 := hu0 ▸ hW₀ x hx
    have hp1_ne : p1 ≠ 0 := hp1 ▸ hW₁ x hx
    have hs1_ne : s1 ≠ 0 := hs1 ▸ hlam₁ x hx
    rw [← hu0, ← hp1, ← hs1]
    simp only [inv_div]
    field_simp [hu0_ne, hp1_ne, hs1_ne]
    ring
  have hW_int := twoParam_wronskian_eq_integral hx hφ₀ hφ₁ heig₀ heig₁ hbc_W
  have hW_ux : φ 0 x * darbouxEigenstate φ 1 1 x = ODE.analyticWronskian ![φ 0, φ 1] x := by
    rw [ODE.analyticWronskian_pair, darbouxEigenstate_succ, logDarbouxLower_def]
    change φ 0 x * (deriv (φ 1) x - deriv (φ 0) x / φ 0 x * φ 1 x) =
      φ 0 x * deriv (φ 1) x - deriv (φ 0) x * φ 1 x
    field_simp [hW₀ x hx]
  have hI₁_eq : I 1 x - darbouxEigenstate φ 1 1 x * φ 1 x =
      (ε 1 - ε 0) * cumulativeSqFinite (φ 1) c₁ x := by
    rw [hI₁]
    exact twoParam_I1_sub_prod_eq hx hφ₀ hφ₁ heig₀ heig₁ hW₀ hψ₁_int hbc_prod
  have huxψ₁ : darbouxEigenstate φ 1 1 x * φ 0 x =
      -(ε 1 - ε 0) * ∫ y in c₁..x, φ 0 y * φ 1 y := by
    rw [mul_comm, hW_ux, hW_int]
  have hI₀_eq : I 0 x = cumulativeSqFinite (φ 0) c₁ x := by
    rw [hI₀]
    rfl
  rw [hrev, huxψ₁,
    show I 1 x + lam 1 - darbouxEigenstate φ 1 1 x * φ 1 x =
      (I 1 x - darbouxEigenstate φ 1 1 x * φ 1 x) + lam 1 by ring,
    hI₁_eq, hI₀_eq]
  ring

/-- Nonvanishing of the two-parameter virtual state `Φ_0(x; λ_0, λ_1)` on `(c₁, c₂)` whenever
`λ_0 ∉ [-I_0(c₂), 0]` and `λ_1 ∉ [-I_1(c₂), 0]` under Sturm–Liouville orthogonality. -/
theorem twoParamVirtualZero_ne_zero_of_notMem_Icc {U : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {I : ℕ → ℝ → ℝ} {lam : ℕ → ℝ} {c₁ c₂ : ℝ} (hε : ε 0 < ε 1)
    (hφ₀ : ∀ y ∈ Set.Icc c₁ c₂, ContDiffAt ℝ 3 (φ 0) y)
    (hφ₁ : ∀ y ∈ Set.Icc c₁ c₂, ContDiffAt ℝ 3 (φ 1) y)
    (heig₀ : ∀ y ∈ Set.Ioo c₁ c₂, ODE.schrodingerOp U (φ 0) =ᶠ[𝓝 y] fun z ↦ ε 0 * φ 0 z)
    (heig₁ : ∀ y ∈ Set.Ioo c₁ c₂, ODE.schrodingerOp U (φ 1) =ᶠ[𝓝 y] fun z ↦ ε 1 * φ 1 z)
    (hW₀ : ∀ y ∈ Set.Ioo c₁ c₂, φ 0 y ≠ 0)
    (hW₁ : ∀ y ∈ Set.Ioo c₁ c₂, darbouxEigenstate φ 1 1 y ≠ 0)
    (hI₀ : I 0 = cumulativeSqFinite (darbouxEigenstate φ 0 0) c₁)
    (hI₁ : I 1 = cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁)
    (hψ₁_int : IntervalIntegrable (fun y ↦ darbouxEigenstate φ 1 1 y ^ 2) volume c₁ c₂)
    (hbc_W : Filter.Tendsto (ODE.analyticWronskian ![φ 0, φ 1]) (𝓝[>] c₁) (𝓝 0))
    (hbc_prod₁ : Filter.Tendsto (fun y ↦ darbouxEigenstate φ 1 1 y * φ 1 y) (𝓝[>] c₁) (𝓝 0))
    (hbc_prod₂ : Filter.Tendsto (fun y ↦ darbouxEigenstate φ 1 1 y * φ 1 y) (𝓝[<] c₂) (𝓝 0))
    (hortho : (∫ y in c₁..c₂, φ 0 y * φ 1 y) = 0)
    (hlam₀ : lam 0 ∉ Set.Icc (-cumulativeSqFinite (darbouxEigenstate φ 0 0) c₁ c₂) 0)
    (hlam₁ : lam 1 ∉ Set.Icc (-cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁ c₂) 0) :
    ∀ x ∈ Set.Ioo c₁ c₂, isoVirtualState φ I lam 0 1 x ≠ 0 := by
  intro x hx
  have hc : c₁ ≤ c₂ := (lt_trans hx.1 hx.2).le
  have hI₁_ne : ∀ y ∈ Set.Ioo c₁ c₂, I 1 y + lam 1 ≠ 0 := by
    intro y hy
    rw [hI₁]
    have hnn1 : 0 ≤ cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁ y :=
      intervalIntegral.integral_nonneg hy.1.le fun z _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ z in y..c₂, darbouxEigenstate φ 1 1 z ^ 2 :=
      intervalIntegral.integral_nonneg hy.2.le fun z _ ↦ sq_nonneg _
    have hyu : y ∈ Set.uIcc c₁ c₂ := (Set.uIcc_of_le hc).symm ▸ Set.Ioo_subset_Icc_self hy
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hψ₁_int.mono_set (Set.uIcc_subset_uIcc_left hyu))
      (hψ₁_int.mono_set (Set.uIcc_subset_uIcc_right hyu))
    have hle : cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁ y ≤
        cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁ c₂ := by
      rw [cumulativeSqFinite_def, cumulativeSqFinite_def]
      linarith
    have hlam1' := hlam₁
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hlam1'
    rcases hlam1' with hlt | hgt <;> linarith
  rw [twoParamVirtualZero_eq_gramDet hx hφ₀ hφ₁ heig₀ heig₁ hW₀ hW₁ hI₀ hI₁
    hI₁_ne hψ₁_int hbc_W hbc_prod₁]
  have hφ₀_cont : ContinuousOn (φ 0) (Set.Icc c₁ c₂) :=
    fun y hy ↦ (hφ₀ y hy).continuousAt.continuousWithinAt
  have hφ₁_cont : ContinuousOn (φ 1) (Set.Icc c₁ c₂) :=
    fun y hy ↦ (hφ₁ y hy).continuousAt.continuousWithinAt
  let A : ℝ := cumulativeSqFinite (φ 0) c₁ x
  let A₂ : ℝ := cumulativeSqFinite (φ 0) c₁ c₂
  let B : ℝ := cumulativeSqFinite (φ 1) c₁ x
  let B₂ : ℝ := cumulativeSqFinite (φ 1) c₁ c₂
  let C : ℝ := ∫ y in c₁..x, φ 0 y * φ 1 y
  let Δ : ℝ := ε 1 - ε 0
  have hΔ : 0 < Δ := sub_pos.mpr hε
  have hI₁_c₂ : cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁ c₂ = Δ * B₂ := by
    have h_ev : ∀ᶠ y in 𝓝[<] c₂,
        cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁ y -
          darbouxEigenstate φ 1 1 y * φ 1 y = Δ * cumulativeSqFinite (φ 1) c₁ y := by
      filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
      exact twoParam_I1_sub_prod_eq ⟨lt_trans hx.1 hy.1, hy.2⟩
        hφ₀ hφ₁ heig₀ heig₁ hW₀ hψ₁_int hbc_prod₁
    have hL1 : Filter.Tendsto (cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁)
        (𝓝[<] c₂) (𝓝 (cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁ c₂)) := by
      rw [show cumulativeSqFinite (darbouxEigenstate φ 1 1) c₁ =
        fun y ↦ ∫ z in c₁..y, darbouxEigenstate φ 1 1 z ^ 2 from
        funext (cumulativeSqFinite_def (darbouxEigenstate φ 1 1) c₁)]
      exact tendsto_integral_Iio (lt_trans hx.1 hx.2) hψ₁_int
    have hR1 : Filter.Tendsto (cumulativeSqFinite (φ 1) c₁) (𝓝[<] c₂) (𝓝 B₂) := by
      rw [show cumulativeSqFinite (φ 1) c₁ = fun y ↦ ∫ z in c₁..y, φ 1 z ^ 2 from
        funext (cumulativeSqFinite_def (φ 1) c₁)]
      exact tendsto_integral_Iio (lt_trans hx.1 hx.2)
        ((hφ₁_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hc)
    linarith [tendsto_nhds_unique ((hL1.sub hbc_prod₂).congr' h_ev) (tendsto_const_nhds.mul hR1)]
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hx.1.le fun y _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hx.1.le fun y _ ↦ sq_nonneg _
  have hA_sub : A₂ - A = ∫ y in x..c₂, φ 0 y ^ 2 :=
    intervalIntegral_sub_left_of_cont hx.1.le hx.2.le (hφ₀_cont.pow 2)
  have hB_sub : B₂ - B = ∫ y in x..c₂, φ 1 y ^ 2 :=
    intervalIntegral_sub_left_of_cont hx.1.le hx.2.le (hφ₁_cont.pow 2)
  have hA_sub_nn : 0 ≤ A₂ - A :=
    hA_sub ▸ intervalIntegral.integral_nonneg hx.2.le fun _ _ ↦ sq_nonneg _
  have hB_sub_nn : 0 ≤ B₂ - B :=
    hB_sub ▸ intervalIntegral.integral_nonneg hx.2.le fun _ _ ↦ sq_nonneg _
  have hCS_left : C ^ 2 ≤ A * B := intervalIntegral_mul_sq_le hx.1.le
    (hφ₀_cont.mono (Set.Icc_subset_Icc_right hx.2.le))
    (hφ₁_cont.mono (Set.Icc_subset_Icc_right hx.2.le))
  have hCS_right : C ^ 2 ≤ (A₂ - A) * (B₂ - B) := by
    have hC_neg : C = -∫ y in x..c₂, φ 0 y * φ 1 y := by
      have hsub := intervalIntegral_sub_left_of_cont hx.1.le hx.2.le
        (fun y hy ↦ (hφ₀_cont y hy).mul (hφ₁_cont y hy))
      simp only [Pi.mul_apply] at hsub
      have hC_eq : C = ∫ y in c₁..x, φ 0 y * φ 1 y := rfl
      rw [hortho] at hsub
      linarith
    rw [hC_neg, neg_sq, hA_sub, hB_sub]
    exact intervalIntegral_mul_sq_le hx.2.le
      (hφ₀_cont.mono (Set.Icc_subset_Icc_left hx.1.le))
      (hφ₁_cont.mono (Set.Icc_subset_Icc_left hx.1.le))
  have hlam₀' : lam 0 < -A₂ ∨ 0 < lam 0 := by
    have h : lam 0 ∉ Set.Icc (-A₂) 0 := hlam₀
    rwa [Set.mem_Icc, not_and_or, not_le, not_le] at h
  have hlam₁' : lam 1 < -(Δ * B₂) ∨ 0 < lam 1 := by
    have h := hlam₁
    rwa [hI₁_c₂, Set.mem_Icc, not_and_or, not_le, not_le] at h
  have hΔB_nn : 0 ≤ Δ * B := mul_nonneg hΔ.le hB_nn
  have hΔB_le : Δ * B ≤ Δ * B₂ := mul_le_mul_of_nonneg_left (by linarith) hΔ.le
  have hdet_ne : (A + lam 0) * (Δ * B + lam 1) - Δ * C ^ 2 ≠ 0 := by
    rcases hlam₀' with h0lt | h0gt <;> rcases hlam₁' with h1lt | h1gt
    · have h1 : A₂ - A < -(A + lam 0) := by linarith
      have h2 : Δ * (B₂ - B) < -(Δ * B + lam 1) := by linarith
      have hprod : Δ * (A₂ - A) * (B₂ - B) < (-(A + lam 0)) * (-(Δ * B + lam 1)) := by
        calc Δ * (A₂ - A) * (B₂ - B) = (A₂ - A) * (Δ * (B₂ - B)) := by ring
          _ ≤ (-(A + lam 0)) * (Δ * (B₂ - B)) :=
              mul_le_mul_of_nonneg_right h1.le (mul_nonneg hΔ.le hB_sub_nn)
          _ < (-(A + lam 0)) * (-(Δ * B + lam 1)) :=
              mul_lt_mul_of_pos_left h2 (lt_of_le_of_lt hA_sub_nn h1)
      have hcs : Δ * C ^ 2 ≤ Δ * (A₂ - A) * (B₂ - B) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hCS_right hΔ.le
      linarith [show (-(A + lam 0)) * (-(Δ * B + lam 1)) = (A + lam 0) * (Δ * B + lam 1) by ring]
    · have h3 : (A + lam 0) * (Δ * B + lam 1) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have h4 : 0 ≤ Δ * C ^ 2 := mul_nonneg hΔ.le (sq_nonneg C)
      linarith
    · have h3 : (A + lam 0) * (Δ * B + lam 1) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have h4 : 0 ≤ Δ * C ^ 2 := mul_nonneg hΔ.le (sq_nonneg C)
      linarith
    · have h1 : A < A + lam 0 := by linarith
      have h2 : Δ * B < Δ * B + lam 1 := by linarith
      have hprod : Δ * A * B < (A + lam 0) * (Δ * B + lam 1) := by
        calc Δ * A * B = A * (Δ * B) := by ring
          _ ≤ (A + lam 0) * (Δ * B) := mul_le_mul_of_nonneg_right h1.le hΔB_nn
          _ < (A + lam 0) * (Δ * B + lam 1) :=
              mul_lt_mul_of_pos_left h2 (lt_of_le_of_lt hA_nn h1)
      have hcs : Δ * C ^ 2 ≤ Δ * A * B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hCS_left hΔ.le
      linarith
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hΔ.ne') hdet_ne)
    (mul_ne_zero (hI₁_ne x hx) (hW₀ x hx))

end Papers.arxiv_2506_12939
