/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.MRCAGivenT1
public import Papers.arxiv_2504_19428.UnifT1Coalescent

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# MRCA Time and Population Joint Density Under an Improper Uniform Prior on $T_1$

Formalizes the joint probability density of the population most recent common ancestor (MRCA) time
$T_2$ and contemporaneous population size $X_{\mathrm{MRCA}}$ conditioned on terminal population
size $X(T_1) = x > 0$ under an improper uniform prior on the initiation time $T_1$, obtained by
integrating the finite-$T_1$ joint density `mrcaGivenT1JointDensity` against the improper-uniform
posterior `unifT1PosteriorDensity` over $(s, \infty)$, together with its marginal $T_2$ integral
consistency and joint normalization in Burden and Griffiths, *The Feller diffusion conditioned on a
single ancestral founder* (`arXiv:2504.19428`), proved under standard Lean axioms in
`Papers.«arxiv-2504.19428»`.

## Main declarations

* Improper-uniform-$T_1$ MRCA joint distribution:
  `Papers.«arxiv-2504.19428».mrcaUnifT1JointDensity`,
  `Papers.«arxiv-2504.19428».mrcaUnifT1JointDensity_def`,
  `Papers.«arxiv-2504.19428».mrcaUnifT1JointDensity_of_pos`,
  `Papers.«arxiv-2504.19428».mrcaUnifT1JointDensity_of_notMem`,
  `Papers.«arxiv-2504.19428».mrcaUnifT1JointDensity_nonneg`,
  `Papers.«arxiv-2504.19428».theorem_mrcaUnifT1`,
  `Papers.«arxiv-2504.19428».integral_mrcaUnifT1JointDensity_z`,
  `Papers.«arxiv-2504.19428».integral_mrcaUnifT1JointDensity_eq_one`.

## Source correspondence

* Section 7.2 of `paper_SingleFounder_v56_arxiv.tex`:
  - Theorem 10 (`\label{jointMRCAUnifT1}`):
    `mrcaUnifT1JointDensity`, `theorem_mrcaUnifT1`, `integral_mrcaUnifT1JointDensity_z`,
    `integral_mrcaUnifT1JointDensity_eq_one`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### MRCA Joint Density Under an Improper Uniform Prior on $T_1$ -/

/-- Joint probability density of $(T_2, X_{\mathrm{MRCA}})$ given terminal population size
$X(T_1) = x > 0$ under an improper uniform prior on $T_1$, supported on $s > 0$ and $z > 0$:
$$f_{T_2, X_{\mathrm{MRCA}}}^{\mathrm{unif}\,T_1}(s, z; x) =
\frac{1}{2} \left(\frac{\mu(s; |\alpha|)}{\beta(s; |\alpha|)}\right)^2
x^2 e^{-x / \beta(s; |\alpha|)} e^{-z \mu(s; |\alpha|)}.$$ -/
def mrcaUnifT1JointDensity (α x s z : ℝ) : ℝ :=
  if 0 < s ∧ 0 < z then
    (1 / 2) * (fellerMu |α| s / fellerBeta |α| s) ^ 2 * x ^ 2 *
      Real.exp (-x / fellerBeta |α| s) * Real.exp (-z * fellerMu |α| s)
  else 0

/-- Definitional unfolding of `mrcaUnifT1JointDensity`. -/
theorem mrcaUnifT1JointDensity_def (α x s z : ℝ) :
    mrcaUnifT1JointDensity α x s z =
      if 0 < s ∧ 0 < z then
        (1 / 2) * (fellerMu |α| s / fellerBeta |α| s) ^ 2 * x ^ 2 *
          Real.exp (-x / fellerBeta |α| s) * Real.exp (-z * fellerMu |α| s)
      else 0 := by
  rfl

@[simp, grind =]
theorem mrcaUnifT1JointDensity_of_pos (α x : ℝ) {s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    mrcaUnifT1JointDensity α x s z =
      (1 / 2) * (fellerMu |α| s / fellerBeta |α| s) ^ 2 * x ^ 2 *
        Real.exp (-x / fellerBeta |α| s) * Real.exp (-z * fellerMu |α| s) := by
  simp [mrcaUnifT1JointDensity_def, hs, hz]

/-- `mrcaUnifT1JointDensity` vanishes outside $(0, \infty) \times (0, \infty)$. -/
theorem mrcaUnifT1JointDensity_of_notMem (α x s z : ℝ) (h : ¬(0 < s ∧ 0 < z)) :
    mrcaUnifT1JointDensity α x s z = 0 := by
  simp [mrcaUnifT1JointDensity_def, h]

/-- Nonnegativity of `mrcaUnifT1JointDensity` for all real arguments. -/
theorem mrcaUnifT1JointDensity_nonneg (α x s z : ℝ) :
    0 ≤ mrcaUnifT1JointDensity α x s z := by
  rw [mrcaUnifT1JointDensity_def]
  split_ifs with h
  · have hμ := fellerMu_pos |α| h.1
    have hβ := fellerBeta_pos |α| h.1
    positivity
  · exact le_rfl

private lemma mrcaUnifT1_integrand_eq (α x : ℝ) {s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    Set.EqOn
      (fun t ↦ mrcaGivenT1JointDensity α t x s z * unifT1PosteriorDensity α x t)
      (fun t ↦
        ((1 / 2) * (fellerMu |α| s / fellerBeta |α| s) ^ 2 * x ^ 2 *
          Real.exp (-x / fellerBeta |α| s) * Real.exp (-z / fellerBeta |α| s)) *
        (z / 2 * (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
          Real.exp (-z * fellerMu |α| (t - s))))
      (Set.Ioi s) := by
  intro t ht
  have ht_pos : 0 < t := lt_trans hs ht
  have hts : 0 < t - s := sub_pos.mpr ht
  have hβs := fellerBeta_pos |α| hs
  have hμt := fellerMu_pos |α| ht_pos
  have hβt := fellerBeta_pos |α| ht_pos
  have hβts := fellerBeta_pos |α| hts
  dsimp only
  rw [mrcaGivenT1JointDensity_of_mem α t x hs ht hz, unifT1PosteriorDensity_of_pos α x ht_pos,
    fellerU_symm |α| hs ht, fellerU_def, sub_sub_cancel]
  have hexp_z : Real.exp (-z * ((fellerBeta |α| s)⁻¹ + fellerMu |α| (t - s))) =
      Real.exp (-z / fellerBeta |α| s) * Real.exp (-z * fellerMu |α| (t - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_x : Real.exp (-x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹)) *
      Real.exp (-x / fellerBeta |α| t) = Real.exp (-x / fellerBeta |α| s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (1 / 2) * ((fellerMu |α| s ^ 2 * fellerBeta |α| t * fellerMu |α| (t - s)) /
        (fellerBeta |α| s ^ 2 * fellerMu |α| t * fellerBeta |α| (t - s))) *
        z * x * Real.exp (-z * ((fellerBeta |α| s)⁻¹ + fellerMu |α| (t - s))) *
        Real.exp (-x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹)) *
        ((x / 2) * (fellerMu |α| t / fellerBeta |α| t) * Real.exp (-x / fellerBeta |α| t))
      = (1 / 2) * (fellerMu |α| s / fellerBeta |α| s) ^ 2 * x ^ 2 *
          (Real.exp (-x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹)) *
            Real.exp (-x / fellerBeta |α| t)) *
          Real.exp (-z * ((fellerBeta |α| s)⁻¹ + fellerMu |α| (t - s))) *
          (z / 2 * (fellerMu |α| (t - s) / fellerBeta |α| (t - s))) := by
        field_simp [hβs.ne', hμt.ne', hβt.ne', hβts.ne']
    _ = _ := by rw [hexp_x, hexp_z]; ring

/-- Mixing the finite-$T_1$ MRCA joint density `mrcaGivenT1JointDensity` against the
improper-uniform posterior density `unifT1PosteriorDensity` over $t \in (s, \infty)$ yields
`mrcaUnifT1JointDensity α x s z` for all $\alpha, x \in \mathbb{R}$, $s > 0$, and $z > 0$. -/
theorem theorem_mrcaUnifT1 (α x : ℝ) {s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    ∫ t in Set.Ioi s, mrcaGivenT1JointDensity α t x s z * unifT1PosteriorDensity α x t =
      mrcaUnifT1JointDensity α x s z := by
  let C : ℝ := (1 / 2) * (fellerMu |α| s / fellerBeta |α| s) ^ 2 * x ^ 2 *
    Real.exp (-x / fellerBeta |α| s) * Real.exp (-z / fellerBeta |α| s)
  let g : ℝ → ℝ := fun t ↦ if t ≤ s then 0 else C * Real.exp (-z * fellerMu |α| (t - s))
  have hcongr : Set.EqOn
      (fun t ↦ mrcaGivenT1JointDensity α t x s z * unifT1PosteriorDensity α x t)
      (fun t ↦ C * (z / 2 * (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
        Real.exp (-z * fellerMu |α| (t - s))))
      (Set.Ioi s) := mrcaUnifT1_integrand_eq α x hs hz
  have hderiv : ∀ t ∈ Set.Ioi s, HasDerivAt g
      (C * (z / 2 * (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
        Real.exp (-z * fellerMu |α| (t - s)))) t := by
    intro t ht
    have hts : 0 < t - s := sub_pos.mpr ht
    have hsub : HasDerivAt (fun u ↦ u - s) 1 t := by simpa using (hasDerivAt_id t).sub_const s
    have hμ_deriv : HasDerivAt (fun u ↦ fellerMu |α| (u - s))
        (-(fellerMu |α| (t - s) / (2 * fellerBeta |α| (t - s)))) t := by
      simpa [Function.comp_def] using (hasDerivAt_fellerMu |α| hts).comp t hsub
    have harg : HasDerivAt (fun u ↦ -z * fellerMu |α| (u - s))
        (-z * -(fellerMu |α| (t - s) / (2 * fellerBeta |α| (t - s)))) t :=
      hμ_deriv.const_mul (-z)
    have hexp := harg.exp.const_mul C
    have hev : (fun u ↦ C * Real.exp (-z * fellerMu |α| (u - s))) =ᶠ[𝓝 t] g := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : s < u)
      simp [g, not_le.mpr hu]
    convert hexp.congr_of_eventuallyEq hev.symm using 1
    ring
  have hlim_s : Tendsto (fun t ↦ C * Real.exp (-z * fellerMu |α| (t - s))) (𝓝[>] s) (𝓝 0) := by
    have hsub : Tendsto (fun t ↦ t - s) (𝓝[>] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ ↦ t - s) := continuous_id.sub continuous_const
        simpa using (hc.tendsto s).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Set.mem_Ioi.mpr (sub_pos.mpr ht)
    have hμ_top : Tendsto (fun v ↦ fellerMu |α| v) (𝓝[>] 0) atTop := by
      have hsub2 := (tendsto_inv_fellerBeta_nhdsGT_zero |α|).atTop_add
        (tendsto_const_nhds (x := 2 * |α|))
      refine hsub2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
      linarith [fellerMu_sub_inv_fellerBeta |α| hv]
    have harg_bot : Tendsto (fun t ↦ -z * fellerMu |α| (t - s)) (𝓝[>] s) atBot :=
      (hμ_top.comp hsub).const_mul_atTop_of_neg (neg_lt_zero.mpr hz)
    simpa using (Real.tendsto_exp_atBot.comp harg_bot).const_mul C
  have hcont : ContinuousWithinAt g (Set.Ici s) s := by
    rw [ContinuousWithinAt, show g s = 0 by simp [g], ← Set.Ioi_union_left, nhdsWithin_union,
      tendsto_sup]
    refine ⟨hlim_s.congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
      simp [g, not_le.mpr ht]
    · rw [nhdsWithin_singleton]; simpa [g] using tendsto_pure_nhds g s
  have hlim_top : Tendsto g atTop (𝓝 (C * Real.exp (-z * (2 * |α|)))) := by
    have hev : (fun t ↦ C * Real.exp (-z * fellerMu |α| (t - s))) =ᶠ[atTop] g := by
      filter_upwards [eventually_gt_atTop s] with t ht
      simp [g, not_le.mpr ht]
    refine Tendsto.congr' hev ?_
    have hsub : Tendsto (fun t ↦ t - s) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -s))
    have hμ_lim : Tendsto (fun t ↦ fellerMu |α| (t - s)) atTop (𝓝 (2 * |α|)) :=
      (tendsto_fellerMu_abs_atTop α).comp hsub
    exact ((Real.continuous_exp.tendsto _).comp (hμ_lim.const_mul (-z))).const_mul C
  have hnonneg : ∀ t ∈ Set.Ioi s,
      0 ≤ C * (z / 2 * (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
        Real.exp (-z * fellerMu |α| (t - s))) := fun t ht ↦ by
    have hts : 0 < t - s := sub_pos.mpr ht
    have hμts := fellerMu_pos |α| hts
    have hβts := fellerBeta_pos |α| hts
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim_top
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hint, show g s = 0 by simp [g], sub_zero,
    mrcaUnifT1JointDensity_of_pos α x hs hz]
  have hsub_id : (fellerBeta |α| s)⁻¹ + 2 * |α| = fellerMu |α| s := by
    linarith [fellerMu_sub_inv_fellerBeta |α| hs]
  have hexp_final : Real.exp (-z / fellerBeta |α| s) * Real.exp (-z * (2 * |α|)) =
      Real.exp (-z * fellerMu |α| s) := by
    rw [← Real.exp_add]; congr 1; rw [← hsub_id]; ring
  dsimp only [C]
  calc
    (1 / 2) * (fellerMu |α| s / fellerBeta |α| s) ^ 2 * x ^ 2 *
        Real.exp (-x / fellerBeta |α| s) * Real.exp (-z / fellerBeta |α| s) *
        Real.exp (-z * (2 * |α|))
      = (1 / 2) * (fellerMu |α| s / fellerBeta |α| s) ^ 2 * x ^ 2 *
          Real.exp (-x / fellerBeta |α| s) *
          (Real.exp (-z / fellerBeta |α| s) * Real.exp (-z * (2 * |α|))) := by ring
    _ = (1 / 2) * (fellerMu |α| s / fellerBeta |α| s) ^ 2 * x ^ 2 *
          Real.exp (-x / fellerBeta |α| s) * Real.exp (-z * fellerMu |α| s) := by
        rw [hexp_final]

/-- Marginal $T_2$ density under an improper uniform prior on $T_1$, obtained by integrating
`mrcaUnifT1JointDensity α x s z` over $z \in (0, \infty)$: equals
`unifT1CoalescentDensity α x 2 s` for $s > 0$. -/
theorem integral_mrcaUnifT1JointDensity_z (α x : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ z in Set.Ioi (0 : ℝ), mrcaUnifT1JointDensity α x s z =
      unifT1CoalescentDensity α x 2 s := by
  have hμ := fellerMu_pos |α| hs
  let c : ℝ := (1 / 2) * (fellerMu |α| s / fellerBeta |α| s) ^ 2 * x ^ 2 *
    Real.exp (-x / fellerBeta |α| s)
  have heq : Set.EqOn (fun z ↦ mrcaUnifT1JointDensity α x s z)
      (fun z ↦ c * (z ^ 0 * Real.exp (-(fellerMu |α| s * z)))) (Set.Ioi 0) := fun z hz ↦ by
    dsimp only
    rw [mrcaUnifT1JointDensity_of_pos α x hs (Set.mem_Ioi.mp hz), pow_zero, one_mul]
    have hexp : Real.exp (-z * fellerMu |α| s) = Real.exp (-(fellerMu |α| s * z)) := by
      congr 1; ring
    rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi 0 hμ, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    unifT1CoalescentDensity_of_mem α x (by norm_num : 1 ≤ 2) hs]
  simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  dsimp only [c]
  have hβ := fellerBeta_pos |α| hs
  field_simp [hμ.ne', hβ.ne']

/-- Joint normalization of `mrcaUnifT1JointDensity` over $(0, \infty) \times (0, \infty)$ for
$x > 0$. -/
theorem integral_mrcaUnifT1JointDensity_eq_one (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ s in Set.Ioi (0 : ℝ), ∫ z in Set.Ioi (0 : ℝ), mrcaUnifT1JointDensity α x s z = 1 := by
  have heq : Set.EqOn
      (fun s ↦ ∫ z in Set.Ioi (0 : ℝ), mrcaUnifT1JointDensity α x s z)
      (unifT1CoalescentDensity α x 2) (Set.Ioi 0) := fun s hs ↦
    integral_mrcaUnifT1JointDensity_z α x hs
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  exact integral_unifT1CoalescentDensity_eq_one α hx (by norm_num : 1 ≤ 2)

end Papers.arxiv_2504_19428

end
