module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, Syed Abbas, "Set-Valued
   Riemann-Liouville integral and some Regular Selections", arXiv:2512.23584 (v2),
   https://arxiv.org/abs/2512.23584. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23584.MeasurableSelections

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness Witnesses for $0 < \rho < 1$ under Mere Integrable Boundedness

In `v2` (`New_Arxiv_Version.tex`) of Subhash Chandra and Syed Abbas, *Set-valued Riemann-Liouville
integral and some regular selections* (`arXiv:2512.23584v2`), Theorems 3.2 (`\label{THnonempty}`,
`New_Arxiv_Version.tex:372-375`) and 3.4 (`\label{conti}`, `New_Arxiv_Version.tex:442-447`)—as well
as Theorem 3.9(a) (`New_Arxiv_Version.tex:865`), which invokes Theorem 3.4—require $F$ to be
bounded on $[a, b]$ and hold as stated for all $\rho > 0$. The genuine-carrier $\rho = 1/2$
constructions on $[0, 1]$ formalized here establish sharpness of that boundedness hypothesis:
weakening boundedness on $[a, b]$ to mere integrable boundedness causes nonemptiness, Hausdorff
continuity, and compactness of ${}_a\mathfrak{J}^\rho F$ to fail for $0 < \rho < 1$:

1. **Singleton blow-up at $u = 1/2$ (`singularTestFn`, `singularSingletonMap`,
   `sharpness_nonempty_and_conti_half`)**: $F(t) = \{f(t)\}$ with
   $f(t) = (1/2 - t)^{-1/2}\,\mathbf{1}_{[0, 1/2)}(t)$ has nonempty compact convex values, Borel
   graph, and integrable boundedness on $[0, 1]$, yet ${}_0\mathfrak{J}^{1/2} F(1/2) = \emptyset$,
   extended Hausdorff continuity fails at $1/2$, and $({}_0 J^{1/2} f)(u) \to +\infty$ as
   $u \to (1/2)^-$, so no nonempty bounded assignment at $u = 1/2$ (including `{0}` from Bochner
   totalization) can make the fractional integral Hausdorff continuous at $1/2$.
2. **Everywhere nonempty compact jump discontinuity (`jumpTestFn`, `jumpSingletonMap`,
   `sharpness_jump_discontinuity_half`)**: $G(t) = \{g(t)\}$ with
   $g(t) = (t - 1/2)^{-1/2}\,\mathbf{1}_{(1/2, 1]}(t)$ has nonempty compact convex values, Borel
   graph, integrable boundedness, and nonempty compact singleton integral
   ${}_0\mathfrak{J}^{1/2} G(u)$ at every $u \in [0, 1]$, yet jumps from $\{0\}$ on $[0, 1/2]$ to
   $\{\Gamma(1/2)\}$ on $(1/2, 1]$, showing that `IsHausdorffContinuousOn` fails without
   boundedness even when all fibers are nonempty and compact.
3. **Nonempty unbounded/non-compact fiber (`singularIntervalMap`,
   `sharpness_noncompact_half`)**: $H(t) = [0, f(t)]$ has nonempty compact convex values, Borel
   graph, integrable boundedness, and nonempty integral ${}_0\mathfrak{J}^{1/2} H(1/2)$ (containing
   $0$), yet ${}_0\mathfrak{J}^{1/2} H(1/2)$ is unbounded and non-compact.
4. **Compact-interval singleton witness for Remark 2.14 (`New_Arxiv_Version.tex:246-264`)**:
   `exists_integrablyBoundedOn_not_isBoundedSetValuedOn` shows that `singularSingletonMap` is
   integrably bounded on $[0, 1]$ with nonempty compact convex values and Borel graph, yet is not
   bounded on $[0, 1]$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23584

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Auxiliary integral and Borel-graph lemmas -/

private lemma integral_Ioo_inv_half_sub {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (1 / 2)) :
    ∫ t in Ioo (0 : ℝ) u, (1 / 2 - t)⁻¹ = -Real.log (1 - 2 * u) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun x : ℝ ↦ -Real.log (1 / 2 - x)) (1 / 2 - t)⁻¹ t := by
    intro t ht
    rw [uIcc_of_le hu.1] at ht
    have hpos : 0 < 1 / 2 - t := by linarith [ht.2, hu.2]
    have hsub : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) - x) (-1) t := by
      convert (hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t) using 1
      · rfl
      · ring
    have hlog := (Real.hasDerivAt_log hpos.ne').comp t hsub
    convert hlog.neg using 1
    · rfl
    · ring
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 / 2 - t)⁻¹) (uIcc 0 u) := by
    rw [uIcc_of_le hu.1]
    refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
    linarith [ht.2, hu.2]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 - t)⁻¹) volume 0 u :=
    hcont.intervalIntegrable
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hsub_ne : (1 / 2 - u : ℝ) ≠ 0 := by linarith [hu.2]
  have hdiv : (1 / 2 - u) / (1 / 2 : ℝ) = 1 - 2 * u := by ring
  rw [sub_zero, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← neg_sub,
    ← Real.log_div hsub_ne h12, hdiv]

private lemma isBorelSetValuedOn_singleton {f : ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    IsBorelSetValuedOn (fun t ↦ {f t}) a b := by
  rw [isBorelSetValuedOn_iff]
  have hgr : setValuedGraphOn (fun t ↦ {f t}) a b =
      (Icc a b ×ˢ univ) ∩ (fun p : ℝ × ℝ ↦ p.2 - f p.1) ⁻¹' {0} := by
    ext ⟨t, y⟩
    simp [sub_eq_zero]
  rw [hgr]
  exact (measurableSet_Icc.prod MeasurableSet.univ).inter
    ((measurable_snd.sub (hf.comp measurable_fst)) (measurableSet_singleton 0))

private lemma tendsto_neg_log_one_sub_two_mul :
    Tendsto (fun u : ℝ ↦ -Real.log (1 - 2 * u)) (𝓝[<] (1 / 2)) atTop := by
  have hsub : Tendsto (fun u : ℝ ↦ 1 - 2 * u) (𝓝[<] (1 / 2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun u : ℝ ↦ (1 : ℝ) - 2 * u) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      have h0 : (1 : ℝ) - 2 * (1 / 2 : ℝ) = 0 := by norm_num
      simpa [h0] using (hc.continuousAt (x := (1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change (0 : ℝ) < 1 - 2 * u
      linarith [mem_Iio.mp hu]
  exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp hsub

/-! ### Sharpness witness 1: Singleton blow-up at $u = 1/2$, $\rho = 1/2$ on $[0, 1]$ -/

/-- Singular $L^1([0, 1])$ test function $f(t) = (1/2 - t)^{-1/2}\,\mathbf{1}_{[0, 1/2)}(t)$ whose
Riemann–Liouville fractional integral of order $\rho = 1/2$ diverges at $u = 1/2$. -/
def singularTestFn (t : ℝ) : ℝ :=
  if t ∈ Ico (0 : ℝ) (1 / 2) then (1 / 2 - t) ^ (-(1 / 2 : ℝ)) else 0

/-- Defining equation for `singularTestFn`. -/
lemma singularTestFn_def :
    singularTestFn =
      fun t : ℝ ↦ if t ∈ Ico (0 : ℝ) (1 / 2) then (1 / 2 - t) ^ (-(1 / 2 : ℝ)) else 0 := by
  rfl

/-- Pointwise evaluation of `singularTestFn`. -/
@[simp]
theorem singularTestFn_apply (t : ℝ) :
    singularTestFn t =
      if t ∈ Ico (0 : ℝ) (1 / 2) then (1 / 2 - t) ^ (-(1 / 2 : ℝ)) else 0 := by
  rfl

/-- Singleton-valued multifunction $F(t) = \{f(t)\}$ built from `singularTestFn`. -/
def singularSingletonMap (t : ℝ) : Set ℝ :=
  {singularTestFn t}

/-- Defining equation for `singularSingletonMap`. -/
lemma singularSingletonMap_def :
    singularSingletonMap = fun t : ℝ ↦ {singularTestFn t} := by
  rfl

/-- Pointwise evaluation of `singularSingletonMap`. -/
@[simp]
theorem singularSingletonMap_apply (t : ℝ) :
    singularSingletonMap t = {singularTestFn t} := by
  rfl

/-- `singularTestFn` is everywhere non-negative. -/
theorem singularTestFn_nonneg (t : ℝ) : 0 ≤ singularTestFn t := by
  rw [singularTestFn_apply]
  split_ifs with ht
  · exact Real.rpow_nonneg (by linarith [ht.2]) _
  · exact le_rfl

/-- `singularTestFn` is Borel measurable. -/
theorem measurable_singularTestFn : Measurable singularTestFn := by
  rw [singularTestFn_def]
  exact Measurable.ite measurableSet_Ico
    ((measurable_const.sub measurable_id).pow_const _) measurable_const

/-- `singularTestFn` is Lebesgue integrable on $[0, 1]$. -/
theorem integrableOn_singularTestFn : IntegrableOn singularTestFn (Icc 0 1) volume := by
  have hunion : Icc (0 : ℝ) 1 = Ico (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 :=
    (Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 - t) ^ (-(1 / 2 : ℝ))) volume 0 (1 / 2) := by
      simpa [sub_self] using (h0.comp_sub_left (1 / 2 : ℝ)).symm
    have h2 : IntegrableOn (fun t : ℝ ↦ (1 / 2 - t) ^ (-(1 / 2 : ℝ)))
        (Ico (0 : ℝ) (1 / 2)) volume := by
      have hioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h1
      exact hioo.congr_set_ae Ioo_ae_eq_Ico.symm
    refine h2.congr_fun (fun t ht ↦ ?_) measurableSet_Ico
    rw [singularTestFn_apply]
    exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)).symm
  · refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    rw [singularTestFn_apply]
    have hnot : t ∉ Ico (0 : ℝ) (1 / 2) := fun h ↦ not_lt.mpr ht.1 h.2
    exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)).symm

/-- `singularSingletonMap` is Borel-measurable on $[0, 1]$. -/
theorem isBorelSetValuedOn_singularSingletonMap :
    IsBorelSetValuedOn singularSingletonMap 0 1 := by
  rw [singularSingletonMap_def]
  exact isBorelSetValuedOn_singleton measurable_singularTestFn 0 1

/-- `singularSingletonMap` is integrably bounded on $[0, 1]$ (dominated by `singularTestFn`). -/
theorem isIntegrablyBoundedOn_singularSingletonMap :
    IsIntegrablyBoundedOn singularSingletonMap 0 1 := by
  refine isIntegrablyBoundedOn_iff.mpr ⟨singularTestFn, integrableOn_singularTestFn, ?_⟩
  intro t _ x hx
  rw [singularSingletonMap_apply, mem_singleton_iff] at hx
  rw [hx, abs_of_nonneg (singularTestFn_nonneg t)]

/-- `singularTestFn` is not Riemann–Liouville integrable of order $1/2$ at $u = 1/2$. -/
theorem not_riemannLiouvilleIntegrable_singularTestFn_half :
    ¬ RiemannLiouvilleIntegrable (1 / 2) 0 singularTestFn (1 / 2) := by
  intro hrl
  rw [riemannLiouvilleIntegrable_iff] at hrl
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hinv_int : IntegrableOn (fun t : ℝ ↦ (1 / 2 - t)⁻¹) (Ioo (0 : ℝ) (1 / 2)) volume := by
    have hmul : IntegrableOn
        (fun t ↦ Real.Gamma (1 / 2) *
          (((1 / 2 - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) • singularTestFn t))
        (Ioo (0 : ℝ) (1 / 2)) volume := hrl.const_mul (Real.Gamma (1 / 2))
    refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hpos : 0 < 1 / 2 - t := sub_pos.mpr ht.2
    have ht_ico : t ∈ Ico (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
    have hpow : (1 / 2 - t) ^ (1 / 2 - 1 : ℝ) * (1 / 2 - t) ^ (-(1 / 2 : ℝ)) = (1 / 2 - t)⁻¹ := by
      rw [← Real.rpow_add hpos]
      norm_num
      exact Real.rpow_neg_one (1 / 2 - t)
    simp only [singularTestFn_apply, ht_ico, ↓reduceIte, smul_eq_mul]
    calc
      Real.Gamma (1 / 2) * ((1 / 2 - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2) *
          (1 / 2 - t) ^ (-(1 / 2 : ℝ)))
        = (Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) *
            ((1 / 2 - t) ^ (1 / 2 - 1 : ℝ) * (1 / 2 - t) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 1 * (1 / 2 - t)⁻¹ := by rw [div_self hG.ne', hpow]
      _ = (1 / 2 - t)⁻¹ := one_mul _
  set M := ∫ t in Ioo (0 : ℝ) (1 / 2), (1 / 2 - t)⁻¹
  have hle : ∀ᶠ u in 𝓝[<] (1 / 2 : ℝ), -Real.log (1 - 2 * u) ≤ M := by
    have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hmem] with u hu
    rw [← integral_Ioo_inv_half_sub ⟨hu.1.le, hu.2⟩]
    refine setIntegral_mono_set hinv_int ?_ (Eventually.of_forall (Ioo_subset_Ioo_right hu.2.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact inv_nonneg.mpr (sub_pos.mpr ht.2).le
  have hgt : ∀ᶠ u in 𝓝[<] (1 / 2 : ℝ), M < -Real.log (1 - 2 * u) :=
    tendsto_neg_log_one_sub_two_mul.eventually (eventually_gt_atTop M)
  obtain ⟨u, h1, h2⟩ := (hle.and hgt).exists
  exact not_lt.mpr h1 h2

/-- Sharpness witness for boundedness in Theorem 3.2 (`\label{THnonempty}`,
`New_Arxiv_Version.tex:372-375`) at $u = 1/2$, $\rho = 1/2$: under mere integrable boundedness,
${}_0\mathfrak{J}^{1/2} F(1/2) = \emptyset$. -/
theorem setValuedRLIntegral_singularSingletonMap_half :
    setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap (1 / 2) = ∅ := by
  ext y
  simp only [mem_setValuedRLIntegral_iff, mem_empty_iff_false, iff_false]
  rintro ⟨f, hf_sel, hf_rl, -⟩
  apply not_riemannLiouvilleIntegrable_singularTestFn_half
  rw [riemannLiouvilleIntegrable_iff] at hf_rl ⊢
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))
  have hf_ae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) (1 / 2))), f t = singularTestFn t := by
    have hmem := ae_mono (Measure.restrict_mono hsub le_rfl) hf_sel.ae_mem
    filter_upwards [hmem] with t ht
    simpa [singularSingletonMap_apply] using ht
  refine hf_rl.congr_fun_ae ?_
  filter_upwards [hf_ae] with t ht
  rw [ht]

/-- For every $u \in [0, 1/2)$, `singularTestFn` is Riemann–Liouville integrable of order $1/2$
at $u$. -/
theorem riemannLiouvilleIntegrable_singularTestFn_of_mem_Ico {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (1 / 2)) :
    RiemannLiouvilleIntegrable (1 / 2) 0 singularTestFn u := by
  refine riemannLiouvilleIntegrable_of_abs_le (M := (1 / 2 - u) ^ (-(1 / 2 : ℝ)))
    (by norm_num) hu.1 measurable_singularTestFn.aestronglyMeasurable fun t ht ↦ ?_
  have ht_ico : t ∈ Ico (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.trans hu.2⟩
  rw [abs_of_nonneg (singularTestFn_nonneg t), singularTestFn_apply,
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht_ico)]
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu.2) (by linarith [ht.2]) (by norm_num)

/-- For every $u \in [0, 1/2)$, ${}_0\mathfrak{J}^{1/2} F(u) = \{({}_0 J^{1/2} f)(u)\}$. -/
theorem setValuedRLIntegral_singularSingletonMap_of_mem_Ico {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (1 / 2)) :
    setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap u =
      {riemannLiouvilleIntegral (1 / 2) 0 singularTestFn u} := by
  ext y
  rw [mem_setValuedRLIntegral_iff, mem_singleton_iff]
  constructor
  · rintro ⟨f, hf_sel, -, rfl⟩
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    refine integral_congr_ae ?_
    have hsub : Ioo (0 : ℝ) u ⊆ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith [hu.2]))
    have hf_ae := ae_mono (Measure.restrict_mono hsub le_rfl) hf_sel.ae_mem
    filter_upwards [hf_ae] with t ht
    have hft : f t = singularTestFn t := by simpa [singularSingletonMap_apply] using ht
    rw [hft]
  · rintro rfl
    refine ⟨singularTestFn,
      isIntegrableAESelectionOn_of_isIntegrableSelectionOn ⟨integrableOn_singularTestFn, ?_⟩,
      riemannLiouvilleIntegrable_singularTestFn_of_mem_Ico hu, rfl⟩
    intro t _
    simp [singularSingletonMap_apply]

/-- Explicit logarithmic lower bound on $({}_0 J^{1/2} f)(u)$ for $u \in [0, 1/2)$. -/
theorem riemannLiouvilleIntegral_singularTestFn_ge {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (1 / 2)) :
    (Real.Gamma (1 / 2))⁻¹ * (-Real.log (1 - 2 * u)) ≤
      riemannLiouvilleIntegral (1 / 2) 0 singularTestFn u := by
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 / 2 - t)⁻¹) (Icc 0 u) := by
    refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
    linarith [ht.2, hu.2]
  have hinv_int : IntegrableOn (fun t : ℝ ↦ (Real.Gamma (1 / 2))⁻¹ * (1 / 2 - t)⁻¹)
      (Ioo (0 : ℝ) u) volume :=
    (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
  have hrl_int : IntegrableOn
      (fun t : ℝ ↦ ((u - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) • singularTestFn t)
      (Ioo (0 : ℝ) u) volume :=
    riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_singularTestFn_of_mem_Ico hu)
  rw [← integral_Ioo_inv_half_sub hu, ← integral_const_mul, riemannLiouvilleIntegral_def]
  refine setIntegral_mono_on hinv_int hrl_int measurableSet_Ioo fun t ht ↦ ?_
  have ht_ico : t ∈ Ico (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.trans hu.2⟩
  have hut : 0 < u - t := sub_pos.mpr ht.2
  have hht : 0 < 1 / 2 - t := sub_pos.mpr ht_ico.2
  have hrpow_le : (1 / 2 - t) ^ (-(1 / 2 : ℝ)) ≤ (u - t) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hut (by linarith [hu.2]) (by norm_num)
  have hprod : (1 / 2 - t)⁻¹ ≤ (u - t) ^ (1 / 2 - 1 : ℝ) * singularTestFn t := by
    rw [singularTestFn_apply, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht_ico)]
    have hmul_eq : (1 / 2 - t)⁻¹ = (1 / 2 - t) ^ (-(1 / 2 : ℝ)) * (1 / 2 - t) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hht]
      norm_num
      exact (Real.rpow_neg_one (1 / 2 - t)).symm
    have hexp : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hmul_eq, hexp]
    exact mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hht.le _)
  calc
    (Real.Gamma (1 / 2))⁻¹ * (1 / 2 - t)⁻¹
      ≤ (Real.Gamma (1 / 2))⁻¹ * ((u - t) ^ (1 / 2 - 1 : ℝ) * singularTestFn t) :=
        mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hG.le)
    _ = ((u - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) • singularTestFn t := by
        rw [smul_eq_mul]
        ring

/-- The fractional integral $({}_0 J^{1/2} f)(u)$ diverges to $+\infty$ as $u \to (1/2)^-$. -/
theorem tendsto_riemannLiouvilleIntegral_singularTestFn_nhdsLT_half :
    Tendsto (riemannLiouvilleIntegral (1 / 2) 0 singularTestFn) (𝓝[<] (1 / 2)) atTop := by
  have hG : 0 < (Real.Gamma (1 / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
  have hlow : Tendsto (fun u : ℝ ↦ (Real.Gamma (1 / 2))⁻¹ * (-Real.log (1 - 2 * u)))
      (𝓝[<] (1 / 2)) atTop :=
    Filter.Tendsto.const_mul_atTop hG tendsto_neg_log_one_sub_two_mul
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
  exact riemannLiouvilleIntegral_singularTestFn_ge ⟨hu.1.le, hu.2⟩

/-- Regardless of what nonempty bounded set $S \subseteq \mathbb{R}$ is assigned at $u = 1/2$
(for instance $S = \{0\}$ under Bochner totalization), replacing the value of
${}_0\mathfrak{J}^{1/2} F$ at $1/2$ by $S$ yields a map that is not Hausdorff continuous at $1/2$
on $[0, 1]$. -/
theorem not_isHausdorffContinuousAtOn_singularSingletonMap_update_half (S : Set ℝ)
    (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) :
    ¬ IsHausdorffContinuousAtOn
        (fun u ↦ if u = 1 / 2 then S else setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap u)
        0 1 (1 / 2) := by
  intro hcont
  rw [isHausdorffContinuousAtOn_iff] at hcont
  have hle_nhds : 𝓝[<] (1 / 2 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] (1 / 2 : ℝ) := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    exact ⟨hu.1.le, by linarith [hu.2]⟩
  have hzero : Tendsto (fun u ↦ hausdorffDist
      (if u = 1 / 2 then S else setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap u) S)
      (𝓝[<] (1 / 2)) (𝓝 0) := by
    simpa using hcont.mono_left hle_nhds
  obtain ⟨M, hM⟩ := hS_bdd.subset_closedBall (0 : ℝ)
  have hsub : Tendsto (fun u ↦ riemannLiouvilleIntegral (1 / 2) 0 singularTestFn u - M)
      (𝓝[<] (1 / 2)) atTop :=
    tendsto_riemannLiouvilleIntegral_singularTestFn_nhdsLT_half.atTop_add tendsto_const_nhds
  have hdist_top : Tendsto (fun u ↦ hausdorffDist
      (if u = 1 / 2 then S else setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap u) S)
      (𝓝[<] (1 / 2)) atTop := by
    refine tendsto_atTop_mono' _ ?_ hsub
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    have hne : u ≠ 1 / 2 := hu.2.ne
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
      setValuedRLIntegral_singularSingletonMap_of_mem_Ico ⟨hu.1.le, hu.2⟩]
    have hfin : hausdorffEDist {riemannLiouvilleIntegral (1 / 2) 0 singularTestFn u} S ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded (singleton_nonempty _) hS_ne
        Bornology.isBounded_singleton hS_bdd
    refine le_trans ?_ (infDist_le_hausdorffDist_of_mem (mem_singleton _) hfin)
    refine (le_infDist hS_ne).mpr fun s hs ↦ ?_
    have hsM : |s| ≤ M := by simpa [mem_closedBall, Real.dist_eq] using hM hs
    rw [Real.dist_eq]
    linarith [le_abs_self (riemannLiouvilleIntegral (1 / 2) 0 singularTestFn u - s),
      (abs_le.mp hsM).2]
  have hlt1 : ∀ᶠ u in 𝓝[<] (1 / 2 : ℝ), hausdorffDist
      (if u = 1 / 2 then S else setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap u) S < 1 :=
    hzero.eventually (Iio_mem_nhds zero_lt_one)
  have hgt1 : ∀ᶠ u in 𝓝[<] (1 / 2 : ℝ), 1 < hausdorffDist
      (if u = 1 / 2 then S else setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap u) S :=
    hdist_top.eventually (eventually_gt_atTop 1)
  obtain ⟨u, h1, h2⟩ := (hlt1.and hgt1).exists
  exact lt_asymm h1 h2

/-- Bundled sharpness witness 1 showing that boundedness in Theorems 3.2 (`\label{THnonempty}`,
`New_Arxiv_Version.tex:372-375`) and 3.4 (`\label{conti}`, `New_Arxiv_Version.tex:442-447`)
cannot be weakened to integrable boundedness when $0 < \rho < 1$: at $\rho = 1/2$ on $[0, 1]$,
`singularSingletonMap` satisfies all remaining hypotheses yet has empty integral at $1/2$ and fails
Hausdorff continuity there under any nonempty bounded fiber assignment. -/
theorem sharpness_nonempty_and_conti_half :
    (∀ t ∈ Icc (0 : ℝ) 1, (singularSingletonMap t).Nonempty) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsCompact (singularSingletonMap t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Convex ℝ (singularSingletonMap t)) ∧
    IsBorelSetValuedOn singularSingletonMap 0 1 ∧
    IsIntegrablyBoundedOn singularSingletonMap 0 1 ∧
    setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap (1 / 2) = ∅ ∧
    ¬ Tendsto (fun u ↦ hausdorffEDist
        (setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap u)
        (setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap (1 / 2)))
        (𝓝[Icc (0 : ℝ) 1] (1 / 2)) (𝓝 0) ∧
    (∀ S : Set ℝ, S.Nonempty → Bornology.IsBounded S →
      ¬ IsHausdorffContinuousAtOn
          (fun u ↦ if u = 1 / 2 then S else
            setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap u)
          0 1 (1 / 2)) := by
  refine ⟨fun t _ ↦ singleton_nonempty _, fun t _ ↦ isCompact_singleton,
    fun t _ ↦ convex_singleton _, isBorelSetValuedOn_singularSingletonMap,
    isIntegrablyBoundedOn_singularSingletonMap, setValuedRLIntegral_singularSingletonMap_half, ?_,
    not_isHausdorffContinuousAtOn_singularSingletonMap_update_half⟩
  intro h_edist
  have hle_nhds : 𝓝[<] (1 / 2 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] (1 / 2 : ℝ) := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    exact ⟨hu.1.le, by linarith [hu.2]⟩
  have hlt : ∀ᶠ u in 𝓝[<] (1 / 2 : ℝ), hausdorffEDist
      (setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap u)
      (setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap (1 / 2)) < ⊤ :=
    (h_edist.mono_left hle_nhds).eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  have heq_top : ∀ᶠ u in 𝓝[<] (1 / 2 : ℝ), hausdorffEDist
      (setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap u)
      (setValuedRLIntegral (1 / 2) 0 1 singularSingletonMap (1 / 2)) = ⊤ := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    rw [setValuedRLIntegral_singularSingletonMap_of_mem_Ico ⟨hu.1.le, hu.2⟩,
      setValuedRLIntegral_singularSingletonMap_half, hausdorffEDist_empty (singleton_nonempty _)]
  obtain ⟨u, h1, h2⟩ := (hlt.and heq_top).exists
  exact (lt_irrefl (⊤ : ℝ≥0∞)) (h2 ▸ h1)

/-! ### Sharpness witness 1b: Everywhere nonempty compact jump discontinuity at $u = 1/2$ -/

/-- Singular $L^1([0, 1])$ test function $g(t) = (t - 1/2)^{-1/2}\,\mathbf{1}_{(1/2, 1]}(t)$ whose
order-$1/2$ Riemann–Liouville integral is finite everywhere on $[0, 1]$ and jumps from $0$ on
$[0, 1/2]$ to $\Gamma(1/2) = \sqrt{\pi}$ on $(1/2, 1]$. -/
def jumpTestFn (t : ℝ) : ℝ :=
  if t ∈ Ioc (1 / 2 : ℝ) 1 then (t - 1 / 2) ^ (-(1 / 2 : ℝ)) else 0

/-- Defining equation for `jumpTestFn`. -/
lemma jumpTestFn_def :
    jumpTestFn =
      fun t : ℝ ↦ if t ∈ Ioc (1 / 2 : ℝ) 1 then (t - 1 / 2) ^ (-(1 / 2 : ℝ)) else 0 := by
  rfl

/-- Pointwise evaluation of `jumpTestFn`. -/
@[simp]
theorem jumpTestFn_apply (t : ℝ) :
    jumpTestFn t =
      if t ∈ Ioc (1 / 2 : ℝ) 1 then (t - 1 / 2) ^ (-(1 / 2 : ℝ)) else 0 := by
  rfl

/-- Singleton-valued multifunction $G(t) = \{g(t)\}$ built from `jumpTestFn`. -/
def jumpSingletonMap (t : ℝ) : Set ℝ :=
  {jumpTestFn t}

/-- Defining equation for `jumpSingletonMap`. -/
lemma jumpSingletonMap_def :
    jumpSingletonMap = fun t : ℝ ↦ {jumpTestFn t} := by
  rfl

/-- Pointwise evaluation of `jumpSingletonMap`. -/
@[simp]
theorem jumpSingletonMap_apply (t : ℝ) :
    jumpSingletonMap t = {jumpTestFn t} := by
  rfl

private lemma jumpTestFn_nonneg (t : ℝ) : 0 ≤ jumpTestFn t := by
  rw [jumpTestFn_apply]
  split_ifs with ht
  · exact Real.rpow_nonneg (by linarith [ht.1]) _
  · exact le_rfl

private lemma measurable_jumpTestFn : Measurable jumpTestFn := by
  rw [jumpTestFn_def]
  exact Measurable.ite measurableSet_Ioc
    ((measurable_id.sub measurable_const).pow_const _) measurable_const

private lemma integrableOn_jumpTestFn : IntegrableOn jumpTestFn (Icc 0 1) volume := by
  have hunion : Icc (0 : ℝ) 1 = Icc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) 1 :=
    (Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    rw [jumpTestFn_apply]
    have hnot : t ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt.mpr ht.2 h.1
    exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)).symm
  · have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - 1 / 2) ^ (-(1 / 2 : ℝ))) volume (1 / 2) 1 := by
      convert h0.comp_sub_right (1 / 2 : ℝ) using 1 <;> norm_num
    have h2 : IntegrableOn (fun t : ℝ ↦ (t - 1 / 2) ^ (-(1 / 2 : ℝ)))
        (Ioc (1 / 2 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h1
    refine h2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    rw [jumpTestFn_apply]
    exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)).symm

private lemma riemannLiouvilleIntegrable_jumpTestFn {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    RiemannLiouvilleIntegrable (1 / 2) 0 jumpTestFn u := by
  by_cases hle : u ≤ 1 / 2
  · rw [riemannLiouvilleIntegrable_iff]
    refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hnot : t ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt.mpr (ht.2.le.trans hle) h.1
    dsimp only
    rw [jumpTestFn_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), smul_zero]
  · push Not at hle
    rw [riemannLiouvilleIntegrable_iff]
    refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Ioc
    have hunion : Ioc (0 : ℝ) u = Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) u :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) hle.le).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      have hnot : t ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt.mpr ht.2 h.1
      dsimp only
      rw [jumpTestFn_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), smul_zero]
    · set m := (1 / 2 + u) / 2 with hm
      have h1m : 1 / 2 < m := by linarith [hm]
      have hmu : m < u := by linarith [hm]
      have hunion2 : Ioc (1 / 2 : ℝ) u = Ioc (1 / 2 : ℝ) m ∪ Ioc m u :=
        (Ioc_union_Ioc_eq_Ioc h1m.le hmu.le).symm
      rw [hunion2]
      refine IntegrableOn.union ?_ ?_
      · have hker : IntegrableOn jumpTestFn (Ioc (1 / 2 : ℝ) m) volume :=
          integrableOn_jumpTestFn.mono_set fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, hu.2]⟩
        have hdom : IntegrableOn
            (fun t ↦ ((u - m) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) * ‖jumpTestFn t‖)
            (Ioc (1 / 2 : ℝ) m) volume := hker.norm.const_mul _
        have hmeas : AEStronglyMeasurable
            (fun t ↦ ((u - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) • jumpTestFn t)
            (volume.restrict (Ioc (1 / 2 : ℝ) m)) :=
          (((measurable_const.sub measurable_id).pow_const _).div_const _
            |>.aestronglyMeasurable).smul measurable_jumpTestFn.aestronglyMeasurable
        refine hdom.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
        have hum : 0 < u - m := sub_pos.mpr hmu
        have hut : 0 < u - t := by linarith [ht.2, hmu]
        have hrpow : (u - t) ^ (1 / 2 - 1 : ℝ) ≤ (u - m) ^ (-(1 / 2 : ℝ)) := by
          have hexp : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
          rw [hexp]
          exact Real.rpow_le_rpow_of_nonpos hum (by linarith [ht.2]) (by norm_num)
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hut _),
          abs_of_pos hG]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrpow hG.le) (norm_nonneg _)
      · have hrl_m := riemannLiouvilleIntegrable_of_abs_le
          (ρ := 1 / 2) (a := m) (u := u) (M := (m - 1 / 2) ^ (-(1 / 2 : ℝ)))
          (by norm_num) hmu.le measurable_jumpTestFn.aestronglyMeasurable fun t ht ↦ by
            have ht_ioc : t ∈ Ioc (1 / 2 : ℝ) 1 := ⟨h1m.trans ht.1, ht.2.le.trans hu.2⟩
            rw [abs_of_nonneg (jumpTestFn_nonneg t), jumpTestFn_apply,
              ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht_ioc)]
            exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr h1m) (by linarith [ht.1]) (by norm_num)
        exact (riemannLiouvilleIntegrable_iff.mp hrl_m).congr_set_ae Ioo_ae_eq_Ioc.symm

/-- On $[0, 1/2]$, every fiber of ${}_0\mathfrak{J}^{1/2}(\text{jumpSingletonMap})$ equals
$\{0\}$. -/
theorem setValuedRLIntegral_jumpSingletonMap_of_le_half {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap u = {0} := by
  have hval : riemannLiouvilleIntegral (1 / 2) 0 jumpTestFn u = 0 := by
    trans riemannLiouvilleIntegral (1 / 2) 0 (0 : ℝ → ℝ) u
    · refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      have hnot : t ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt.mpr (ht.2.le.trans hu.2) h.1
      rw [jumpTestFn_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
      rfl
    · exact riemannLiouvilleIntegral_zero (1 / 2) 0 u
  ext y
  rw [mem_setValuedRLIntegral_iff, mem_singleton_iff]
  constructor
  · rintro ⟨f, hf_sel, -, rfl⟩
    trans riemannLiouvilleIntegral (1 / 2) 0 jumpTestFn u
    · rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine integral_congr_ae ?_
      have hsub : Ioo (0 : ℝ) u ⊆ Icc (0 : ℝ) 1 :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith [hu.2]))
      have hf_ae := ae_mono (Measure.restrict_mono hsub le_rfl) hf_sel.ae_mem
      filter_upwards [hf_ae] with t ht
      have hft : f t = jumpTestFn t := by simpa [jumpSingletonMap_apply] using ht
      rw [hft]
    · exact hval
  · rintro rfl
    refine ⟨jumpTestFn,
      isIntegrableAESelectionOn_of_isIntegrableSelectionOn
        ⟨integrableOn_jumpTestFn, fun t _ ↦ by simp [jumpSingletonMap_apply]⟩,
      riemannLiouvilleIntegrable_jumpTestFn ⟨hu.1, by linarith [hu.2]⟩, hval⟩

/-- On $(1/2, 1]$, every fiber of ${}_0\mathfrak{J}^{1/2}(\text{jumpSingletonMap})$ equals
$\{\Gamma(1/2)\}$. -/
theorem setValuedRLIntegral_jumpSingletonMap_of_gt_half {u : ℝ}
    (hu : u ∈ Ioc (1 / 2 : ℝ) 1) :
    setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap u = {Real.Gamma (1 / 2)} := by
  have hrl := riemannLiouvilleIntegrable_jumpTestFn ⟨by linarith [hu.1], hu.2⟩
  have hval : riemannLiouvilleIntegral (1 / 2) 0 jumpTestFn u = Real.Gamma (1 / 2) := by
    have hpow := riemannLiouvilleIntegral_sub_rpow (α := 1 / 2) (β := -(1 / 2))
      (a := 1 / 2) (x := u) (by norm_num) (by norm_num) hu.1
    have hpow' : riemannLiouvilleIntegral (1 / 2) (1 / 2)
        (fun t : ℝ ↦ (t - 1 / 2) ^ (-(1 / 2 : ℝ))) u = Real.Gamma (1 / 2) := by
      have h1 : (-(1 / 2 : ℝ) + 1 : ℝ) = 1 / 2 := by norm_num
      have h2 : (1 / 2 + -(1 / 2 : ℝ) + 1 : ℝ) = 1 := by norm_num
      have h3 : (1 / 2 + -(1 / 2 : ℝ) : ℝ) = 0 := by norm_num
      rw [h1, h2, h3, Real.Gamma_one, div_one, Real.rpow_zero, mul_one] at hpow
      exact hpow
    rw [← hpow', riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]
    have hunion : Ioc (0 : ℝ) u = Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) u :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) hu.1.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2 : ℝ) u) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    have hint_ioc : IntegrableOn
        (fun t ↦ ((u - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) • jumpTestFn t)
        (Ioc (0 : ℝ) u) volume :=
      (riemannLiouvilleIntegrable_iff.mp hrl).congr_set_ae Ioo_ae_eq_Ioc.symm
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hint_ioc.mono_set (Ioc_subset_Ioc_right hu.1.le))
      (hint_ioc.mono_set (Ioc_subset_Ioc_left (by norm_num)))]
    have hzero : ∫ t in Ioc (0 : ℝ) (1 / 2),
        ((u - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) • jumpTestFn t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have hnot : t ∉ Ioc (1 / 2 : ℝ) 1 := fun h ↦ not_lt.mpr ht.2 h.1
      rw [jumpTestFn_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), smul_zero]
    rw [hzero, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht_ioc : t ∈ Ioc (1 / 2 : ℝ) 1 := ⟨ht.1, ht.2.trans hu.2⟩
    rw [jumpTestFn_apply, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht_ioc)]
  ext y
  rw [mem_setValuedRLIntegral_iff, mem_singleton_iff]
  constructor
  · rintro ⟨f, hf_sel, -, rfl⟩
    trans riemannLiouvilleIntegral (1 / 2) 0 jumpTestFn u
    · rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
      refine integral_congr_ae ?_
      have hsub : Ioo (0 : ℝ) u ⊆ Icc (0 : ℝ) 1 :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hu.2)
      have hf_ae := ae_mono (Measure.restrict_mono hsub le_rfl) hf_sel.ae_mem
      filter_upwards [hf_ae] with t ht
      have hft : f t = jumpTestFn t := by simpa [jumpSingletonMap_apply] using ht
      rw [hft]
    · exact hval
  · rintro rfl
    refine ⟨jumpTestFn,
      isIntegrableAESelectionOn_of_isIntegrableSelectionOn
        ⟨integrableOn_jumpTestFn, fun t _ ↦ by simp [jumpSingletonMap_apply]⟩,
      hrl, hval⟩

/-- Sharpness witness 1b showing that boundedness in Theorem 3.4 (`\label{conti}`,
`New_Arxiv_Version.tex:442-447`) (and Theorem 3.9(a), `New_Arxiv_Version.tex:865`) cannot be
weakened to integrable boundedness when $0 < \rho < 1$: at $\rho = 1/2$ on $[0, 1]$, every fiber
${}_0\mathfrak{J}^{1/2} G(u)$ is nonempty and compact, yet $u \mapsto {}_0\mathfrak{J}^{1/2} G(u)$
has a jump discontinuity of size $\Gamma(1/2) = \sqrt{\pi} > 0$ at $u = 1/2$. -/
theorem sharpness_jump_discontinuity_half :
    (∀ t ∈ Icc (0 : ℝ) 1, (jumpSingletonMap t).Nonempty) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsCompact (jumpSingletonMap t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Convex ℝ (jumpSingletonMap t)) ∧
    IsBorelSetValuedOn jumpSingletonMap 0 1 ∧
    IsIntegrablyBoundedOn jumpSingletonMap 0 1 ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap u).Nonempty ∧
      IsCompact (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap u)) ∧
    ¬ IsHausdorffContinuousAtOn (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap) 0 1 (1 / 2) ∧
    ¬ IsHausdorffContinuousOn (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap) 0 1 := by
  have hB : IsBorelSetValuedOn jumpSingletonMap 0 1 := by
    rw [jumpSingletonMap_def]
    exact isBorelSetValuedOn_singleton measurable_jumpTestFn 0 1
  have hIB : IsIntegrablyBoundedOn jumpSingletonMap 0 1 := by
    refine isIntegrablyBoundedOn_iff.mpr ⟨jumpTestFn, integrableOn_jumpTestFn, ?_⟩
    intro t _ x hx
    rw [jumpSingletonMap_apply, mem_singleton_iff] at hx
    rw [hx, abs_of_nonneg (jumpTestFn_nonneg t)]
  have hfib : ∀ u ∈ Icc (0 : ℝ) 1,
      (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap u).Nonempty ∧
      IsCompact (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap u) := by
    intro u hu
    by_cases hle : u ≤ 1 / 2
    · rw [setValuedRLIntegral_jumpSingletonMap_of_le_half ⟨hu.1, hle⟩]
      exact ⟨singleton_nonempty _, isCompact_singleton⟩
    · push Not at hle
      rw [setValuedRLIntegral_jumpSingletonMap_of_gt_half ⟨hle, hu.2⟩]
      exact ⟨singleton_nonempty _, isCompact_singleton⟩
  have hnot_at : ¬ IsHausdorffContinuousAtOn
      (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap) 0 1 (1 / 2) := by
    intro hcont
    rw [isHausdorffContinuousAtOn_iff] at hcont
    have hle_nhds : 𝓝[>] (1 / 2 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] (1 / 2 : ℝ) := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
      exact ⟨by linarith [hu.1], hu.2.le⟩
    have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hlt : ∀ᶠ u in 𝓝[>] (1 / 2 : ℝ), hausdorffDist
        (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap u)
        (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap (1 / 2)) < Real.Gamma (1 / 2) :=
      (hcont.mono_left hle_nhds).eventually (Iio_mem_nhds hG)
    have heq : ∀ᶠ u in 𝓝[>] (1 / 2 : ℝ), hausdorffDist
        (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap u)
        (setValuedRLIntegral (1 / 2) 0 1 jumpSingletonMap (1 / 2)) = Real.Gamma (1 / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
      rw [setValuedRLIntegral_jumpSingletonMap_of_gt_half ⟨hu.1, hu.2.le⟩,
        setValuedRLIntegral_jumpSingletonMap_of_le_half ⟨by norm_num, le_rfl⟩,
        hausdorffDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hG]
    obtain ⟨u, h1, h2⟩ := (hlt.and heq).exists
    exact lt_irrefl _ (h2 ▸ h1)
  exact ⟨fun t _ ↦ singleton_nonempty _, fun t _ ↦ isCompact_singleton,
    fun t _ ↦ convex_singleton _, hB, hIB, hfib, hnot_at,
    fun hc ↦ hnot_at ((isHausdorffContinuousOn_iff.mp hc) (1 / 2) ⟨by norm_num, by norm_num⟩)⟩

/-! ### Sharpness witness 2: Nonempty yet unbounded and non-compact value at $u = 1/2$, $\rho =
  1/2$ -/

/-- Interval-valued multifunction $H(t) = [0, f(t)]$ built from `singularTestFn`. -/
def singularIntervalMap (t : ℝ) : Set ℝ :=
  Icc 0 (singularTestFn t)

/-- Defining equation for `singularIntervalMap`. -/
lemma singularIntervalMap_def :
    singularIntervalMap = fun t : ℝ ↦ Icc 0 (singularTestFn t) := by
  rfl

/-- Pointwise evaluation of `singularIntervalMap`. -/
@[simp]
theorem singularIntervalMap_apply (t : ℝ) :
    singularIntervalMap t = Icc 0 (singularTestFn t) := by
  rfl

/-- Sharpness witness 2 showing that boundedness cannot be weakened to integrable boundedness for
compactness in Theorem 3.4 (`\label{conti}`, `New_Arxiv_Version.tex:442-447`) when $0 < \rho < 1$:
at $\rho = 1/2$ on $[0, 1]$, the fiber ${}_0\mathfrak{J}^{1/2} H(1/2)$ is nonempty (containing $0$),
yet is unbounded and therefore non-compact. -/
theorem sharpness_noncompact_half :
    (∀ t ∈ Icc (0 : ℝ) 1, (singularIntervalMap t).Nonempty) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsCompact (singularIntervalMap t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Convex ℝ (singularIntervalMap t)) ∧
    IsBorelSetValuedOn singularIntervalMap 0 1 ∧
    IsIntegrablyBoundedOn singularIntervalMap 0 1 ∧
    (setValuedRLIntegral (1 / 2) 0 1 singularIntervalMap (1 / 2)).Nonempty ∧
    ¬ Bornology.IsBounded (setValuedRLIntegral (1 / 2) 0 1 singularIntervalMap (1 / 2)) ∧
    ¬ IsCompact (setValuedRLIntegral (1 / 2) 0 1 singularIntervalMap (1 / 2)) := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (singularIntervalMap t).Nonempty := fun t _ ↦
    nonempty_Icc.mpr (singularTestFn_nonneg t)
  have hcomp : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (singularIntervalMap t) := fun _ _ ↦ isCompact_Icc
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1, Convex ℝ (singularIntervalMap t) := fun _ _ ↦ convex_Icc _ _
  have hB : IsBorelSetValuedOn singularIntervalMap 0 1 := by
    rw [isBorelSetValuedOn_iff]
    have hgr : setValuedGraphOn singularIntervalMap 0 1 =
        (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) ∩
        (fun p : ℝ × ℝ ↦ p.2 - singularTestFn p.1) ⁻¹' Iic 0 := by
      ext ⟨t, y⟩
      simp [singularIntervalMap_apply, and_assoc]
    rw [hgr]
    exact (measurableSet_Icc.prod measurableSet_Ici).inter
      ((measurable_snd.sub (measurable_singularTestFn.comp measurable_fst)) measurableSet_Iic)
  have hIB : IsIntegrablyBoundedOn singularIntervalMap 0 1 := by
    refine isIntegrablyBoundedOn_iff.mpr ⟨singularTestFn, integrableOn_singularTestFn, ?_⟩
    intro t _ x hx
    rw [singularIntervalMap_apply] at hx
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have h0_mem : (0 : ℝ) ∈ setValuedRLIntegral (1 / 2) 0 1 singularIntervalMap (1 / 2) := by
    rw [mem_setValuedRLIntegral_iff]
    refine ⟨0,
      isIntegrableAESelectionOn_of_isIntegrableSelectionOn
        ⟨integrableOn_zero, fun t _ ↦ ⟨le_rfl, singularTestFn_nonneg t⟩⟩,
      riemannLiouvilleIntegrable_zero (1 / 2) 0 (1 / 2),
      riemannLiouvilleIntegral_zero (1 / 2) 0 (1 / 2)⟩
  have hnot_bdd : ¬ Bornology.IsBounded
      (setValuedRLIntegral (1 / 2) 0 1 singularIntervalMap (1 / 2)) := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℝ)
    have hG : 0 < (Real.Gamma (1 / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num))
    have hlow_top : Tendsto (fun c : ℝ ↦ (Real.Gamma (1 / 2))⁻¹ * (-Real.log (1 - 2 * c)))
        (𝓝[<] (1 / 2)) atTop :=
      Filter.Tendsto.const_mul_atTop hG tendsto_neg_log_one_sub_two_mul
    have hlt : ∀ᶠ c in 𝓝[<] (1 / 2 : ℝ),
        M < (Real.Gamma (1 / 2))⁻¹ * (-Real.log (1 - 2 * c)) :=
      hlow_top.eventually (eventually_gt_atTop M)
    have hioo : ∀ᶠ c in 𝓝[<] (1 / 2 : ℝ), c ∈ Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsLT (by norm_num)
    obtain ⟨c, hc_ioo, hc_gt⟩ := (hioo.and hlt).exists
    let fc : ℝ → ℝ := fun t ↦ if t ∈ Ico (0 : ℝ) c then singularTestFn t else 0
    have hfc_meas : Measurable fc :=
      Measurable.ite measurableSet_Ico measurable_singularTestFn measurable_const
    have hfc_sel : IsSelectionOn singularIntervalMap fc 0 1 := by
      rw [isSelectionOn_iff]
      intro t _
      dsimp only [fc]
      split_ifs
      · exact ⟨singularTestFn_nonneg t, le_rfl⟩
      · exact ⟨le_rfl, singularTestFn_nonneg t⟩
    have hfc_int : IsIntegrableSelectionOn (Icc 0 1) volume singularIntervalMap fc :=
      isIntegrableSelectionOn_of_aestronglyMeasurable hfc_meas.aestronglyMeasurable hfc_sel hIB
    have hfc_rl : RiemannLiouvilleIntegrable (1 / 2) 0 fc (1 / 2) := by
      refine riemannLiouvilleIntegrable_of_abs_le (M := (1 / 2 - c) ^ (-(1 / 2 : ℝ)))
        (by norm_num) (by norm_num) hfc_meas.aestronglyMeasurable fun t _ ↦ ?_
      dsimp only [fc]
      split_ifs with ht
      · have ht_ico : t ∈ Ico (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans hc_ioo.2⟩
        rw [abs_of_nonneg (singularTestFn_nonneg t), singularTestFn_apply,
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht_ico)]
        exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hc_ioo.2) (by linarith [ht.2]) (by norm_num)
      · rw [abs_zero]
        exact Real.rpow_nonneg (sub_pos.mpr hc_ioo.2).le _
    have hfc_mem : riemannLiouvilleIntegral (1 / 2) 0 fc (1 / 2) ∈
        setValuedRLIntegral (1 / 2) 0 1 singularIntervalMap (1 / 2) :=
      riemannLiouvilleIntegral_mem_setValuedRLIntegral hfc_int hfc_rl
    have hfc_ge : (Real.Gamma (1 / 2))⁻¹ * (-Real.log (1 - 2 * c)) ≤
        riemannLiouvilleIntegral (1 / 2) 0 fc (1 / 2) := by
      have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
      have hcont : ContinuousOn (fun t : ℝ ↦ (1 / 2 - t)⁻¹) (Icc 0 c) := by
        refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
        linarith [ht.2, hc_ioo.2]
      have hinv_int : IntegrableOn (fun t : ℝ ↦ (Real.Gamma (1 / 2))⁻¹ * (1 / 2 - t)⁻¹)
          (Ioo (0 : ℝ) c) volume :=
        (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
      have hrl_int := riemannLiouvilleIntegrable_iff.mp hfc_rl
      have hsub_int : IntegrableOn
          (fun t ↦ ((1 / 2 - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) • fc t)
          (Ioo (0 : ℝ) c) volume :=
        hrl_int.mono_set (Ioo_subset_Ioo_right hc_ioo.2.le)
      calc
        (Real.Gamma (1 / 2))⁻¹ * (-Real.log (1 - 2 * c))
          = ∫ t in Ioo (0 : ℝ) c, (Real.Gamma (1 / 2))⁻¹ * (1 / 2 - t)⁻¹ := by
              rw [integral_const_mul, integral_Ioo_inv_half_sub ⟨hc_ioo.1.le, hc_ioo.2⟩]
        _ ≤ ∫ t in Ioo (0 : ℝ) c,
              ((1 / 2 - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) • fc t := by
              refine setIntegral_mono_on hinv_int hsub_int measurableSet_Ioo fun t ht ↦ ?_
              have ht_c : t ∈ Ico (0 : ℝ) c := ⟨ht.1.le, ht.2⟩
              have ht_h : t ∈ Ico (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.trans hc_ioo.2⟩
              have hpos : 0 < 1 / 2 - t := sub_pos.mpr ht_h.2
              have hpow : (1 / 2 - t) ^ (1 / 2 - 1 : ℝ) * (1 / 2 - t) ^ (-(1 / 2 : ℝ)) =
                  (1 / 2 - t)⁻¹ := by
                rw [← Real.rpow_add hpos]
                norm_num
                exact Real.rpow_neg_one (1 / 2 - t)
              simp only [fc, singularTestFn_apply, ht_c, ht_h, ↓reduceIte, smul_eq_mul]
              exact le_of_eq (by rw [← hpow]; ring)
        _ ≤ ∫ t in Ioo (0 : ℝ) (1 / 2),
              ((1 / 2 - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) • fc t := by
              refine setIntegral_mono_set hrl_int ?_
                (Eventually.of_forall (Ioo_subset_Ioo_right hc_ioo.2.le))
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              have hfc_nn : 0 ≤ fc t := by
                dsimp only [fc]
                split_ifs
                · exact singularTestFn_nonneg t
                · exact le_rfl
              exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) hG_pos.le)
                hfc_nn
        _ = riemannLiouvilleIntegral (1 / 2) 0 fc (1 / 2) := (riemannLiouvilleIntegral_def ..).symm
    have hle_M : |riemannLiouvilleIntegral (1 / 2) 0 fc (1 / 2)| ≤ M := by
      simpa [mem_closedBall, Real.dist_eq] using hM hfc_mem
    linarith [(abs_le.mp hle_M).2]
  exact ⟨hne, hcomp, hconv, hB, hIB, ⟨0, h0_mem⟩, hnot_bdd, fun hc ↦ hnot_bdd hc.isBounded⟩

/-! ### Remark 2.14: Compact-interval singleton witness (`New_Arxiv_Version.tex:246-264`) -/

/-- Compact-interval singleton witness for Remark 2.14 (`New_Arxiv_Version.tex:246-264`):
`singularSingletonMap` is integrably bounded on $[0, 1]$ with nonempty compact convex values and
Borel graph, yet is not bounded on $[0, 1]$. -/
theorem exists_integrablyBoundedOn_not_isBoundedSetValuedOn :
    (∀ t ∈ Icc (0 : ℝ) 1, (singularSingletonMap t).Nonempty) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsCompact (singularSingletonMap t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Convex ℝ (singularSingletonMap t)) ∧
    IsBorelSetValuedOn singularSingletonMap 0 1 ∧
    IsIntegrablyBoundedOn singularSingletonMap 0 1 ∧
    ¬ IsBoundedSetValuedOn singularSingletonMap 0 1 := by
  refine ⟨fun t _ ↦ singleton_nonempty _, fun t _ ↦ isCompact_singleton,
    fun t _ ↦ convex_singleton _, isBorelSetValuedOn_singularSingletonMap,
    isIntegrablyBoundedOn_singularSingletonMap, ?_⟩
  rw [isBoundedSetValuedOn_iff_exists_abs_le (F := singularSingletonMap)
    (fun _ _ ↦ singleton_nonempty _)]
  rintro ⟨M, hM_nn, hM⟩
  set δ := min (1 / 4 : ℝ) ((M + 1) ^ (-(2 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_pow : δ ≤ (M + 1) ^ (-(2 : ℝ)) := min_le_right _ _
  set t := (1 / 2 : ℝ) - δ with ht_def
  have ht_ico : t ∈ Ico (0 : ℝ) (1 / 2) := ⟨by linarith [ht_def], by linarith [ht_def]⟩
  have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht_ico.1, by linarith [ht_ico.2]⟩
  have hle := hM t ht_icc (singularTestFn t) (by simp [singularSingletonMap_apply])
  have hval : singularTestFn t = δ ^ (-(1 / 2 : ℝ)) := by
    rw [singularTestFn_apply, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht_ico)]
    congr 1
    ring
  have hge : M + 1 ≤ δ ^ (-(1 / 2 : ℝ)) := by
    have hpow : ((M + 1) ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)) = M + 1 := by
      rw [← Real.rpow_mul (by linarith)]
      norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow_of_nonpos hδ_pos hδ_le_pow (by norm_num)
  rw [abs_of_nonneg (singularTestFn_nonneg t), hval] at hle
  linarith

end Papers.arxiv_2512_23584

end
