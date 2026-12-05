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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.Calculus.FuzzyNumber.Metric

/-!
# Bounded Variation and Lipschitz Preservation for the Set-Valued Riemann–Liouville Integral

Formalizes Theorems 3.5 (`\label{BV}`, `New_Arxiv_Version.tex:594-715`) and 3.6 (`\label{LP}`,
`New_Arxiv_Version.tex:717-811`) of Subhash Chandra and Syed Abbas, *Set-Valued Riemann-Liouville
integral and some Regular Selections* (`arXiv:2512.23584v2`), under standard Lean axioms:

- **Boundedness of scalar BV functions (`New_Arxiv_Version.tex:622`)**:
  `exists_abs_le_of_boundedVariationOn`.
- **Scalar Lipschitz and BV regularity of ${}_a J^\rho g$ for $\rho \ge 1$
  (`New_Arxiv_Version.tex:634-661`, `758-781`)**: `abs_riemannLiouvilleIntegral_sub_le_of_one_le`,
  `lipschitzOnWith_riemannLiouvilleIntegral_of_one_le`, and
  `boundedVariationOn_riemannLiouvilleIntegral_of_one_le`, with the exact constant
  $L_0 = \frac{M}{\Gamma(\rho)}(b - a)^{\rho - 1}$.
- **Theorem 3.5 (`\label{BV}`, `New_Arxiv_Version.tex:594-715`)**: interval multifunction variation
  bound `setValuedEVariationOn_Icc_le`, envelope variation inequality
  `setValuedEVariationOn_setValuedRLIntegral_le`, convexity-free version
  `theorem_BV_without_convexity` (supporting Remark 3.8, `New_Arxiv_Version.tex:846-848`), and
  the exact bounded variation preservation theorem `theorem_BV`.
- **Theorem 3.6 (`\label{LP}`, `New_Arxiv_Version.tex:717-811`)**: uniform boundedness of
  Hausdorff-Lipschitz multifunctions `exists_abs_le_of_isHausdorffLipschitzWithOn`, quantitative
  Lipschitz preservation `isHausdorffLipschitzWithOn_setValuedRLIntegral_of_abs_le`, and the
  exact Lipschitz preservation theorem `theorem_LP`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23584

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Boundedness of scalar functions of bounded variation -/

/-- Every real-valued function of bounded variation on $[a, b]$ is uniformly bounded on $[a, b]$
(`New_Arxiv_Version.tex:622`). -/
theorem exists_abs_le_of_boundedVariationOn {a b : ℝ} {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, |g t| ≤ M := by
  by_cases hab : a ≤ b
  · refine ⟨|g a| + (eVariationOn g (Icc a b)).toReal,
      add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, fun t ht ↦ ?_⟩
    have hed : edist (g t) (g a) ≤ eVariationOn g (Icc a b) :=
      eVariationOn.edist_le g ht (left_mem_Icc.mpr hab)
    have hdist : |g t - g a| ≤ (eVariationOn g (Icc a b)).toReal := by
      rw [edist_dist, Real.dist_eq] at hed
      exact (ENNReal.ofReal_le_iff_le_toReal hg).mp hed
    calc |g t| = |(g t - g a) + g a| := by ring_nf
      _ ≤ |g t - g a| + |g a| := abs_add_le _ _
      _ ≤ |g a| + (eVariationOn g (Icc a b)).toReal := by linarith
  · exact ⟨0, le_rfl, fun _ ht ↦ (hab (ht.1.trans ht.2)).elim⟩

/-! ### Scalar Lipschitz and bounded-variation bounds for `riemannLiouvilleIntegral` -/

private lemma rpow_sub_rpow_le_mul_sub {ρ x y c : ℝ} (hρ : 1 ≤ ρ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hyc : y ≤ c) :
    y ^ ρ - x ^ ρ ≤ ρ * c ^ (ρ - 1) * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hρ_nn : 0 ≤ ρ := zero_le_one.trans hρ
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ ρ) (Icc x y) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hρ_nn
    have hderiv : ∀ s ∈ Ioo x y, HasDerivAt (fun s : ℝ ↦ s ^ ρ) (ρ * s ^ (ρ - 1)) s :=
      fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hx hs.1).ne')
    obtain ⟨ξ, ⟨hxξ, hξy⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ ρ) (fun s ↦ ρ * s ^ (ρ - 1)) hlt hcont hderiv
    have hsub_pos : 0 < y - x := sub_pos.mpr hlt
    have heq : y ^ ρ - x ^ ρ = ρ * ξ ^ (ρ - 1) * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
    rw [heq]
    have hξc : ξ ^ (ρ - 1) ≤ c ^ (ρ - 1) :=
      Real.rpow_le_rpow (hx.trans hxξ.le) (hξy.le.trans hyc) (sub_nonneg.mpr hρ)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξc hρ_nn) hsub_pos.le

private lemma integrableOn_rlKernel_mul_Ioc {ρ a b x M : ℝ} {g : ℝ → ℝ}
    (hρ : 0 < ρ) (hx : x ∈ Icc a b)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hM : ∀ t ∈ Icc a b, |g t| ≤ M) :
    IntegrableOn (fun t ↦ ((x - t) ^ (ρ - 1) / Real.Gamma ρ) * g t) (Ioc a x) volume := by
  have hsub : Ioo a x ⊆ Icc a b := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)
  have hrl : RiemannLiouvilleIntegrable ρ a g x :=
    riemannLiouvilleIntegrable_of_abs_le hρ hx.1 (hg_meas.mono_set hsub)
      (fun t ht ↦ hM t (hsub ht))
  rw [riemannLiouvilleIntegrable_iff] at hrl
  simpa [smul_eq_mul] using hrl.congr_set_ae Ioo_ae_eq_Ioc.symm

/-- Sharp scalar Lipschitz estimate (`New_Arxiv_Version.tex:634-661`, `758-781`): for $\rho \ge 1$
and a measurable function $g$ bounded by $M \ge 0$ on $[a, b]$,
$$\left|({}_a J^\rho g)(v) - ({}_a J^\rho g)(u)\right| \le
  \frac{M}{\Gamma(\rho)}(b - a)^{\rho - 1} |v - u| \qquad (u, v \in [a, b]).$$ -/
theorem abs_riemannLiouvilleIntegral_sub_le_of_one_le {ρ a b u v M : ℝ} {g : ℝ → ℝ}
    (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc a b, |g t| ≤ M) :
    |riemannLiouvilleIntegral ρ a g v - riemannLiouvilleIntegral ρ a g u| ≤
      (M / Real.Gamma ρ) * (b - a) ^ (ρ - 1) * |v - u| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm v u]
    exact this hv hu (le_of_not_ge huv)
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ_pos
  let K : ℝ → ℝ → ℝ := fun x t ↦ (x - t) ^ (ρ - 1) / Real.Gamma ρ
  have hIg_eq : ∀ x, riemannLiouvilleIntegral ρ a g x = ∫ t in Ioc a x, K x t * g t := by
    intro x
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo]
    simp only [K, smul_eq_mul]
  have hIM_eq : ∀ x, riemannLiouvilleIntegral ρ a (fun _ ↦ M) x =
      ∫ t in Ioc a x, K x t * M := by
    intro x
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo]
    simp only [K, smul_eq_mul]
  have hgv_int : IntegrableOn (fun t ↦ K v t * g t) (Ioc a v) volume :=
    integrableOn_rlKernel_mul_Ioc hρ_pos hv hg_meas hM
  have hgu_int : IntegrableOn (fun t ↦ K u t * g t) (Ioc a u) volume :=
    integrableOn_rlKernel_mul_Ioc hρ_pos hu hg_meas hM
  have hMv_int : IntegrableOn (fun t ↦ K v t * M) (Ioc a v) volume :=
    integrableOn_rlKernel_mul_Ioc hρ_pos hv aestronglyMeasurable_const
      (fun _ _ ↦ by rw [abs_of_nonneg hM_nn])
  have hMu_int : IntegrableOn (fun t ↦ K u t * M) (Ioc a u) volume :=
    integrableOn_rlKernel_mul_Ioc hρ_pos hu aestronglyMeasurable_const
      (fun _ _ ↦ by rw [abs_of_nonneg hM_nn])
  have hgv_au : IntegrableOn (fun t ↦ K v t * g t) (Ioc a u) volume :=
    hgv_int.mono_set (Ioc_subset_Ioc_right huv)
  have hgv_uv : IntegrableOn (fun t ↦ K v t * g t) (Ioc u v) volume :=
    hgv_int.mono_set (Ioc_subset_Ioc_left hu.1)
  have hMv_au : IntegrableOn (fun t ↦ K v t * M) (Ioc a u) volume :=
    hMv_int.mono_set (Ioc_subset_Ioc_right huv)
  have hMv_uv : IntegrableOn (fun t ↦ K v t * M) (Ioc u v) volume :=
    hMv_int.mono_set (Ioc_subset_Ioc_left hu.1)
  have hunion : Ioc a u ∪ Ioc u v = Ioc a v := Ioc_union_Ioc_eq_Ioc hu.1 huv
  have hdisj : Disjoint (Ioc a u) (Ioc u v) := Ioc_disjoint_Ioc_of_le le_rfl
  have hsplit_g : riemannLiouvilleIntegral ρ a g v - riemannLiouvilleIntegral ρ a g u =
      (∫ t in Ioc a u, (K v t - K u t) * g t) + ∫ t in Ioc u v, K v t * g t := by
    rw [hIg_eq v, hIg_eq u, ← hunion,
      setIntegral_union hdisj measurableSet_Ioc hgv_au hgv_uv]
    have hsub : (∫ t in Ioc a u, K v t * g t) - (∫ t in Ioc a u, K u t * g t) =
        ∫ t in Ioc a u, (K v t - K u t) * g t := by
      rw [← integral_sub hgv_au hgu_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      ring
    linarith
  have hsplit_M : (∫ t in Ioc a u, (K v t - K u t) * M) + (∫ t in Ioc u v, K v t * M) =
      riemannLiouvilleIntegral ρ a (fun _ ↦ M) v -
        riemannLiouvilleIntegral ρ a (fun _ ↦ M) u := by
    rw [hIM_eq v, hIM_eq u, ← hunion,
      setIntegral_union hdisj measurableSet_Ioc hMv_au hMv_uv]
    have hsub : (∫ t in Ioc a u, K v t * M) - (∫ t in Ioc a u, K u t * M) =
        ∫ t in Ioc a u, (K v t - K u t) * M := by
      rw [← integral_sub hMv_au hMu_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      ring
    linarith
  have h1 : |∫ t in Ioc a u, (K v t - K u t) * g t| ≤
      ∫ t in Ioc a u, (K v t - K u t) * M := by
    have hnorm : |∫ t in Ioc a u, (K v t - K u t) * g t| ≤
        ∫ t in Ioc a u, |(K v t - K u t) * g t| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun t ↦ (K v t - K u t) * g t)
    refine hnorm.trans (setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t ht ↦ ?_)
    · have hsub_int : IntegrableOn (fun t ↦ (K v t - K u t) * g t) (Ioc a u) volume := by
        have hsub_eq : (fun t ↦ (K v t - K u t) * g t) =
            (fun t ↦ K v t * g t) - (fun t ↦ K u t * g t) :=
          funext fun t ↦ sub_mul _ _ _
        rw [hsub_eq]
        exact hgv_au.sub hgu_int
      exact hsub_int.norm
    · have hsub_eq : (fun t ↦ (K v t - K u t) * M) =
          (fun t ↦ K v t * M) - (fun t ↦ K u t * M) :=
        funext fun t ↦ sub_mul _ _ _
      rw [hsub_eq]
      exact hMv_au.sub hMu_int
    · have ht_Icc : t ∈ Icc a b := ⟨ht.1.le, ht.2.trans hu.2⟩
      have hK_nn : 0 ≤ K v t - K u t := by
        simp only [K, sub_nonneg]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.mpr ht.2) (sub_le_sub_right huv t) (sub_nonneg.mpr hρ))
          hG.le
      rw [abs_mul, abs_of_nonneg hK_nn]
      exact mul_le_mul_of_nonneg_left (hM t ht_Icc) hK_nn
  have h2 : |∫ t in Ioc u v, K v t * g t| ≤ ∫ t in Ioc u v, K v t * M := by
    have hnorm : |∫ t in Ioc u v, K v t * g t| ≤ ∫ t in Ioc u v, |K v t * g t| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun t ↦ K v t * g t)
    refine hnorm.trans (setIntegral_mono_on hgv_uv.norm hMv_uv measurableSet_Ioc fun t ht ↦ ?_)
    have ht_Icc : t ∈ Icc a b := ⟨hu.1.trans ht.1.le, ht.2.trans hv.2⟩
    have hK_nn : 0 ≤ K v t :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _) hG.le
    rw [abs_mul, abs_of_nonneg hK_nn]
    exact mul_le_mul_of_nonneg_left (hM t ht_Icc) hK_nn
  have hconst_diff :
      riemannLiouvilleIntegral ρ a (fun _ ↦ M) v -
        riemannLiouvilleIntegral ρ a (fun _ ↦ M) u =
      (M / (ρ * Real.Gamma ρ)) * ((v - a) ^ ρ - (u - a) ^ ρ) := by
    rw [riemannLiouvilleIntegral_const hρ_pos hv.1 M,
      riemannLiouvilleIntegral_const hρ_pos hu.1 M,
      Real.Gamma_add_one hρ_pos.ne']
    simp only [smul_eq_mul]
    ring
  have hpow : (v - a) ^ ρ - (u - a) ^ ρ ≤ ρ * (b - a) ^ (ρ - 1) * (v - u) := by
    have h := rpow_sub_rpow_le_mul_sub hρ (sub_nonneg.mpr hu.1)
      (sub_le_sub_right huv a) (sub_le_sub_right hv.2 a)
    simpa [sub_sub_sub_cancel_right] using h
  have hcoeff_nn : 0 ≤ M / (ρ * Real.Gamma ρ) :=
    div_nonneg hM_nn (mul_pos hρ_pos hG).le
  calc |riemannLiouvilleIntegral ρ a g v - riemannLiouvilleIntegral ρ a g u|
      ≤ |∫ t in Ioc a u, (K v t - K u t) * g t| + |∫ t in Ioc u v, K v t * g t| := by
        rw [hsplit_g]
        exact abs_add_le _ _
    _ ≤ (∫ t in Ioc a u, (K v t - K u t) * M) + (∫ t in Ioc u v, K v t * M) :=
        add_le_add h1 h2
    _ = (M / (ρ * Real.Gamma ρ)) * ((v - a) ^ ρ - (u - a) ^ ρ) := by
        rw [hsplit_M, hconst_diff]
    _ ≤ (M / (ρ * Real.Gamma ρ)) * (ρ * (b - a) ^ (ρ - 1) * (v - u)) :=
        mul_le_mul_of_nonneg_left hpow hcoeff_nn
    _ = (M / Real.Gamma ρ) * (b - a) ^ (ρ - 1) * |v - u| := by
        rw [abs_of_nonneg (sub_nonneg.mpr huv)]
        field_simp [hρ_pos.ne', hG.ne']

/-- For $\rho \ge 1$ and $a \le b$, the Riemann–Liouville fractional integral of a measurable
function $g$ bounded by $M \ge 0$ on $[a, b]$ is Lipschitz on $[a, b]$ with constant
$L_0 = \frac{M}{\Gamma(\rho)}(b - a)^{\rho - 1}$ (`New_Arxiv_Version.tex:654-657`, `778-781`). -/
theorem lipschitzOnWith_riemannLiouvilleIntegral_of_one_le {ρ a b M : ℝ} {g : ℝ → ℝ}
    (hρ : 1 ≤ ρ) (hab : a ≤ b)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc a b, |g t| ≤ M) :
    LipschitzOnWith (Real.toNNReal ((M / Real.Gamma ρ) * (b - a) ^ (ρ - 1)))
      (riemannLiouvilleIntegral ρ a g) (Icc a b) := by
  have hL₀_nn : 0 ≤ (M / Real.Gamma ρ) * (b - a) ^ (ρ - 1) :=
    mul_nonneg (div_nonneg hM_nn (Real.Gamma_pos_of_pos (zero_lt_one.trans_le hρ)).le)
      (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  rw [Real.coe_toNNReal _ hL₀_nn]
  simpa [Real.dist_eq, abs_sub_comm] using
    abs_riemannLiouvilleIntegral_sub_le_of_one_le hρ hv hu hg_meas hM_nn hM

/-- For $\rho \ge 1$, the Riemann–Liouville fractional integral of a measurable function $g$
bounded by $M \ge 0$ on $[a, b]$ has bounded variation on $[a, b]$
(`New_Arxiv_Version.tex:658-661`). -/
theorem boundedVariationOn_riemannLiouvilleIntegral_of_one_le {ρ a b M : ℝ} {g : ℝ → ℝ}
    (hρ : 1 ≤ ρ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc a b, |g t| ≤ M) :
    BoundedVariationOn (riemannLiouvilleIntegral ρ a g) (Icc a b) := by
  by_cases hab : a ≤ b
  · set L₀ : ℝ := (M / Real.Gamma ρ) * (b - a) ^ (ρ - 1)
    have hL₀_nn : 0 ≤ L₀ :=
      mul_nonneg (div_nonneg hM_nn (Real.Gamma_pos_of_pos (zero_lt_one.trans_le hρ)).le)
        (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
    rw [BoundedVariationOn]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (L₀ * (b - a))) ENNReal.ofReal_ne_top ?_
    rw [eVariationOn]
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    have hterm : ∀ i ∈ Finset.range n,
        edist (riemannLiouvilleIntegral ρ a g (u (i + 1)))
          (riemannLiouvilleIntegral ρ a g (u i)) ≤
        ENNReal.ofReal (L₀ * u (i + 1) - L₀ * u i) := by
      intro i _
      have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
      have habs := abs_riemannLiouvilleIntegral_sub_le_of_one_le hρ
        (hu_mem i) (hu_mem (i + 1)) hg_meas hM_nn hM
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at habs
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ∑ i ∈ Finset.range n,
          edist (riemannLiouvilleIntegral ρ a g (u (i + 1)))
            (riemannLiouvilleIntegral ρ a g (u i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L₀ * u (i + 1) - L₀ * u i) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (L₀ * u (i + 1) - L₀ * u i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _
          have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
          nlinarith
      _ = ENNReal.ofReal (L₀ * u n - L₀ * u 0) := by
          rw [Finset.sum_range_sub (fun i ↦ L₀ * u i) n]
      _ ≤ ENNReal.ofReal (L₀ * (b - a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h0 : a ≤ u 0 := (hu_mem 0).1
          have hn : u n ≤ b := (hu_mem n).2
          nlinarith
  · rw [BoundedVariationOn]
    refine ne_top_of_le_ne_top (b := 0) ENNReal.zero_ne_top ?_
    rw [eVariationOn]
    exact iSup_le fun ⟨_, u, _, hu_mem⟩ ↦ (hab ((hu_mem 0).1.trans (hu_mem 0).2)).elim

/-! ### Theorem 3.5: Bounded variation preservation -/

/-- Variation bound for closed-interval set-valued maps (`New_Arxiv_Version.tex:696-712`): if
$A(u) \le B(u)$ for every $u \in [a, b]$, then
$$V\big(u \mapsto [A(u), B(u)],\, [a, b]\big) \le V(A, [a, b]) + V(B, [a, b]).$$ -/
theorem setValuedEVariationOn_Icc_le {a b : ℝ} {A B : ℝ → ℝ}
    (hAB : ∀ u ∈ Icc a b, A u ≤ B u) :
    setValuedEVariationOn (fun u ↦ Icc (A u) (B u)) (Icc a b) ≤
      eVariationOn A (Icc a b) + eVariationOn B (Icc a b) := by
  rw [setValuedEVariationOn_def]
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  have hterm : ∀ i ∈ Finset.range n,
      hausdorffEDist (Icc (A (u (i + 1))) (B (u (i + 1)))) (Icc (A (u i)) (B (u i))) ≤
        edist (A (u (i + 1))) (A (u i)) + edist (B (u (i + 1))) (B (u i)) := by
    intro i _
    have h1 : A (u (i + 1)) ≤ B (u (i + 1)) := hAB _ (hu_mem (i + 1))
    have h2 : A (u i) ≤ B (u i) := hAB _ (hu_mem i)
    have hfin : hausdorffEDist (Icc (A (u (i + 1))) (B (u (i + 1))))
        (Icc (A (u i)) (B (u i))) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded
        (nonempty_Icc.mpr h1) (nonempty_Icc.mpr h2)
        isCompact_Icc.isBounded isCompact_Icc.isBounded
    rw [← ENNReal.ofReal_toReal hfin, ← hausdorffDist,
      PaperLib.Metric.hausdorffDist_Icc_Icc h1 h2, edist_dist, edist_dist,
      Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  calc ∑ i ∈ Finset.range n,
        hausdorffEDist (Icc (A (u (i + 1))) (B (u (i + 1)))) (Icc (A (u i)) (B (u i)))
      ≤ ∑ i ∈ Finset.range n,
          (edist (A (u (i + 1))) (A (u i)) + edist (B (u (i + 1))) (B (u i))) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range n, edist (A (u (i + 1))) (A (u i))) +
          (∑ i ∈ Finset.range n, edist (B (u (i + 1))) (B (u i))) :=
        Finset.sum_add_distrib
    _ ≤ eVariationOn A (Icc a b) + eVariationOn B (Icc a b) := by
        refine add_le_add ?_ ?_
        · rw [eVariationOn]
          exact le_iSup
            (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b } ↦
              ∑ i ∈ Finset.range p.1, edist (A (p.2.1 (i + 1))) (A (p.2.1 i)))
            ⟨n, u, hu_mono, hu_mem⟩
        · rw [eVariationOn]
          exact le_iSup
            (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b } ↦
              ∑ i ∈ Finset.range p.1, edist (B (p.2.1 (i + 1))) (B (p.2.1 i)))
            ⟨n, u, hu_mono, hu_mem⟩

private lemma setValuedEVariationOn_congr {F G : ℝ → Set ℝ} {s : Set ℝ}
    (h : ∀ u ∈ s, F u = G u) :
    setValuedEVariationOn F s = setValuedEVariationOn G s := by
  rw [setValuedEVariationOn_def, setValuedEVariationOn_def]
  congr 1
  ext ⟨n, u, _, hu_mem⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h _ (hu_mem (i + 1)), h _ (hu_mem i)]

private lemma riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope_of_one_le
    {ρ a b u : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hu : u ∈ Icc a b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) :
    riemannLiouvilleIntegral ρ a (lowerEnvelope F) u ≤
      riemannLiouvilleIntegral ρ a (upperEnvelope F) u := by
  obtain ⟨h, hh_int, hh_bd⟩ := isIntegrablyBoundedOn_iff.mp hIB
  exact riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope
    (zero_lt_one.trans_le hρ) hu hne hcomp hB
    (riemannLiouvilleIntegrable_of_integrableOn_of_one_le hρ hu hh_int) hh_bd

/-- Explicit total-variation inequality (`New_Arxiv_Version.tex:708-712`): for $\rho \ge 1$, the
Hausdorff total variation of ${}_a\mathfrak{J}^\rho F$ on $[a, b]$ is bounded by the sum of the
scalar total variations of ${}_a J^\rho \underline{f}$ and ${}_a J^\rho \overline{f}$. -/
theorem setValuedEVariationOn_setValuedRLIntegral_le {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t)) (hB : IsBorelSetValuedOn F a b)
    (hIB : IsIntegrablyBoundedOn F a b) :
    setValuedEVariationOn (setValuedRLIntegral ρ a b F) (Icc a b) ≤
      eVariationOn (riemannLiouvilleIntegral ρ a (lowerEnvelope F)) (Icc a b) +
        eVariationOn (riemannLiouvilleIntegral ρ a (upperEnvelope F)) (Icc a b) := by
  rw [setValuedEVariationOn_congr (fun u hu ↦
    setValuedRLIntegral_eq_Icc_of_one_le hρ hu hne hcomp hB hIB)]
  exact setValuedEVariationOn_Icc_le fun u hu ↦
    riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope_of_one_le hρ hu hne hcomp hB hIB

/-- Strengthened Theorem 3.5 without convexity of the values $F(u)$ (supporting Remark 3.8,
`New_Arxiv_Version.tex:846-848`, and holding for all $\rho \ge 1$): if $F$ has nonempty compact
values, is Borel measurable, integrably bounded, and of Hausdorff bounded variation on $[a, b]$,
then ${}_a\mathfrak{J}^\rho F$ has nonempty compact convex values and Hausdorff bounded variation on
$[a, b]$. -/
theorem theorem_BV_without_convexity {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b)
    (hBV : IsHausdorffBoundedVariationOn F a b) :
    (∀ u ∈ Icc a b, (setValuedRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRLIntegral ρ a b F u)) ∧
    (∀ u ∈ Icc a b, Convex ℝ (setValuedRLIntegral ρ a b F u)) ∧
    IsHausdorffBoundedVariationOn (setValuedRLIntegral ρ a b F) a b := by
  have hIcc : ∀ u ∈ Icc a b,
      setValuedRLIntegral ρ a b F u =
        Icc (riemannLiouvilleIntegral ρ a (lowerEnvelope F) u)
          (riemannLiouvilleIntegral ρ a (upperEnvelope F) u) :=
    fun u hu ↦ setValuedRLIntegral_eq_Icc_of_one_le hρ hu hne hcomp hB hIB
  have hle : ∀ u ∈ Icc a b,
      riemannLiouvilleIntegral ρ a (lowerEnvelope F) u ≤
        riemannLiouvilleIntegral ρ a (upperEnvelope F) u :=
    fun u hu ↦
      riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope_of_one_le hρ hu hne hcomp hB hIB
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [hIcc u hu]
    exact nonempty_Icc.mpr (hle u hu)
  · rw [hIcc u hu]
    exact isCompact_Icc
  · rw [hIcc u hu]
    exact convex_Icc _ _
  · rw [isHausdorffBoundedVariationOn_iff] at hBV ⊢
    have hlow_bv : BoundedVariationOn (lowerEnvelope F) (Icc a b) :=
      ne_top_of_le_ne_top hBV (eVariationOn_lowerEnvelope_le_setValuedEVariationOn hne hcomp)
    have hupp_bv : BoundedVariationOn (upperEnvelope F) (Icc a b) :=
      ne_top_of_le_ne_top hBV (eVariationOn_upperEnvelope_le_setValuedEVariationOn hne hcomp)
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_abs_le_of_boundedVariationOn hlow_bv
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_abs_le_of_boundedVariationOn hupp_bv
    have han : IsAnalyticSetValuedOn F a b := hB.isAnalyticSetValuedOn
    have hIlow_bv : BoundedVariationOn (riemannLiouvilleIntegral ρ a (lowerEnvelope F)) (Icc a b) :=
      boundedVariationOn_riemannLiouvilleIntegral_of_one_le hρ
        (aestronglyMeasurable_lowerEnvelope han hne hcomp) hM₁_nn hM₁
    have hIupp_bv : BoundedVariationOn (riemannLiouvilleIntegral ρ a (upperEnvelope F)) (Icc a b) :=
      boundedVariationOn_riemannLiouvilleIntegral_of_one_le hρ
        (aestronglyMeasurable_upperEnvelope han hne hcomp) hM₂_nn hM₂
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hIlow_bv, hIupp_bv⟩)
      (setValuedEVariationOn_setValuedRLIntegral_le hρ hne hcomp hB hIB)

/-- Theorem 3.5 (`\label{BV}`, `New_Arxiv_Version.tex:594-715`): if
$F : [a, b] \rightrightarrows \mathbb{R}$ has nonempty compact convex values, is Borel measurable,
integrably bounded, and of bounded variation on $[a, b]$ with respect to $H_d$, and $\rho > 1$,
then ${}_a\mathfrak{J}^\rho F(u)$ is nonempty, compact, and convex for every $u \in [a, b]$, and
$u \mapsto {}_a\mathfrak{J}^\rho F(u)$ is of bounded variation on $[a, b]$ with respect to $H_d$. -/
theorem theorem_BV {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t)) (hconv : ∀ t ∈ Icc a b, Convex ℝ (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b)
    (hBV : IsHausdorffBoundedVariationOn F a b) :
    (∀ u ∈ Icc a b, (setValuedRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRLIntegral ρ a b F u)) ∧
    (∀ u ∈ Icc a b, Convex ℝ (setValuedRLIntegral ρ a b F u)) ∧
    IsHausdorffBoundedVariationOn (setValuedRLIntegral ρ a b F) a b := by
  have hF_Icc : ∀ u ∈ Icc a b, F u = Icc (lowerEnvelope F u) (upperEnvelope F u) :=
    fun u hu ↦ set_eq_Icc_lowerEnvelope_upperEnvelope (hne u hu) (hcomp u hu) (hconv u hu)
  have hIcc : ∀ u ∈ Icc a b,
      setValuedRLIntegral ρ a b F u =
        Icc (riemannLiouvilleIntegral ρ a (lowerEnvelope F) u)
          (riemannLiouvilleIntegral ρ a (upperEnvelope F) u) :=
    fun u hu ↦ setValuedRLIntegral_eq_Icc_of_one_le hρ.le hu hne hcomp hB hIB
  have hle : ∀ u ∈ Icc a b,
      riemannLiouvilleIntegral ρ a (lowerEnvelope F) u ≤
        riemannLiouvilleIntegral ρ a (upperEnvelope F) u :=
    fun u hu ↦
      riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope_of_one_le hρ.le hu hne hcomp hB hIB
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [hIcc u hu]
    exact nonempty_Icc.mpr (hle u hu)
  · rw [hIcc u hu]
    exact isCompact_Icc
  · rw [hIcc u hu]
    exact convex_Icc _ _
  · rw [isHausdorffBoundedVariationOn_iff] at hBV ⊢
    have hstep_le : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b →
        edist (lowerEnvelope F v) (lowerEnvelope F u) ≤ hausdorffEDist (F v) (F u) ∧
        edist (upperEnvelope F v) (upperEnvelope F u) ≤ hausdorffEDist (F v) (F u) := by
      intro u v hu hv
      have hfin : hausdorffEDist (F v) (F u) ≠ ⊤ :=
        hausdorffEDist_ne_top_of_nonempty_of_bounded (hne v hv) (hne u hu)
          (hcomp v hv).isBounded (hcomp u hu).isBounded
      have hhd : hausdorffDist (F v) (F u) =
          max |lowerEnvelope F v - lowerEnvelope F u|
            |upperEnvelope F v - upperEnvelope F u| := by
        rw [hF_Icc v hv, hF_Icc u hu]
        exact PaperLib.Metric.hausdorffDist_Icc_Icc
          (lowerEnvelope_le_upperEnvelope (hne v hv) (hcomp v hv))
          (lowerEnvelope_le_upperEnvelope (hne u hu) (hcomp u hu))
      rw [← ENNReal.ofReal_toReal hfin, ← hausdorffDist, hhd,
        edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
      exact ⟨ENNReal.ofReal_le_ofReal (le_max_left _ _),
        ENNReal.ofReal_le_ofReal (le_max_right _ _)⟩
    have hlow_bv : BoundedVariationOn (lowerEnvelope F) (Icc a b) := by
      refine ne_top_of_le_ne_top hBV ?_
      rw [eVariationOn, setValuedEVariationOn_def]
      refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦
        (Finset.sum_le_sum fun i _ ↦ (hstep_le (hu_mem i) (hu_mem (i + 1))).1).trans
          (le_iSup (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b } ↦
            ∑ i ∈ Finset.range p.1, hausdorffEDist (F (p.2.1 (i + 1))) (F (p.2.1 i)))
            ⟨n, u, hu_mono, hu_mem⟩)
    have hupp_bv : BoundedVariationOn (upperEnvelope F) (Icc a b) := by
      refine ne_top_of_le_ne_top hBV ?_
      rw [eVariationOn, setValuedEVariationOn_def]
      refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦
        (Finset.sum_le_sum fun i _ ↦ (hstep_le (hu_mem i) (hu_mem (i + 1))).2).trans
          (le_iSup (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Icc a b } ↦
            ∑ i ∈ Finset.range p.1, hausdorffEDist (F (p.2.1 (i + 1))) (F (p.2.1 i)))
            ⟨n, u, hu_mono, hu_mem⟩)
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_abs_le_of_boundedVariationOn hlow_bv
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_abs_le_of_boundedVariationOn hupp_bv
    have han : IsAnalyticSetValuedOn F a b := hB.isAnalyticSetValuedOn
    have hIlow_bv :
        BoundedVariationOn (riemannLiouvilleIntegral ρ a (lowerEnvelope F)) (Icc a b) :=
      boundedVariationOn_riemannLiouvilleIntegral_of_one_le hρ.le
        (aestronglyMeasurable_lowerEnvelope han hne hcomp) hM₁_nn hM₁
    have hIupp_bv :
        BoundedVariationOn (riemannLiouvilleIntegral ρ a (upperEnvelope F)) (Icc a b) :=
      boundedVariationOn_riemannLiouvilleIntegral_of_one_le hρ.le
        (aestronglyMeasurable_upperEnvelope han hne hcomp) hM₂_nn hM₂
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hIlow_bv, hIupp_bv⟩)
      (setValuedEVariationOn_setValuedRLIntegral_le hρ.le hne hcomp hB hIB)

/-! ### Theorem 3.6: Lipschitz preservation -/

/-- Uniform boundedness of Hausdorff-Lipschitz set-valued maps on $[a, b]$
(`New_Arxiv_Version.tex:733-750`): if $F$ has nonempty compact values and is $L$-Lipschitz on
$[a, b]$ with respect to $H_d$, then $|x| \le H_d(F(a), \{0\}) + L (b - a)$ for all
$u \in [a, b]$ and $x \in F(u)$. -/
theorem exists_abs_le_of_isHausdorffLipschitzWithOn {a b L : ℝ} {F : ℝ → Set ℝ}
    (hab : a ≤ b) (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hLip : IsHausdorffLipschitzWithOn L F a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc a b, ∀ x ∈ F u, |x| ≤ M := by
  obtain ⟨hL_nn, hLip_le⟩ := isHausdorffLipschitzWithOn_iff.mp hLip
  let R₀ : ℝ := hausdorffDist (F a) {0}
  refine ⟨R₀ + L * (b - a),
    add_nonneg hausdorffDist_nonneg (mul_nonneg hL_nn (sub_nonneg.mpr hab)), fun u hu x hx ↦ ?_⟩
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  obtain ⟨y, hyFa, hinf_eq⟩ := (hcomp a ha).exists_infDist_eq_dist (hne a ha) x
  have hfin_ua : hausdorffEDist (F u) (F a) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hne u hu) (hne a ha)
      (hcomp u hu).isBounded (hcomp a ha).isBounded
  have hfin_a0 : hausdorffEDist (F a) {0} ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (hne a ha) (singleton_nonempty 0)
      (hcomp a ha).isBounded Bornology.isBounded_singleton
  have hxy : |x - y| ≤ L * (b - a) := by
    have h1 : |x - y| ≤ hausdorffDist (F u) (F a) := by
      rw [← Real.dist_eq, ← hinf_eq]
      exact infDist_le_hausdorffDist_of_mem hx hfin_ua
    have h2 : hausdorffDist (F u) (F a) ≤ L * |u - a| := hLip_le u hu a ha
    have h3 : |u - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      exact sub_le_sub_right hu.2 a
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hL_nn))
  have hyR₀ : |y| ≤ R₀ := by
    have hinf0 : infDist y ({(0 : ℝ)} : Set ℝ) = |y| := by
      rw [infDist_singleton, Real.dist_eq, sub_zero]
    rw [← hinf0]
    exact infDist_le_hausdorffDist_of_mem hyFa hfin_a0
  calc |x| = |y + (x - y)| := by ring_nf
    _ ≤ |y| + |x - y| := abs_add_le _ _
    _ ≤ R₀ + L * (b - a) := add_le_add hyR₀ hxy

/-- Quantitative Hausdorff-Lipschitz bound (`New_Arxiv_Version.tex:780`, `803-808`): if
$\rho \ge 1$, $a \le b$, and $F$ is uniformly bounded by $M \ge 0$ on $[a, b]$ with nonempty
compact values and Borel graph, then ${}_a\mathfrak{J}^\rho F$ is Hausdorff-Lipschitz on $[a, b]$
with constant $L_0 = \frac{M}{\Gamma(\rho)}(b - a)^{\rho - 1}$. -/
theorem isHausdorffLipschitzWithOn_setValuedRLIntegral_of_abs_le {ρ a b M : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 ≤ ρ) (hab : a ≤ b)
    (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b)
    (hM_nn : 0 ≤ M) (hM : ∀ t ∈ Icc a b, ∀ x ∈ F t, |x| ≤ M) :
    IsHausdorffLipschitzWithOn ((M / Real.Gamma ρ) * (b - a) ^ (ρ - 1))
      (setValuedRLIntegral ρ a b F) a b := by
  have hIB : IsIntegrablyBoundedOn F a b :=
    isIntegrablyBoundedOn_iff.mpr
      ⟨fun _ ↦ M, integrableOn_const isCompact_Icc.measure_lt_top.ne, hM⟩
  have hL₀_nn : 0 ≤ (M / Real.Gamma ρ) * (b - a) ^ (ρ - 1) :=
    mul_nonneg (div_nonneg hM_nn (Real.Gamma_pos_of_pos (zero_lt_one.trans_le hρ)).le)
      (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
  rw [isHausdorffLipschitzWithOn_iff]
  refine ⟨hL₀_nn, fun u hu v hv ↦ ?_⟩
  rw [setValuedRLIntegral_eq_Icc_of_one_le hρ hu hne hcomp hB hIB,
    setValuedRLIntegral_eq_Icc_of_one_le hρ hv hne hcomp hB hIB]
  have hle_u :=
    riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope_of_one_le hρ hu hne hcomp hB hIB
  have hle_v :=
    riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope_of_one_le hρ hv hne hcomp hB hIB
  rw [PaperLib.Metric.hausdorffDist_Icc_Icc hle_u hle_v]
  have han : IsAnalyticSetValuedOn F a b := hB.isAnalyticSetValuedOn
  have hlow_bd : ∀ t ∈ Icc a b, |lowerEnvelope F t| ≤ M :=
    fun t ht ↦ hM t ht _ (lowerEnvelope_mem (hne t ht) (hcomp t ht))
  have hupp_bd : ∀ t ∈ Icc a b, |upperEnvelope F t| ≤ M :=
    fun t ht ↦ hM t ht _ (upperEnvelope_mem (hne t ht) (hcomp t ht))
  refine max_le ?_ ?_
  · exact abs_riemannLiouvilleIntegral_sub_le_of_one_le hρ hv hu
      (aestronglyMeasurable_lowerEnvelope han hne hcomp) hM_nn hlow_bd
  · exact abs_riemannLiouvilleIntegral_sub_le_of_one_le hρ hv hu
      (aestronglyMeasurable_upperEnvelope han hne hcomp) hM_nn hupp_bd

/-- Theorem 3.6 (`\label{LP}`, `New_Arxiv_Version.tex:717-811`): if
$F : [a, b] \rightrightarrows \mathbb{R}$ has nonempty compact values, is Borel measurable,
integrably bounded, and Lipschitz on $[a, b]$ with respect to $H_d$, and $\rho > 1$, then
${}_a\mathfrak{J}^\rho F(u)$ is nonempty and compact for every $u \in [a, b]$, and
$u \mapsto {}_a\mathfrak{J}^\rho F(u)$ is Lipschitz on $[a, b]$ with respect to $H_d$. -/
theorem theorem_LP {ρ a b : ℝ} {F : ℝ → Set ℝ}
    (hρ : 1 < ρ) (hne : ∀ t ∈ Icc a b, (F t).Nonempty)
    (hcomp : ∀ t ∈ Icc a b, IsCompact (F t))
    (hB : IsBorelSetValuedOn F a b) (hIB : IsIntegrablyBoundedOn F a b)
    (hLip : IsHausdorffLipschitzOn F a b) :
    (∀ u ∈ Icc a b, (setValuedRLIntegral ρ a b F u).Nonempty) ∧
    (∀ u ∈ Icc a b, IsCompact (setValuedRLIntegral ρ a b F u)) ∧
    IsHausdorffLipschitzOn (setValuedRLIntegral ρ a b F) a b := by
  have hIcc : ∀ u ∈ Icc a b,
      setValuedRLIntegral ρ a b F u =
        Icc (riemannLiouvilleIntegral ρ a (lowerEnvelope F) u)
          (riemannLiouvilleIntegral ρ a (upperEnvelope F) u) :=
    fun u hu ↦ setValuedRLIntegral_eq_Icc_of_one_le hρ.le hu hne hcomp hB hIB
  have hle : ∀ u ∈ Icc a b,
      riemannLiouvilleIntegral ρ a (lowerEnvelope F) u ≤
        riemannLiouvilleIntegral ρ a (upperEnvelope F) u :=
    fun u hu ↦
      riemannLiouvilleIntegral_lowerEnvelope_le_upperEnvelope_of_one_le hρ.le hu hne hcomp hB hIB
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [hIcc u hu]
    exact nonempty_Icc.mpr (hle u hu)
  · rw [hIcc u hu]
    exact isCompact_Icc
  · by_cases hab : a ≤ b
    · obtain ⟨L, hL⟩ := isHausdorffLipschitzOn_iff.mp hLip
      obtain ⟨M, hM_nn, hM⟩ :=
        exists_abs_le_of_isHausdorffLipschitzWithOn hab hne hcomp hL
      exact isHausdorffLipschitzOn_iff.mpr
        ⟨(M / Real.Gamma ρ) * (b - a) ^ (ρ - 1),
          isHausdorffLipschitzWithOn_setValuedRLIntegral_of_abs_le
            hρ.le hab hne hcomp hB hM_nn hM⟩
    · exact isHausdorffLipschitzOn_iff.mpr
        ⟨0, isHausdorffLipschitzWithOn_iff.mpr
          ⟨le_rfl, fun _ hu ↦ (hab (hu.1.trans hu.2)).elim⟩⟩

end Papers.arxiv_2512_23584

end
