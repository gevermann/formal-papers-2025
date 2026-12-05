module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Byankin, Aleksandr Tynda, Denis
   Sidorov, Aliona Dreglea, "Numerical solution of locally loaded Volterra integral equations",
   arXiv:2503.21452, https://arxiv.org/abs/2503.21452. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2503_21452.Resolvent

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularity Bootstrap for Linear Locally Loaded Volterra Integral Equations

This module establishes the automatic $C^1$ and $C^2$ regularity bootstrap for continuous solutions
of linear locally loaded Volterra integral equations under standard Lean axioms, supporting the
quadratic convergence theory of Section 3 of Byankin, Tynda, Sidorov, and Dreglea
(`arXiv:2503.21452`):

* **Boundary extension of differentiability on $[t_0, T]$**: extending interior derivatives with
  continuous boundary limits to `HasDerivWithinAt` and `ContDiffOn ℝ n` on `[t_0, T]`.
* **Volterra integral operator regularity**: proving that $t \mapsto \int_{t_0}^t K(t, s) u(s)\,ds$
  maps continuous functions $u \in C([t_0, T])$ to $C^1([t_0, T])$ when $K \in C^1([t_0, T]^2)$
  and maps $C^1([t_0, T])$ functions to $C^2([t_0, T])$ when $K \in C^2([t_0, T]^2)$, with
  explicit Leibniz differentiation formula
  $(d/dt)\int_{t_0}^t K(t, s) u(s)\,ds = K(t, t) u(t) + \int_{t_0}^t \partial_t K(t, s) u(s)\,ds$.
* **Automatic $C^2$ regularity bootstrap** (`contDiffOn_two_iccExtend_of_isLVIESolution`):
  showing that whenever $a_0, a_j, f \in C^2([t_0, T])$ with $a_0(t) \neq 0$ on $[t_0, T]$ and
  $K \in C^2([t_0, T]^2)$, any continuous LVIE solution $x \in C([t_0, T], \mathbb{R})$
  automatically satisfies `ContDiffOn ℝ 2 (IccExtend ht₀T x) (Icc t₀ T)`.

## Main declarations

* `Papers.arxiv_2503_21452.contDiffOn_one_integral_kernel_mul`,
  `Papers.arxiv_2503_21452.contDiffOn_two_integral_kernel_mul`,
  `Papers.arxiv_2503_21452.contDiffOn_two_iccExtend_of_isLVIESolution`.

## Source correspondence

* Section 3, regularity precondition for `\label{eqv3:7}`
  (`template.tex`): `contDiffOn_two_iccExtend_of_isLVIESolution`.

## Formalization Notes

* Equation `(12)` in `arXiv:2503.21452` claims $\mathcal{O}(h^2)$ convergence
  assuming only continuity of the data; `contDiffOn_two_iccExtend_of_isLVIESolution` supplies the
  missing sufficient $C^2$ data regularity hypothesis ensuring $x \in C^2([t_0, T])$.
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2503_21452

/-- Clamped parametric continuity on `[t₀, T]` of `t ↦ ∫ s in t₀..t, F t s`. -/
lemma continuousOn_intervalIntegral_parametric {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn F.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) :
    ContinuousOn (fun t ↦ ∫ s in t₀..t, F t s) (Icc t₀ T) := by
  let proj := Set.projIcc t₀ T ht₀T
  let G : ℝ → ℝ → ℝ := fun t s ↦ F (proj t) (proj s)
  have hproj : Continuous proj := continuous_projIcc
  have hmap : Continuous (fun p : ℝ × ℝ ↦ ((proj p.1 : ℝ), (proj p.2 : ℝ))) :=
    (continuous_subtype_val.comp hproj).fst'.prodMk (continuous_subtype_val.comp hproj).snd'
  have hG : Continuous G.uncurry :=
    hF.comp_continuous hmap fun p ↦ ⟨(proj p.1).2, (proj p.2).2⟩
  have hprim : Continuous fun t ↦ ∫ s in t₀..t, G t s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_id
  refine hprim.continuousOn.congr fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_mem : s ∈ Icc t₀ T := uIcc_subset_Icc (left_mem_Icc.mpr ht₀T) ht hs
  simp only [G, proj, Set.projIcc_of_mem ht₀T ht, Set.projIcc_of_mem ht₀T hs_mem]

/-- Extend differentiability from `(t₀, T)` to `[t₀, T]` when `f` is continuous on `[t₀, T]` and
its interior derivative `g` extends continuously to `[t₀, T]`. -/
lemma hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {t₀ T : ℝ} (ht₀T : t₀ < T) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc t₀ T)) (hg_cont : ContinuousOn g (Icc t₀ T))
    (hf_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt f (g t) t) :
    ∀ t ∈ Icc t₀ T, HasDerivWithinAt f (g t) (Icc t₀ T) t := by
  intro t ht
  have hf_diff : DifferentiableOn ℝ f (Ioo t₀ T) :=
    fun s hs ↦ (hf_deriv s hs).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ s ∈ Ioo t₀ T, deriv f s = g s := fun s hs ↦ (hf_deriv s hs).deriv
  by_cases ht_left : t = t₀
  · rw [ht_left]
    have ht_ici : HasDerivWithinAt f (g t₀) (Ici t₀) t₀ := by
      refine hasDerivWithinAt_Ici_of_tendsto_deriv hf_diff
        ((hf_cont.continuousWithinAt (left_mem_Icc.mpr ht₀T.le)).mono Ioo_subset_Icc_self)
        (Ioo_mem_nhdsGT ht₀T) ?_
      have htend : Tendsto g (𝓝[>] t₀) (𝓝 (g t₀)) :=
        (hg_cont.continuousWithinAt (left_mem_Icc.mpr ht₀T.le)).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht₀T) Ioo_subset_Icc_self))
      refine htend.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht₀T] with s hs
      exact (hderiv_eq s hs).symm
    exact ht_ici.mono Icc_subset_Ici_self
  · by_cases ht_right : t = T
    · rw [ht_right]
      have ht_iic : HasDerivWithinAt f (g T) (Iic T) T := by
        refine hasDerivWithinAt_Iic_of_tendsto_deriv hf_diff
          ((hf_cont.continuousWithinAt (right_mem_Icc.mpr ht₀T.le)).mono Ioo_subset_Icc_self)
          (Ioo_mem_nhdsLT ht₀T) ?_
        have htend : Tendsto g (𝓝[<] T) (𝓝 (g T)) :=
          (hg_cont.continuousWithinAt (right_mem_Icc.mpr ht₀T.le)).mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht₀T) Ioo_subset_Icc_self))
        refine htend.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT ht₀T] with s hs
        exact (hderiv_eq s hs).symm
      exact ht_iic.mono Icc_subset_Iic_self
    · have ht_ioo : t ∈ Ioo t₀ T :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht_left), lt_of_le_of_ne ht.2 ht_right⟩
      exact (hf_deriv t ht_ioo).hasDerivWithinAt

/-- `C^1` regularity on `[t₀, T]` from continuous interior derivative extending continuously to
`[t₀, T]`. -/
lemma contDiffOn_one_of_hasDerivAt_Ioo {t₀ T : ℝ} (ht₀T : t₀ < T) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc t₀ T)) (hg_cont : ContinuousOn g (Icc t₀ T))
    (hf_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt f (g t) t) :
    ContDiffOn ℝ 1 f (Icc t₀ T) := by
  have hud : UniqueDiffOn ℝ (Icc t₀ T) := uniqueDiffOn_Icc ht₀T
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hud]
  refine ⟨fun h ↦ by simp at h, fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (g t), ?_, ?_⟩
  · exact contDiffOn_zero.mpr
      ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp_continuousOn hg_cont)
  · intro t ht
    exact (hasDerivWithinAt_Icc_of_hasDerivAt_Ioo ht₀T
      hf_cont hg_cont hf_deriv t ht).hasFDerivWithinAt

/-- Partial `t`-derivative `∂ₜ K(t, s)` of `K` within `[t₀, T] × [t₀, T]`. -/
noncomputable def partialT (t₀ T : ℝ) (K : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  fderivWithin ℝ K.uncurry (Icc t₀ T ×ˢ Icc t₀ T) (t, s) (1, 0)

private lemma hasDerivWithinAt_partialT {t₀ T : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) {s : ℝ} (hs : s ∈ Icc t₀ T) :
    ∀ t ∈ Icc t₀ T, HasDerivWithinAt (fun r ↦ K r s) (partialT t₀ T K t s) (Icc t₀ T) t := by
  intro t ht
  have hdiff : DifferentiableWithinAt ℝ K.uncurry (Icc t₀ T ×ˢ Icc t₀ T) (t, s) :=
    hK.differentiableOn one_ne_zero (t, s) ⟨ht, hs⟩
  have hfd : HasFDerivWithinAt K.uncurry
      (fderivWithin ℝ K.uncurry (Icc t₀ T ×ˢ Icc t₀ T) (t, s))
      (Icc t₀ T ×ˢ Icc t₀ T) (t, s) :=
    hdiff.hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun r : ℝ ↦ (r, s)) (1, 0) (Icc t₀ T) t :=
    (hasDerivWithinAt_id t (Icc t₀ T)).prodMk (hasDerivWithinAt_const t (Icc t₀ T) s)
  have hmaps : MapsTo (fun r : ℝ ↦ (r, s)) (Icc t₀ T) (Icc t₀ T ×ˢ Icc t₀ T) :=
    fun r hr ↦ ⟨hr, hs⟩
  have hcomp := hfd.comp_hasDerivWithinAt t hline hmaps
  simpa [partialT, Function.comp_def] using hcomp

private lemma hasDerivAt_partialT_Ioo {t₀ T : ℝ} {K : ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) {s : ℝ} (hs : s ∈ Icc t₀ T)
    {t : ℝ} (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun r ↦ K r s) (partialT t₀ T K t s) t :=
  (hasDerivWithinAt_partialT hK hs t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private lemma contDiffOn_partialT {t₀ T : ℝ} (ht₀T : t₀ < T) {K : ℝ → ℝ → ℝ} {n : ℕ}
    (hK : ContDiffOn ℝ (n + 1 : ℕ) K.uncurry (Icc t₀ T ×ˢ Icc t₀ T)) :
    ContDiffOn ℝ n (partialT t₀ T K).uncurry (Icc t₀ T ×ˢ Icc t₀ T) := by
  have hud : UniqueDiffOn ℝ (Icc t₀ T ×ˢ Icc t₀ T) :=
    (uniqueDiffOn_Icc ht₀T).prod (uniqueDiffOn_Icc ht₀T)
  have hfd : ContDiffOn ℝ n (fderivWithin ℝ K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
      (Icc t₀ T ×ˢ Icc t₀ T) :=
    hK.fderivWithin hud (by simp)
  have heval : ContDiff ℝ n (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L ((1 : ℝ), (0 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff
  exact heval.comp_contDiffOn hfd

/-- Leibniz differentiation formula at interior points `t ∈ (t₀, T)` for
`t ↦ ∫ s in t₀..t, K t s * u s`, assuming only that `K` is `C¹` on `[t₀, T] × [t₀, T]` and `u`
is continuous on `[t₀, T]`. -/
lemma hasDerivAt_integral_kernel_mul_Ioo {t₀ T : ℝ} (ht₀T : t₀ < T)
    {K : ℝ → ℝ → ℝ} (hK : ContDiffOn ℝ 1 K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc t₀ T))
    {t : ℝ} (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun r ↦ ∫ s in t₀..r, K r s * u s)
      (K t t * u t + ∫ s in t₀..t, partialT t₀ T K t s * u s) t := by
  have hIoo_sub : Ioo t₀ T ⊆ Icc t₀ T := Ioo_subset_Icc_self
  have hPt_cont : ContinuousOn (partialT t₀ T K).uncurry (Icc t₀ T ×ˢ Icc t₀ T) :=
    (contDiffOn_partialT (n := 0) ht₀T hK).continuousOn
  have hK_ioo : ContinuousOn K.uncurry (Ioo t₀ T ×ˢ Icc t₀ T) :=
    hK.continuousOn.mono (prod_mono_left hIoo_sub)
  have hPt_ioo : ContinuousOn (partialT t₀ T K).uncurry (Ioo t₀ T ×ˢ Icc t₀ T) :=
    hPt_cont.mono (prod_mono_left hIoo_sub)
  have hu_prod : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2) (Ioo t₀ T ×ˢ Icc t₀ T) :=
    hu.comp continuousOn_snd fun _ hp ↦ hp.2
  have h_fixed_upper :
      HasDerivAt (fun r ↦ ∫ s in t₀..t, K r s * u s)
        (∫ s in t₀..t, partialT t₀ T K t s * u s) t := by
    let Φ : ℝ → ℝ → ℝ := fun r s ↦ K r s * u s
    have hΦ₁ : ContinuousOn Φ.uncurry (Ioo t₀ T ×ˢ Icc t₀ T) := hK_ioo.mul hu_prod
    have hΦ₂ : ∀ s ∈ Icc t₀ T, DifferentiableOn ℝ (fun r ↦ Φ r s) (Ioo t₀ T) :=
      fun s hs r hr ↦
        ((hasDerivAt_partialT_Ioo hK hs hr).mul_const
          (u s)).differentiableAt.differentiableWithinAt
    have hΦ₃ : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ Φ r p.2) p.1)
        (Ioo t₀ T ×ˢ Icc t₀ T) := by
      have heq : EqOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ Φ r p.2) p.1)
          (fun p : ℝ × ℝ ↦
            ContinuousLinearMap.toSpanSingleton ℝ (partialT t₀ T K p.1 p.2 * u p.2))
          (Ioo t₀ T ×ˢ Icc t₀ T) := fun p hp ↦ by
        dsimp only
        rw [← toSpanSingleton_deriv,
          ((hasDerivAt_partialT_Ioo hK hp.2 hp.1).mul_const (u p.2)).deriv]
      rw [continuousOn_congr heq]
      exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp_continuousOn
        (hPt_ioo.mul hu_prod)
    have hIoc_sub : Ioc t₀ t ⊆ Icc t₀ T :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2.le)
    have hIoc_ne_top : volume (Ioc t₀ t) ≠ ⊤ := by simp
    have hfderiv_ioc := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (x₀ := t)
      (isOpen_Ioo.mem_nhds ht) isCompact_Icc measurableSet_Ioc hIoc_ne_top hIoc_sub
      hΦ₁ hΦ₂ hΦ₃
    have hderiv_ioc : HasDerivAt (fun r ↦ ∫ s in Ioc t₀ t, Φ r s)
        (∫ s in Ioc t₀ t, partialT t₀ T K t s * u s) t := by
      have h1 := hfderiv_ioc.hasDerivAt
      have hcomp_int : (∫ s in Ioc t₀ t, fderiv ℝ (fun r ↦ Φ r s) t) 1 =
          ∫ s in Ioc t₀ t, fderiv ℝ (fun r ↦ Φ r s) t 1 := by
        have hint : IntegrableOn (fun s ↦ fderiv ℝ (fun r ↦ Φ r s) t) (Ioc t₀ t) volume := by
          have hc : ContinuousOn (fun s ↦ fderiv ℝ (fun r ↦ Φ r s) t) (Icc t₀ T) :=
            hΦ₃.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
          exact (hc.mono (Icc_subset_Icc_right ht.2.le)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        exact ContinuousLinearMap.integral_apply hint 1
      rw [hcomp_int] at h1
      refine h1.congr_deriv (MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
      rw [← toSpanSingleton_deriv,
        ((hasDerivAt_partialT_Ioo hK (hIoc_sub hs) ht).mul_const (u s)).deriv]
      simp
    have heq_fun : (fun r ↦ ∫ s in t₀..t, K r s * u s) = fun r ↦ ∫ s in Ioc t₀ t, Φ r s := by
      ext r; exact intervalIntegral.integral_of_le ht.1.le
    have heq_val : (∫ s in t₀..t, partialT t₀ T K t s * u s) =
        ∫ s in Ioc t₀ t, partialT t₀ T K t s * u s :=
      intervalIntegral.integral_of_le ht.1.le
    rw [heq_fun, heq_val]
    exact hderiv_ioc
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1_o : (fun h : ℝ ↦ (∫ s in t₀..t, K (t + h) s * u s) - (∫ s in t₀..t, K t s * u s) -
      h • ∫ s in t₀..t, partialT t₀ T K t s * u s) =o[𝓝 0] id :=
    hasDerivAt_iff_isLittleO_nhds_zero.mp h_fixed_upper
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ht.1 ht.2)
  have h2_o : (fun h : ℝ ↦ (∫ s in t..(t + h), K (t + h) s * u s) - h * (K t t * u t)) =o[𝓝 0]
      id := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let F : ℝ → ℝ → ℝ := fun r s ↦ K r s * u s
    have hF_cont : ContinuousOn F.uncurry (Icc t₀ T ×ˢ Icc t₀ T) :=
      hK.continuousOn.mul (hu.comp continuousOn_snd fun _ hp ↦ hp.2)
    have hF_contAt : ContinuousWithinAt F.uncurry (Icc t₀ T ×ˢ Icc t₀ T) (t, t) :=
      hF_cont (t, t) ⟨hIoo_sub ht, hIoo_sub ht⟩
    have hF_nhds : ContinuousAt F.uncurry (t, t) := by
      refine hF_contAt.continuousAt ?_
      rw [nhds_prod_eq]
      exact prod_mem_prod (Icc_mem_nhds ht.1 ht.2) (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hF_nhds ε hε
    let δ : ℝ := min δ₁ δ₀
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₀_pos
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hh
    have hh1 : |h| < δ₁ := hh.trans_le (min_le_left _ _)
    have hh2 : |h| < δ₀ := hh.trans_le (min_le_right _ _)
    have hth_mem : t + h ∈ Ioo t₀ T :=
      hδ₀ (by simpa [Metric.mem_ball, Real.dist_eq] using hh2)
    have hth_icc : t + h ∈ Icc t₀ T := hIoo_sub hth_mem
    have ht_icc : t ∈ Icc t₀ T := hIoo_sub ht
    have hsub : uIcc t (t + h) ⊆ Icc t₀ T := uIcc_subset_Icc ht_icc hth_icc
    have hcont_int : ContinuousOn (fun s ↦ F (t + h) s) (uIcc t (t + h)) :=
      (hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨hth_icc, hs⟩).mono hsub
    have hid_int : (∫ _ in t..(t + h), F t t) = h * (K t t * u t) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    rw [← hid_int, ← intervalIntegral.integral_sub hcont_int.intervalIntegrable
      intervalIntegrable_const]
    have hbound : ∀ s ∈ uIoc t (t + h), ‖F (t + h) s - F t t‖ ≤ ε := fun s hs ↦ by
      have hs' := uIoc_subset_uIcc hs
      have hs_dist : dist s t ≤ |h| := by
        rcases le_total t (t + h) with hle | hle
        · rw [uIcc_of_le hle] at hs'
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs'.1), abs_of_nonneg (by linarith)]
          linarith [hs'.2]
        · rw [uIcc_of_ge hle] at hs'
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs'.2),
            abs_of_nonpos (by linarith)]
          linarith [hs'.1]
      have hprod_dist : dist (t + h, s) (t, t) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa [Real.dist_eq] using hh1, hs_dist.trans_lt hh1⟩
      exact (hδ₁ hprod_dist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    simpa [F, Real.norm_eq_abs, id, add_sub_cancel_left, mul_comm ε |h|] using hnorm
  have h_sum_o := h1_o.add h2_o
  have h_eq : ∀ᶠ h in 𝓝 (0 : ℝ),
      (∫ s in t₀..(t + h), K (t + h) s * u s) - (∫ s in t₀..t, K t s * u s) -
          h • (K t t * u t + ∫ s in t₀..t, partialT t₀ T K t s * u s) =
        ((∫ s in t₀..t, K (t + h) s * u s) - (∫ s in t₀..t, K t s * u s) -
            h • ∫ s in t₀..t, partialT t₀ T K t s * u s) +
          ((∫ s in t..(t + h), K (t + h) s * u s) - h * (K t t * u t)) := by
    refine Metric.eventually_nhds_iff.mpr ⟨δ₀, hδ₀_pos, fun h hh ↦ ?_⟩
    have hth_mem : t + h ∈ Ioo t₀ T :=
      hδ₀ (by simpa [Metric.mem_ball, Real.dist_eq] using hh)
    have hth_icc : t + h ∈ Icc t₀ T := hIoo_sub hth_mem
    have ht_icc : t ∈ Icc t₀ T := hIoo_sub ht
    have hK_slice : ContinuousOn (fun s ↦ K (t + h) s) (Icc t₀ T) :=
      hK.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hth_icc, hs⟩
    have hcont_prod : ContinuousOn (fun s ↦ K (t + h) s * u s) (Icc t₀ T) := hK_slice.mul hu
    have hint1 : IntervalIntegrable (fun s ↦ K (t + h) s * u s) volume t₀ t :=
      (hcont_prod.mono (uIcc_subset_Icc (left_mem_Icc.mpr ht₀T.le) ht_icc)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ K (t + h) s * u s) volume t (t + h) :=
      (hcont_prod.mono (uIcc_subset_Icc ht_icc hth_icc)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, smul_eq_mul]
    ring
  exact h_sum_o.congr' (h_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl

/-- `C^1` regularity on `[t₀, T]` of `t ↦ ∫ s in t₀..t, K t s * u s` when `K` is `C^1` on
`[t₀, T] × [t₀, T]` and `u` is continuous on `[t₀, T]`. -/
theorem contDiffOn_one_integral_kernel_mul {t₀ T : ℝ} (ht₀T : t₀ < T)
    {K : ℝ → ℝ → ℝ} (hK : ContDiffOn ℝ 1 K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc t₀ T)) :
    ContDiffOn ℝ 1 (fun t ↦ ∫ s in t₀..t, K t s * u s) (Icc t₀ T) := by
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.2) (Icc t₀ T ×ˢ Icc t₀ T) :=
    hK.continuousOn.mul (hu.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hf_cont : ContinuousOn (fun t ↦ ∫ s in t₀..t, K t s * u s) (Icc t₀ T) :=
    continuousOn_intervalIntegral_parametric ht₀T.le (F := fun t s ↦ K t s * u s) hF_cont
  have hdiag : ContinuousOn (fun t ↦ K t t * u t) (Icc t₀ T) :=
    (hK.continuousOn.comp (continuousOn_id.prodMk continuousOn_id) fun t ht ↦ ⟨ht, ht⟩).mul hu
  have hpt_prod : ContinuousOn (fun p : ℝ × ℝ ↦ partialT t₀ T K p.1 p.2 * u p.2)
      (Icc t₀ T ×ˢ Icc t₀ T) :=
    (contDiffOn_partialT (n := 0) ht₀T hK).continuousOn.mul
      (hu.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hpt : ContinuousOn (fun t ↦ ∫ s in t₀..t, partialT t₀ T K t s * u s) (Icc t₀ T) :=
    continuousOn_intervalIntegral_parametric ht₀T.le
      (F := fun t s ↦ partialT t₀ T K t s * u s) hpt_prod
  exact contDiffOn_one_of_hasDerivAt_Ioo ht₀T hf_cont (hdiag.add hpt)
    fun _ ht ↦ hasDerivAt_integral_kernel_mul_Ioo ht₀T hK hu ht

private lemma derivWithin_integral_kernel_mul_Icc {t₀ T : ℝ} (ht₀T : t₀ < T)
    {K : ℝ → ℝ → ℝ} (hK : ContDiffOn ℝ 1 K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc t₀ T)) :
    EqOn (derivWithin (fun t ↦ ∫ s in t₀..t, K t s * u s) (Icc t₀ T))
      (fun t ↦ K t t * u t + ∫ s in t₀..t, partialT t₀ T K t s * u s) (Icc t₀ T) := by
  intro t ht
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.2) (Icc t₀ T ×ˢ Icc t₀ T) :=
    hK.continuousOn.mul (hu.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hf_cont := continuousOn_intervalIntegral_parametric ht₀T.le
    (F := fun t s ↦ K t s * u s) hF_cont
  have hdiag : ContinuousOn (fun t ↦ K t t * u t) (Icc t₀ T) :=
    (hK.continuousOn.comp (continuousOn_id.prodMk continuousOn_id) fun s hs ↦ ⟨hs, hs⟩).mul hu
  have hpt_prod : ContinuousOn (fun p : ℝ × ℝ ↦ partialT t₀ T K p.1 p.2 * u p.2)
      (Icc t₀ T ×ˢ Icc t₀ T) :=
    (contDiffOn_partialT (n := 0) ht₀T hK).continuousOn.mul
      (hu.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hpt := continuousOn_intervalIntegral_parametric ht₀T.le
    (F := fun t s ↦ partialT t₀ T K t s * u s) hpt_prod
  have hd := hasDerivWithinAt_Icc_of_hasDerivAt_Ioo ht₀T hf_cont (hdiag.add hpt)
    (fun _ hs ↦ hasDerivAt_integral_kernel_mul_Ioo ht₀T hK hu hs) t ht
  exact hd.derivWithin (uniqueDiffOn_Icc ht₀T t ht)

/-- `C^2` regularity on `[t₀, T]` of `t ↦ ∫ s in t₀..t, K t s * u s` when `K` is `C^2` on
`[t₀, T] × [t₀, T]` and `u` is `C^1` on `[t₀, T]`. -/
theorem contDiffOn_two_integral_kernel_mul {t₀ T : ℝ} (ht₀T : t₀ < T)
    {K : ℝ → ℝ → ℝ} (hK : ContDiffOn ℝ 2 K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc t₀ T)) :
    ContDiffOn ℝ 2 (fun t ↦ ∫ s in t₀..t, K t s * u s) (Icc t₀ T) := by
  have hud : UniqueDiffOn ℝ (Icc t₀ T) := uniqueDiffOn_Icc ht₀T
  have hK1 : ContDiffOn ℝ 1 K.uncurry (Icc t₀ T ×ˢ Icc t₀ T) := hK.of_le (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fun t ↦ ∫ s in t₀..t, K t s * u s) (Icc t₀ T) :=
    contDiffOn_one_integral_kernel_mul ht₀T hK1 hu.continuousOn
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  refine ⟨h1.differentiableOn one_ne_zero, fun h ↦ by simp at h, ?_⟩
  have heq := derivWithin_integral_kernel_mul_Icc ht₀T hK1 hu.continuousOn
  rw [contDiffOn_congr heq]
  have hdiag1 : ContDiffOn ℝ 1 (fun t ↦ K t t * u t) (Icc t₀ T) :=
    (hK1.comp (contDiffOn_id.prodMk contDiffOn_id) fun t ht ↦ ⟨ht, ht⟩).mul hu
  have hpt1 : ContDiffOn ℝ 1 (partialT t₀ T K).uncurry (Icc t₀ T ×ˢ Icc t₀ T) :=
    contDiffOn_partialT (n := 1) ht₀T hK
  have hint1 : ContDiffOn ℝ 1 (fun t ↦ ∫ s in t₀..t, partialT t₀ T K t s * u s) (Icc t₀ T) :=
    contDiffOn_one_integral_kernel_mul ht₀T hpt1 hu.continuousOn
  exact hdiag1.add hint1

/-- **Automatic `$C^2$` regularity bootstrap on `[t₀, T]`:**
If `a₀`, `a j`, `K`, and `f` are `C^2` on `[t₀, T]` (resp. `[t₀, T]^2`) with `a₀(t) ≠ 0` on
`[t₀, T]`, then any continuous LVIE solution `x : C(Set.Icc t₀ T, ℝ)` automatically satisfies
`ContDiffOn ℝ 2 (IccExtend ht₀T x) (Icc t₀ T)`. -/
theorem contDiffOn_two_iccExtend_of_isLVIESolution {t₀ T : ℝ} (ht₀T : t₀ < T)
    {k : ℕ} (tNodes : Fin k → ℝ)
    {a₀ : ℝ → ℝ} (ha₀ : ContDiffOn ℝ 2 a₀ (Icc t₀ T)) (ha₀_ne : ∀ t ∈ Icc t₀ T, a₀ t ≠ 0)
    {a : Fin k → ℝ → ℝ} (ha : ∀ j, ContDiffOn ℝ 2 (a j) (Icc t₀ T))
    {K : ℝ → ℝ → ℝ} (hK : ContDiffOn ℝ 2 K.uncurry (Icc t₀ T ×ˢ Icc t₀ T))
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc t₀ T))
    (lam : ℝ) {x : C(Icc t₀ T, ℝ)}
    (hx : IsLVIESolution ht₀T.le tNodes a₀ a K f lam x) :
    ContDiffOn ℝ 2 (IccExtend ht₀T.le x) (Icc t₀ T) := by
  let xExt : ℝ → ℝ := IccExtend ht₀T.le x
  have hx_eq : EqOn xExt
      (fun t ↦ (lam * (∫ s in t₀..t, K t s * xExt s) +
        (f t - ∑ j : Fin k, a j t * xExt (tNodes j))) / a₀ t) (Icc t₀ T) := by
    intro t ht
    have hsol := hx ⟨t, ht⟩
    have hxt : x ⟨t, ht⟩ = xExt t := (IccExtend_of_mem ht₀T.le x ht).symm
    rw [hxt] at hsol
    have hne : a₀ t ≠ 0 := ha₀_ne t ht
    rw [eq_div_iff hne]
    linarith
  have hx0 : ContinuousOn xExt (Icc t₀ T) := continuousOn_iccExtend ht₀T.le x
  have hrhs1 : ContDiffOn ℝ 1
      (fun t ↦ (lam * (∫ s in t₀..t, K t s * xExt s) +
        (f t - ∑ j : Fin k, a j t * xExt (tNodes j))) / a₀ t) (Icc t₀ T) := by
    have hInt1 : ContDiffOn ℝ 1 (fun t ↦ ∫ s in t₀..t, K t s * xExt s) (Icc t₀ T) :=
      contDiffOn_one_integral_kernel_mul ht₀T (hK.of_le (by norm_num)) hx0
    have hnum1 : ContDiffOn ℝ 1
        (fun t ↦ lam * (∫ s in t₀..t, K t s * xExt s) +
          (f t - ∑ j : Fin k, a j t * xExt (tNodes j))) (Icc t₀ T) := by
      refine (contDiffOn_const.mul hInt1).add ((hf.of_le (by norm_num)).sub ?_)
      exact ContDiffOn.sum fun j _ ↦ ((ha j).of_le (by norm_num)).mul contDiffOn_const
    exact hnum1.div (ha₀.of_le (by norm_num)) ha₀_ne
  have hx1 : ContDiffOn ℝ 1 xExt (Icc t₀ T) := hrhs1.congr hx_eq
  have hrhs2 : ContDiffOn ℝ 2
      (fun t ↦ (lam * (∫ s in t₀..t, K t s * xExt s) +
        (f t - ∑ j : Fin k, a j t * xExt (tNodes j))) / a₀ t) (Icc t₀ T) := by
    have hInt2 : ContDiffOn ℝ 2 (fun t ↦ ∫ s in t₀..t, K t s * xExt s) (Icc t₀ T) :=
      contDiffOn_two_integral_kernel_mul ht₀T hK hx1
    have hnum2 : ContDiffOn ℝ 2
        (fun t ↦ lam * (∫ s in t₀..t, K t s * xExt s) +
          (f t - ∑ j : Fin k, a j t * xExt (tNodes j))) (Icc t₀ T) := by
      refine (contDiffOn_const.mul hInt2).add (hf.sub ?_)
      exact ContDiffOn.sum fun j _ ↦ (ha j).mul contDiffOn_const
    exact hnum2.div ha₀ ha₀_ne
  exact hrhs2.congr hx_eq

end Papers.arxiv_2503_21452
