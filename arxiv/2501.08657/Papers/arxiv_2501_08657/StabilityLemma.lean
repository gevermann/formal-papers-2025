module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.OperatorCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

/-!
# Stability of Viscosity Supersolutions (Lemma `stability`)

Formalizes the viscosity supersolution stability lemma (`Lemma \ref{stability}`) of Galise–Ishii
(`arXiv:2501.08657`).

## Main declarations

* `Papers.«arxiv-2501.08657».stability`: sequential stability under pointwise convergence from
  above, a uniform global lower bound, and locally uniform convergence of the right-hand side on
  $\mathbb{R}^N_+$.
* `Papers.«arxiv-2501.08657».stability_eps`: continuous-parameter $\varepsilon \to 0^+$ stability
  form matching the paper statement, deduced from `stability` along $\varepsilon_n = 1 / (n + 1)$.
* `Papers.«arxiv-2501.08657».stability_zero_ext`,
  `Papers.«arxiv-2501.08657».stability_eps_zero_ext`: variants when $v$ is non-negative,
  lower semicontinuous on $\mathbb{R}^N_+$, and extended by zero outside $\mathbb{R}^N_+$.

## Source correspondence

Corresponds to `arXiv:2501.08657` (`main.tex`): Appendix A (`Lemma \ref{stability}`).

## Notes

In `main.tex`, `Lemma \ref{stability}` states $v \in LSC(\mathbb{R}^N_+) \cap \mathcal{S}$,
whereas the Fatou limit along $x_\varepsilon \pm \tau \xi$ uses lower semicontinuity of $v$ at
points outside $\mathbb{R}^N_+$. Thus `stability` and `stability_eps` take `LowerSemicontinuous v`
explicitly, while `stability_zero_ext` and `stability_eps_zero_ext` derive it automatically from
`LowerSemicontinuousOn v (halfSpacePos N)` when $v \ge 0$ everywhere and $v = 0$ outside
$\mathbb{R}^N_+$.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Semicontinuity, ball geometry, quadratic bounds, and Fatou integration helpers -/

section StabilityHelpers

private lemma lsc_zero_ext {N : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hvOn : LowerSemicontinuousOn v (halfSpacePos N)) (hv_nn : ∀ x, 0 ≤ v x)
    (hv_out : ∀ x, x ∉ halfSpacePos N → v x = 0) : LowerSemicontinuous v := by
  intro x y hy
  by_cases hx : x ∈ halfSpacePos N
  · have hwa : ∀ᶠ z in 𝓝[halfSpacePos N] x, y < v z := hvOn x hx y hy
    rwa [(isOpen_halfSpacePos N).nhdsWithin_eq hx] at hwa
  · rw [hv_out x hx] at hy; exact Eventually.of_forall fun z ↦ lt_of_lt_of_le hy (hv_nn z)

private lemma add_smul_mem_ball {N : ℕ} {x e : EuclideanSpace ℝ (Fin N)} {he : ‖e‖ = 1}
    {τ ρ : ℝ} (hτ₀ : 0 ≤ τ) (hτρ : τ < ρ) :
    x + τ • e ∈ Metric.ball x ρ ∧ x - τ • e ∈ Metric.ball x ρ := by
  have hn : ‖τ • e‖ = τ := by rw [norm_smul, Real.norm_of_nonneg hτ₀, he, mul_one]
  exact ⟨by simpa [Metric.mem_ball, dist_eq_norm, hn] using hτρ,
    by simpa [Metric.mem_ball, dist_eq_norm, norm_neg, hn] using hτρ⟩

private lemma add_smul_notMem_ball {N : ℕ} {x e : EuclideanSpace ℝ (Fin N)} {he : ‖e‖ = 1}
    {τ ρ : ℝ} (hρτ : ρ ≤ τ) (hρ : 0 < ρ) :
    x + τ • e ∉ Metric.ball x ρ ∧ x - τ • e ∉ Metric.ball x ρ := by
  have hn : ‖τ • e‖ = τ := by rw [norm_smul, Real.norm_of_nonneg (hρ.le.trans hρτ), he, mul_one]
  exact ⟨by simpa [Metric.mem_ball, dist_eq_norm, hn] using not_lt_of_ge hρτ,
    by simpa [Metric.mem_ball, dist_eq_norm, norm_neg, hn] using not_lt_of_ge hρτ⟩

private lemma closedBall_sub_closedBall {N : ℕ} {x₀ y : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hy : y ∈ Metric.closedBall x₀ (r / 4)) :
    Metric.closedBall y (r / 8) ⊆ Metric.closedBall x₀ r := fun z hz ↦ by
  rw [Metric.mem_closedBall] at hy hz ⊢
  linarith [dist_triangle z y x₀, dist_nonneg (x := y) (y := x₀)]

private lemma hasQuadDiffAt_patchOnBall {N : ℕ} {u φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r)) :
    ∃ r₁ M₁, HasQuadDiffAt (patchOnBall u φ x₀ r) x₀ r₁ M₁ := by
  have hcont : ContDiffAt ℝ 2 φ x₀ := (hφ.contDiffWithinAt (mem_closedBall_self hr.le)).contDiffAt
    (mem_nhds_iff.2 ⟨r, hr, Metric.ball_subset_closedBall⟩)
  refine hasQuadDiffAt_of_contDiffAt (hcont.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
  exact patchOnBall_of_mem u φ hy

private lemma integral_Ioi_split {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) :
    ∫ τ in Set.Ioi (0 : ℝ), f τ =
      (∫ τ in Set.Ioo (0 : ℝ) ρ, f τ) + ∫ τ in Set.Ici ρ, f τ := by
  have hIoi_eq : Set.Ioi (0 : ℝ) = Set.Ioo 0 ρ ∪ Set.Ici ρ := by
    ext τ; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun h ↦ (lt_or_ge τ ρ).imp (fun h' ↦ ⟨h, h'⟩) id,
      fun h ↦ h.elim And.left (lt_of_lt_of_le hρ)⟩
  rw [hIoi_eq]
  exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2)
    measurableSet_Ici (hf.mono_set Set.Ioo_subset_Ioi_self)
    (hf.mono_set (Set.Ici_subset_Ioi.mpr hρ))

private lemma exists_uniform_quadDiff_on_closedBall {N : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r)) :
    ∃ M ≥ 0, ∀ y ∈ Metric.closedBall x₀ (r / 4), ∀ h : EuclideanSpace ℝ (Fin N),
      ‖h‖ < r / 8 → |φ (y + h) + φ (y - h) - 2 * φ y| ≤ M * ‖h‖ ^ 2 := by
  have hcb2 : Metric.closedBall x₀ (r / 2) ⊆ Metric.ball x₀ r :=
    Metric.closedBall_subset_ball (by linarith)
  have hφ_c2 : ∀ z ∈ Metric.ball x₀ r, ContDiffAt ℝ 2 φ z := fun z hz ↦
    ((hφ.mono Metric.ball_subset_closedBall) z hz).contDiffAt (isOpen_ball.mem_nhds hz)
  have hfd_c1 : ∀ z ∈ Metric.ball x₀ r, ContDiffAt ℝ 1 (fderiv ℝ φ) z :=
    fun z hz ↦ (hφ_c2 z hz).fderiv_right_succ
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ (r / 2)).exists_bound_of_continuousOn
    (fun z hz ↦ (((hfd_c1 z (hcb2 hz)).fderiv_right (m := 0) (by norm_num)).continuousAt.norm
      ).continuousWithinAt)
  set M := max M₀ 0
  have hM_bd : ∀ z ∈ Metric.closedBall x₀ (r / 2), ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M := fun z hz ↦
    (by simpa using hM₀ z hz : ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₀).trans (le_max_left _ _)
  refine ⟨2 * M, by positivity, fun y hy h hh ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ φ (y + t • h) + φ (y - t • h) - 2 * φ y
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ φ (y + t • h) - fderiv ℝ φ (y - t • h)) h
  have hy_norm : dist y x₀ ≤ r / 4 := Metric.mem_closedBall.mp hy
  have hball_pt : ∀ t ∈ Icc (0 : ℝ) 1,
      y + t • h ∈ Metric.closedBall x₀ (r / 2) ∧ y - t • h ∈ Metric.closedBall x₀ (r / 2) := by
    intro t ht
    have hth : ‖t • h‖ ≤ r / 8 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh.le
    refine ⟨?_, ?_⟩ <;> rw [Metric.mem_closedBall] <;>
      linarith [dist_triangle (y + t • h) y x₀, dist_triangle (y - t • h) y x₀,
        (by simpa [dist_eq_norm] using hth : dist (y + t • h) y ≤ r / 8),
        (by simpa [dist_eq_norm, norm_neg] using hth : dist (y - t • h) y ≤ r / 8)]
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hp := hball_pt t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ y + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add y
    have h2 : HasDerivAt (fun s : ℝ ↦ y - s • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub y
    have hφ1 := ((hφ_c2 _ (hcb2 hp.1)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t h1
    have hφ2 := ((hφ_c2 _ (hcb2 hp.2)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t h2
    simpa [g, g', Function.comp_def, sub_eq_add_neg] using (hφ1.add hφ2).sub_const (2 * φ y)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M * ‖h‖ ^ 2 := fun t ht ↦ by
    have hp := hball_pt t ht
    have hmv := (convex_closedBall x₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hfd_c1 z (hcb2 hz)).differentiableAt one_ne_zero) hM_bd hp.2 hp.1
    have hdist : ‖(y + t • h) - (y - t • h)‖ ≤ 2 * ‖h‖ := by
      rw [show (y + t • h) - (y - t • h) = (2 * t) • h from by module, norm_smul,
        Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    calc ‖g' t‖ ≤ ‖fderiv ℝ φ (y + t • h) - fderiv ℝ φ (y - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (M * ‖(y + t • h) - (y - t • h)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (M * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = 2 * M * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [show g 1 = φ (y + h) + φ (y - h) - 2 * φ y from by simp [g],
    show g 0 = 0 from by simp [g]; ring, sub_zero, Real.norm_eq_abs] at hmvt
  simpa using hmvt

private lemma fatou_setIntegral_Ici {ρ : ℝ} {f : ℕ → ℝ → ℝ} {f₀ g : ℝ → ℝ}
    (hf_int : ∀ j, IntegrableOn (f j) (Set.Ici ρ))
    (hf₀_int : IntegrableOn f₀ (Set.Ici ρ)) (hg_int : IntegrableOn g (Set.Ici ρ))
    (h_ge : ∀ j, ∀ τ ∈ Set.Ici ρ, 0 ≤ f j τ + g τ)
    (h₀_ge : ∀ τ ∈ Set.Ici ρ, 0 ≤ f₀ τ + g τ)
    (h_pt : ∀ τ ∈ Set.Ici ρ, ∀ ε > 0, ∀ᶠ j in atTop, f₀ τ - ε ≤ f j τ) :
    ∀ η > 0, ∀ᶠ j in atTop, (∫ τ in Set.Ici ρ, f₀ τ) - η ≤ ∫ τ in Set.Ici ρ, f j τ := by
  intro η hη
  let μ : Measure ℝ := volume.restrict (Set.Ici ρ)
  let H : ℕ → ℝ → ℝ := fun j τ ↦ f j τ + g τ
  let H₀ : ℝ → ℝ := fun τ ↦ f₀ τ + g τ
  have hH_int : ∀ j, Integrable (H j) μ := fun j ↦ (hf_int j).add hg_int
  have hH₀_int : Integrable H₀ μ := hf₀_int.add hg_int
  have hH_nn : ∀ j, 0 ≤ᵐ[μ] H j := fun j ↦ ae_restrict_of_forall_mem measurableSet_Ici (h_ge j)
  have h_liminf_ae : ∀ᵐ τ ∂μ,
      ENNReal.ofReal (H₀ τ) ≤ Filter.liminf (fun j ↦ ENNReal.ofReal (H j τ)) atTop := by
    refine ae_restrict_of_forall_mem measurableSet_Ici fun τ hτ ↦
      le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h_pt τ hτ (H₀ τ - c.toReal)
      (sub_pos.mpr (ENNReal.toReal_lt_of_lt_ofReal hc))] with j hj
    have hj' : c.toReal ≤ H j τ := by dsimp only [H, H₀] at *; linarith
    exact (ENNReal.le_ofReal_iff_toReal_le hc.ne_top (h_ge j τ hτ)).mpr hj'
  have h_fatou : ENNReal.ofReal (∫ τ, H₀ τ ∂μ) ≤
      Filter.liminf (fun j ↦ ENNReal.ofReal (∫ τ, H j τ ∂μ)) atTop := by
    rw [ofReal_integral_eq_lintegral_ofReal hH₀_int
      (ae_restrict_of_forall_mem measurableSet_Ici h₀_ge),
      show (fun j ↦ ENNReal.ofReal (∫ τ, H j τ ∂μ)) =
        fun j ↦ ∫⁻ τ, ENNReal.ofReal (H j τ) ∂μ from
        funext fun j ↦ ofReal_integral_eq_lintegral_ofReal (hH_int j) (hH_nn j)]
    exact (lintegral_mono_ae h_liminf_ae).trans
      (lintegral_liminf_le' fun j ↦ (hH_int j).1.aemeasurable.ennreal_ofReal)
  have h_ev : ∀ᶠ j in atTop, (∫ τ, H₀ τ ∂μ) - η ≤ ∫ τ, H j τ ∂μ := by
    rcases le_or_gt (∫ τ, H₀ τ ∂μ) η with hle | hgt
    · exact Eventually.of_forall fun j ↦ by linarith [integral_nonneg_of_ae (hH_nn j)]
    · filter_upwards [eventually_lt_of_lt_liminf
        (((ENNReal.ofReal_lt_ofReal_iff (lt_trans hη hgt)).mpr (sub_lt_self _ hη)).trans_le
          h_fatou)] with j hj
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr hgt.le)).mp hj).le
  filter_upwards [h_ev] with j hj
  linarith [integral_add hf₀_int hg_int, integral_add (hf_int j) hg_int]

end StabilityHelpers

/-! ### Directional Fatou-DCT limit and perturbed stability -/

section StabilityProof

private lemma dirFracOp_eventually_ge_of_tendsto {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hvS : MemGrowthSpace s v) (hvLSC : LowerSemicontinuous v)
    {C : ℝ} (hv_bdd_below : ∀ x, -C ≤ v x)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ halfSpacePos N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r))
    (hφ0 : φ x₀ = v x₀) (hφle : ∀ x ∈ Metric.ball x₀ r, φ x ≤ v x)
    {vSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} (hvSeqS : ∀ j, MemGrowthSpace s (vSeq j))
    (hvSeq_ge : ∀ j x, v x ≤ vSeq j x)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin N)} (hxSeq_in : ∀ j, xSeq j ∈ Metric.closedBall x₀ (r / 4))
    (hxSeq_lim : Tendsto xSeq atTop (𝓝 x₀))
    (hvSeq_xn_lim : Tendsto (fun j ↦ vSeq j (xSeq j)) atTop (𝓝 (v x₀)))
    {eSeq : ℕ → EuclideanSpace ℝ (Fin N)} (heSeq_norm : ∀ j, ‖eSeq j‖ = 1)
    {e₀ : EuclideanSpace ℝ (Fin N)} (he₀_norm : ‖e₀‖ = 1)
    (heSeq_lim : Tendsto eSeq atTop (𝓝 e₀)) :
    let ρ : ℝ := r / 8
    let ψ₀ := patchOnBall v φ x₀ r
    let ψj := fun j ↦ patchOnBall (vSeq j) (fun x ↦ φ x + (vSeq j (xSeq j) - φ (xSeq j)))
      (xSeq j) ρ
    ∀ η > 0, ∀ᶠ j in atTop,
      dirFracOp s e₀ ψ₀ x₀ - η ≤ dirFracOp s (eSeq j) (ψj j) (xSeq j) := by
  intro ρ ψ₀ ψj η hη
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt_r : ρ < r := by dsimp only [ρ]; linarith
  have hcb4_sub : Metric.closedBall x₀ (r / 4) ⊆ Metric.ball x₀ r :=
    Metric.closedBall_subset_ball (by linarith)
  have hφ_c2 : ∀ z ∈ Metric.ball x₀ r, ContDiffAt ℝ 2 φ z := fun z hz ↦
    ((hφ.mono Metric.ball_subset_closedBall) z hz).contDiffAt (isOpen_ball.mem_nhds hz)
  let F₀ : ℝ → ℝ := secondDiffIntegrand s e₀ ψ₀ x₀
  let Fj : ℕ → ℝ → ℝ := fun j ↦ secondDiffIntegrand s (eSeq j) (ψj j) (xSeq j)
  have hi₀ : IntegrableOn F₀ (Set.Ioi 0) := by
    obtain ⟨r₀, M₀, hqψ₀⟩ := hasQuadDiffAt_patchOnBall (u := v) hr hφ
    exact integrableOn_secondDiffIntegrand hs₀ hs₁ (hvS.patchOnBall hr hφ.continuousOn)
      (hball (mem_ball_self hr)) hqψ₀ he₀_norm
  have hij : ∀ j, IntegrableOn (Fj j) (Set.Ioi 0) := fun j ↦ by
    have hqψj : ∃ rj Mj, HasQuadDiffAt (ψj j) (xSeq j) rj Mj := by
      have hφ_at : ContDiffAt ℝ 2 (fun x ↦ φ x + (vSeq j (xSeq j) - φ (xSeq j))) (xSeq j) :=
        (hφ_c2 (xSeq j) (hcb4_sub (hxSeq_in j))).add contDiffAt_const
      refine hasQuadDiffAt_of_contDiffAt (hφ_at.congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with y hy
      exact patchOnBall_of_mem (vSeq j) _ hy
    obtain ⟨rj, Mj, hqj⟩ := hqψj
    exact integrableOn_secondDiffIntegrand hs₀ hs₁ ((hvSeqS j).patchOnBall hρ
        ((hφ.continuousOn.mono (closedBall_sub_closedBall (hxSeq_in j))).add continuousOn_const))
      (hball (hcb4_sub (hxSeq_in j))) hqj (heSeq_norm j)
  have h_inner_eq : ∀ j,
      Set.EqOn (Fj j) (secondDiffIntegrand s (eSeq j) φ (xSeq j)) (Set.Ioo 0 ρ) :=
    fun j τ hτ ↦ by
      obtain ⟨hp, hm⟩ := add_smul_mem_ball (x := xSeq j) (he := heSeq_norm j) hτ.1.le hτ.2
      dsimp only [Fj, ψj]; simp only [secondDiffIntegrand_def]
      rw [patchOnBall_of_mem (vSeq j) _ hp, patchOnBall_of_mem (vSeq j) _ hm,
        patchOnBall_of_mem (vSeq j) _ (mem_ball_self hρ)]; ring_nf
  have h₀_inner_eq : Set.EqOn F₀ (secondDiffIntegrand s e₀ φ x₀) (Set.Ioo 0 ρ) := fun τ hτ ↦ by
    obtain ⟨hp, hm⟩ := add_smul_mem_ball (x := x₀) (he := he₀_norm) hτ.1.le (hτ.2.trans hρ_lt_r)
    dsimp only [F₀, ψ₀]; simp only [secondDiffIntegrand_def]
    rw [patchOnBall_of_mem v φ hp, patchOnBall_of_mem v φ hm,
      patchOnBall_of_mem v φ (mem_ball_self hr)]
  obtain ⟨M_unif, _, hM_unif⟩ := exists_uniform_quadDiff_on_closedBall hr hφ
  have h_inner_tendsto : Tendsto (fun j ↦ ∫ τ in Set.Ioo (0 : ℝ) ρ, Fj j τ)
      atTop (𝓝 (∫ τ in Set.Ioo (0 : ℝ) ρ, F₀ τ)) := by
    simp_rw [setIntegral_congr_fun measurableSet_Ioo (h_inner_eq _),
      setIntegral_congr_fun measurableSet_Ioo h₀_inner_eq]
    refine tendsto_integral_of_dominated_convergence (fun τ ↦ M_unif * τ ^ (1 - 2 * s))
      (fun j ↦ ((hij j).mono_set Set.Ioo_subset_Ioi_self).aestronglyMeasurable.congr
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (h_inner_eq j))))
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ρ)
        (by linarith)).1.mono_set Ioo_subset_Ioc_self).const_mul M_unif)
      (fun j ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ ?_)
    · have hqd := hM_unif (xSeq j) (hxSeq_in j) (τ • eSeq j)
        (by rw [norm_smul, Real.norm_of_nonneg hτ.1.le, heSeq_norm j, mul_one]; exact hτ.2)
      rw [norm_smul, Real.norm_of_nonneg hτ.1.le, heSeq_norm j, mul_one] at hqd
      rw [Real.norm_eq_abs, secondDiffIntegrand_def, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hτ.1 _)]
      calc |φ (xSeq j + τ • eSeq j) + φ (xSeq j - τ • eSeq j) - 2 * φ (xSeq j)| / τ ^ (1 + 2 * s)
          ≤ (M_unif * τ ^ 2) / τ ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right hqd (Real.rpow_nonneg hτ.1.le _)
        _ = M_unif * τ ^ (1 - 2 * s) := by
            rw [mul_div_assoc, ← Real.rpow_natCast τ 2, ← Real.rpow_sub hτ.1]; congr 2; ring
    · obtain ⟨hp_mem, hm_mem⟩ :=
        add_smul_mem_ball (x := x₀) (he := he₀_norm) hτ.1.le (hτ.2.trans hρ_lt_r)
      simp only [secondDiffIntegrand_def]
      exact ((((hφ_c2 _ hp_mem).continuousAt.tendsto.comp
          (hxSeq_lim.add (tendsto_const_nhds.smul heSeq_lim))).add
        ((hφ_c2 _ hm_mem).continuousAt.tendsto.comp
          (hxSeq_lim.sub (tendsto_const_nhds.smul heSeq_lim)))).sub
        (tendsto_const_nhds.mul
          ((hφ_c2 x₀ (mem_ball_self hr)).continuousAt.tendsto.comp hxSeq_lim))).div_const _
  obtain ⟨M_φ0, hM_φ0⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hφ.continuousOn
  set M_low : ℝ := max (max C 0) |M_φ0|
  have hv_low : ∀ y, -M_low ≤ v y := fun y ↦
    by linarith [(le_max_left C 0).trans (le_max_left _ |M_φ0|), hv_bdd_below y]
  have hψ₀_low : ∀ y, -M_low ≤ ψ₀ y := fun y ↦ by
    dsimp only [ψ₀]; by_cases hy : y ∈ Metric.ball x₀ r
    · rw [patchOnBall_of_mem v φ hy]
      have hbd : |φ y| ≤ |M_φ0| :=
        (hM_φ0 y (Metric.ball_subset_closedBall hy)).trans (le_abs_self M_φ0)
      linarith [neg_abs_le (φ y), (le_max_right (max C 0) |M_φ0| : |M_φ0| ≤ M_low)]
    · rw [patchOnBall_of_notMem v φ hy]; exact hv_low y
  have hψ₀_le_v : ∀ y, ψ₀ y ≤ v y := fun y ↦ by
    dsimp only [ψ₀]; by_cases hy : y ∈ Metric.ball x₀ r
    · rw [patchOnBall_of_mem v φ hy]; exact hφle y hy
    · rw [patchOnBall_of_notMem v φ hy]
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (by
    filter_upwards [hvSeq_xn_lim.eventually (Metric.ball_mem_nhds (v x₀) zero_lt_one)] with j hj
    rw [Real.dist_eq] at hj
    linarith [abs_sub_abs_le_abs_sub (vSeq j (xSeq j)) (v x₀)] :
    ∀ᶠ j in atTop, |vSeq j (xSeq j)| ≤ |v x₀| + 1)
  set B_low : ℝ := 2 * M_low + 2 * (|v x₀| + 1)
  let g_tail : ℝ → ℝ := fun τ ↦ B_low * τ ^ (-(1 + 2 * s))
  have hψj_x : ∀ j, ψj j (xSeq j) = vSeq j (xSeq j) := fun j ↦ by
    dsimp only [ψj]; rw [patchOnBall_of_mem (vSeq j) _ (mem_ball_self hρ)]; ring
  have hψ₀_x₀ : ψ₀ x₀ = v x₀ := by
    dsimp only [ψ₀]; rw [patchOnBall_of_mem v φ (mem_ball_self hr), hφ0]
  have h_outer_ge : ∀ j, ∀ τ ∈ Set.Ici ρ, 0 ≤ Fj (j + J₀) τ + g_tail τ :=
    fun j τ (hτ : ρ ≤ τ) ↦ by
      have hτ_pos : 0 < τ := lt_of_lt_of_le hρ hτ
      obtain ⟨hp_nmem, hm_nmem⟩ :=
        add_smul_notMem_ball (x := xSeq (j + J₀)) (he := heSeq_norm (j + J₀)) hτ hρ
      have hp_ge : -M_low ≤ ψj (j + J₀) (xSeq (j + J₀) + τ • eSeq (j + J₀)) := by
        dsimp only [ψj]; rw [patchOnBall_of_notMem (vSeq (j + J₀)) _ hp_nmem]
        exact (hv_low _).trans (hvSeq_ge (j + J₀) _)
      have hm_ge : -M_low ≤ ψj (j + J₀) (xSeq (j + J₀) - τ • eSeq (j + J₀)) := by
        dsimp only [ψj]; rw [patchOnBall_of_notMem (vSeq (j + J₀)) _ hm_nmem]
        exact (hv_low _).trans (hvSeq_ge (j + J₀) _)
      have hx_bd : ψj (j + J₀) (xSeq (j + J₀)) ≤ |v x₀| + 1 := by
        rw [hψj_x]; exact (le_abs_self _).trans (hJ₀ (j + J₀) (Nat.le_add_left J₀ j))
      dsimp only [Fj, g_tail]; rw [secondDiffIntegrand_def, Real.rpow_neg hτ_pos.le,
        ← div_eq_mul_inv, ← add_div]
      exact div_nonneg (by linarith) (Real.rpow_pos_of_pos hτ_pos _).le
  have h₀_outer_ge : ∀ τ ∈ Set.Ici ρ, 0 ≤ F₀ τ + g_tail τ := fun τ (hτ : ρ ≤ τ) ↦ by
    have hτ_pos : 0 < τ := lt_of_lt_of_le hρ hτ
    dsimp only [F₀, g_tail]; rw [secondDiffIntegrand_def, Real.rpow_neg hτ_pos.le,
      ← div_eq_mul_inv, ← add_div]
    refine div_nonneg ?_ (Real.rpow_pos_of_pos hτ_pos _).le
    linarith [hψ₀_low (x₀ + τ • e₀), hψ₀_low (x₀ - τ • e₀), hψ₀_x₀, le_abs_self (v x₀)]
  have h_outer_pt : ∀ τ ∈ Set.Ici ρ, ∀ ε > 0, ∀ᶠ j in atTop, F₀ τ - ε ≤ Fj (j + J₀) τ := by
    intro τ (hτ : ρ ≤ τ) ε hε
    have hτ_pos : 0 < τ := lt_of_lt_of_le hρ hτ
    have hτp_pos : 0 < τ ^ (1 + 2 * s) := Real.rpow_pos_of_pos hτ_pos _
    set δ' : ℝ := ε * τ ^ (1 + 2 * s) / 4; have hδ' : 0 < δ' := by positivity
    have hx_sub := hxSeq_lim.comp (tendsto_add_atTop_nat J₀)
    have he_sub := heSeq_lim.comp (tendsto_add_atTop_nat J₀)
    have hx_ev : ∀ᶠ j in atTop, vSeq (j + J₀) (xSeq (j + J₀)) < ψ₀ x₀ + δ' := by
      rw [hψ₀_x₀]; exact (hvSeq_xn_lim.comp (tendsto_add_atTop_nat J₀)).eventually
        (Iio_mem_nhds (lt_add_of_pos_right _ hδ'))
    filter_upwards [(hx_sub.add (tendsto_const_nhds.smul he_sub)).eventually
        (hvLSC (x₀ + τ • e₀) (ψ₀ (x₀ + τ • e₀) - δ') (by linarith [hψ₀_le_v (x₀ + τ • e₀)])),
      (hx_sub.sub (tendsto_const_nhds.smul he_sub)).eventually
        (hvLSC (x₀ - τ • e₀) (ψ₀ (x₀ - τ • e₀) - δ') (by linarith [hψ₀_le_v (x₀ - τ • e₀)])),
      hx_ev] with j hjp hjm hjx
    obtain ⟨hp_nmem, hm_nmem⟩ :=
      add_smul_notMem_ball (x := xSeq (j + J₀)) (he := heSeq_norm (j + J₀)) hτ hρ
    have hp_le : ψ₀ (x₀ + τ • e₀) - δ' < ψj (j + J₀) (xSeq (j + J₀) + τ • eSeq (j + J₀)) := by
      dsimp only [ψj]; rw [patchOnBall_of_notMem (vSeq (j + J₀)) _ hp_nmem]
      exact lt_of_lt_of_le hjp (hvSeq_ge (j + J₀) _)
    have hm_le : ψ₀ (x₀ - τ • e₀) - δ' < ψj (j + J₀) (xSeq (j + J₀) - τ • eSeq (j + J₀)) := by
      dsimp only [ψj]; rw [patchOnBall_of_notMem (vSeq (j + J₀)) _ hm_nmem]
      exact lt_of_lt_of_le hjm (hvSeq_ge (j + J₀) _)
    rw [← hψj_x (j + J₀)] at hjx; dsimp only [F₀, Fj]
    rw [secondDiffIntegrand_def, secondDiffIntegrand_def]
    have hdiv := div_le_div_of_nonneg_right (by linarith :
      (ψ₀ (x₀ + τ • e₀) + ψ₀ (x₀ - τ • e₀) - 2 * ψ₀ x₀) - 4 * δ' ≤
        ψj (j + J₀) (xSeq (j + J₀) + τ • eSeq (j + J₀)) +
        ψj (j + J₀) (xSeq (j + J₀) - τ • eSeq (j + J₀)) -
        2 * ψj (j + J₀) (xSeq (j + J₀))) hτp_pos.le
    rwa [sub_div, show 4 * δ' / τ ^ (1 + 2 * s) = ε by dsimp only [δ']; field_simp [hτp_pos.ne']]
      at hdiv
  have hf_pos := fracConst_pos hs₀ hs₁
  set η' : ℝ := η / (2 * fracConst s); have hη' : 0 < η' := by positivity
  have h_outer_ev : ∀ᶠ j in atTop,
      (∫ τ in Set.Ici ρ, F₀ τ) - η' ≤ ∫ τ in Set.Ici ρ, Fj j τ := by
    have hg_tail_int : IntegrableOn g_tail (Set.Ici ρ) :=
      ((integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (by linarith) hρ).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul B_low
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (fatou_setIntegral_Ici
      (fun j ↦ (hij (j + J₀)).mono_set (Set.Ici_subset_Ioi.mpr hρ))
      (hi₀.mono_set (Set.Ici_subset_Ioi.mpr hρ)) hg_tail_int h_outer_ge h₀_outer_ge h_outer_pt
      η' hη')
    refine eventually_atTop.mpr ⟨J₀ + J₁, fun j hj ↦ ?_⟩
    have hsub := hJ₁ (j - J₀) (Nat.le_sub_of_add_le' hj)
    rwa [Nat.sub_add_cancel (le_trans (Nat.le_add_right J₀ J₁) hj)] at hsub
  filter_upwards [h_inner_tendsto.eventually (Ioi_mem_nhds (sub_lt_self _ hη')) |>.mono
      fun _ h ↦ h.le, h_outer_ev] with j hj1 hj2
  have hsplit₀ := integral_Ioi_split hρ hi₀
  have hsplit_j := integral_Ioi_split hρ (hij j)
  dsimp only [F₀, Fj] at hj1 hj2 hsplit₀ hsplit_j
  rw [dirFracOp_def, dirFracOp_def, hsplit₀, hsplit_j]
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (∫ τ in Set.Ioo (0 : ℝ) ρ, secondDiffIntegrand s e₀ ψ₀ x₀ τ) +
      (∫ τ in Set.Ici ρ, secondDiffIntegrand s e₀ ψ₀ x₀ τ) - 2 * η' ≤
    (∫ τ in Set.Ioo (0 : ℝ) ρ, secondDiffIntegrand s (eSeq j) (ψj j) (xSeq j) τ) +
      ∫ τ in Set.Ici ρ, secondDiffIntegrand s (eSeq j) (ψj j) (xSeq j) τ) hf_pos.le
  have h2η : fracConst s * (2 * η') = η := by dsimp only [η']; field_simp [hf_pos.ne']
  linarith

private lemma stability_perturbed {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hq : 0 < q)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hvS : MemGrowthSpace s v) (hvLSC : LowerSemicontinuous v)
    {C : ℝ} (hv_bdd_below : ∀ x, -C ≤ v x)
    (vSeq gSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hvSeq_vis : ∀ n, IsViscositySupersol op s (halfSpacePos N)
      (fun x y ↦ y ^ q - gSeq n x) (vSeq n))
    (hvSeq_lsc : ∀ n, LowerSemicontinuous (vSeq n))
    (hvSeq_ge : ∀ n x, v x ≤ vSeq n x)
    (hvSeq_lim : ∀ x, Tendsto (fun n ↦ vSeq n x) atTop (𝓝 (v x)))
    (hg_lim : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
      ∀ η > 0, ∃ N₀, ∀ n ≥ N₀, ∀ x ∈ K, |gSeq n x| < η)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ r ⊆ halfSpacePos N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r))
    (hφ0 : φ x₀ = v x₀) (hφle : ∀ x ∈ Metric.ball x₀ r, φ x ≤ v x)
    {δ : ℝ} (hδ : 0 < δ) :
    let φ_δ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ x - δ * ‖x - x₀‖ ^ 2
    truncFracOp op s (patchOnBall v φ_δ x₀ r) x₀ + (v x₀) ^ q ≤ 0 := by
  intro φ_δ
  have hφ_δ_cd : ContDiffOn ℝ 2 φ_δ (Metric.closedBall x₀ r) :=
    hφ.sub (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).const_smul δ).contDiffOn
  have hφ_δ_0 : φ_δ x₀ = v x₀ := by simp [φ_δ, hφ0]
  have hφ_δ_le : ∀ x ∈ Metric.ball x₀ r, φ_δ x ≤ v x := fun x hx ↦ by
    have hnn : 0 ≤ δ * ‖x - x₀‖ ^ 2 := by positivity
    dsimp only [φ_δ]; linarith [hφle x hx]
  have hcb4_sub : Metric.closedBall x₀ (r / 4) ⊆ Metric.ball x₀ r :=
    Metric.closedBall_subset_ball (by linarith)
  have hmin_exists : ∀ n, ∃ x ∈ Metric.closedBall x₀ (r / 4),
      IsMinOn (fun y ↦ vSeq n y - φ_δ y) (Metric.closedBall x₀ (r / 4)) x := fun n ↦ by
    have hφ_cont : ContinuousOn (fun y ↦ -φ_δ y) (Metric.closedBall x₀ (r / 4)) :=
      (hφ_δ_cd.continuousOn.mono (hcb4_sub.trans Metric.ball_subset_closedBall)).neg
    exact (by simpa [sub_eq_add_neg] using
      ((hvSeq_lsc n).lowerSemicontinuousOn _).add hφ_cont.lowerSemicontinuousOn :
      LowerSemicontinuousOn (fun y ↦ vSeq n y - φ_δ y) (Metric.closedBall x₀ (r / 4))
    ).exists_isMinOn ⟨x₀, mem_closedBall_self (by positivity)⟩ (isCompact_closedBall x₀ (r / 4))
  choose xSeq hxSeq_in hxSeq_min using hmin_exists
  have hxSeq_lim : Tendsto xSeq atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (by
      simpa using ((hvSeq_lim x₀).sub (tendsto_const_nhds (x := v x₀))).div_const δ :
      Tendsto (fun n ↦ (vSeq n x₀ - v x₀) / δ) atTop (𝓝 0)) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have h1 : vSeq n (xSeq n) - φ_δ (xSeq n) ≤ vSeq n x₀ - φ_δ x₀ :=
      hxSeq_min n (mem_closedBall_self (by positivity))
    have h2 : φ (xSeq n) ≤ vSeq n (xSeq n) :=
      (hφle (xSeq n) (hcb4_sub (hxSeq_in n))).trans (hvSeq_ge n (xSeq n))
    dsimp only [φ_δ] at h1
    rw [hφ0, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h1
    have hbd1 := div_le_div_of_nonneg_right
      (by linarith : δ * ‖xSeq n - x₀‖ ^ 2 ≤ vSeq n x₀ - v x₀) hδ.le
    rw [mul_div_cancel_left₀ _ hδ.ne'] at hbd1
    have hbd2 := hN₀ n hn; rw [Real.dist_eq, sub_zero] at hbd2; rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (hbd1.trans_lt (lt_of_le_of_lt (le_abs_self _) hbd2))
  have hvSeq_xn_lim : Tendsto (fun n ↦ vSeq n (xSeq n)) atTop (𝓝 (v x₀)) := by
    have hφ_δ_lim : Tendsto (fun n ↦ φ_δ (xSeq n)) atTop (𝓝 (v x₀)) := by
      change Tendsto (φ_δ ∘ xSeq) atTop (𝓝 (v x₀))
      rw [← hφ_δ_0]
      exact ((hφ_δ_cd.mono Metric.ball_subset_closedBall).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hr))).tendsto.comp hxSeq_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hφ_δ_lim (by
        simpa using hφ_δ_lim.add ((hvSeq_lim x₀).sub (tendsto_const_nhds (x := v x₀))))
      (fun n ↦ (hφ_δ_le (xSeq n) (hcb4_sub (hxSeq_in n))).trans (hvSeq_ge n (xSeq n)))
      fun n ↦ by
        have h1 : vSeq n (xSeq n) - φ_δ (xSeq n) ≤ vSeq n x₀ - φ_δ x₀ :=
          hxSeq_min n (mem_closedBall_self (by positivity))
        linarith [hφ_δ_0]
  let ρ : ℝ := r / 8; have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  let ψ₀ := patchOnBall v φ_δ x₀ r
  let φt : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n x ↦ φ_δ x + (vSeq n (xSeq n) - φ_δ (xSeq n))
  let ψn : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n ↦ patchOnBall (vSeq n) (φt n) (xSeq n) ρ
  have hvSeqS : ∀ n, MemGrowthSpace s (vSeq n) := fun n ↦
    ((isViscositySupersol_iff op s (halfSpacePos N) _ (vSeq n)).mp (hvSeq_vis n)).1
  have hφt_cd : ∀ n, ContDiffOn ℝ 2 (φt n) (Metric.closedBall (xSeq n) ρ) := fun n ↦
    (hφ_δ_cd.mono (closedBall_sub_closedBall (hxSeq_in n))).add contDiffOn_const
  have h_ev_vis : ∀ᶠ n in atTop,
      truncFracOp op s (ψn n) (xSeq n) + (vSeq n (xSeq n)) ^ q ≤ gSeq n (xSeq n) := by
    filter_upwards [hxSeq_lim.eventually (Metric.ball_mem_nhds x₀ hρ)] with n hxn_small
    have hballn : Metric.ball (xSeq n) ρ ⊆ halfSpacePos N := fun y hy ↦ by
      apply hball; rw [Metric.mem_ball] at hy ⊢; dsimp only [ρ] at hy
      linarith [dist_triangle y (xSeq n) x₀, Metric.mem_closedBall.mp (hxSeq_in n)]
    have hφt_le : ∀ y ∈ Metric.ball (xSeq n) ρ, φt n y ≤ vSeq n y := fun y hy ↦ by
      have hy_cb4 : y ∈ Metric.closedBall x₀ (r / 4) := by
        rw [Metric.mem_ball] at hy; rw [Metric.mem_closedBall]; dsimp only [ρ] at *
        linarith [dist_triangle y (xSeq n) x₀]
      have hmin : vSeq n (xSeq n) - φ_δ (xSeq n) ≤ vSeq n y - φ_δ y := hxSeq_min n hy_cb4
      dsimp only [φt]; linarith
    have hvis := ((isViscositySupersol_iff op s (halfSpacePos N) _ (vSeq n)).mp
      (hvSeq_vis n)).2.2 (xSeq n) (hball (hcb4_sub (hxSeq_in n))) ρ hρ hballn (φt n)
      (hφt_cd n) (by dsimp only [φt]; ring) hφt_le
    dsimp only [ψn]; linarith
  have h_ψn_props : ∀ n,
      MemGrowthSpace s (ψn n) ∧ ∃ rn Mn, HasQuadDiffAt (ψn n) (xSeq n) rn Mn := fun n ↦
    ⟨(hvSeqS n).patchOnBall hρ (hφt_cd n).continuousOn,
      hasQuadDiffAt_patchOnBall (u := vSeq n) hρ (hφt_cd n)⟩
  have h_g_lim : ∀ η > 0, ∀ᶠ n in atTop, |gSeq n (xSeq n)| < η := fun η hη ↦ by
    obtain ⟨N₀, hN₀⟩ := hg_lim (Metric.closedBall x₀ (r / 4))
      (isCompact_closedBall x₀ (r / 4)) (hcb4_sub.trans hball) η hη
    exact eventually_atTop.mpr ⟨N₀, fun n hn ↦ hN₀ n hn (xSeq n) (hxSeq_in n)⟩
  have h_pow_lim : Tendsto (fun n ↦ (vSeq n (xSeq n)) ^ q) atTop (𝓝 ((v x₀) ^ q)) :=
    (Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp hvSeq_xn_lim
  have h_frame_lim : ∀ {k : ℕ} {idx : ℕ → ℕ}, StrictMono idx →
      ∀ {ξSeq : ℕ → TauCeti.finiteOrthonormalFrame ℝ k N} {ξ₀},
        Tendsto (ξSeq ∘ idx) atTop (𝓝 ξ₀) → ∀ η > 0, ∀ᶠ j in atTop,
          frameSumOp s ξ₀ ψ₀ x₀ - η ≤
            frameSumOp s (ξSeq (idx j)) (ψn (idx j)) (xSeq (idx j)) := by
    intro k idx hidx ξSeq ξ₀ hξ_lim η hη
    set η₁ : ℝ := η / ((k : ℝ) + 1); have hη₁ : 0 < η₁ := by positivity
    have h_dir : ∀ i : Fin k, ∀ᶠ j in atTop, dirFracOp s (frameVec ξ₀ i) ψ₀ x₀ - η₁ ≤
        dirFracOp s (frameVec (ξSeq (idx j)) i) (ψn (idx j)) (xSeq (idx j)) := fun i ↦
      dirFracOp_eventually_ge_of_tendsto hs₀ hs₁ hvS hvLSC hv_bdd_below hr hball hφ_δ_cd
        hφ_δ_0 hφ_δ_le (fun j ↦ hvSeqS (idx j)) (fun j ↦ hvSeq_ge (idx j))
        (fun j ↦ hxSeq_in (idx j)) (hxSeq_lim.comp hidx.tendsto_atTop)
        (hvSeq_xn_lim.comp hidx.tendsto_atTop) (fun j ↦ norm_frameVec (ξSeq (idx j)) i)
        (norm_frameVec ξ₀ i) ((continuous_frameVec i).continuousAt.tendsto.comp hξ_lim) η₁ hη₁
    filter_upwards [Filter.eventually_all.mpr h_dir] with j hj
    rw [frameSumOp_def, frameSumOp_def]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hj i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have h_k : (k : ℝ) * η₁ ≤ η := by
      dsimp only [η₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    linarith
  cases op with
  | max k =>
    have hkN' : k ≤ N := hkN; rw [truncFracOp_max]
    suffices truncFracOpMax k s ψ₀ x₀ ≤ -(v x₀) ^ q by linarith
    refine truncFracOpMax_le hkN' fun ξ ↦ le_of_forall_pos_le_add fun η hη ↦ ?_
    set η₁ : ℝ := η / 3; have hη₁ : 0 < η₁ := by positivity
    obtain ⟨n, hn_sum, hn_vis, hn_pow, hn_g⟩ :=
      ((h_frame_lim strictMono_id (ξSeq := fun _ ↦ ξ) tendsto_const_nhds η₁ hη₁).and
        (h_ev_vis.and ((h_pow_lim.eventually (Ioi_mem_nhds (sub_lt_self ((v x₀) ^ q) hη₁))).and
          ((h_g_lim η₁ hη₁).mono fun _ h ↦ (le_abs_self _).trans_lt h)))).exists
    obtain ⟨rn, Mn, hqn⟩ := (h_ψn_props n).2
    have hmax := frameSumOp_le_truncFracOpMax hs₀ hs₁ (h_ψn_props n).1
      (hball (hcb4_sub (hxSeq_in n))) hqn ξ
    rw [truncFracOp_max] at hn_vis
    have h3 : 3 * η₁ = η := by dsimp only [η₁]; ring
    dsimp only [Function.id_def] at hn_sum; linarith
  | min k =>
    have hkN' : k ≤ N := hkN; rw [truncFracOp_min]
    have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
      ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN'⟩
    have hξ_exists : ∀ n, ∃ ξ : TauCeti.finiteOrthonormalFrame ℝ k N,
        frameSumOp s ξ (ψn n) (xSeq n) <
          truncFracOpMin k s (ψn n) (xSeq n) + 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨rn, Mn, hqn⟩ := (h_ψn_props n).2
      have hbdd := bdd_range_frameSumOp (k := k) hs₀ hs₁ (h_ψn_props n).1
        (hball (hcb4_sub (hxSeq_in n))) hqn
      obtain ⟨_, ⟨ξ, rfl⟩, hξ⟩ := (csInf_lt_iff hbdd.1 (Set.range_nonempty _)).mp
        (lt_add_of_pos_right (truncFracOpMin k s (ψn n) (xSeq n))
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨ξ, hξ⟩
    choose ξSeq hξSeq using hξ_exists
    obtain ⟨ξ₀, idx, hidx, hξ_lim⟩ := CompactSpace.tendsto_subseq ξSeq
    obtain ⟨r₀, M₀, hqψ₀⟩ := hasQuadDiffAt_patchOnBall (u := v) hr hφ_δ_cd
    have hmin_le := truncFracOpMin_le_frameSumOp hs₀ hs₁
      (hvS.patchOnBall hr hφ_δ_cd.continuousOn) (hball (mem_ball_self hr)) hqψ₀ ξ₀
    have hξ₀_le : frameSumOp s ξ₀ ψ₀ x₀ + (v x₀) ^ q ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_; rw [zero_add]
      set η₁ : ℝ := η / 4; have hη₁ : 0 < η₁ := by positivity
      have h_vis_sub : ∀ᶠ j in atTop,
          truncFracOpMin k s (ψn (idx j)) (xSeq (idx j)) + (vSeq (idx j) (xSeq (idx j))) ^ q ≤
            gSeq (idx j) (xSeq (idx j)) := by
        filter_upwards [hidx.tendsto_atTop.eventually h_ev_vis] with j hj
        rwa [truncFracOp_min] at hj
      obtain ⟨j, hj_sum, hj_vis, hj_pow, hj_g, hj_eps⟩ := ((h_frame_lim hidx hξ_lim η₁ hη₁).and
        (h_vis_sub.and (((h_pow_lim.comp hidx.tendsto_atTop).eventually
            (Ioi_mem_nhds (sub_lt_self ((v x₀) ^ q) hη₁))).and
          (((hidx.tendsto_atTop.eventually (h_g_lim η₁ hη₁)).mono fun _ h ↦
              (le_abs_self _).trans_lt h).and
            ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx.tendsto_atTop).eventually
              (Iio_mem_nhds hη₁)))))).exists
      have h4 : 4 * η₁ = η := by dsimp only [η₁]; ring
      dsimp only [Function.comp_def] at hj_pow hj_eps
      linarith [hξSeq (idx j)]
    linarith

end StabilityProof

/-! ### Main stability theorems -/

section MainTheorems

/-- **Stability Lemma (`Lemma \ref{stability}`)**: sequential stability of viscosity
supersolutions of $\mathcal{I} v + v^q \le 0$ in $\mathbb{R}^N_+$ under pointwise convergence
from above, a uniform global lower bound $v \ge -C$, and locally uniform convergence
$g_n \to 0$ on $\mathbb{R}^N_+$. -/
theorem stability {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hq : 0 < q)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hvS : MemGrowthSpace s v) (hvLSC : LowerSemicontinuous v)
    {C : ℝ} (hv_bdd_below : ∀ x, -C ≤ v x)
    (vSeq gSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hvSeq_vis : ∀ n, IsViscositySupersol op s (halfSpacePos N)
      (fun x y ↦ y ^ q - gSeq n x) (vSeq n))
    (hvSeq_lsc : ∀ n, LowerSemicontinuous (vSeq n))
    (hvSeq_ge : ∀ n x, v x ≤ vSeq n x)
    (hvSeq_lim : ∀ x, Tendsto (fun n ↦ vSeq n x) atTop (𝓝 (v x)))
    (hg_lim : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
      ∀ η > 0, ∃ N₀, ∀ n ≥ N₀, ∀ x ∈ K, |gSeq n x| < η) :
    IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) v := by
  refine (isViscositySupersol_iff op s (halfSpacePos N) _ v).mpr
    ⟨hvS, hvLSC.lowerSemicontinuousOn _, ?_⟩
  intro x₀ hx₀ r hr hball φ hφ hφ0 hφle
  let ψ := patchOnBall v φ x₀ r
  let w₀ := patchOnBall (fun _ : EuclideanSpace ℝ (Fin N) ↦ (0 : ℝ))
    (fun x ↦ ‖x - x₀‖ ^ 2) x₀ r
  have hw₀_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hw₀S : MemGrowthSpace s w₀ :=
    (MemGrowthSpaceOn.const hs₀ (halfSpacePos N) 0).patchOnBall hr hw₀_cd.continuous.continuousOn
  obtain ⟨rw, Mw, hqw₀⟩ := hasQuadDiffAt_patchOnBall (u := fun _ ↦ 0) hr hw₀_cd.contDiffOn
  obtain ⟨Bw, hBw_nn, hBw⟩ := bddBelow_range_dirFracOp hs₀ hs₁ hw₀S hx₀ hqw₀
  have hψS : MemGrowthSpace s ψ := hvS.patchOnBall hr hφ.continuousOn
  obtain ⟨rψ, Mψ, hqψ⟩ := hasQuadDiffAt_patchOnBall (u := v) hr hφ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  set Cw : ℝ := (op.rank : ℝ) * Bw; set δ : ℝ := ε / (Cw + 1)
  have hδ : 0 < δ := by positivity
  let φ_δ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ x - δ * ‖x - x₀‖ ^ 2
  let ψ_δ := patchOnBall v φ_δ x₀ r
  have hφ_δ_cd : ContDiffOn ℝ 2 φ_δ (Metric.closedBall x₀ r) :=
    hφ.sub (hw₀_cd.const_smul δ).contDiffOn
  have hψ_δS : MemGrowthSpace s ψ_δ := hvS.patchOnBall hr hφ_δ_cd.continuousOn
  obtain ⟨rδ, Mδ, hqψ_δ⟩ := hasQuadDiffAt_patchOnBall (u := v) hr hφ_δ_cd
  have hψ_eq : ψ = ψ_δ + δ • w₀ := by
    ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [ψ, ψ_δ, w₀]
    by_cases hy : y ∈ Metric.ball x₀ r
    · rw [patchOnBall_of_mem v φ hy, patchOnBall_of_mem v φ_δ hy, patchOnBall_of_mem _ _ hy]
      dsimp only [φ_δ]; ring
    · rw [patchOnBall_of_notMem v φ hy, patchOnBall_of_notMem v φ_δ hy,
        patchOnBall_of_notMem _ _ hy]; ring
  obtain ⟨rws, Mws, hqws⟩ : ∃ r' M', HasQuadDiffAt (δ • w₀) x₀ r' M' := by
    refine hasQuadDiffAt_of_contDiffAt ((hw₀_cd.const_smul δ).contDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    simp only [Pi.smul_apply, smul_eq_mul]; dsimp only [w₀]; rw [patchOnBall_of_mem _ _ hy]
  have hdir_le : ∀ {e : EuclideanSpace ℝ (Fin N)}, ‖e‖ = 1 →
      dirFracOp s e ψ x₀ ≤ dirFracOp s e ψ_δ x₀ + δ * Bw := fun {e} he ↦ by
    have hadd := dirFracOp_add hs₀ hs₁ hψ_δS (hw₀S.smul δ) hx₀ hqψ_δ hqws he
    rw [← hψ_eq] at hadd
    have hsmul : dirFracOp s e (δ • w₀) x₀ = δ * dirFracOp s e w₀ x₀ := dirFracOp_smul s e δ w₀ x₀
    nlinarith [(le_abs_self _).trans (hBw e he)]
  have hop_le : truncFracOp op s ψ x₀ ≤ truncFracOp op s ψ_δ x₀ + δ * Cw := by
    have hsum_le : ∀ {k : ℕ} (ξ : TauCeti.finiteOrthonormalFrame ℝ k N),
        frameSumOp s ξ ψ x₀ ≤ frameSumOp s ξ ψ_δ x₀ + δ * ((k : ℝ) * Bw) := fun ξ ↦ by
      simp only [frameSumOp_def]
      calc ∑ i : Fin _, dirFracOp s (frameVec ξ i) ψ x₀
          ≤ ∑ i : Fin _, (dirFracOp s (frameVec ξ i) ψ_δ x₀ + δ * Bw) :=
            Finset.sum_le_sum fun i _ ↦ hdir_le (norm_frameVec ξ i)
        _ = (∑ i : Fin _, dirFracOp s (frameVec ξ i) ψ_δ x₀) + δ * ((_ : ℝ) * Bw) := by
            simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    cases op with
    | min k =>
      have hkN' : k ≤ N := hkN; rw [truncFracOp_min, truncFracOp_min]
      have hcw : Cw = (k : ℝ) * Bw := rfl
      refine sub_le_iff_le_add.mp (le_truncFracOpMin hkN' fun ξ ↦ ?_)
      have hmin := truncFracOpMin_le_frameSumOp hs₀ hs₁ hψS hx₀ hqψ ξ
      have hs := hsum_le ξ; rw [← hcw] at hs; linarith
    | max k =>
      have hkN' : k ≤ N := hkN; rw [truncFracOp_max, truncFracOp_max]
      have hcw : Cw = (k : ℝ) * Bw := rfl
      refine truncFracOpMax_le hkN' fun ξ ↦ ?_
      have hmax := frameSumOp_le_truncFracOpMax hs₀ hs₁ hψ_δS hx₀ hqψ_δ ξ
      have hs := hsum_le ξ; rw [← hcw] at hs; linarith
  have hpert := stability_perturbed op hkN hs₀ hs₁ hq hvS hvLSC hv_bdd_below vSeq gSeq
    hvSeq_vis hvSeq_lsc hvSeq_ge hvSeq_lim hg_lim hr hball hφ hφ0 hφle hδ
  have hδCw : δ * Cw ≤ ε := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < Cw + 1)]
    nlinarith [hε]
  linarith

/-- **Stability Lemma (`Lemma \ref{stability}`, continuous $\varepsilon \to 0^+$ version)**:
deduced from `stability` along $\varepsilon_n = 1 / (n + 1)$. -/
theorem stability_eps {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hq : 0 < q)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hvS : MemGrowthSpace s v) (hvLSC : LowerSemicontinuous v)
    {C : ℝ} (hv_bdd_below : ∀ x, -C ≤ v x)
    (vEps gEps : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hvEps_vis : ∀ ε > 0, IsViscositySupersol op s (halfSpacePos N)
      (fun x y ↦ y ^ q - gEps ε x) (vEps ε))
    (hvEps_lsc : ∀ ε > 0, LowerSemicontinuous (vEps ε))
    (hvEps_gt : ∀ ε > 0, ∀ x, v x < vEps ε x)
    (hvEps_lim : ∀ x, Tendsto (fun ε ↦ vEps ε x) (𝓝[>] 0) (𝓝 (v x)))
    (hgEps_lim : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
      ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ x ∈ K, |gEps ε x| < η) :
    IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) v := by
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < εSeq n := fun n ↦ by dsimp only [εSeq]; positivity
  refine stability op hkN hs₀ hs₁ hq hvS hvLSC hv_bdd_below
    (fun n ↦ vEps (εSeq n)) (fun n ↦ gEps (εSeq n))
    (fun n ↦ hvEps_vis (εSeq n) (hε_pos n)) (fun n ↦ hvEps_lsc (εSeq n) (hε_pos n))
    (fun n x ↦ (hvEps_gt (εSeq n) (hε_pos n) x).le)
    (fun x ↦ (hvEps_lim x).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hε_pos))) ?_
  intro K hK hKsub η hη
  obtain ⟨δ, hδ, h_unif⟩ := hgEps_lim K hK hKsub η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨N₀, fun n hn x hx ↦ h_unif (εSeq n) ⟨hε_pos n, ?_⟩ x hx⟩
  dsimp only [εSeq]
  have hn' : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h_gt : 1 / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN₀ (by linarith)
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
    ((div_lt_iff₀ hδ).mp h_gt |> fun h ↦ by linarith)

/-- Sequential stability for nonnegative viscosity supersolutions on $\mathbb{R}^N_+$ extended
by zero outside $\mathbb{R}^N_+$. -/
theorem stability_zero_ext {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hq : 0 < q)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hvS : MemGrowthSpace s v)
    (hvLSC : LowerSemicontinuousOn v (halfSpacePos N))
    (hv_nonneg : ∀ x, 0 ≤ v x) (hv_out : ∀ x, x ∉ halfSpacePos N → v x = 0)
    (vSeq gSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hvSeq_vis : ∀ n, IsViscositySupersol op s (halfSpacePos N)
      (fun x y ↦ y ^ q - gSeq n x) (vSeq n))
    (hvSeq_lsc : ∀ n, LowerSemicontinuous (vSeq n))
    (hvSeq_ge : ∀ n x, v x ≤ vSeq n x)
    (hvSeq_lim : ∀ x, Tendsto (fun n ↦ vSeq n x) atTop (𝓝 (v x)))
    (hg_lim : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
      ∀ η > 0, ∃ N₀, ∀ n ≥ N₀, ∀ x ∈ K, |gSeq n x| < η) :
    IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) v :=
  stability op hkN hs₀ hs₁ hq hvS (lsc_zero_ext hvLSC hv_nonneg hv_out)
    (C := 0) (fun x ↦ by simpa only [neg_zero] using hv_nonneg x)
    vSeq gSeq hvSeq_vis hvSeq_lsc hvSeq_ge hvSeq_lim hg_lim

/-- Continuous-parameter $\varepsilon \to 0^+$ stability for nonnegative viscosity supersolutions
on $\mathbb{R}^N_+$ extended by zero outside $\mathbb{R}^N_+$. -/
theorem stability_eps_zero_ext {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hq : 0 < q)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hvS : MemGrowthSpace s v)
    (hvLSC : LowerSemicontinuousOn v (halfSpacePos N))
    (hv_nonneg : ∀ x, 0 ≤ v x) (hv_out : ∀ x, x ∉ halfSpacePos N → v x = 0)
    (vEps gEps : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hvEps_vis : ∀ ε > 0, IsViscositySupersol op s (halfSpacePos N)
      (fun x y ↦ y ^ q - gEps ε x) (vEps ε))
    (hvEps_lsc : ∀ ε > 0, LowerSemicontinuous (vEps ε))
    (hvEps_gt : ∀ ε > 0, ∀ x, v x < vEps ε x)
    (hvEps_lim : ∀ x, Tendsto (fun ε ↦ vEps ε x) (𝓝[>] 0) (𝓝 (v x)))
    (hgEps_lim : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
      ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ x ∈ K, |gEps ε x| < η) :
    IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) v :=
  stability_eps op hkN hs₀ hs₁ hq hvS (lsc_zero_ext hvLSC hv_nonneg hv_out)
    (C := 0) (fun x ↦ by simpa only [neg_zero] using hv_nonneg x)
    vEps gEps hvEps_vis hvEps_lsc hvEps_gt hvEps_lim hgEps_lim

end MainTheorems

end Papers.arxiv_2501_08657
