module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "Solution Theory of
   Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces", arXiv:2503.18656,
   https://arxiv.org/abs/2503.18656. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18656.BarronCalculus
public import Papers.arxiv_2503_18656.EllipticCompactness
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Elliptic Regularity in Spectral Barron Spaces (Lemma A.2, Corollary A.3, Theorem 3)

This module formalizes the injectivity of pointwise evaluation on spectral Barron spaces, the
classical maximum principle on `ℝᵈ` for `C²` functions vanishing at infinity, Lemma A.2
(`lmm:injective`), Corollary A.3 (`cor:bdd_inv`), and Theorem 3 (`thm:reg`), together with the
sharp explicit small-drift a priori bound, from Ye Feng and Jianfeng Lu,
*Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces*
(`arXiv:2503.18656`).

All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_18656.BarronSpace.toTemperedDistribution_eq_integral_eval` and
  `Papers.arxiv_2503_18656.BarronSpace.eval_injective`: injectivity of `BarronSpace.eval`
  for `s ≥ 0`.
* `Papers.arxiv_2503_18656.elliptic_zero_of_tendsto_cocompact`: classical maximum principle on
  `ℝᵈ` for `C²` solutions of `γv - Δv + μ · ∇v = 0` vanishing at infinity.
* `Papers.arxiv_2503_18656.lmm_injective`: Lemma A.2 (`lmm:injective`), injectivity of
  `I + 𝒯` on `𝓑ˢ(ℝᵈ)`.
* `Papers.arxiv_2503_18656.cor_bdd_inv` and
  `Papers.arxiv_2503_18656.oneAddDriftResolventEquiv`: Corollary A.3 (`cor:bdd_inv`), bounded
  invertibility of `I + 𝒯` via the Fredholm alternative.
* `Papers.arxiv_2503_18656.ellipticSolveCLM`, `ellipticSolveCLM_fixed_point`,
  `ellipticSolveCLM_pde`, `ellipticSolveCLM_unique`, `norm_ellipticSolveCLM_le`, `thm_reg`,
  `thm_reg_unique`, and `norm_ellipticSolveCLM_sharp_le`: Theorem 3 (`thm:reg`) and sharp a
  priori regularity estimates.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_18656

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal NNReal RealInnerProductSpace BigOperators SchwartzMap

/-! ### Injectivity of Pointwise Evaluation on Spectral Barron Spaces -/

namespace BarronSpace

/-- For `s ≥ 0`, pairing `u.toTemperedDistribution` with a Schwartz function `φ` equals
integration against the pointwise evaluation `u.eval`. -/
theorem toTemperedDistribution_eq_integral_eval {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : BarronSpace d s) (φ : 𝓢(Euc d, ℂ)) :
    u.toTemperedDistribution φ = ∫ x : Euc d, (u.eval x : ℂ) * φ x := by
  rw [toTemperedDistribution_apply]
  have hdom : Integrable (fun p : Euc d × Euc d ↦ ‖u.hat p.1‖ * ‖φ p.2‖)
      (volume.prod volume) :=
    (integrable_hat hs u).norm.mul_prod φ.integrable.norm
  have hmeas : AEStronglyMeasurable
      (fun p : Euc d × Euc d ↦
        u.hat p.1 * (Complex.exp (Complex.I * (⟪p.2, p.1⟫ : ℂ)) * φ p.2))
      (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : Euc d × Euc d ↦ u.hat p.1)
        (volume.prod volume) :=
      (aestronglyMeasurable_hat u).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have h2 : AEStronglyMeasurable
        (fun p : Euc d × Euc d ↦ Complex.exp (Complex.I * (⟪p.2, p.1⟫ : ℂ)))
        (volume.prod volume) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_snd.inner continuous_fst)))).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : Euc d × Euc d ↦ φ p.2) (volume.prod volume) :=
      (φ.continuous.comp continuous_snd).aestronglyMeasurable
    exact h1.mul (h2.mul h3)
  have hint : Integrable
      (fun p : Euc d × Euc d ↦
        u.hat p.1 * (Complex.exp (Complex.I * (⟪p.2, p.1⟫ : ℂ)) * φ p.2))
      (volume.prod volume) := by
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ∫ ξ : Euc d, u.hat ξ * (∫ x : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * φ x)
      = ∫ ξ : Euc d, ∫ x : Euc d,
          u.hat ξ * (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * φ x) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [integral_const_mul]
    _ = ∫ x : Euc d, ∫ ξ : Euc d,
          u.hat ξ * (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * φ x) :=
        integral_integral_swap hint
    _ = ∫ x : Euc d, (u.eval x : ℂ) * φ x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [ofReal_eval hs, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        ring

/-- Pointwise evaluation `BarronSpace.eval` is injective on `𝓑ˢ(ℝᵈ)` for every `s ≥ 0`. -/
theorem eval_injective {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (BarronSpace.eval (d := d) (s := s)) := by
  intro u v huv
  apply toTemperedDistribution_injective
  ext φ
  rw [toTemperedDistribution_eq_integral_eval hs u φ,
    toTemperedDistribution_eq_integral_eval hs v φ, huv]

end BarronSpace

/-! ### Classical Maximum Principle on `ℝᵈ` for `C²` Functions Vanishing at Infinity -/

/-- One-dimensional second-derivative test at a global maximum `0` of a `C²` function. -/
private theorem deriv2_nonpos_of_isMaxOn {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hmax : IsMaxOn g Set.univ 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hg2 : Differentiable ℝ (deriv g) := by
    have hcd2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) g := hg
    have hcd1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hcd2).2.2
    exact hcd1.differentiable (by decide)
  have h0 : deriv g 0 = 0 := (hmax.isLocalMax Filter.univ_mem).deriv_eq_zero
  have hd : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := (hg2 0).hasDerivAt
  have htend : Filter.Tendsto (slope (deriv g) 0) (𝓝[>] 0) (𝓝 (deriv (deriv g) 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < slope (deriv g) 0 t :=
    htend.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hmvt : ∃ c ∈ Set.Ioo 0 (δ / 2),
      deriv g c = (g (δ / 2) - g 0) / (δ / 2 - 0) :=
    exists_hasDerivAt_eq_slope g (deriv g) hhalf_pos
      hg1.continuous.continuousOn (fun x _ ↦ (hg1 x).hasDerivAt)
  obtain ⟨c, hc, hslope_eq⟩ := hmvt
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    linarith [hc.2]
  have hsc : 0 < slope (deriv g) 0 c := hδ_prop hc_dist hc.1
  rw [slope_def_field, h0, sub_zero, sub_zero, div_pos_iff_of_pos_right hc.1] at hsc
  rw [hslope_eq, sub_zero, div_pos_iff_of_pos_right hhalf_pos] at hsc
  have hle : g (δ / 2) ≤ g 0 := hmax (Set.mem_univ (δ / 2))
  linarith

/-- Directional second derivative along `e` is nonpositive at a global maximum of a `C²`
function on `ℝᵈ`. -/
private theorem fderiv_fderiv_nonpos_of_isMaxOn {d : ℕ} {v : Euc d → ℝ}
    (hv : ContDiff ℝ 2 v) {x₀ : Euc d} (hmax : IsMaxOn v Set.univ x₀) (e : Euc d) :
    fderiv ℝ (fderiv ℝ v) x₀ e e ≤ 0 := by
  let γ : ℝ → Euc d := fun t ↦ x₀ + t • e
  let g : ℝ → ℝ := v ∘ γ
  have hγ_cd : ContDiff ℝ 2 γ :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_cd : ContDiff ℝ 2 g := hv.comp hγ_cd
  have hg_max : IsMaxOn g Set.univ 0 := fun t _ ↦ by
    dsimp only [g, γ, Function.comp_apply]
    rw [zero_smul, add_zero]
    exact hmax (Set.mem_univ _)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ e t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • e) ((1 : ℝ) • e) t := (hasDerivAt_id t).smul_const e
    rw [one_smul] at h1
    exact h1.const_add x₀
  have hv_diff : Differentiable ℝ v := hv.differentiable (by decide)
  have hdg : deriv g = fun t ↦ fderiv ℝ v (γ t) e := by
    ext t
    exact ((hv_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
  have hfv_diff : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hcomp : HasDerivAt (fderiv ℝ v ∘ γ) (fderiv ℝ (fderiv ℝ v) x₀ e) 0 := by
    have h := (hfv_diff (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0)
    rwa [hγ0] at h
  have hdg2 : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ v) x₀ e e) 0 := by
    rw [hdg]
    exact (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt 0 hcomp
  rw [← hdg2.deriv]
  exact deriv2_nonpos_of_isMaxOn hg_cd hg_max

/-- At a global maximum of a `C²` function on `ℝᵈ`, the Laplacian is nonpositive. -/
private theorem laplacian_nonpos_of_isMaxOn {d : ℕ} {v : Euc d → ℝ}
    (hv : ContDiff ℝ 2 v) {x₀ : Euc d} (hmax : IsMaxOn v Set.univ x₀) :
    laplacian v x₀ ≤ 0 := by
  rw [laplacian_def]
  exact Finset.sum_nonpos fun i _ ↦
    fderiv_fderiv_nonpos_of_isMaxOn hv hmax (EuclideanSpace.single i 1)

/-- At a global maximum of a `C²` function on `ℝᵈ`, the Fréchet derivative vanishes. -/
private theorem fderiv_eq_zero_of_isMaxOn {d : ℕ} {v : Euc d → ℝ}
    {x₀ : Euc d} (hmax : IsMaxOn v Set.univ x₀) :
    fderiv ℝ v x₀ = 0 :=
  (hmax.isLocalMax Filter.univ_mem).fderiv_eq_zero

/-- One-sided classical maximum principle: a `C²` solution vanishing at infinity satisfies
`v ≤ 0` everywhere. -/
private theorem elliptic_nonpos_of_tendsto_cocompact {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : Euc d → Euc d) {v : Euc d → ℝ}
    (hv_cd : ContDiff ℝ 2 v)
    (hv_van : Filter.Tendsto v (Filter.cocompact (Euc d)) (𝓝 0))
    (hpde : ∀ x : Euc d, γ * v x - laplacian v x + fderiv ℝ v x (μ x) = 0)
    (x₀ : Euc d) : v x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    Filter.mem_cocompact.mp (hv_van (Metric.ball_mem_nhds 0 hpos))
  let K' : Set (Euc d) := K ∪ {x₀}
  have hK'_comp : IsCompact K' := hK_comp.union isCompact_singleton
  have hK'_ne : K'.Nonempty := ⟨x₀, Or.inr rfl⟩
  obtain ⟨xstar, _, hxstar_max⟩ :=
    hK'_comp.exists_isMaxOn hK'_ne hv_cd.continuous.continuousOn
  have hge0 : v x₀ ≤ v xstar := hxstar_max (Or.inr rfl)
  have hglobal : IsMaxOn v Set.univ xstar := by
    intro y _
    by_cases hy : y ∈ K'
    · exact hxstar_max hy
    · have hyK : y ∈ Kᶜ := fun h ↦ hy (Or.inl h)
      have hball : v y ∈ Metric.ball (0 : ℝ) (v x₀) := hK_sub hyK
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
      exact ((le_abs_self (v y)).trans_lt hball).le.trans hge0
  have hfd : fderiv ℝ v xstar = 0 := fderiv_eq_zero_of_isMaxOn hglobal
  have hlap : laplacian v xstar ≤ 0 := laplacian_nonpos_of_isMaxOn hv_cd hglobal
  have hval : 0 < γ * v xstar := mul_pos hγ (lt_of_lt_of_le hpos hge0)
  have heq := hpde xstar
  rw [hfd, zero_apply, add_zero] at heq
  linarith

/-- Linearity of `laplacian` under negation for `C²` functions. -/
private theorem laplacian_neg {d : ℕ} {v : Euc d → ℝ} (x : Euc d) :
    laplacian (fun y ↦ -v y) x = -laplacian v x := by
  rw [laplacian_def, laplacian_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfd : fderiv ℝ (fun y ↦ -v y) = fun y ↦ -(fderiv ℝ v y) := by
    ext y w
    change fderiv ℝ (-v) y w = -(fderiv ℝ v y) w
    rw [fderiv_neg]
    rfl
  rw [hfd]
  change fderiv ℝ (-(fderiv ℝ v)) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = _
  rw [fderiv_neg]
  rfl

/-- Linearity of `laplacian` under subtraction for `C²` functions. -/
private theorem laplacian_sub {d : ℕ} {u v : Euc d → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : Euc d) :
    laplacian (fun y ↦ u y - v y) x = laplacian u x - laplacian v x := by
  rw [laplacian_def, laplacian_def, laplacian_def, ← Finset.sum_sub_distrib]
  have hu_diff : Differentiable ℝ u := hu.differentiable (by decide)
  have hv_diff : Differentiable ℝ v := hv.differentiable (by decide)
  have hfu_diff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hfv_diff : Differentiable ℝ (fderiv ℝ v) :=
    (hv.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hfd : fderiv ℝ (fun y ↦ u y - v y) = fun y ↦ fderiv ℝ u y - fderiv ℝ v y := by
    ext y w
    change fderiv ℝ (u - v) y w = (fderiv ℝ u y - fderiv ℝ v y) w
    rw [fderiv_sub (hu_diff y) (hv_diff y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfd]
  change fderiv ℝ (fderiv ℝ u - fderiv ℝ v) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = _
  rw [fderiv_sub (hfu_diff x) (hfv_diff x)]
  rfl

/-- Classical maximum principle on `ℝᵈ`: any `C²` function vanishing at infinity that solves
`γ v - Δ v + μ · ∇ v = 0` everywhere with `γ > 0` vanishes identically. -/
theorem elliptic_zero_of_tendsto_cocompact {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (μ : Euc d → Euc d) {v : Euc d → ℝ}
    (hv_cd : ContDiff ℝ 2 v)
    (hv_van : Filter.Tendsto v (Filter.cocompact (Euc d)) (𝓝 0))
    (hpde : ∀ x : Euc d, γ * v x - laplacian v x + fderiv ℝ v x (μ x) = 0)
    (x : Euc d) : v x = 0 := by
  have hle : v x ≤ 0 := elliptic_nonpos_of_tendsto_cocompact hγ μ hv_cd hv_van hpde x
  have hge : -v x ≤ 0 := by
    refine elliptic_nonpos_of_tendsto_cocompact hγ μ (v := fun y ↦ -v y)
      hv_cd.neg (by simpa using hv_van.neg) (fun y ↦ ?_) x
    have hfd : fderiv ℝ (fun z ↦ -v z) y (μ y) = -fderiv ℝ v y (μ y) := by
      change fderiv ℝ (-v) y (μ y) = -fderiv ℝ v y (μ y)
      rw [fderiv_neg]
      rfl
    rw [laplacian_neg, hfd]
    linarith [hpde y]
  linarith

/-! ### Lemma A.2 (`lmm:injective`) and Corollary A.3 (`cor:bdd_inv`) -/

/-- **Lemma A.2** (`lmm:injective`): for any `s ≥ 1`, `γ > 0`, and `μ ∈ 𝓑^{s-1}(ℝᵈ)`, the
operator `I + 𝒯 : 𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑ˢ(ℝᵈ)` is injective. -/
theorem lmm_injective {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) :
    Function.Injective
      (1 + driftResolventOp hs hγ μ : BarronSpace d s →L[ℝ] BarronSpace d s) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv_eq : v = -driftResolventOp hs hγ μ v := by
    have h1 : v + driftResolventOp hs hγ μ v = 0 := hv
    exact eq_neg_of_add_eq_zero_left h1
  let vLift : BarronSpace d (s + 1) := -driftResolventLiftOp hs hγ μ v
  have hEmb : BarronSpace.embedCLM (by linarith : s ≤ s + 1) vLift = v := by
    dsimp only [vLift]
    rw [map_neg, embedCLM_driftResolventLiftOp, ← hv_eq]
  have heval_eq : vLift.eval = v.eval := by
    ext x
    rw [← BarronSpace.eval_embedCLM (by linarith : 0 ≤ s + 1) (by linarith : s ≤ s + 1) vLift x,
      hEmb]
  let w : BarronSpace d ((s - 1) + 2) :=
    BarronSpace.resolventTwoCLM (s := s - 1) γ hγ (driftOp hs μ v)
  have hvLift_neg_w : vLift.eval = fun x : Euc d ↦ -w.eval x := by
    ext x
    dsimp only [vLift, w]
    rw [BarronSpace.eval_neg (by linarith : 0 ≤ s + 1), driftResolventLiftOp_apply,
      BarronSpace.eval_embedCLM (by linarith : 0 ≤ (s - 1) + 2)]
  have hpde : ∀ x : Euc d,
      γ * vLift.eval x - laplacian vLift.eval x +
        fderiv ℝ vLift.eval x (vecEval μ x) = 0 := by
    intro x
    have hw_pde :=
      BarronSpace.resolventTwoCLM_pde (sub_nonneg.mpr hs) hγ (driftOp hs μ v) x
    have hlap : laplacian vLift.eval x = -laplacian w.eval x := by
      rw [hvLift_neg_w, laplacian_neg]
    have hval : vLift.eval x = -w.eval x := congrFun hvLift_neg_w x
    have hgrad : fderiv ℝ vLift.eval x (vecEval μ x) =
        (driftOp hs μ v).eval x := by
      let v' : BarronSpace d ((s - 1) + 1) :=
        BarronSpace.embedCLM (by linarith : (s - 1) + 1 ≤ s) v
      have hv'_eval : vLift.eval = v'.eval := by
        ext y
        rw [heval_eq]
        exact (BarronSpace.eval_embedCLM (by linarith : 0 ≤ s)
          (by linarith : (s - 1) + 1 ≤ s) v y).symm
      rw [hv'_eval, BarronSpace.fderiv_eval_apply (sub_nonneg.mpr hs) v' x
        (vecEval μ x), eval_driftOp hs μ v x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [vecEval_ofLp]
    rw [hval, hlap, hgrad]
    linarith [hw_pde]
  have hvLift_zero : ∀ x : Euc d, vLift.eval x = 0 :=
    elliptic_zero_of_tendsto_cocompact hγ (vecEval μ)
      (BarronSpace.contDiff_eval_nat 2 (by linarith : (2 : ℝ) ≤ s + 1) vLift)
      (BarronSpace.tendsto_eval_cocompact (by linarith : 0 ≤ s + 1) vLift)
      hpde
  apply BarronSpace.eval_injective (by linarith : 0 ≤ s)
  ext x
  rw [← heval_eq, hvLift_zero x, BarronSpace.eval_zero]

/-- **Corollary A.3** (`cor:bdd_inv`): for any `s ≥ 1`, `γ > 0`, and `μ ∈ 𝓑^{s-1}(ℝᵈ)`, the
operator `I + 𝒯 : 𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑ˢ(ℝᵈ)` is boundedly invertible. -/
theorem cor_bdd_inv {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) :
    (1 + driftResolventOp hs hγ μ : BarronSpace d s →L[ℝ] BarronSpace d s).IsInvertible := by
  have hcomp := lmm_compact hs hγ μ
  exact (TauCeti.isFredholm_one_add hcomp).isInvertible_of_injective_of_index_eq_zero
    (lmm_injective hs hγ μ) (ContinuousLinearMap.index_one_add_eq_zero hcomp)

/-- Continuous linear equivalence `I + 𝒯 : 𝓑ˢ(ℝᵈ) ≃L[ℝ] 𝓑ˢ(ℝᵈ)` extracted from
Corollary A.3 (`cor_bdd_inv`). -/
def oneAddDriftResolventEquiv {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) :
    BarronSpace d s ≃L[ℝ] BarronSpace d s where
  toLinearEquiv :=
    { toFun := (1 + driftResolventOp hs hγ μ : BarronSpace d s →L[ℝ] BarronSpace d s)
      invFun :=
        (1 + driftResolventOp hs hγ μ : BarronSpace d s →L[ℝ] BarronSpace d s).inverse
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := (cor_bdd_inv hs hγ μ).inverse_apply_self
      right_inv := (cor_bdd_inv hs hγ μ).self_apply_inverse }
  continuous_toFun :=
    (1 + driftResolventOp hs hγ μ : BarronSpace d s →L[ℝ] BarronSpace d s).continuous
  continuous_invFun :=
    (1 + driftResolventOp hs hγ μ : BarronSpace d s →L[ℝ] BarronSpace d s).inverse.continuous

/-- Pointwise application formula for `oneAddDriftResolventEquiv`. -/
@[simp]
theorem oneAddDriftResolventEquiv_apply {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d (s - 1)) (v : BarronSpace d s) :
    oneAddDriftResolventEquiv hs hγ μ v = v + driftResolventOp hs hγ μ v := by
  unfold oneAddDriftResolventEquiv
  rfl

/-! ### Theorem 3 (`thm:reg`) and Sharp A Priori Bounds -/

/-- Bounded linear solution operator `(γI - Δ + μ · ∇)⁻¹ : 𝓑ˢ(ℝᵈ) →L[ℝ] 𝓑^{s+1}(ℝᵈ)`
defined as `(I + 𝒯)⁻¹ (γI - Δ)⁻¹` for `s ≥ 1`, `γ > 0`, and `μ ∈ 𝓑ˢ(ℝᵈ)`. -/
def ellipticSolveCLM {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d s) :
    BarronSpace d s →L[ℝ] BarronSpace d (s + 1) :=
  ((oneAddDriftResolventEquiv (s := s + 1) (by linarith) hγ
    (fun i ↦ BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s) (μ i))).symm :
      BarronSpace d (s + 1) →L[ℝ] BarronSpace d (s + 1)).comp
    (BarronSpace.resolventOneCLM (s := s) γ hγ)

/-- Pointwise application formula for `ellipticSolveCLM`. -/
@[simp]
theorem ellipticSolveCLM_apply {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d s) (v_f : BarronSpace d s) :
    ellipticSolveCLM hs hγ μ v_f =
      (oneAddDriftResolventEquiv (s := s + 1) (by linarith) hγ
        (fun i ↦ BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s) (μ i))).symm
        (BarronSpace.resolventOneCLM (s := s) γ hγ v_f) := by
  unfold ellipticSolveCLM
  rfl

/-- Auxiliary identification of `driftResolventOp` at level `s + 1` with `resolventOneCLM`
applied to the drift sum `∑ᵢ μᵢ ∂ᵢ v`. -/
private theorem driftResolventOp_succ_eq {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d s) (v : BarronSpace d (s + 1)) :
    driftResolventOp (s := s + 1) (by linarith) hγ
        (fun i ↦ BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s) (μ i)) v =
      BarronSpace.resolventOneCLM (s := s) γ hγ
        (∑ i : Fin d, (μ i).mul (by linarith) (BarronSpace.partialDerivCLM (s := s) i v)) := by
  have hdrift : BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s)
        (∑ i : Fin d, (μ i).mul (by linarith) (BarronSpace.partialDerivCLM (s := s) i v)) =
      driftOp (s := s + 1) (by linarith)
        (fun i ↦ BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s) (μ i)) v := by
    rw [driftOp_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [BarronSpace.embedCLM_mul (by linarith : 0 ≤ (s + 1) - 1)
        (by linarith : (s + 1) - 1 ≤ s),
      BarronSpace.embedCLM_partialDerivCLM (by linarith : (s + 1) - 1 ≤ s)]
  apply BarronSpace.ext_hat
  filter_upwards [hat_driftResolventOp_ae (s := s + 1) (by linarith) hγ
      (fun i ↦ BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s) (μ i)) v,
    BarronSpace.hat_resolventOneCLM_ae (s := s) γ hγ
      (∑ i : Fin d, (μ i).mul (by linarith) (BarronSpace.partialDerivCLM (s := s) i v)),
    BarronSpace.hat_embedCLM_ae (by linarith : (s + 1) - 1 ≤ s)
      (∑ i : Fin d, (μ i).mul (by linarith) (BarronSpace.partialDerivCLM (s := s) i v))] with
    ξ h1 h2 h3
  rw [h1, h2, ← hdrift, h3]

/-- Fixed-point equation for `v := ellipticSolveCLM hs hγ μ v_f`:
`v = (γI - Δ)⁻¹ (v_f - ∑ᵢ μᵢ ∂ᵢ v)`. -/
theorem ellipticSolveCLM_fixed_point {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d s) (v_f : BarronSpace d s) :
    ellipticSolveCLM hs hγ μ v_f =
      BarronSpace.resolventOneCLM (s := s) γ hγ
        (v_f - ∑ i : Fin d,
          (μ i).mul (by linarith)
            (BarronSpace.partialDerivCLM (s := s) i (ellipticSolveCLM hs hγ μ v_f))) := by
  let μ' : Fin d → BarronSpace d ((s + 1) - 1) :=
    fun i ↦ BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s) (μ i)
  let E := oneAddDriftResolventEquiv (s := s + 1) (by linarith) hγ μ'
  set v : BarronSpace d (s + 1) := ellipticSolveCLM hs hγ μ v_f
  have hEv : E v = BarronSpace.resolventOneCLM (s := s) γ hγ v_f := by
    dsimp only [v, E, μ']
    rw [ellipticSolveCLM_apply]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  rw [oneAddDriftResolventEquiv_apply] at hEv
  have hv_sub : v = BarronSpace.resolventOneCLM (s := s) γ hγ v_f -
      driftResolventOp (s := s + 1) (by linarith) hγ μ' v :=
    eq_sub_of_add_eq hEv
  calc v = BarronSpace.resolventOneCLM (s := s) γ hγ v_f -
            driftResolventOp (s := s + 1) (by linarith) hγ μ' v := hv_sub
    _ = BarronSpace.resolventOneCLM (s := s) γ hγ v_f -
          BarronSpace.resolventOneCLM (s := s) γ hγ
            (∑ i : Fin d, (μ i).mul (by linarith) (BarronSpace.partialDerivCLM (s := s) i v)) := by
          rw [driftResolventOp_succ_eq hs hγ μ v]
    _ = BarronSpace.resolventOneCLM (s := s) γ hγ
          (v_f - ∑ i : Fin d,
            (μ i).mul (by linarith) (BarronSpace.partialDerivCLM (s := s) i v)) :=
          (map_sub _ _ _).symm

/-- Classical PDE verification: `v := ellipticSolveCLM hs hγ μ v_f` solves
`γ v - Δ v + μ · ∇ v = v_f` everywhere on `ℝᵈ`. -/
theorem ellipticSolveCLM_pde {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d s) (v_f : BarronSpace d s) (x : Euc d) :
    γ * (ellipticSolveCLM hs hγ μ v_f).eval x -
      laplacian (ellipticSolveCLM hs hγ μ v_f).eval x +
      fderiv ℝ (ellipticSolveCLM hs hγ μ v_f).eval x (vecEval μ x) =
      v_f.eval x := by
  set v : BarronSpace d (s + 1) := ellipticSolveCLM hs hγ μ v_f
  let drift : BarronSpace d s :=
    ∑ i : Fin d, (μ i).mul (by linarith) (BarronSpace.partialDerivCLM (s := s) i v)
  have hfp : v = BarronSpace.resolventOneCLM (s := s) γ hγ (v_f - drift) :=
    ellipticSolveCLM_fixed_point hs hγ μ v_f
  have hpde := BarronSpace.resolventOneCLM_pde hs hγ (v_f - drift) x
  rw [← hfp] at hpde
  have hdrift_eval : drift.eval x = fderiv ℝ v.eval x (vecEval μ x) := by
    dsimp only [drift]
    rw [eval_sum (by linarith : 0 ≤ s),
      BarronSpace.fderiv_eval_apply (by linarith : 0 ≤ s) v x (vecEval μ x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [BarronSpace.eval_mul (by linarith : 0 ≤ s), vecEval_ofLp]
  rw [BarronSpace.eval_sub (by linarith : 0 ≤ s), hdrift_eval] at hpde
  linarith

/-- Uniqueness of classical solutions in `𝓑^{s+1}(ℝᵈ)` to `γ v - Δ v + μ · ∇ v = v_f`. -/
theorem ellipticSolveCLM_unique {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d s) (v_f : BarronSpace d s)
    {v : BarronSpace d (s + 1)}
    (hpde : ∀ x : Euc d,
      γ * v.eval x - laplacian v.eval x +
        fderiv ℝ v.eval x (vecEval μ x) = v_f.eval x) :
    v = ellipticSolveCLM hs hγ μ v_f := by
  set vstar : BarronSpace d (s + 1) := ellipticSolveCLM hs hγ μ v_f
  let w : BarronSpace d (s + 1) := v - vstar
  have hv_cd : ContDiff ℝ 2 v.eval :=
    BarronSpace.contDiff_eval_nat 2 (by linarith : (2 : ℝ) ≤ s + 1) v
  have hvstar_cd : ContDiff ℝ 2 vstar.eval :=
    BarronSpace.contDiff_eval_nat 2 (by linarith : (2 : ℝ) ≤ s + 1) vstar
  have hw_eval : w.eval = fun y : Euc d ↦ v.eval y - vstar.eval y := by
    ext y
    exact BarronSpace.eval_sub (by linarith : 0 ≤ s + 1) v vstar y
  have hw_pde : ∀ x : Euc d,
      γ * w.eval x - laplacian w.eval x +
        fderiv ℝ w.eval x (vecEval μ x) = 0 := by
    intro x
    have hlap : laplacian w.eval x = laplacian v.eval x - laplacian vstar.eval x := by
      rw [hw_eval, laplacian_sub hv_cd hvstar_cd x]
    have hfd : fderiv ℝ w.eval x (vecEval μ x) =
        fderiv ℝ v.eval x (vecEval μ x) -
          fderiv ℝ vstar.eval x (vecEval μ x) := by
      rw [hw_eval]
      change fderiv ℝ (v.eval - vstar.eval) x (vecEval μ x) = _
      rw [fderiv_sub (hv_cd.differentiable (by decide) x)
        (hvstar_cd.differentiable (by decide) x)]
      rfl
    have hval : w.eval x = v.eval x - vstar.eval x := congrFun hw_eval x
    rw [hval, hlap, hfd]
    linarith [hpde x, ellipticSolveCLM_pde hs hγ μ v_f x]
  have hw_zero : ∀ x : Euc d, w.eval x = 0 :=
    elliptic_zero_of_tendsto_cocompact hγ (vecEval μ)
      (BarronSpace.contDiff_eval_nat 2 (by linarith : (2 : ℝ) ≤ s + 1) w)
      (BarronSpace.tendsto_eval_cocompact (by linarith : 0 ≤ s + 1) w)
      hw_pde
  have hw_eq0 : w = 0 := by
    apply BarronSpace.eval_injective (by linarith : 0 ≤ s + 1)
    ext x
    rw [hw_zero x, BarronSpace.eval_zero]
  exact sub_eq_zero.mp hw_eq0

/-- Operator-norm regularity bound from the proof of Theorem 3 (`thm:reg`):
`‖v*‖_{𝓑^{s+1}} ≤ ‖(I + 𝒯)⁻¹‖_{𝓑^{s+1} → 𝓑^{s+1}} (1 + γ⁻¹) ‖v_f‖_{𝓑ˢ}`. -/
theorem norm_ellipticSolveCLM_le {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d s) (v_f : BarronSpace d s) :
    ‖ellipticSolveCLM hs hγ μ v_f‖ ≤
      ‖((oneAddDriftResolventEquiv (s := s + 1) (by linarith) hγ
          (fun i ↦ BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s) (μ i))).symm :
        BarronSpace d (s + 1) →L[ℝ] BarronSpace d (s + 1))‖ *
        (1 + γ⁻¹) * ‖v_f‖ := by
  let E := oneAddDriftResolventEquiv (s := s + 1) (by linarith) hγ
    (fun i ↦ BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s) (μ i))
  rw [ellipticSolveCLM_apply]
  calc ‖E.symm (BarronSpace.resolventOneCLM (s := s) γ hγ v_f)‖
      ≤ ‖E.symm.toContinuousLinearMap‖ *
          ‖BarronSpace.resolventOneCLM (s := s) γ hγ v_f‖ :=
        ContinuousLinearMap.le_opNorm E.symm.toContinuousLinearMap _
    _ = ‖E.symm.toContinuousLinearMap‖ *
          ‖BarronSpace.embedCLM (by linarith : s + 1 ≤ s + 2)
            (BarronSpace.resolventTwoCLM (s := s) γ hγ v_f)‖ := by
        rw [BarronSpace.embedCLM_resolventTwoCLM]
    _ ≤ ‖E.symm.toContinuousLinearMap‖ *
          ‖BarronSpace.resolventTwoCLM (s := s) γ hγ v_f‖ :=
        mul_le_mul_of_nonneg_left (BarronSpace.norm_embedCLM_le _ _) (norm_nonneg _)
    _ ≤ ‖E.symm.toContinuousLinearMap‖ * ((1 + γ⁻¹) * ‖v_f‖) :=
        mul_le_mul_of_nonneg_left (BarronSpace.norm_resolventTwoCLM_le γ hγ v_f) (norm_nonneg _)
    _ = ‖E.symm.toContinuousLinearMap‖ * (1 + γ⁻¹) * ‖v_f‖ := by ring

/-- **Theorem 3** (`thm:reg`): for any `s ≥ 1`, `γ > 0`, and `μ ∈ 𝓑ˢ(ℝᵈ)`, there exists a
constant `C > 0` (depending only on `d`, `s`, `γ`, `μ`) such that for every `v_f ∈ 𝓑ˢ(ℝᵈ)`
there exists a unique `v ∈ 𝓑^{s+1}(ℝᵈ)` solving `γ v - Δ v + μ · ∇ v = v_f` everywhere on
`ℝᵈ` and satisfying `‖v‖_{𝓑^{s+1}} ≤ C ‖v_f‖_{𝓑ˢ}`. -/
theorem thm_reg {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d s) :
    ∃ C : ℝ, 0 < C ∧ ∀ v_f : BarronSpace d s,
      ∃! v : BarronSpace d (s + 1),
        (∀ x : Euc d, γ * v.eval x - laplacian v.eval x +
          fderiv ℝ v.eval x (vecEval μ x) = v_f.eval x) ∧
        ‖v‖ ≤ C * ‖v_f‖ := by
  let E := oneAddDriftResolventEquiv (s := s + 1) (by linarith) hγ
    (fun i ↦ BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s) (μ i))
  refine ⟨(‖E.symm.toContinuousLinearMap‖ + 1) * (1 + γ⁻¹), by positivity, fun v_f ↦ ?_⟩
  refine ⟨ellipticSolveCLM hs hγ μ v_f, ⟨ellipticSolveCLM_pde hs hγ μ v_f, ?_⟩, ?_⟩
  · calc ‖ellipticSolveCLM hs hγ μ v_f‖
        ≤ ‖E.symm.toContinuousLinearMap‖ * (1 + γ⁻¹) * ‖v_f‖ :=
          norm_ellipticSolveCLM_le hs hγ μ v_f
      _ ≤ ((‖E.symm.toContinuousLinearMap‖ + 1) * (1 + γ⁻¹)) * ‖v_f‖ := by
          have h1 : 0 ≤ (1 + γ⁻¹) * ‖v_f‖ := by positivity
          nlinarith
  · intro v ⟨hpde, _⟩
    exact ellipticSolveCLM_unique hs hγ μ v_f hpde

/-- **Theorem 3** (`thm:reg`, separated form): existence and uniqueness of the classical PDE
solution in `𝓑^{s+1}(ℝᵈ)` together with the uniform a priori bound `‖v‖_{𝓑^{s+1}} ≤ C ‖v_f‖_{𝓑ˢ}`
for every solution. -/
theorem thm_reg_unique {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d s) :
    ∃ C : ℝ, 0 < C ∧ ∀ v_f : BarronSpace d s,
      (∃! v : BarronSpace d (s + 1),
        ∀ x : Euc d, γ * v.eval x - laplacian v.eval x +
          fderiv ℝ v.eval x (vecEval μ x) = v_f.eval x) ∧
      ∀ v : BarronSpace d (s + 1),
        (∀ x : Euc d, γ * v.eval x - laplacian v.eval x +
          fderiv ℝ v.eval x (vecEval μ x) = v_f.eval x) →
        ‖v‖ ≤ C * ‖v_f‖ := by
  let E := oneAddDriftResolventEquiv (s := s + 1) (by linarith) hγ
    (fun i ↦ BarronSpace.embedCLM (by linarith : (s + 1) - 1 ≤ s) (μ i))
  refine ⟨(‖E.symm.toContinuousLinearMap‖ + 1) * (1 + γ⁻¹), by positivity, fun v_f ↦ ?_⟩
  refine ⟨⟨ellipticSolveCLM hs hγ μ v_f, ellipticSolveCLM_pde hs hγ μ v_f,
    fun v hpde ↦ ellipticSolveCLM_unique hs hγ μ v_f hpde⟩, fun v hpde ↦ ?_⟩
  rw [ellipticSolveCLM_unique hs hγ μ v_f hpde]
  calc ‖ellipticSolveCLM hs hγ μ v_f‖
      ≤ ‖E.symm.toContinuousLinearMap‖ * (1 + γ⁻¹) * ‖v_f‖ :=
        norm_ellipticSolveCLM_le hs hγ μ v_f
    _ ≤ ((‖E.symm.toContinuousLinearMap‖ + 1) * (1 + γ⁻¹)) * ‖v_f‖ := by
        have h1 : 0 ≤ (1 + γ⁻¹) * ‖v_f‖ := by positivity
        nlinarith

/-- Sharp explicit a priori bound under the small-drift condition
`‖μ‖_{𝓑ˢ} < 2 (√(1 + γ) - 1)`:
`‖v*‖_{𝓑^{s+1}} ≤ ‖v_f‖_{𝓑ˢ} / (2 (√(1 + γ) - 1) - ‖μ‖_{𝓑ˢ})`. -/
theorem norm_ellipticSolveCLM_sharp_le {d : ℕ} {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (μ : Fin d → BarronSpace d s)
    (hsmall : vecNorm μ < 2 * (Real.sqrt (1 + γ) - 1))
    (v_f : BarronSpace d s) :
    ‖ellipticSolveCLM hs hγ μ v_f‖ ≤
      ‖v_f‖ / (2 * (Real.sqrt (1 + γ) - 1) - vecNorm μ) := by
  set v : BarronSpace d (s + 1) := ellipticSolveCLM hs hγ μ v_f
  set c : ℝ := 2 * (Real.sqrt (1 + γ) - 1)
  have hc : 0 < c := two_mul_sqrt_one_add_sub_one_pos hγ
  have hden : 0 < c - vecNorm μ := sub_pos.mpr hsmall
  have hbound : ‖v‖ ≤ c⁻¹ * (‖v_f‖ + vecNorm μ * ‖v‖) := by
    have hfp := ellipticSolveCLM_fixed_point hs hγ μ v_f
    calc ‖v‖
        = ‖BarronSpace.resolventOneCLM (s := s) γ hγ
            (v_f - ∑ i : Fin d, (μ i).mul (by linarith)
              (BarronSpace.partialDerivCLM (s := s) i v))‖ := congrArg norm hfp
      _ ≤ c⁻¹ * ‖v_f - ∑ i : Fin d, (μ i).mul (by linarith)
            (BarronSpace.partialDerivCLM (s := s) i v)‖ :=
          BarronSpace.norm_resolventOneCLM_le γ hγ _
      _ ≤ c⁻¹ * (‖v_f‖ + ‖∑ i : Fin d, (μ i).mul (by linarith)
            (BarronSpace.partialDerivCLM (s := s) i v)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hc.le)
      _ ≤ c⁻¹ * (‖v_f‖ + ∑ i : Fin d, ‖(μ i).mul (by linarith)
            (BarronSpace.partialDerivCLM (s := s) i v)‖) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (norm_sum_le _ _) _) (inv_nonneg.mpr hc.le)
      _ ≤ c⁻¹ * (‖v_f‖ + ∑ i : Fin d, ‖μ i‖ * ‖BarronSpace.partialDerivCLM (s := s) i v‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right (Finset.sum_le_sum fun i _ ↦
              BarronSpace.norm_mul_le (by linarith) _ _) _)
            (inv_nonneg.mpr hc.le)
      _ ≤ c⁻¹ * (‖v_f‖ + ∑ i : Fin d, ‖μ i‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (BarronSpace.norm_partialDerivCLM_le i v)
                (norm_nonneg _)) _)
            (inv_nonneg.mpr hc.le)
      _ = c⁻¹ * (‖v_f‖ + vecNorm μ * ‖v‖) := by
          rw [← Finset.sum_mul, vecNorm_def]
  rw [le_div_iff₀ hden]
  have hmul : c * ‖v‖ ≤ ‖v_f‖ + vecNorm μ * ‖v‖ := by
    calc c * ‖v‖ ≤ c * (c⁻¹ * (‖v_f‖ + vecNorm μ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hbound hc.le
      _ = ‖v_f‖ + vecNorm μ * ‖v‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  linarith

end Papers.arxiv_2503_18656

end
end
