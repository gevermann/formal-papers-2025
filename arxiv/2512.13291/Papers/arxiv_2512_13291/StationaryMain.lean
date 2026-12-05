module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.Comparison
public import Papers.arxiv_2512_13291.Stationary
import Papers.arxiv_2512_13291.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Global Unit-Initial-Data Convergence and Stationary/Quenching Dichotomy

Formalization of Lemma 3.2(ii) and Theorem 1.1 of `arXiv:2512.13291`:
* `Papers.arxiv_2512_13291.unit_init_global_converges_to_stationary`: if $(u_1, v_1)$ is globally
  defined on $[0, \infty)$, then it converges uniformly in space from above to a continuous
  stationary solution $(w, z)$ (Lemma 3.2(ii) / `lema.1quencheatodo`).
* `Papers.arxiv_2512_13291.IsMaximalStationarySolution`,
  `Papers.arxiv_2512_13291.unit_init_global_maximal_stationary`, and
  `Papers.arxiv_2512_13291.existence_dichotomy_stationary_quenching`: existence of a bounded open
  neighborhood $U \subset \mathbb{R}^2$ of $(0, 0)$ governing stationary solutions, coexistence of
  global and quenching solutions on $\overline{U} \cap (0, \infty)^2$, universal finite-time
  quenching outside $\overline{U}$, downward closure, strict $(0, 1)^2$ inclusion, and monotonicity
  of maximal stationary solutions (Theorem 1.1 / `teo.estacionarias`).

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 1 (Theorem 1.1 / `teo.estacionarias`) and Section 3 (Lemma 3.2(ii) /
  `lema.1quencheatodo` and the proof of Theorem 1.1).

## Formalization Notes

See `Papers/arxiv_2512_13291/README.md` (section Formalization Notes).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2512_13291

/-! ### Section 3.2(ii): Global Unit-Initial-Data Convergence to a Stationary Solution -/

section UnitInitGlobal

/-- Jacobian determinant of the steady-state reaction map at `(w, z)`. -/
private def stationaryDet (lam mu p q alpha beta w z : ℝ) : ℝ :=
  (1 - lam * alpha * z ^ (-p) * w ^ (-alpha - 1)) *
    (1 - mu * beta * w ^ (-q) * z ^ (-beta - 1)) -
  lam * mu * p * q * z ^ (-p - beta - 1) * w ^ (-q - alpha - 1)

private lemma tendsto_stationaryDet {ι : Type*} {l : Filter ι}
    {lam_n mu_n w_n z_n : ι → ℝ} {lam mu p q alpha beta w z : ℝ}
    (hlam : Tendsto lam_n l (nhds lam)) (hmu : Tendsto mu_n l (nhds mu))
    (hw : Tendsto w_n l (nhds w)) (hz : Tendsto z_n l (nhds z))
    (hw_ne : w ≠ 0) (hz_ne : z ≠ 0) :
    Tendsto (fun n ↦ stationaryDet (lam_n n) (mu_n n) p q alpha beta (w_n n) (z_n n)) l
      (nhds (stationaryDet lam mu p q alpha beta w z)) := by
  unfold stationaryDet
  have hzp := hz.rpow_const (Or.inl hz_ne) (p := -p)
  have hwa1 := hw.rpow_const (Or.inl hw_ne) (p := -alpha - 1)
  have hwq := hw.rpow_const (Or.inl hw_ne) (p := -q)
  have hzb1 := hz.rpow_const (Or.inl hz_ne) (p := -beta - 1)
  have hzp2 := hz.rpow_const (Or.inl hz_ne) (p := -p - beta - 1)
  have hwa2 := hw.rpow_const (Or.inl hw_ne) (p := -q - alpha - 1)
  exact ((tendsto_const_nhds.sub (((hlam.mul_const alpha).mul hzp).mul hwa1)).mul
    (tendsto_const_nhds.sub (((hmu.mul_const beta).mul hwq).mul hzb1))).sub
    ((((((hlam.mul hmu).mul_const p).mul_const q).mul hzp2).mul hwa2))

/-- Time-derivative formulas and second-derivative linear equations for a global solution. -/
private lemma global_timeDeriv_secondDeriv {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    ∃ ϕ ψ : ℝ → C(closure Ω, ℝ),
      ContinuousOn ϕ (Set.Ici 0) ∧ ContinuousOn ψ (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω,
        HasDerivWithinAt (fun s ↦ u s x) (ϕ t x) (Set.Ici 0) t ∧
        HasDerivWithinAt (fun s ↦ v s x) (ψ t x) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω,
        ϕ t x = nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha) ∧
        ψ t x = nonlocalDiff Ω J (v t) x - mu * (u t x) ^ (-q) * (v t x) ^ (-beta)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω,
        HasDerivWithinAt (fun s ↦ ϕ s x)
          (kernelOp Ω hΩ.isBounded J hJ.continuous (ϕ t) x - ϕ t x +
            lam * alpha * (v t x) ^ (-p) * (u t x) ^ (-alpha - 1) * ϕ t x +
            lam * p * (v t x) ^ (-p - 1) * (u t x) ^ (-alpha) * ψ t x)
          (Set.Ici 0) t ∧
        HasDerivWithinAt (fun s ↦ ψ s x)
          (kernelOp Ω hΩ.isBounded J hJ.continuous (ψ t) x - ψ t x +
            mu * q * (u t x) ^ (-q - 1) * (v t x) ^ (-beta) * ϕ t x +
            mu * beta * (u t x) ^ (-q) * (v t x) ^ (-beta - 1) * ψ t x)
          (Set.Ici 0) t) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hudiff : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hcd_all : ContDiffOn ℝ ∞ (fun t ↦ (u t, v t)) (Set.Ici 0) := by
    simpa [timeInterval_top] using
      ((isClassicalSolution_iff Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v).mp hsol).2.1
  have hcd_u : ContDiffOn ℝ ∞ u (Set.Ici 0) := contDiff_fst.comp_contDiffOn hcd_all
  have hcd_v : ContDiffOn ℝ ∞ v (Set.Ici 0) := contDiff_snd.comp_contDiffOn hcd_all
  let ϕ : ℝ → C(closure Ω, ℝ) := fun t ↦ fderivWithin ℝ u (Set.Ici 0) t 1
  let ψ : ℝ → C(closure Ω, ℝ) := fun t ↦ fderivWithin ℝ v (Set.Ici 0) t 1
  have hϕ_cont : ContinuousOn ϕ (Set.Ici 0) :=
    (hcd_u.fderivWithin hudiff (m := (⊤ : ℕ∞))
      (WithTop.coe_le_coe.mpr le_top)).continuousOn.clm_apply continuousOn_const
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
    (hcd_v.fderivWithin hudiff (m := (⊤ : ℕ∞))
      (WithTop.coe_le_coe.mpr le_top)).continuousOn.clm_apply continuousOn_const
  have hd_eval : ∀ {w : ℝ → C(closure Ω, ℝ)}, ContDiffOn ℝ ∞ w (Set.Ici 0) →
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω,
        HasDerivWithinAt (fun s ↦ w s x) (fderivWithin ℝ w (Set.Ici 0) t 1 x) (Set.Ici 0) t := by
    intro w hw t ht x
    have hf : HasFDerivWithinAt w (fderivWithin ℝ w (Set.Ici 0) t) (Set.Ici 0) t :=
      (hw.differentiableOn (by simp) t ht).hasFDerivWithinAt
    exact ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasFDerivWithinAt t hf).hasDerivWithinAt
  have hϕ_hd := hd_eval hcd_u
  have hψ_hd := hd_eval hcd_v
  have hϕ_rhs : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω,
      ϕ t x = nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha) :=
    fun t ht x ↦ by
      have ht' : t ∈ timeInterval ⊤ := by rwa [timeInterval_top]
      have h2 := hsol.derivWithin_u ht' x
      rw [timeInterval_top] at h2
      exact ((hϕ_hd t ht x).derivWithin (hudiff t ht)).symm.trans h2
  have hψ_rhs : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω,
      ψ t x = nonlocalDiff Ω J (v t) x - mu * (u t x) ^ (-q) * (v t x) ^ (-beta) :=
    fun t ht x ↦ by
      have ht' : t ∈ timeInterval ⊤ := by rwa [timeInterval_top]
      have h2 := hsol.derivWithin_v ht' x
      rw [timeInterval_top] at h2
      exact ((hψ_hd t ht x).derivWithin (hudiff t ht)).symm.trans h2
  refine ⟨ϕ, ψ, hϕ_cont, hψ_cont, fun t ht x ↦ ⟨hϕ_hd t ht x, hψ_hd t ht x⟩,
    fun t ht x ↦ ⟨hϕ_rhs t ht x, hψ_rhs t ht x⟩, fun t ht x ↦ ?_⟩
  have ht' : t ∈ timeInterval ⊤ := by rwa [timeInterval_top]
  have hLu : HasFDerivWithinAt u (fderivWithin ℝ u (Set.Ici 0) t) (Set.Ici 0) t :=
    (hcd_u.differentiableOn (by simp) t ht).hasFDerivWithinAt
  have hLv : HasFDerivWithinAt v (fderivWithin ℝ v (Set.Ici 0) t) (Set.Ici 0) t :=
    (hcd_v.differentiableOn (by simp) t ht).hasFDerivWithinAt
  let K_x := (ContinuousMap.evalCLM ℝ x).comp (kernelOp Ω hΩ.isBounded J hJ.continuous)
  have hd_diff : ∀ {w : ℝ → C(closure Ω, ℝ)}, ContDiffOn ℝ ∞ w (Set.Ici 0) →
      HasDerivWithinAt (fun s ↦ nonlocalDiff Ω J (w s) x)
        (kernelOp Ω hΩ.isBounded J hJ.continuous (fderivWithin ℝ w (Set.Ici 0) t 1) x -
          fderivWithin ℝ w (Set.Ici 0) t 1 x) (Set.Ici 0) t := by
    intro w hw
    have hLw : HasFDerivWithinAt w (fderivWithin ℝ w (Set.Ici 0) t) (Set.Ici 0) t :=
      (hw.differentiableOn (by simp) t ht).hasFDerivWithinAt
    have hd_Kw : HasDerivWithinAt (fun s ↦ kernelOp Ω hΩ.isBounded J hJ.continuous (w s) x)
        (kernelOp Ω hΩ.isBounded J hJ.continuous (fderivWithin ℝ w (Set.Ici 0) t 1) x)
        (Set.Ici 0) t :=
      (K_x.hasFDerivAt.comp_hasFDerivWithinAt t hLw).hasDerivWithinAt
    have h1 := (hd_Kw.sub (hd_eval hw t ht x)).add
      (hasDerivWithinAt_const t (Set.Ici 0) (1 - ∫ y in Ω, J (x.1 - y)))
    rw [add_zero] at h1
    refine h1.congr (fun s _ ↦ ?_) ?_
    · rw [nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ, map_sub,
        ContinuousMap.sub_apply, kernelOp_apply_one]
      simp only [Pi.add_apply, Pi.sub_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply]
      ring
    · rw [nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ, map_sub,
        ContinuousMap.sub_apply, kernelOp_apply_one]
      simp only [Pi.add_apply, Pi.sub_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply]
      ring
  have hd_vp := (hψ_hd t ht x).rpow_const (Or.inl (hsol.v_pos ht' x).ne') (p := -p)
  have hd_ua := (hϕ_hd t ht x).rpow_const (Or.inl (hsol.u_pos ht' x).ne') (p := -alpha)
  have hd_uq := (hϕ_hd t ht x).rpow_const (Or.inl (hsol.u_pos ht' x).ne') (p := -q)
  have hd_vb := (hψ_hd t ht x).rpow_const (Or.inl (hsol.v_pos ht' x).ne') (p := -beta)
  refine ⟨(((hd_diff hcd_u).sub ((hd_vp.mul hd_ua).const_mul lam)).congr_deriv (by ring)).congr
    (fun s hs ↦ by rw [hϕ_rhs s hs x]; simp only [Pi.sub_apply, Pi.mul_apply]; ring)
    (by rw [hϕ_rhs t ht x]; simp only [Pi.sub_apply, Pi.mul_apply]; ring),
    (((hd_diff hcd_v).sub ((hd_uq.mul hd_vb).const_mul mu)).congr_deriv (by ring)).congr
    (fun s hs ↦ by rw [hψ_rhs s hs x]; simp only [Pi.sub_apply, Pi.mul_apply]; ring)
    (by rw [hψ_rhs t ht x]; simp only [Pi.sub_apply, Pi.mul_apply]; ring)⟩

/-- Elementary positive-determinant and trace-sign lemma for a $2 \times 2$ cooperative ODE
subsolution via the positive root $k > 0$ of $c_0 k^2 + (a_0 - d_0) k - b_0 = 0$. -/
private lemma det_and_diag_pos_of_decaying_pos_subsolution {U V U' V' : ℝ → ℝ} {t₀ a₀ b₀ c₀ d₀ : ℝ}
    (_ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hc₀ : 0 < c₀) (_hd₀ : 0 < d₀)
    (hU_pos : 0 < U t₀) (hV_pos : 0 < V t₀)
    (hUV_nn : ∀ t ∈ Set.Ici t₀, 0 ≤ U t ∧ 0 ≤ V t)
    (hU_hd : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt U (U' t) (Set.Ici t₀) t)
    (hV_hd : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt V (V' t) (Set.Ici t₀) t)
    (hU_ineq : ∀ t ∈ Set.Ici t₀, (a₀ - 1) * U t + b₀ * V t ≤ U' t)
    (hV_ineq : ∀ t ∈ Set.Ici t₀, c₀ * U t + (d₀ - 1) * V t ≤ V' t)
    (hU_lim : Tendsto U atTop (nhds 0)) (hV_lim : Tendsto V atTop (nhds 0)) :
    0 < 1 - d₀ ∧ 0 < (1 - a₀) * (1 - d₀) - b₀ * c₀ := by
  have h_no_nonneg : ∀ {F F' : ℝ → ℝ}, 0 < F t₀ → Tendsto F atTop (nhds 0) →
      (∀ t ∈ Set.Ici t₀, HasDerivWithinAt F (F' t) (Set.Ici t₀) t) →
      (∀ t ∈ interior (Set.Ici t₀), 0 ≤ F' t) → False := by
    intro F F' hF0 hFlim hFhd hF'nn
    have hmono : MonotoneOn F (Set.Ici t₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
        (fun t ht ↦ (hFhd t ht).continuousWithinAt)
        (fun t ht ↦ (hFhd t (interior_subset ht)).mono interior_subset) hF'nn
    have hge : ∀ᶠ t in atTop, F t₀ ≤ F t := by
      filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
      exact hmono Set.self_mem_Ici ht ht
    have hlim_le : F t₀ ≤ 0 := ge_of_tendsto hFlim hge
    linarith
  have hd_lt : 0 < 1 - d₀ := by
    by_contra hle; push Not at hle
    exact h_no_nonneg hV_pos hV_lim hV_hd fun t ht ↦ by
      have ht' := interior_subset ht
      have hcU : 0 ≤ c₀ * U t := mul_nonneg hc₀.le (hUV_nn t ht').1
      have hdV : 0 ≤ (d₀ - 1) * V t := mul_nonneg (by linarith) (hUV_nn t ht').2
      linarith [hV_ineq t ht']
  let Δ : ℝ := (a₀ - d₀) ^ 2 + 4 * b₀ * c₀
  have hΔ_gt : (a₀ - d₀) ^ 2 < Δ := by dsimp [Δ]; nlinarith
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt (sq_nonneg _) hΔ_gt
  have hsqrt_gt : |a₀ - d₀| < Real.sqrt Δ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_gt
  let k : ℝ := (-(a₀ - d₀) + Real.sqrt Δ) / (2 * c₀)
  have hk_pos : 0 < k := div_pos (by linarith [le_abs_self (a₀ - d₀)]) (by linarith)
  have hk_quad : c₀ * k ^ 2 + (a₀ - d₀) * k - b₀ = 0 := by
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    have hc_ne : 2 * c₀ ≠ 0 := by linarith
    dsimp [k]; field_simp [hc_ne]; nlinarith [hsq]
  let lam_max : ℝ := a₀ - 1 + k * c₀
  let W : ℝ → ℝ := fun t ↦ U t + k * V t
  have hW_lim : Tendsto W atTop (nhds 0) := by
    simpa [W] using hU_lim.add (hV_lim.const_mul k)
  have hlam_neg : lam_max < 0 := by
    by_contra hge0; push Not at hge0
    exact h_no_nonneg (by dsimp [W]; nlinarith) hW_lim
      (fun t ht ↦ (hU_hd t ht).add ((hV_hd t ht).const_mul k)) fun t ht ↦ by
        have ht' := interior_subset ht
        have h1 := hU_ineq t ht'
        have h2 := mul_le_mul_of_nonneg_left (hV_ineq t ht') hk_pos.le
        have hcoef : b₀ + k * (d₀ - 1) = lam_max * k := by dsimp [lam_max]; linarith [hk_quad]
        have hid : (a₀ - 1 + k * c₀) * U t + (b₀ + k * (d₀ - 1)) * V t =
            lam_max * (U t + k * V t) := by rw [hcoef]; dsimp [lam_max]; ring
        have hW_nn : 0 ≤ W t := by dsimp [W]; nlinarith [(hUV_nn t ht').1, (hUV_nn t ht').2]
        dsimp [W] at hW_nn ⊢; nlinarith
  have hkc : k * c₀ = (-(a₀ - d₀) + Real.sqrt Δ) / 2 := by
    dsimp [k]; have hc_ne : c₀ ≠ 0 := hc₀.ne'; field_simp [hc_ne]
  have hsqrt_lt : Real.sqrt Δ < (1 - a₀) + (1 - d₀) := by dsimp [lam_max] at hlam_neg; linarith
  have hsq_lt : Δ < ((1 - a₀) + (1 - d₀)) ^ 2 := by
    have hnn := Real.sqrt_nonneg Δ
    have hsq := Real.sq_sqrt hΔ_pos.le
    nlinarith
  refine ⟨hd_lt, ?_⟩
  dsimp [Δ] at hsq_lt; nlinarith

/-- Pointwise measurable positive bounded solutions of the stationary equations satisfying
nonnegative Jacobian determinant are continuous and hence classical stationary solutions. -/
private lemma stationary_of_measurable_eq_and_jac_nonneg {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {w_fn z_fn : closure Ω → ℝ}
    (hw_meas : Measurable w_fn) (hz_meas : Measurable z_fn)
    (hw_pos : ∀ x : closure Ω, 0 < w_fn x) (hz_pos : ∀ x : closure Ω, 0 < z_fn x)
    (hw_le1 : ∀ x : closure Ω, w_fn x ≤ 1) (hz_le1 : ∀ x : closure Ω, z_fn x ≤ 1)
    (heq_w : ∀ x : closure Ω,
      (∫ y : closure Ω, J (x.1 - y.1) * w_fn y ∂domainMeasure Ω) + complementIntegral Ω J x.1 =
        w_fn x + lam * (z_fn x) ^ (-p) * (w_fn x) ^ (-alpha))
    (heq_z : ∀ x : closure Ω,
      (∫ y : closure Ω, J (x.1 - y.1) * z_fn y ∂domainMeasure Ω) + complementIntegral Ω J x.1 =
        z_fn x + mu * (w_fn x) ^ (-q) * (z_fn x) ^ (-beta))
    (hd_nn : ∀ x : closure Ω, 0 ≤ 1 - mu * beta * (w_fn x) ^ (-q) * (z_fn x) ^ (-beta - 1))
    (hdet_nn : ∀ x : closure Ω, 0 ≤ stationaryDet lam mu p q alpha beta (w_fn x) (z_fn x)) :
    ∃ w z : C(closure Ω, ℝ),
      (∀ x : closure Ω, w x = w_fn x ∧ z x = z_fn x) ∧
      IsStationarySolution Ω J lam mu p q alpha beta w z := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ.isBounded
  have hcont_int : ∀ {f : closure Ω → ℝ}, Measurable f → (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 1) →
      Continuous (fun x : closure Ω ↦ ∫ y : closure Ω, J (x.1 - y.1) * f y ∂domainMeasure Ω) :=
    fun {f} hf_meas hf_nn hf_le1 ↦
      MeasureTheory.continuous_of_dominated
        (fun x ↦ (((hJ.continuous.comp (continuous_const.sub continuous_subtype_val)).measurable.mul
          hf_meas).aestronglyMeasurable))
        (fun x ↦ .of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hJ.nonneg _) (hf_nn y))]
          exact (mul_le_of_le_one_right (hJ.nonneg _) (hf_le1 y)).trans
            (hJ.antitone_norm (by simp)))
        (integrable_const (J 0))
        (.of_forall fun y ↦
          (hJ.continuous.comp (continuous_subtype_val.sub continuous_const)).mul_const (f y))
  have hrhs_w_cont : Continuous (fun x : closure Ω ↦
      w_fn x + lam * (z_fn x) ^ (-p) * (w_fn x) ^ (-alpha)) := by
    have heq : (fun x : closure Ω ↦ w_fn x + lam * (z_fn x) ^ (-p) * (w_fn x) ^ (-alpha)) =
        fun x : closure Ω ↦
          (∫ y : closure Ω, J (x.1 - y.1) * w_fn y ∂domainMeasure Ω) + complementIntegral Ω J x.1 :=
      funext fun x ↦ (heq_w x).symm
    rw [heq]
    exact (hcont_int hw_meas (fun y ↦ (hw_pos y).le) hw_le1).add
      (continuous_complementIntegral hΩ.isBounded hΩ.measurableSet hJ)
  have hrhs_z_cont : Continuous (fun x : closure Ω ↦
      z_fn x + mu * (w_fn x) ^ (-q) * (z_fn x) ^ (-beta)) := by
    have heq : (fun x : closure Ω ↦ z_fn x + mu * (w_fn x) ^ (-q) * (z_fn x) ^ (-beta)) =
        fun x : closure Ω ↦
          (∫ y : closure Ω, J (x.1 - y.1) * z_fn y ∂domainMeasure Ω) + complementIntegral Ω J x.1 :=
      funext fun x ↦ (heq_z x).symm
    rw [heq]
    exact (hcont_int hz_meas (fun y ↦ (hz_pos y).le) hz_le1).add
      (continuous_complementIntegral hΩ.isBounded hΩ.measurableSet hJ)
  have hlo_symm : ∀ {mu' q' beta' : ℝ} {f g : closure Ω → ℝ},
      0 < mu' → 0 < q' → 0 < beta' → Measurable g →
      (∀ y, 0 < f y) → (∀ y, f y ≤ 1) → (∀ y, 0 < g y) → (∀ y, g y ≤ 1) →
      (∀ x : closure Ω,
        (∫ y : closure Ω, J (x.1 - y.1) * g y ∂domainMeasure Ω) + complementIntegral Ω J x.1 =
          g x + mu' * (f x) ^ (-q') * (g x) ^ (-beta')) →
      ∀ x : closure Ω, mu' ^ (1 / q') ≤ f x := by
    intro mu' q' beta' f g hmu' hq' hbeta' hg_meas hf_pos _ hg_pos hg_le1 heq_g x
    by_contra hlt; push Not at hlt
    have h1 : (∫ y : closure Ω, J (x.1 - y.1) * g y ∂domainMeasure Ω) +
        complementIntegral Ω J x.1 ≤ 1 := by
      have hle_j : (∫ y : closure Ω, J (x.1 - y.1) * g y ∂domainMeasure Ω) ≤
          ∫ y in Ω, J (x.1 - y) := by
        rw [← integral_domainMeasure_coe Ω (fun y ↦ J (x.1 - y))]
        have hbnd : Integrable (fun y : closure Ω ↦ J (x.1 - y.1)) (domainMeasure Ω) :=
          (integrable_const (J 0)).mono'
            ((hJ.continuous.comp
              (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable)
            (.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (hJ.nonneg _)]; exact hJ.antitone_norm (by simp))
        refine integral_mono (hbnd.mono'
          (((hJ.continuous.comp (continuous_const.sub continuous_subtype_val)).measurable.mul
            hg_meas).aestronglyMeasurable) (.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (hJ.nonneg _) (hg_pos y).le)]
              exact mul_le_of_le_one_right (hJ.nonneg _) (hg_le1 y))) hbnd
          fun y ↦ mul_le_of_le_one_right (hJ.nonneg _) (hg_le1 y)
      linarith [integral_domain_add_complementIntegral hΩ.measurableSet hJ x.1]
    have hgb : 1 ≤ (g x) ^ (-beta') := by
      simpa using Real.rpow_le_rpow_of_nonpos (hg_pos x) (hg_le1 x) (neg_nonpos.mpr hbeta'.le)
    have hfq : 1 < mu' * (f x) ^ (-q') := by
      have hlt_q : (f x) ^ q' < mu' := by
        calc (f x) ^ q' < (mu' ^ (1 / q')) ^ q' := Real.rpow_lt_rpow (hf_pos x).le hlt hq'
          _ = mu' := by rw [← Real.rpow_mul hmu'.le, one_div_mul_cancel hq'.ne', Real.rpow_one]
      rw [Real.rpow_neg (hf_pos x).le]
      exact (lt_mul_inv_iff₀ (Real.rpow_pos_of_pos (hf_pos x) q')).mpr (by linarith)
    have hprod : 1 < mu' * (f x) ^ (-q') * (g x) ^ (-beta') := one_lt_mul_of_lt_of_le hfq hgb
    linarith [heq_g x, hg_pos x]
  have hlo_w := hlo_symm hp.mu_pos hp.q_pos hp.beta_pos hz_meas hw_pos hw_le1 hz_pos hz_le1 heq_z
  have hlo_z := hlo_symm hp.lam_pos hp.p_pos hp.alpha_pos hw_meas hz_pos hz_le1 hw_pos hw_le1 heq_w
  have hwz_cont : Continuous (fun x : closure Ω ↦ (w_fn x, z_fn x)) := by
    refine SeqContinuous.continuous fun xs x_hat hxs ↦ ?_
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨σ, hσ_mono, hσ_far⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
    let m_w : ℝ := mu ^ (1 / q)
    let m_z : ℝ := lam ^ (1 / p)
    have hK_seq : IsSeqCompact (Set.Icc m_w 1 ×ˢ Set.Icc m_z 1) :=
      (isCompact_Icc.prod isCompact_Icc).isSeqCompact
    let seq : ℕ → ℝ × ℝ := fun n ↦ (w_fn (xs (σ n)), z_fn (xs (σ n)))
    obtain ⟨⟨A, B⟩, hAB_mem, τ, hτ_mono, hAB_lim⟩ :=
      hK_seq (x := seq) fun n ↦
        ⟨⟨hlo_w (xs (σ n)), hw_le1 (xs (σ n))⟩, ⟨hlo_z (xs (σ n)), hz_le1 (xs (σ n))⟩⟩
    have hA_pos : 0 < A := (Real.rpow_pos_of_pos hp.mu_pos _).trans_le hAB_mem.1.1
    have hB_pos : 0 < B := (Real.rpow_pos_of_pos hp.lam_pos _).trans_le hAB_mem.2.1
    have hne_AB : A ≠ w_fn x_hat ∨ B ≠ z_fn x_hat := by
      by_contra hboth; push Not at hboth
      rw [hboth.1, hboth.2] at hAB_lim
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hAB_lim ε hε
      have hfar := hσ_far (τ N₁)
      have hlt := hN₁ N₁ (le_refl N₁)
      dsimp [Function.comp] at hfar
      dsimp [seq] at hlt; linarith
    have hxs_sub : Tendsto (fun n ↦ xs (σ (τ n))) atTop (nhds x_hat) :=
      hxs.comp (hσ_mono.comp hτ_mono).tendsto_atTop
    have hA_lim : Tendsto (fun n ↦ w_fn (xs (σ (τ n)))) atTop (nhds A) :=
      (continuous_fst.tendsto (A, B)).comp hAB_lim
    have hB_lim : Tendsto (fun n ↦ z_fn (xs (σ (τ n)))) atTop (nhds B) :=
      (continuous_snd.tendsto (A, B)).comp hAB_lim
    have heq_1 : A + lam * B ^ (-p) * A ^ (-alpha) =
        w_fn x_hat + lam * (z_fn x_hat) ^ (-p) * (w_fn x_hat) ^ (-alpha) :=
      tendsto_nhds_unique
        (hA_lim.add (((hB_lim.rpow_const (Or.inl hB_pos.ne')).const_mul lam).mul
          (hA_lim.rpow_const (Or.inl hA_pos.ne'))))
        ((hrhs_w_cont.tendsto x_hat).comp hxs_sub)
    have heq_2 : B + mu * A ^ (-q) * B ^ (-beta) =
        z_fn x_hat + mu * (w_fn x_hat) ^ (-q) * (z_fn x_hat) ^ (-beta) :=
      tendsto_nhds_unique
        (hB_lim.add (((hA_lim.rpow_const (Or.inl hA_pos.ne')).const_mul mu).mul
          (hB_lim.rpow_const (Or.inl hB_pos.ne'))))
        ((hrhs_z_cont.tendsto x_hat).comp hxs_sub)
    have hdet_AB_nn : 0 ≤ stationaryDet lam mu p q alpha beta A B :=
      ge_of_tendsto (tendsto_stationaryDet tendsto_const_nhds tendsto_const_nhds
        hA_lim hB_lim hA_pos.ne' hB_pos.ne') (.of_forall fun n ↦ hdet_nn (xs (σ (τ n))))
    have hd_AB_nn : 0 ≤ 1 - mu * beta * A ^ (-q) * B ^ (-beta - 1) :=
      ge_of_tendsto (tendsto_const_nhds.sub
        ((((hA_lim.rpow_const (Or.inl hA_pos.ne')).const_mul (mu * beta)).mul
          (hB_lim.rpow_const (Or.inl hB_pos.ne')))))
        (.of_forall fun n ↦ hd_nn (xs (σ (τ n))))
    have hd_AB_pos : 0 < 1 - mu * beta * A ^ (-q) * B ^ (-beta - 1) := by
      rcases eq_or_lt_of_le hd_AB_nn with h0 | hpos
      · exfalso
        have hbc_pos : 0 < lam * mu * p * q * B ^ (-p - beta - 1) * A ^ (-q - alpha - 1) :=
          mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hp.lam_pos hp.mu_pos) hp.p_pos) hp.q_pos)
            (Real.rpow_pos_of_pos hB_pos _)) (Real.rpow_pos_of_pos hA_pos _)
        unfold stationaryDet at hdet_AB_nn
        rw [← h0, mul_zero, zero_sub] at hdet_AB_nn; linarith
      · exact hpos
    have h_elim : ∀ {w₁ z₁ w₂ z₂ : ℝ}, 0 < w₁ → 0 < z₁ → 0 < w₂ → 0 < z₂ →
        (w₂ ≠ w₁ ∨ z₂ ≠ z₁) →
        w₂ + lam * z₂ ^ (-p) * w₂ ^ (-alpha) = w₁ + lam * z₁ ^ (-p) * w₁ ^ (-alpha) →
        z₂ + mu * w₂ ^ (-q) * z₂ ^ (-beta) = z₁ + mu * w₁ ^ (-q) * z₁ ^ (-beta) →
        0 < 1 - mu * beta * w₁ ^ (-q) * z₁ ^ (-beta - 1) →
        0 ≤ stationaryDet lam mu p q alpha beta w₁ z₁ → w₂ < w₁ := by
      intro w₁ z₁ w₂ z₂ hw₁ hz₁ hw₂ hz₂ hne he1 he2 hd1_pos hdet1
      have hc1 := rpow_prod_convex_sub_gt hp.alpha_pos hp.p_pos hw₂ hz₂ hw₁ hz₁ hne
      have hc2 := rpow_prod_convex_sub_gt hp.q_pos hp.beta_pos hw₂ hz₂ hw₁ hz₁ hne
      let a₁ : ℝ := lam * alpha * z₁ ^ (-p) * w₁ ^ (-alpha - 1)
      let b₁ : ℝ := lam * p * z₁ ^ (-p - 1) * w₁ ^ (-alpha)
      let c₁ : ℝ := mu * q * w₁ ^ (-q - 1) * z₁ ^ (-beta)
      let d₁ : ℝ := mu * beta * w₁ ^ (-q) * z₁ ^ (-beta - 1)
      have hi1 : (1 - a₁) * (w₂ - w₁) - b₁ * (z₂ - z₁) < 0 := by
        have hm := mul_lt_mul_of_pos_left hc1 hp.lam_pos
        dsimp [a₁, b₁]; nlinarith [he1]
      have hi2 : (1 - d₁) * (z₂ - z₁) - c₁ * (w₂ - w₁) < 0 := by
        have hm := mul_lt_mul_of_pos_left hc2 hp.mu_pos
        dsimp [c₁, d₁]; nlinarith [he2]
      have hb₁_pos : 0 < b₁ := mul_pos (mul_pos (mul_pos hp.lam_pos hp.p_pos)
        (Real.rpow_pos_of_pos hz₁ _)) (Real.rpow_pos_of_pos hw₁ _)
      have hbc₁ : b₁ * c₁ = lam * mu * p * q * z₁ ^ (-p - beta - 1) * w₁ ^ (-q - alpha - 1) := by
        dsimp [b₁, c₁]
        have hv_sp : z₁ ^ (-p - 1) * z₁ ^ (-beta) = z₁ ^ (-p - beta - 1) := by
          rw [← Real.rpow_add hz₁]; congr 1; ring
        have hu_sp : w₁ ^ (-alpha) * w₁ ^ (-q - 1) = w₁ ^ (-q - alpha - 1) := by
          rw [← Real.rpow_add hw₁]; congr 1; ring
        calc lam * p * z₁ ^ (-p - 1) * w₁ ^ (-alpha) * (mu * q * w₁ ^ (-q - 1) * z₁ ^ (-beta))
            = lam * mu * p * q * (z₁ ^ (-p - 1) * z₁ ^ (-beta)) *
                (w₁ ^ (-alpha) * w₁ ^ (-q - 1)) := by ring
          _ = lam * mu * p * q * z₁ ^ (-p - beta - 1) * w₁ ^ (-q - alpha - 1) := by
              rw [hv_sp, hu_sp]
      have hdet_nn' : 0 ≤ (1 - a₁) * (1 - d₁) - b₁ * c₁ := by
        unfold stationaryDet at hdet1; dsimp [a₁, d₁]; linarith [hdet1, hbc₁]
      have hcomb : ((1 - a₁) * (1 - d₁) - b₁ * c₁) * (w₂ - w₁) < 0 := by
        have hm1 := mul_lt_mul_of_pos_left hi1 hd1_pos
        have hm2 := mul_lt_mul_of_pos_left hi2 hb₁_pos
        linarith
      by_contra hge; push Not at hge
      have hnn := mul_nonneg hdet_nn' (sub_nonneg.mpr hge)
      linarith
    have hd_xhat_pos : 0 < 1 - mu * beta * (w_fn x_hat) ^ (-q) * (z_fn x_hat) ^ (-beta - 1) := by
      rcases eq_or_lt_of_le (hd_nn x_hat) with h0 | hpos
      · exfalso
        have hdet_xh := hdet_nn x_hat
        have hbc_pos : 0 < lam * mu * p * q * (z_fn x_hat) ^ (-p - beta - 1) *
            (w_fn x_hat) ^ (-q - alpha - 1) :=
          mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hp.lam_pos hp.mu_pos) hp.p_pos) hp.q_pos)
            (Real.rpow_pos_of_pos (hz_pos x_hat) _)) (Real.rpow_pos_of_pos (hw_pos x_hat) _)
        unfold stationaryDet at hdet_xh
        rw [← h0, mul_zero, zero_sub] at hdet_xh; linarith
      · exact hpos
    have hlt1 := h_elim (hw_pos x_hat) (hz_pos x_hat) hA_pos hB_pos hne_AB heq_1 heq_2
      hd_xhat_pos (hdet_nn x_hat)
    have hlt2 := h_elim hA_pos hB_pos (hw_pos x_hat) (hz_pos x_hat)
      (hne_AB.imp Ne.symm Ne.symm) heq_1.symm heq_2.symm hd_AB_pos hdet_AB_nn
    linarith
  let w : C(closure Ω, ℝ) := ⟨w_fn, continuous_fst.comp hwz_cont⟩
  let z : C(closure Ω, ℝ) := ⟨z_fn, continuous_snd.comp hwz_cont⟩
  refine ⟨w, z, fun _ ↦ ⟨rfl, rfl⟩,
    (isStationarySolution_iff Ω J lam mu p q alpha beta w z).mpr
      ⟨fun x ↦ ⟨hw_pos x, hz_pos x⟩, fun x ↦ ?_⟩⟩
  have h1 := heq_w x
  have h2 := heq_z x
  have heqw : nonlocalDiff Ω J w x =
      (∫ y : closure Ω, J (x.1 - y.1) * w_fn y ∂domainMeasure Ω) + complementIntegral Ω J x.1 -
        w_fn x := by
    rw [nonlocalDiff_def, ← kernelOp_apply Ω hΩ.isBounded J hJ.continuous w x, kernelOp_def]; rfl
  have heqz : nonlocalDiff Ω J z x =
      (∫ y : closure Ω, J (x.1 - y.1) * z_fn y ∂domainMeasure Ω) + complementIntegral Ω J x.1 -
        z_fn x := by
    rw [nonlocalDiff_def, ← kernelOp_apply Ω hΩ.isBounded J hJ.continuous z x, kernelOp_def]; rfl
  rw [heqw, heqz]
  change _ - lam * (z_fn x) ^ (-p) * (w_fn x) ^ (-alpha) = 0 ∧
    _ - mu * (w_fn x) ^ (-q) * (z_fn x) ^ (-beta) = 0
  exact ⟨by linarith, by linarith⟩

/-- Internal strengthening of Lemma 3.2(ii) that also exports Jacobian nonnegativity at `(w, z)`. -/
private lemma unit_init_global_converges_with_jac {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₁ v₁ : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta 1 1 ⊤ u₁ v₁) :
    ∃ w z : C(closure Ω, ℝ),
      IsStationarySolution Ω J lam mu p q alpha beta w z ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, w x ≤ u₁ t x ∧ z x ≤ v₁ t x) ∧
      Tendsto u₁ atTop (nhds w) ∧
      Tendsto v₁ atTop (nhds z) ∧
      (∀ x : closure Ω, 0 ≤ 1 - mu * beta * (w x) ^ (-q) * (z x) ^ (-beta - 1) ∧
        0 ≤ stationaryDet lam mu p q alpha beta (w x) (z x)) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ.isBounded
  have hle_one : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, u₁ t x ≤ 1 ∧ v₁ t x ≤ 1 :=
    global_le_one_of_init_le_one hΩ hJ hp hsol (fun _ ↦ le_refl 1) (fun _ ↦ le_refl 1)
  have hderiv_nonpos := timeDeriv_nonpos_of_init_nonpos hΩ hJ hp hsol
    (fun x ↦ by simp [nonlocalDiff_const_one hΩ.measurableSet hJ x, hp.lam_pos.le])
    (fun x ↦ by simp [nonlocalDiff_const_one hΩ.measurableSet hJ x, hp.mu_pos.le])
  obtain ⟨ϕ, ψ, _, _, hϕψ_hd, hϕψ_rhs, hϕψ_hd2⟩ := global_timeDeriv_secondDeriv hΩ hJ hsol
  have hudiff : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hϕψ_le : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, ϕ t x ≤ 0 ∧ ψ t x ≤ 0 := fun t ht x ↦ by
    have ht' : t ∈ timeInterval ⊤ := by rwa [timeInterval_top]
    have hd := hderiv_nonpos t ht' x
    rw [timeInterval_top, (hϕψ_hd t ht x).1.derivWithin (hudiff t ht),
      (hϕψ_hd t ht x).2.derivWithin (hudiff t ht)] at hd
    exact hd
  have hu_anti : ∀ x : closure Ω, AntitoneOn (fun t ↦ u₁ t x) (Set.Ici 0) := fun x ↦
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hϕψ_hd t ht x).1.continuousWithinAt)
      (fun t ht ↦ ((hϕψ_hd t (interior_subset ht) x).1).mono interior_subset)
      (fun t ht ↦ (hϕψ_le t (interior_subset ht) x).1)
  have hv_anti : ∀ x : closure Ω, AntitoneOn (fun t ↦ v₁ t x) (Set.Ici 0) := fun x ↦
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hϕψ_hd t ht x).2.continuousWithinAt)
      (fun t ht ↦ ((hϕψ_hd t (interior_subset ht) x).2).mono interior_subset)
      (fun t ht ↦ (hϕψ_le t (interior_subset ht) x).2)
  let w_fn : closure Ω → ℝ := fun x ↦ ⨅ n : ℕ, u₁ n x
  let z_fn : closure Ω → ℝ := fun x ↦ ⨅ n : ℕ, v₁ n x
  have hanti_lim : ∀ {f : ℝ → ℝ}, AntitoneOn f (Set.Ici 0) → (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ f t) →
      (∀ t ∈ Set.Ici (0 : ℝ), (⨅ n : ℕ, f n) ≤ f t) ∧
      Tendsto f atTop (nhds (⨅ n : ℕ, f n)) := by
    intro f hf_anti hf_nn
    have hbdd : BddBelow (Set.range fun n : ℕ ↦ f n) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact hf_nn n (Nat.cast_nonneg n)⟩
    have hle : ∀ t ∈ Set.Ici (0 : ℝ), (⨅ n : ℕ, f n) ≤ f t := fun t ht ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact (ciInf_le hbdd n).trans (hf_anti ht (Nat.cast_nonneg n) hn)
    refine ⟨hle, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_atTop_ciInf (fun m n hmn ↦
        hf_anti (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_le.mpr hmn)) hbdd) ε hε
    refine ⟨(N₀ : ℝ), fun t ht ↦ ?_⟩
    have ht_nn : (0 : ℝ) ≤ t := (Nat.cast_nonneg N₀).trans ht
    have h1 := hf_anti (Nat.cast_nonneg N₀) ht_nn ht
    have h2 := hle t ht_nn
    have hd := hN₀ N₀ (le_refl N₀)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ciInf_le hbdd N₀))] at hd
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith
  have hw_props := fun x ↦ hanti_lim (hu_anti x) fun t ht ↦
    (hsol.u_pos (by rwa [timeInterval_top]) x).le
  have hz_props := fun x ↦ hanti_lim (hv_anti x) fun t ht ↦
    (hsol.v_pos (by rwa [timeInterval_top]) x).le
  have hw_le_u : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, w_fn x ≤ u₁ t x := fun t ht x ↦
    (hw_props x).1 t ht
  have hz_le_v : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, z_fn x ≤ v₁ t x := fun t ht x ↦
    (hz_props x).1 t ht
  have hw_lim : ∀ x : closure Ω, Tendsto (fun t ↦ u₁ t x) atTop (nhds (w_fn x)) := fun x ↦
    (hw_props x).2
  have hz_lim : ∀ x : closure Ω, Tendsto (fun t ↦ v₁ t x) atTop (nhds (z_fn x)) := fun x ↦
    (hz_props x).2
  have hw_nn : ∀ x : closure Ω, 0 ≤ w_fn x := fun x ↦
    le_ciInf fun n ↦ (hsol.u_pos (by rw [timeInterval_top]; exact Nat.cast_nonneg n) x).le
  have hz_nn : ∀ x : closure Ω, 0 ≤ z_fn x := fun x ↦
    le_ciInf fun n ↦ (hsol.v_pos (by rw [timeInterval_top]; exact Nat.cast_nonneg n) x).le
  have hw_le1 : ∀ x : closure Ω, w_fn x ≤ 1 := fun x ↦
    (hw_le_u 0 (le_refl 0) x).trans (hle_one 0 (le_refl 0) x).1
  have hz_le1 : ∀ x : closure Ω, z_fn x ≤ 1 := fun x ↦
    (hz_le_v 0 (le_refl 0) x).trans (hle_one 0 (le_refl 0) x).2
  have hpos_symm : ∀ {mu' q' beta' : ℝ} {f g d_g : ℝ → C(closure Ω, ℝ)} {l_f : closure Ω → ℝ},
      0 < mu' → 0 < q' → 0 < beta' →
      (∀ t ∈ timeInterval ⊤, ∀ x : closure Ω, 0 < f t x ∧ 0 < g t x) →
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, g t x ≤ 1) →
      (∀ x : closure Ω, 0 ≤ l_f x) →
      (∀ x : closure Ω, Tendsto (fun t ↦ f t x) atTop (nhds (l_f x))) →
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω,
        HasDerivWithinAt (fun s ↦ g s x) (d_g t x) (Set.Ici 0) t) →
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω,
        d_g t x = nonlocalDiff Ω J (g t) x - mu' * (f t x) ^ (-q') * (g t x) ^ (-beta')) →
      ∀ x : closure Ω, 0 < l_f x := by
    intro mu' q' beta' f g d_g l_f hmu' hq' hbeta' hfg_pos hg_le1 hlf_nn hlf_lim hdg_hd hdg_rhs x₀
    by_contra hle0
    have hf0 : l_f x₀ = 0 := le_antisymm (not_lt.mp hle0) (hlf_nn x₀)
    let ε₀ : ℝ := (mu' / 2) ^ (1 / q')
    have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos (half_pos hmu') _
    obtain ⟨t₁, ht₁_spec⟩ := Metric.tendsto_atTop.mp (hlf_lim x₀) ε₀ hε₀_pos
    let T₀ : ℝ := max 0 t₁
    have hT₀_nn : 0 ≤ T₀ := le_max_left 0 t₁
    have hf_lt : ∀ t ≥ T₀, f t x₀ < ε₀ := fun t ht ↦ by
      have ht_nn : (0 : ℝ) ≤ t := hT₀_nn.trans ht
      have ht' : t ∈ timeInterval ⊤ := by rwa [timeInterval_top]
      have hd := ht₁_spec t ((le_max_right 0 t₁).trans ht)
      rwa [hf0, Real.dist_eq, sub_zero, abs_of_pos (hfg_pos t ht' x₀).1] at hd
    have hdg_le : ∀ t ≥ T₀, d_g t x₀ ≤ -1 := fun t ht ↦ by
      have ht_nn : (0 : ℝ) ≤ t := hT₀_nn.trans ht
      have ht' : t ∈ timeInterval ⊤ := by rwa [timeInterval_top]
      rw [hdg_rhs t ht_nn x₀]
      have hd_le := nonlocalDiff_le_one_sub hΩ.isBounded hΩ.measurableSet hJ
        (fun y ↦ hg_le1 t ht_nn y) x₀
      have hgb : 1 ≤ (g t x₀) ^ (-beta') := by
        simpa using Real.rpow_le_rpow_of_nonpos (hfg_pos t ht' x₀).2 (hg_le1 t ht_nn x₀)
          (neg_nonpos.mpr hbeta'.le)
      have hfq : 2 ≤ mu' * (f t x₀) ^ (-q') := by
        have h1 : (f t x₀) ^ q' ≤ ε₀ ^ q' :=
          Real.rpow_le_rpow (hfg_pos t ht' x₀).1.le (hf_lt t ht).le hq'.le
        have h2 : ε₀ ^ q' = mu' / 2 := by
          dsimp [ε₀]; rw [← Real.rpow_mul (half_pos hmu').le, one_div_mul_cancel hq'.ne',
            Real.rpow_one]
        rw [h2] at h1
        rw [Real.rpow_neg (hfg_pos t ht' x₀).1.le]
        exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos (hfg_pos t ht' x₀).1 q')).mpr (by linarith)
      have hprod : 2 ≤ mu' * (f t x₀) ^ (-q') * (g t x₀) ^ (-beta') := by nlinarith
      linarith [(hfg_pos t ht' x₀).2]
    have hanti_lin : AntitoneOn (fun t ↦ g t x₀ + t) (Set.Ici T₀) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ d_g t x₀ + 1) (convex_Ici T₀)
        (fun t ht ↦ (((hdg_hd t (hT₀_nn.trans ht) x₀).mono
          (Set.Ici_subset_Ici.mpr hT₀_nn)).add (hasDerivWithinAt_id t _)).continuousWithinAt)
        (fun t ht ↦ (((hdg_hd t (hT₀_nn.trans (interior_subset ht)) x₀).mono
          (Set.Ici_subset_Ici.mpr hT₀_nn)).add (hasDerivWithinAt_id t _)).mono interior_subset)
        (fun t ht ↦ by linarith [hdg_le t (interior_subset ht)])
    have hT₀_le2 : T₀ ≤ T₀ + 2 := by linarith
    have hmem2 : T₀ + 2 ∈ timeInterval ⊤ := by rw [timeInterval_top, Set.mem_Ici]; linarith
    have hle_at := hanti_lin Set.self_mem_Ici hT₀_le2 hT₀_le2
    have hg_pos_2 := (hfg_pos (T₀ + 2) hmem2 x₀).2
    have hg_le1_0 := hg_le1 T₀ hT₀_nn x₀
    dsimp at hle_at; linarith
  have hw_pos : ∀ x : closure Ω, 0 < w_fn x :=
    hpos_symm hp.mu_pos hp.q_pos hp.beta_pos (fun t ht x ↦ ⟨hsol.u_pos ht x, hsol.v_pos ht x⟩)
      (fun t ht x ↦ (hle_one t ht x).2) hw_nn hw_lim (fun t ht x ↦ (hϕψ_hd t ht x).2)
      (fun t ht x ↦ (hϕψ_rhs t ht x).2)
  have hz_pos : ∀ x : closure Ω, 0 < z_fn x :=
    hpos_symm hp.lam_pos hp.p_pos hp.alpha_pos (fun t ht x ↦ ⟨hsol.v_pos ht x, hsol.u_pos ht x⟩)
      (fun t ht x ↦ (hle_one t ht x).1) hz_nn hz_lim (fun t ht x ↦ (hϕψ_hd t ht x).1)
      (fun t ht x ↦ (hϕψ_rhs t ht x).1)
  have hw_meas : Measurable w_fn := Measurable.iInf fun n ↦ (u₁ n).continuous.measurable
  have hz_meas : Measurable z_fn := Measurable.iInf fun n ↦ (v₁ n).continuous.measurable
  let int_w : closure Ω → ℝ := fun x ↦ ∫ y : closure Ω, J (x.1 - y.1) * w_fn y ∂domainMeasure Ω
  let int_z : closure Ω → ℝ := fun x ↦ ∫ y : closure Ω, J (x.1 - y.1) * z_fn y ∂domainMeasure Ω
  have hk_lim : ∀ {f : ℝ → C(closure Ω, ℝ)} {l_f : closure Ω → ℝ},
      (∀ t ∈ timeInterval ⊤, ∀ y : closure Ω, 0 < f t y) →
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ y : closure Ω, f t y ≤ 1) →
      (∀ y : closure Ω, Tendsto (fun t ↦ f t y) atTop (nhds (l_f y))) →
      ∀ x : closure Ω, Tendsto (fun t ↦ kernelOp Ω hΩ.isBounded J hJ.continuous (f t) x)
        atTop (nhds (∫ y : closure Ω, J (x.1 - y.1) * l_f y ∂domainMeasure Ω)) := by
    intro f l_f hf_pos hf_le1 hfl x
    have heq : (fun t ↦ kernelOp Ω hΩ.isBounded J hJ.continuous (f t) x) =
        fun t ↦ ∫ y : closure Ω, J (x.1 - y.1) * f t y ∂domainMeasure Ω :=
      funext fun t ↦ kernelOp_def Ω hΩ.isBounded J hJ.continuous (f t) x
    rw [heq]
    exact tendsto_integral_filter_of_dominated_convergence
      (F := fun t (y : closure Ω) ↦ J (x.1 - y.1) * f t y) (fun _ ↦ J 0)
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦
        ((hJ.continuous.comp (continuous_const.sub continuous_subtype_val)).mul
          (f t).continuous).aestronglyMeasurable)
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ .of_forall fun y ↦ by
        have ht' : t ∈ timeInterval ⊤ := by rwa [timeInterval_top]
        rw [Real.norm_of_nonneg (mul_nonneg (hJ.nonneg _) (hf_pos t ht' y).le)]
        exact (mul_le_of_le_one_right (hJ.nonneg _) (hf_le1 t ht y)).trans
          (hJ.antitone_norm (by simp)))
      (integrable_const (J 0)) (.of_forall fun y ↦ (hfl y).const_mul (J (x.1 - y.1)))
  have hint_u_lim := hk_lim (fun t ht x ↦ hsol.u_pos ht x) (fun t ht x ↦ (hle_one t ht x).1) hw_lim
  have hint_v_lim := hk_lim (fun t ht x ↦ hsol.v_pos ht x) (fun t ht x ↦ (hle_one t ht x).2) hz_lim
  have htendsto_zero_of_deriv : ∀ {f f' : ℝ → ℝ} {L : ℝ},
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t) →
      (∃ l : ℝ, Tendsto f atTop (nhds l)) →
      Tendsto f' atTop (nhds L) → L = 0 := by
    have h_neg : ∀ {g g' : ℝ → ℝ} {M : ℝ},
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Set.Ici 0) t) →
        (∃ l : ℝ, Tendsto g atTop (nhds l)) →
        Tendsto g' atTop (nhds M) → M < 0 → False := by
      intro g g' M hgd ⟨l, hgl⟩ hg'M hlt
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hg'M (-M / 2) (by linarith)
      let T₀ : ℝ := max 0 T₁
      have hT₀ : 0 ≤ T₀ := le_max_left 0 T₁
      have hanti : AntitoneOn (fun t ↦ g t - (M / 2) * t) (Set.Ici T₀) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T₀)
          (fun t ht ↦ (((hgd t (hT₀.trans ht)).mono (Set.Ici_subset_Ici.mpr hT₀)).sub
            (((hasDerivAt_id t).const_mul (M / 2)).hasDerivWithinAt)).continuousWithinAt)
          (fun t ht ↦ (((hgd t (hT₀.trans (interior_subset ht))).mono
            (Set.Ici_subset_Ici.mpr hT₀)).sub
            (((hasDerivAt_id t).const_mul (M / 2)).hasDerivWithinAt)).mono interior_subset)
          fun t ht ↦ by
            have hd := hT₁ t ((le_max_right 0 T₁).trans (interior_subset ht))
            rw [Real.dist_eq, abs_lt] at hd; linarith
      obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hgl 1 zero_lt_one
      let T_end : ℝ := max T₀ T₂ + (|g T₀ - l| + 4) / (-M / 2)
      have hTe_ge_T₀ : T₀ ≤ T_end := (le_max_left T₀ T₂).trans
        (le_add_of_nonneg_right (div_nonneg (by positivity) (by linarith)))
      have hTe_ge_T₂ : T₂ ≤ T_end := (le_max_right T₀ T₂).trans
        (le_add_of_nonneg_right (div_nonneg (by positivity) (by linarith)))
      have hle_m := hanti Set.self_mem_Ici hTe_ge_T₀ hTe_ge_T₀
      have hd_end := hT₂ T_end hTe_ge_T₂
      rw [Real.dist_eq, abs_lt] at hd_end
      have hmul : (-M / 2) * (T_end - T₀) ≥ |g T₀ - l| + 4 := by
        have hdiff : T_end - T₀ ≥ (|g T₀ - l| + 4) / (-M / 2) := by
          dsimp [T_end]; linarith [le_max_left T₀ T₂]
        have h1 := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ -M / 2 by linarith)
        rwa [mul_div_cancel₀ _ (by linarith)] at h1
      dsimp at hle_m; linarith [le_abs_self (g T₀ - l), neg_abs_le (g T₀ - l)]
    intro f f' L hfd ⟨l, hfl⟩ hf'L
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h_neg hfd ⟨l, hfl⟩ hf'L hlt
    · exact h_neg (fun t ht ↦ (hfd t ht).neg) ⟨-l, hfl.neg⟩ hf'L.neg (by linarith)
  have hϕ_lim0 : ∀ x : closure Ω, Tendsto (fun t ↦ ϕ t x) atTop (nhds 0) ∧
      int_w x + complementIntegral Ω J x.1 =
        w_fn x + lam * (z_fn x) ^ (-p) * (w_fn x) ^ (-alpha) := by
    intro x
    let L_u : ℝ := int_w x + complementIntegral Ω J x.1 - w_fn x -
      lam * (z_fn x) ^ (-p) * (w_fn x) ^ (-alpha)
    have hlim_rhs : Tendsto (fun t ↦ ϕ t x) atTop (nhds L_u) := by
      refine Filter.Tendsto.congr' ?_ ((((hint_u_lim x).add tendsto_const_nhds).sub
        (hw_lim x)).sub (((hz_lim x).rpow_const (Or.inl (hz_pos x).ne')).const_mul lam |>.mul
          ((hw_lim x).rpow_const (Or.inl (hw_pos x).ne'))))
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [(hϕψ_rhs t ht x).1, nonlocalDiff_def, kernelOp_apply]
    have hL0 := htendsto_zero_of_deriv (fun t ht ↦ (hϕψ_hd t ht x).1) ⟨w_fn x, hw_lim x⟩ hlim_rhs
    exact ⟨hL0 ▸ hlim_rhs, by dsimp [L_u] at hL0; linarith⟩
  have hψ_lim0 : ∀ x : closure Ω, Tendsto (fun t ↦ ψ t x) atTop (nhds 0) ∧
      int_z x + complementIntegral Ω J x.1 =
        z_fn x + mu * (w_fn x) ^ (-q) * (z_fn x) ^ (-beta) := by
    intro x
    let L_v : ℝ := int_z x + complementIntegral Ω J x.1 - z_fn x -
      mu * (w_fn x) ^ (-q) * (z_fn x) ^ (-beta)
    have hlim_rhs : Tendsto (fun t ↦ ψ t x) atTop (nhds L_v) := by
      refine Filter.Tendsto.congr' ?_ ((((hint_v_lim x).add tendsto_const_nhds).sub
        (hz_lim x)).sub (((hw_lim x).rpow_const (Or.inl (hw_pos x).ne')).const_mul mu |>.mul
          ((hz_lim x).rpow_const (Or.inl (hz_pos x).ne'))))
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [(hϕψ_rhs t ht x).2, nonlocalDiff_def, kernelOp_apply]
    have hL0 := htendsto_zero_of_deriv (fun t ht ↦ (hϕψ_hd t ht x).2) ⟨z_fn x, hz_lim x⟩ hlim_rhs
    exact ⟨hL0 ▸ hlim_rhs, by dsimp [L_v] at hL0; linarith⟩
  have hϕψ_strict_neg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, ϕ t x < 0 ∧ ψ t x < 0 := by
    have hexp_bound : ∀ {d : ℝ → C(closure Ω, ℝ)} {c : ℝ}, 0 < c →
        (∀ s ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, d s x ≤ 0) →
        (∀ x : closure Ω, d 0 x = -c) →
        (∀ s ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, ∃ rhs : ℝ,
          HasDerivWithinAt (fun τ ↦ d τ x) rhs (Set.Ici 0) s ∧
          rhs ≤ kernelOp Ω hΩ.isBounded J hJ.continuous (d s) x - d s x) →
        ∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, d t x < 0 := by
      intro d c hc hd_le hd0 hd_ode t ht x
      let rhs_fn : ℝ → ℝ := fun s ↦
        if hs : s ∈ Set.Ici (0 : ℝ) then (hd_ode s hs x).choose else 0
      have hd_s : ∀ s ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun τ ↦ d τ x) (rhs_fn s) (Set.Ici 0) s := fun s hs ↦ by
        have h1 := (hd_ode s hs x).choose_spec.1
        dsimp [rhs_fn]; split_ifs; exact h1
      have hanti : AntitoneOn (fun s ↦ Real.exp s * d s x) (Set.Ici 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos
          (f' := fun s ↦ Real.exp s * d s x + Real.exp s * rhs_fn s) (convex_Ici 0)
          (fun s hs ↦ (((Real.hasDerivAt_exp s).hasDerivWithinAt).mul
            (hd_s s hs)).continuousWithinAt)
          (fun s hs ↦ (((Real.hasDerivAt_exp s).hasDerivWithinAt).mul
            (hd_s s (interior_subset hs))).mono interior_subset) fun s hs ↦ by
              have hs' := interior_subset hs
              have hK_le : kernelOp Ω hΩ.isBounded J hJ.continuous (d s) x ≤ 0 := by
                simpa using kernelOp_le_const hΩ.isBounded hJ (fun y ↦ hd_le s hs' y) x
              have hrhs : rhs_fn s ≤ kernelOp Ω hΩ.isBounded J hJ.continuous (d s) x - d s x := by
                have h2 := (hd_ode s hs' x).choose_spec.2
                dsimp [rhs_fn]; split_ifs with h
                · exact h2
                · exact absurd hs' h
              nlinarith [Real.exp_pos s]
      have hle := hanti Set.self_mem_Ici ht ht
      dsimp at hle; rw [Real.exp_zero, one_mul, hd0] at hle
      nlinarith [Real.exp_pos t]
    intro t ht x
    refine ⟨hexp_bound hp.lam_pos (fun s hs y ↦ (hϕψ_le s hs y).1)
        (fun y ↦ by rw [(hϕψ_rhs 0 (le_refl 0) y).1, hsol.u_init, hsol.v_init]
                    simp [nonlocalDiff_const_one hΩ.measurableSet hJ y])
        (fun s hs y ↦ ⟨_, (hϕψ_hd2 s hs y).1, by
          have hts' : s ∈ timeInterval ⊤ := by rwa [timeInterval_top]
          have ha_nn : 0 ≤ lam * alpha * (v₁ s y) ^ (-p) * (u₁ s y) ^ (-alpha - 1) :=
            mul_nonneg (mul_nonneg (mul_nonneg hp.lam_pos.le hp.alpha_pos.le)
              (Real.rpow_nonneg (hsol.v_pos hts' y).le _))
              (Real.rpow_nonneg (hsol.u_pos hts' y).le _)
          have hb_nn : 0 ≤ lam * p * (v₁ s y) ^ (-p - 1) * (u₁ s y) ^ (-alpha) :=
            mul_nonneg (mul_nonneg (mul_nonneg hp.lam_pos.le hp.p_pos.le)
              (Real.rpow_nonneg (hsol.v_pos hts' y).le _))
              (Real.rpow_nonneg (hsol.u_pos hts' y).le _)
          nlinarith [(hϕψ_le s hs y).1, (hϕψ_le s hs y).2]⟩) t ht x,
      hexp_bound hp.mu_pos (fun s hs y ↦ (hϕψ_le s hs y).2)
        (fun y ↦ by rw [(hϕψ_rhs 0 (le_refl 0) y).2, hsol.u_init, hsol.v_init]
                    simp [nonlocalDiff_const_one hΩ.measurableSet hJ y])
        (fun s hs y ↦ ⟨_, (hϕψ_hd2 s hs y).2, by
          have hts' : s ∈ timeInterval ⊤ := by rwa [timeInterval_top]
          have hc_nn : 0 ≤ mu * q * (u₁ s y) ^ (-q - 1) * (v₁ s y) ^ (-beta) :=
            mul_nonneg (mul_nonneg (mul_nonneg hp.mu_pos.le hp.q_pos.le)
              (Real.rpow_nonneg (hsol.u_pos hts' y).le _))
              (Real.rpow_nonneg (hsol.v_pos hts' y).le _)
          have hd_nn : 0 ≤ mu * beta * (u₁ s y) ^ (-q) * (v₁ s y) ^ (-beta - 1) :=
            mul_nonneg (mul_nonneg (mul_nonneg hp.mu_pos.le hp.beta_pos.le)
              (Real.rpow_nonneg (hsol.u_pos hts' y).le _))
              (Real.rpow_nonneg (hsol.v_pos hts' y).le _)
          nlinarith [(hϕψ_le s hs y).1, (hϕψ_le s hs y).2]⟩) t ht x⟩
  have hjac_pos_time : ∀ x₀ : closure Ω, ∀ t₀ ∈ Set.Ici (0 : ℝ),
      0 < 1 - mu * beta * (u₁ t₀ x₀) ^ (-q) * (v₁ t₀ x₀) ^ (-beta - 1) ∧
      0 < stationaryDet lam mu p q alpha beta (u₁ t₀ x₀) (v₁ t₀ x₀) := by
    intro x₀ t₀ ht₀
    have ht₀' : t₀ ∈ timeInterval ⊤ := by rwa [timeInterval_top]
    let a₀ : ℝ := lam * alpha * (v₁ t₀ x₀) ^ (-p) * (u₁ t₀ x₀) ^ (-alpha - 1)
    let b₀ : ℝ := lam * p * (v₁ t₀ x₀) ^ (-p - 1) * (u₁ t₀ x₀) ^ (-alpha)
    let c₀ : ℝ := mu * q * (u₁ t₀ x₀) ^ (-q - 1) * (v₁ t₀ x₀) ^ (-beta)
    let d₀ : ℝ := mu * beta * (u₁ t₀ x₀) ^ (-q) * (v₁ t₀ x₀) ^ (-beta - 1)
    have hcoeff_mono : ∀ (C r s t : ℝ), 0 ≤ C → 0 ≤ r → 0 ≤ s → t ∈ Set.Ici t₀ →
        C * (v₁ t₀ x₀) ^ (-r) * (u₁ t₀ x₀) ^ (-s) ≤ C * (v₁ t x₀) ^ (-r) * (u₁ t x₀) ^ (-s) := by
      intro C r s t hC hr hs ht
      have ht_nn : t ∈ Set.Ici (0 : ℝ) := ht₀.trans ht
      have ht' : t ∈ timeInterval ⊤ := by rwa [timeInterval_top]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hsol.v_pos ht' x₀) (hv_anti x₀ ht₀ ht_nn ht) (by linarith))
          hC)
        (Real.rpow_le_rpow_of_nonpos (hsol.u_pos ht' x₀) (hu_anti x₀ ht₀ ht_nn ht) (by linarith))
        (Real.rpow_nonneg (hsol.u_pos ht₀' x₀).le _)
        (mul_nonneg hC (Real.rpow_nonneg (hsol.v_pos ht' x₀).le _))
    have hcoeff_mono' : ∀ (C r s t : ℝ), 0 ≤ C → 0 ≤ r → 0 ≤ s → t ∈ Set.Ici t₀ →
        C * (u₁ t₀ x₀) ^ (-r) * (v₁ t₀ x₀) ^ (-s) ≤ C * (u₁ t x₀) ^ (-r) * (v₁ t x₀) ^ (-s) := by
      intro C r s t hC hr hs ht
      have ht_nn : t ∈ Set.Ici (0 : ℝ) := ht₀.trans ht
      have ht' : t ∈ timeInterval ⊤ := by rwa [timeInterval_top]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hsol.u_pos ht' x₀) (hu_anti x₀ ht₀ ht_nn ht) (by linarith))
          hC)
        (Real.rpow_le_rpow_of_nonpos (hsol.v_pos ht' x₀) (hv_anti x₀ ht₀ ht_nn ht) (by linarith))
        (Real.rpow_nonneg (hsol.v_pos ht₀' x₀).le _)
        (mul_nonneg hC (Real.rpow_nonneg (hsol.u_pos ht' x₀).le _))
    have hres := det_and_diag_pos_of_decaying_pos_subsolution
      (a₀ := a₀) (b₀ := b₀) (c₀ := c₀) (d₀ := d₀)
      (mul_pos (mul_pos (mul_pos hp.lam_pos hp.alpha_pos)
        (Real.rpow_pos_of_pos (hsol.v_pos ht₀' x₀) _))
        (Real.rpow_pos_of_pos (hsol.u_pos ht₀' x₀) _))
      (mul_pos (mul_pos (mul_pos hp.lam_pos hp.p_pos)
        (Real.rpow_pos_of_pos (hsol.v_pos ht₀' x₀) _))
        (Real.rpow_pos_of_pos (hsol.u_pos ht₀' x₀) _))
      (mul_pos (mul_pos (mul_pos hp.mu_pos hp.q_pos)
        (Real.rpow_pos_of_pos (hsol.u_pos ht₀' x₀) _))
        (Real.rpow_pos_of_pos (hsol.v_pos ht₀' x₀) _))
      (mul_pos (mul_pos (mul_pos hp.mu_pos hp.beta_pos)
        (Real.rpow_pos_of_pos (hsol.u_pos ht₀' x₀) _))
        (Real.rpow_pos_of_pos (hsol.v_pos ht₀' x₀) _))
      (U := fun t ↦ -ϕ t x₀) (V := fun t ↦ -ψ t x₀)
      (neg_pos.mpr (hϕψ_strict_neg t₀ ht₀ x₀).1) (neg_pos.mpr (hϕψ_strict_neg t₀ ht₀ x₀).2)
      (fun t ht ↦ ⟨neg_nonneg.mpr (hϕψ_le t (ht₀.trans ht) x₀).1,
                   neg_nonneg.mpr (hϕψ_le t (ht₀.trans ht) x₀).2⟩)
      (fun t ht ↦ ((hϕψ_hd2 t (ht₀.trans ht) x₀).1.neg).mono (Set.Ici_subset_Ici.mpr ht₀))
      (fun t ht ↦ ((hϕψ_hd2 t (ht₀.trans ht) x₀).2.neg).mono (Set.Ici_subset_Ici.mpr ht₀))
      (fun t ht ↦ by
        have ht_nn := ht₀.trans ht
        have hK_le : kernelOp Ω hΩ.isBounded J hJ.continuous (ϕ t) x₀ ≤ 0 := by
          simpa using kernelOp_le_const hΩ.isBounded hJ (fun y ↦ (hϕψ_le t ht_nn y).1) x₀
        have ha := hcoeff_mono (lam * alpha) p (alpha + 1) t
          (mul_nonneg hp.lam_pos.le hp.alpha_pos.le) hp.p_pos.le (by linarith [hp.alpha_pos]) ht
        have hb := hcoeff_mono (lam * p) (p + 1) alpha t
          (mul_nonneg hp.lam_pos.le hp.p_pos.le) (by linarith [hp.p_pos]) hp.alpha_pos.le ht
        have he1 : -(p + 1) = -p - 1 := by ring
        have he2 : -(alpha + 1) = -alpha - 1 := by ring
        rw [he2] at ha; rw [he1] at hb
        dsimp [a₀, b₀]
        nlinarith [(hϕψ_le t ht_nn x₀).1, (hϕψ_le t ht_nn x₀).2])
      (fun t ht ↦ by
        have ht_nn := ht₀.trans ht
        have hK_le : kernelOp Ω hΩ.isBounded J hJ.continuous (ψ t) x₀ ≤ 0 := by
          simpa using kernelOp_le_const hΩ.isBounded hJ (fun y ↦ (hϕψ_le t ht_nn y).2) x₀
        have hc := hcoeff_mono' (mu * q) (q + 1) beta t
          (mul_nonneg hp.mu_pos.le hp.q_pos.le) (by linarith [hp.q_pos]) hp.beta_pos.le ht
        have hd := hcoeff_mono' (mu * beta) q (beta + 1) t
          (mul_nonneg hp.mu_pos.le hp.beta_pos.le) hp.q_pos.le (by linarith [hp.beta_pos]) ht
        have he1 : -(q + 1) = -q - 1 := by ring
        have he2 : -(beta + 1) = -beta - 1 := by ring
        rw [he1] at hc; rw [he2] at hd
        dsimp [c₀, d₀]
        nlinarith [(hϕψ_le t ht_nn x₀).1, (hϕψ_le t ht_nn x₀).2])
      (by simpa using (hϕ_lim0 x₀).1.neg) (by simpa using (hψ_lim0 x₀).1.neg)
    have hbc_eq : b₀ * c₀ =
        lam * mu * p * q * (v₁ t₀ x₀) ^ (-p - beta - 1) * (u₁ t₀ x₀) ^ (-q - alpha - 1) := by
      dsimp [b₀, c₀]
      have hv_sp : (v₁ t₀ x₀) ^ (-p - 1) * (v₁ t₀ x₀) ^ (-beta) = (v₁ t₀ x₀) ^ (-p - beta - 1) := by
        rw [← Real.rpow_add (hsol.v_pos ht₀' x₀)]; congr 1; ring
      have hu_sp : (u₁ t₀ x₀) ^ (-alpha) * (u₁ t₀ x₀) ^ (-q - 1) =
          (u₁ t₀ x₀) ^ (-q - alpha - 1) := by
        rw [← Real.rpow_add (hsol.u_pos ht₀' x₀)]; congr 1; ring
      calc lam * p * (v₁ t₀ x₀) ^ (-p - 1) * (u₁ t₀ x₀) ^ (-alpha) *
            (mu * q * (u₁ t₀ x₀) ^ (-q - 1) * (v₁ t₀ x₀) ^ (-beta))
          = lam * mu * p * q * ((v₁ t₀ x₀) ^ (-p - 1) * (v₁ t₀ x₀) ^ (-beta)) *
              ((u₁ t₀ x₀) ^ (-alpha) * (u₁ t₀ x₀) ^ (-q - 1)) := by ring
        _ = lam * mu * p * q * (v₁ t₀ x₀) ^ (-p - beta - 1) * (u₁ t₀ x₀) ^ (-q - alpha - 1) := by
            rw [hv_sp, hu_sp]
    rw [hbc_eq] at hres
    unfold stationaryDet; dsimp [a₀, d₀] at hres; exact hres
  have hjac_lim : ∀ x₀ : closure Ω,
      0 ≤ 1 - mu * beta * (w_fn x₀) ^ (-q) * (z_fn x₀) ^ (-beta - 1) ∧
      0 ≤ stationaryDet lam mu p q alpha beta (w_fn x₀) (z_fn x₀) := fun x₀ ↦
    ⟨ge_of_tendsto (tendsto_const_nhds.sub
        ((((hw_lim x₀).rpow_const (Or.inl (hw_pos x₀).ne')).const_mul (mu * beta)).mul
          ((hz_lim x₀).rpow_const (Or.inl (hz_pos x₀).ne'))))
        (Filter.eventually_ge_atTop 0 |>.mono fun t ht ↦ (hjac_pos_time x₀ t ht).1.le),
     ge_of_tendsto (tendsto_stationaryDet tendsto_const_nhds tendsto_const_nhds
        (hw_lim x₀) (hz_lim x₀) (hw_pos x₀).ne' (hz_pos x₀).ne')
        (Filter.eventually_ge_atTop 0 |>.mono fun t ht ↦ (hjac_pos_time x₀ t ht).2.le)⟩
  obtain ⟨w, z, hwz_eq, hstat⟩ := stationary_of_measurable_eq_and_jac_nonneg hΩ hJ hp
    hw_meas hz_meas hw_pos hz_pos hw_le1 hz_le1
    (fun x ↦ (hϕ_lim0 x).2) (fun x ↦ (hψ_lim0 x).2)
    (fun x ↦ (hjac_lim x).1) (fun x ↦ (hjac_lim x).2)
  have hw_fun : (fun x ↦ w x) = w_fn := funext fun x ↦ (hwz_eq x).1
  have hz_fun : (fun x ↦ z x) = z_fn := funext fun x ↦ (hwz_eq x).2
  refine ⟨w, z, hstat,
    fun t ht x ↦ ⟨(hwz_eq x).1.trans_le (hw_le_u t ht x), (hwz_eq x).2.trans_le (hz_le_v t ht x)⟩,
    dini_uniform_of_antitoneOn hu_anti (fun t ht x ↦ (hwz_eq x).1.trans_le (hw_le_u t ht x))
      (fun x ↦ (hwz_eq x).1.symm ▸ hw_lim x),
    dini_uniform_of_antitoneOn hv_anti (fun t ht x ↦ (hwz_eq x).2.trans_le (hz_le_v t ht x))
      (fun x ↦ (hwz_eq x).2.symm ▸ hz_lim x),
    fun x ↦ by rw [(hwz_eq x).1, (hwz_eq x).2]; exact hjac_lim x⟩

/-- Lemma 3.2(ii) (`lema.1quencheatodo`): if $(u_1, v_1)$ is a globally defined classical solution
on $[0, \infty)$ with unit initial data $(1, 1)$, then there exists a stationary solution $(w, z)$
such that $w(x) \le u_1(x, t)$ and $z(x) \le v_1(x, t)$ for all $(x, t) \in \overline{\Omega}
\times [0, \infty)$ and $(u_1(\cdot, t), v_1(\cdot, t)) \to (w, z)$ uniformly on
$\overline{\Omega}$ as $t \to \infty$. -/
theorem unit_init_global_converges_to_stationary {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₁ v₁ : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta 1 1 ⊤ u₁ v₁) :
    ∃ w z : C(closure Ω, ℝ),
      IsStationarySolution Ω J lam mu p q alpha beta w z ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ x : closure Ω, w x ≤ u₁ t x ∧ z x ≤ v₁ t x) ∧
      Tendsto u₁ atTop (nhds w) ∧
      Tendsto v₁ atTop (nhds z) := by
  obtain ⟨w, z, hstat, hle, hlim_u, hlim_v, -⟩ :=
    unit_init_global_converges_with_jac hΩ hJ hp hsol
  exact ⟨w, z, hstat, hle, hlim_u, hlim_v⟩

end UnitInitGlobal

/-! ### Section 1.1: Existence and Quenching Parameter Dichotomy (Theorem 1.1) -/

section ExistenceDichotomy

/-- Maximal stationary solution $(w, z) \in C(\overline{\Omega}) \times C(\overline{\Omega})$ of
system (1.1): a stationary solution dominating every stationary solution $(w', z')$ for the same
parameters $(\lambda, \mu)$. -/
def IsMaximalStationarySolution {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ)
    (w z : C(closure Ω, ℝ)) : Prop :=
  IsStationarySolution Ω J lam mu p q alpha beta w z ∧
  ∀ w' z' : C(closure Ω, ℝ), IsStationarySolution Ω J lam mu p q alpha beta w' z' →
    ∀ x : closure Ω, w' x ≤ w x ∧ z' x ≤ z x

/-- Characterization of `IsMaximalStationarySolution`. -/
@[simp, grind =]
theorem isMaximalStationarySolution_iff {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ)
    (w z : C(closure Ω, ℝ)) :
    IsMaximalStationarySolution Ω J lam mu p q alpha beta w z ↔
      IsStationarySolution Ω J lam mu p q alpha beta w z ∧
      ∀ w' z' : C(closure Ω, ℝ), IsStationarySolution Ω J lam mu p q alpha beta w' z' →
        ∀ x : closure Ω, w' x ≤ w x ∧ z' x ≤ z x := Iff.rfl

/-- The uniform limit $(w, z)$ of the global unit-initial-data solution $(u_1, v_1)$ is the
maximal stationary solution for $(\lambda, \mu)$. -/
theorem unit_init_global_maximal_stationary {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₁ v₁ : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta 1 1 ⊤ u₁ v₁)
    {w z : C(closure Ω, ℝ)}
    (hstat : IsStationarySolution Ω J lam mu p q alpha beta w z)
    (hlim_u : Tendsto u₁ atTop (nhds w)) (hlim_v : Tendsto v₁ atTop (nhds z)) :
    IsMaximalStationarySolution Ω J lam mu p q alpha beta w z := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  refine ⟨hstat, fun w' z' hs' x ↦ ?_⟩
  have hbnd' := stationarySolution_bounds hΩ hJ hp hs'
  have hcomp := comparison_principle hΩ hJ hp hsol.isSupersolution_of_zero
    (hs'.isSubsolution hΩ.isBounded (fun _ ↦ ⟨le_rfl, le_rfl⟩) 0 ⊤ (WithTop.coe_lt_top 0))
    (fun y ↦ ⟨(hbnd' y).2.1, (hbnd' y).2.2.2⟩)
  have hu_pt : Tendsto (fun t ↦ u₁ t x) atTop (nhds (w x)) :=
    ((ContinuousMap.evalCLM ℝ x).continuous.tendsto w).comp hlim_u
  have hv_pt : Tendsto (fun t ↦ v₁ t x) atTop (nhds (z x)) :=
    ((ContinuousMap.evalCLM ℝ x).continuous.tendsto z).comp hlim_v
  refine ⟨ge_of_tendsto hu_pt (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_),
          ge_of_tendsto hv_pt (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)⟩
  · have ht' : t ∈ shiftedTimeInterval 0 (min (⊤ : WithTop ℝ) ⊤) := by
      rw [min_self, shiftedTimeInterval_top]; exact ht
    exact (hcomp t ht' x).1
  · have ht' : t ∈ shiftedTimeInterval 0 (min (⊤ : WithTop ℝ) ⊤) := by
      rw [min_self, shiftedTimeInterval_top]; exact ht
    exact (hcomp t ht' x).2

/-- For every $(\lambda, \mu) \in (0, \infty)^2$, small positive constant initial data produce a
finite-time quenching classical solution via Lemma 2.4. -/
private lemma exists_quenching_of_pos_params {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta) :
    ∃ (u₀ v₀ : C(closure Ω, ℝ)) (T_fin : ℝ) (u v : ℝ → C(closure Ω, ℝ)),
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ (T_fin : WithTop ℝ) u v ∧
      Quenches T_fin u v := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  obtain ⟨pt, hpt⟩ := hΩ.nonempty_closure
  let x₀ : closure Ω := ⟨pt, hpt⟩
  let c : ℝ := min (1 / 2) (min ((mu / 2) ^ (1 / q)) ((lam / 2) ^ (1 / p)))
  have hc_pos : 0 < c := lt_min (by norm_num)
    (lt_min (Real.rpow_pos_of_pos (half_pos hp.mu_pos) _)
      (Real.rpow_pos_of_pos (half_pos hp.lam_pos) _))
  have hc_le1 : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let u₀ : C(closure Ω, ℝ) := ContinuousMap.const _ c
  let v₀ : C(closure Ω, ℝ) := ContinuousMap.const _ c
  have hnorm_u : ‖u₀‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro y; simp [u₀, Real.norm_of_nonneg hc_pos.le, hc_le1]
  have hnorm_v : ‖v₀‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro y; simp [v₀, Real.norm_of_nonneg hc_pos.le, hc_le1]
  have hmax_u : max 1 ‖u₀‖ = 1 := max_eq_left hnorm_u
  have hmax_v : max 1 ‖v₀‖ = 1 := max_eq_left hnorm_v
  have hu₀_small : u₀ x₀ ≤ (mu / ((max 1 ‖v₀‖) ^ (1 + beta) + 1)) ^ (1 / q) := by
    rw [hmax_v, Real.one_rpow]; norm_num; rw [← one_div]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hv₀_small : v₀ x₀ ≤ (lam / ((max 1 ‖u₀‖) ^ (1 + alpha) + 1)) ^ (1 / p) := by
    rw [hmax_u, Real.one_rpow]; norm_num; rw [← one_div]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hwp := (afjWellPosednessHypothesis_iff Ω J lam mu p q alpha beta).mp
    (afjWellPosedness Ω J lam mu p q alpha beta)
  obtain ⟨T, u, v, hsol, hdich, -⟩ := hwp hΩ hJ hp u₀ v₀ (fun _ ↦ ⟨hc_pos, hc_pos⟩)
  have hT_le := (finite_time_quenching_of_small_point hΩ hJ hp zero_lt_one x₀
    hu₀_small hv₀_small hsol).2.2
  rcases hdich with rfl | ⟨T_fin, rfl, hq⟩
  · simp at hT_le
  · exact ⟨u₀, v₀, T_fin, u, v, hsol, hq⟩

/-- Downward existence, dominance, and Jacobian nonnegativity for maximal stationary solutions
when $0 < \lambda_1 \le \lambda_2$ and $0 < \mu_1 \le \mu_2$. -/
private lemma downward_maximal_stationary {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam₁ mu₁ lam₂ mu₂ p q alpha beta : ℝ}
    (hp₁ : IsPosParams lam₁ mu₁ p q alpha beta)
    (hle_lam : lam₁ ≤ lam₂) (hle_mu : mu₁ ≤ mu₂)
    {w₂ z₂ : C(closure Ω, ℝ)}
    (hs₂ : IsStationarySolution Ω J lam₂ mu₂ p q alpha beta w₂ z₂) :
    ∃ w₁ z₁ : C(closure Ω, ℝ),
      IsMaximalStationarySolution Ω J lam₁ mu₁ p q alpha beta w₁ z₁ ∧
      (∀ x : closure Ω, w₂ x ≤ w₁ x ∧ z₂ x ≤ z₁ x) ∧
      (∀ x : closure Ω, 0 ≤ 1 - mu₁ * beta * (w₁ x) ^ (-q) * (z₁ x) ^ (-beta - 1) ∧
        0 ≤ stationaryDet lam₁ mu₁ p q alpha beta (w₁ x) (z₁ x)) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hp₂ : IsPosParams lam₂ mu₂ p q alpha beta :=
    (isPosParams_iff _ _ _ _ _ _).mpr ⟨lt_of_lt_of_le hp₁.lam_pos hle_lam,
      lt_of_lt_of_le hp₁.mu_pos hle_mu, hp₁.p_pos, hp₁.q_pos, hp₁.alpha_pos, hp₁.beta_pos⟩
  obtain ⟨hs₂_pos, hs₂_eq⟩ := (isStationarySolution_iff _ _ _ _ _ _ _ _ _ _).mp hs₂
  have hbnd₂ := stationarySolution_bounds hΩ hJ hp₂ hs₂
  have hwp := (afjWellPosednessHypothesis_iff Ω J lam₁ mu₁ p q alpha beta).mp
    (afjWellPosedness Ω J lam₁ mu₁ p q alpha beta)
  obtain ⟨T, u₁, v₁, hsol₁, hdich, -⟩ := hwp hΩ hJ hp₁ 1 1 (fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩)
  have hsub₂ : IsSubsolution Ω hΩ.isBounded J lam₁ mu₁ p q alpha beta 1 1 0 T
      (fun _ ↦ w₂) (fun _ ↦ z₂) := by
    refine (isSubsolution_iff Ω hΩ.isBounded J lam₁ mu₁ p q alpha beta 1 1 0 T
      (fun _ ↦ w₂) (fun _ ↦ z₂)).mpr
      ⟨hsol₁.pos_time, contDiffOn_const, fun x ↦ ⟨(hbnd₂ x).2.1, (hbnd₂ x).2.2.2⟩,
       fun _ _ ↦ hs₂_pos, fun t ht x ↦ ?_⟩
    have hudiff := uniqueDiffOn_shiftedTimeInterval hsol₁.pos_time t ht
    have hcw : derivWithin (fun _ : ℝ ↦ w₂ x) (shiftedTimeInterval 0 T) t = 0 :=
      (hasDerivWithinAt_const t _ (w₂ x)).derivWithin hudiff
    have hcz : derivWithin (fun _ : ℝ ↦ z₂ x) (shiftedTimeInterval 0 T) t = 0 :=
      (hasDerivWithinAt_const t _ (z₂ x)).derivWithin hudiff
    have h1 : lam₁ * (z₂ x) ^ (-p) * (w₂ x) ^ (-alpha) ≤
        lam₂ * (z₂ x) ^ (-p) * (w₂ x) ^ (-alpha) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle_lam (Real.rpow_nonneg (hs₂_pos x).2.le _))
        (Real.rpow_nonneg (hs₂_pos x).1.le _)
    have h2 : mu₁ * (w₂ x) ^ (-q) * (z₂ x) ^ (-beta) ≤
        mu₂ * (w₂ x) ^ (-q) * (z₂ x) ^ (-beta) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle_mu (Real.rpow_nonneg (hs₂_pos x).1.le _))
        (Real.rpow_nonneg (hs₂_pos x).2.le _)
    rw [hcw, hcz]
    exact ⟨by linarith [(hs₂_eq x).1], by linarith [(hs₂_eq x).2]⟩
  have hcomp := comparison_principle hΩ hJ hp₁ hsol₁.isSupersolution_of_zero hsub₂
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hT_top : T = ⊤ := by
    rcases hdich with rfl | ⟨T_fin, rfl, hq⟩
    · rfl
    · exfalso
      let m₀ : ℝ := min (spatialMin w₂) (spatialMin z₂)
      have hm₀ : 0 < m₀ :=
        lt_min (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded _ fun x ↦ (hs₂_pos x).1)
          (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded _ fun x ↦ (hs₂_pos x).2)
      have hev : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin),
          m₀ ≤ min (spatialMin (u₁ t)) (spatialMin (v₁ t)) := by
        filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds hq.pos_time), self_mem_nhdsWithin]
          with t ht0 htT
        have ht_sh : t ∈ shiftedTimeInterval 0 (min (T_fin : WithTop ℝ) (T_fin : WithTop ℝ)) := by
          rw [min_self, shiftedTimeInterval_coe]; exact ⟨ht0, htT⟩
        exact min_le_min (spatialMin_mono hΩ.nonempty hΩ.isBounded fun x ↦ (hcomp t ht_sh x).1)
          (spatialMin_mono hΩ.nonempty hΩ.isBounded fun x ↦ (hcomp t ht_sh x).2)
      obtain ⟨t_bad, hge, hlt⟩ :=
        (hev.and_frequently (((quenches_iff T_fin u₁ v₁).mp hq).2.2 m₀ hm₀)).exists
      linarith
  subst hT_top
  obtain ⟨w₁, z₁, hs₁, hle₁, hlim_u, hlim_v, hjac₁⟩ :=
    unit_init_global_converges_with_jac hΩ hJ hp₁ hsol₁
  refine ⟨w₁, z₁, unit_init_global_maximal_stationary hΩ hJ hp₁ hsol₁ hs₁ hlim_u hlim_v,
    fun x ↦ ?_, hjac₁⟩
  have hu_pt : Tendsto (fun t ↦ u₁ t x) atTop (nhds (w₁ x)) :=
    ((ContinuousMap.evalCLM ℝ x).continuous.tendsto w₁).comp hlim_u
  have hv_pt : Tendsto (fun t ↦ v₁ t x) atTop (nhds (z₁ x)) :=
    ((ContinuousMap.evalCLM ℝ x).continuous.tendsto z₁).comp hlim_v
  refine ⟨ge_of_tendsto hu_pt (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_),
          ge_of_tendsto hv_pt (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)⟩
  · have ht' : t ∈ shiftedTimeInterval 0 (min (⊤ : WithTop ℝ) ⊤) := by
      rw [min_self, shiftedTimeInterval_top]; exact ht
    exact (hcomp t ht' x).1
  · have ht' : t ∈ shiftedTimeInterval 0 (min (⊤ : WithTop ℝ) ⊤) := by
      rw [min_self, shiftedTimeInterval_top]; exact ht
    exact (hcomp t ht' x).2

/-- Closedness of the stationary parameter locus in $(0, \infty)^2$ via monotone approximation
from below along $(r_n \lambda, r_n \mu)$ as $r_n \nearrow 1$. -/
private lemma closed_pos_stationary {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {p q alpha beta : ℝ} (hp : 0 < p) (hq : 0 < q) (halpha : 0 < alpha) (hbeta : 0 < beta)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hcl : (lam, mu) ∈ closure {P : ℝ × ℝ | 0 < P.1 ∧ 0 < P.2 ∧
      ∃ w z : C(closure Ω, ℝ), IsStationarySolution Ω J P.1 P.2 p q alpha beta w z}) :
    ∃ w z : C(closure Ω, ℝ), IsStationarySolution Ω J lam mu p q alpha beta w z := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ.isBounded
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_half : ∀ n : ℕ, 1 / 2 ≤ r n := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    dsimp [r]; linarith
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by linarith [hr_half n]
  have hr_lt1 : ∀ n : ℕ, r n < 1 := fun n ↦ by
    have hpos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [r]; linarith
  have hr_mono : Monotone r := fun m n hmn ↦ by
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_le (α := ℝ).mpr hmn]
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) hle
    dsimp [r]; linarith
  have hr_lim : Tendsto r atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 1 < ε * ((n : ℝ) + 2) := by
      have hgt : 1 / ε < (n : ℝ) + 2 := hN₀.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr hn])
      have hmul := (div_lt_iff₀ hε).mp hgt
      linarith
    rw [Real.dist_eq]
    have hdiff : r n - 1 = -(1 / ((n : ℝ) + 2)) := by dsimp [r]; ring
    rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hn_pos), div_lt_iff₀ hn_pos]
    linarith
  have hex_seq : ∀ n : ℕ, ∃ w z : C(closure Ω, ℝ),
      IsMaximalStationarySolution Ω J (r n * lam) (r n * mu) p q alpha beta w z ∧
      (∀ x : closure Ω, 0 ≤ 1 - (r n * mu) * beta * (w x) ^ (-q) * (z x) ^ (-beta - 1) ∧
        0 ≤ stationaryDet (r n * lam) (r n * mu) p q alpha beta (w x) (z x)) := by
    intro n
    let δ : ℝ := min ((1 - r n) * lam) ((1 - r n) * mu)
    have hδ : 0 < δ := lt_min (mul_pos (sub_pos.mpr (hr_lt1 n)) hlam)
      (mul_pos (sub_pos.mpr (hr_lt1 n)) hmu)
    obtain ⟨⟨lam', mu'⟩, hP', hdist⟩ := Metric.mem_closure_iff.mp hcl δ hδ
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hdist
    have hlam_le : r n * lam ≤ lam' := by
      linarith [hdist.1.2, min_le_left ((1 - r n) * lam) ((1 - r n) * mu)]
    have hmu_le : r n * mu ≤ mu' := by
      linarith [hdist.2.2, min_le_right ((1 - r n) * lam) ((1 - r n) * mu)]
    obtain ⟨w', z', hs'⟩ := hP'.2.2
    have hpn : IsPosParams (r n * lam) (r n * mu) p q alpha beta :=
      (isPosParams_iff _ _ _ _ _ _).mpr
        ⟨mul_pos (hr_pos n) hlam, mul_pos (hr_pos n) hmu, hp, hq, halpha, hbeta⟩
    obtain ⟨w, z, hmax, -, hjac⟩ := downward_maximal_stationary hΩ hJ hpn hlam_le hmu_le hs'
    exact ⟨w, z, hmax, hjac⟩
  choose w_seq z_seq hwz_seq using hex_seq
  have hwz_anti : ∀ {m n : ℕ}, m ≤ n → ∀ x : closure Ω,
      w_seq n x ≤ w_seq m x ∧ z_seq n x ≤ z_seq m x := by
    intro m n hmn x
    have hpm : IsPosParams (r m * lam) (r m * mu) p q alpha beta :=
      (isPosParams_iff _ _ _ _ _ _).mpr
        ⟨mul_pos (hr_pos m) hlam, mul_pos (hr_pos m) hmu, hp, hq, halpha, hbeta⟩
    obtain ⟨w', z', hs', hle', -⟩ := downward_maximal_stationary hΩ hJ hpm
      (mul_le_mul_of_nonneg_right (hr_mono hmn) hlam.le)
      (mul_le_mul_of_nonneg_right (hr_mono hmn) hmu.le)
      (hwz_seq n).1.1
    have hmax_m := (hwz_seq m).1.2 w' z' hs'.1 x
    exact ⟨(hle' x).1.trans hmax_m.1, (hle' x).2.trans hmax_m.2⟩
  let m_w : ℝ := (mu / 2) ^ (1 / q)
  let m_z : ℝ := (lam / 2) ^ (1 / p)
  have hm_w_pos : 0 < m_w := Real.rpow_pos_of_pos (half_pos hmu) _
  have hm_z_pos : 0 < m_z := Real.rpow_pos_of_pos (half_pos hlam) _
  have hwz_bnds : ∀ n : ℕ, ∀ x : closure Ω,
      m_w ≤ w_seq n x ∧ w_seq n x ≤ 1 ∧ m_z ≤ z_seq n x ∧ z_seq n x ≤ 1 := by
    intro n x
    have hpn : IsPosParams (r n * lam) (r n * mu) p q alpha beta :=
      (isPosParams_iff _ _ _ _ _ _).mpr
        ⟨mul_pos (hr_pos n) hlam, mul_pos (hr_pos n) hmu, hp, hq, halpha, hbeta⟩
    obtain ⟨hw_gt, hw_le1, hz_gt, hz_le1⟩ := stationarySolution_bounds hΩ hJ hpn (hwz_seq n).1.1 x
    have hmw_le : m_w ≤ (r n * mu) ^ (1 / q) :=
      Real.rpow_le_rpow (half_pos hmu).le (by nlinarith [hr_half n]) (one_div_nonneg.mpr hq.le)
    have hmz_le : m_z ≤ (r n * lam) ^ (1 / p) :=
      Real.rpow_le_rpow (half_pos hlam).le (by nlinarith [hr_half n]) (one_div_nonneg.mpr hp.le)
    exact ⟨hmw_le.trans hw_gt.le, hw_le1, hmz_le.trans hz_gt.le, hz_le1⟩
  let w_fn : closure Ω → ℝ := fun x ↦ ⨅ n : ℕ, w_seq n x
  let z_fn : closure Ω → ℝ := fun x ↦ ⨅ n : ℕ, z_seq n x
  have hw_lim : ∀ x : closure Ω, Tendsto (fun n : ℕ ↦ w_seq n x) atTop (nhds (w_fn x)) := fun x ↦
    tendsto_atTop_ciInf (fun _ _ hmn ↦ (hwz_anti hmn x).1)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact (hm_w_pos.trans_le (hwz_bnds n x).1).le⟩
  have hz_lim : ∀ x : closure Ω, Tendsto (fun n : ℕ ↦ z_seq n x) atTop (nhds (z_fn x)) := fun x ↦
    tendsto_atTop_ciInf (fun _ _ hmn ↦ (hwz_anti hmn x).2)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact (hm_z_pos.trans_le (hwz_bnds n x).2.2.1).le⟩
  have hw_pos : ∀ x : closure Ω, 0 < w_fn x := fun x ↦
    hm_w_pos.trans_le (le_ciInf fun n ↦ (hwz_bnds n x).1)
  have hz_pos : ∀ x : closure Ω, 0 < z_fn x := fun x ↦
    hm_z_pos.trans_le (le_ciInf fun n ↦ (hwz_bnds n x).2.2.1)
  have hw_le1 : ∀ x : closure Ω, w_fn x ≤ 1 := fun x ↦
    (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (hm_w_pos.trans_le (hwz_bnds n x).1).le⟩ 0).trans
      (hwz_bnds 0 x).2.1
  have hz_le1 : ∀ x : closure Ω, z_fn x ≤ 1 := fun x ↦
    (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (hm_z_pos.trans_le (hwz_bnds n x).2.2.1).le⟩ 0).trans
      (hwz_bnds 0 x).2.2.2
  have hp_lim : IsPosParams lam mu p q alpha beta :=
    (isPosParams_iff _ _ _ _ _ _).mpr ⟨hlam, hmu, hp, hq, halpha, hbeta⟩
  have hr_lam : Tendsto (fun n ↦ r n * lam) atTop (nhds lam) := by
    simpa using hr_lim.mul_const lam
  have hr_mu : Tendsto (fun n ↦ r n * mu) atTop (nhds mu) := by
    simpa using hr_lim.mul_const mu
  have h_int_lim : ∀ {seq_f : ℕ → C(closure Ω, ℝ)} {l_f : closure Ω → ℝ},
      (∀ n x, 0 ≤ seq_f n x ∧ seq_f n x ≤ 1) →
      (∀ x, Tendsto (fun n ↦ seq_f n x) atTop (nhds (l_f x))) →
      ∀ x : closure Ω, Tendsto (fun n ↦ ∫ y : closure Ω, J (x.1 - y.1) * seq_f n y ∂domainMeasure Ω)
        atTop (nhds (∫ y : closure Ω, J (x.1 - y.1) * l_f y ∂domainMeasure Ω)) := by
    intro seq_f l_f hbnd hlim x
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ J 0)
      (fun n ↦ ((hJ.continuous.comp (continuous_const.sub continuous_subtype_val)).mul
        (seq_f n).continuous).aestronglyMeasurable)
      (integrable_const (J 0))
      (fun n ↦ .of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hJ.nonneg _) (hbnd n y).1)]
        exact (mul_le_of_le_one_right (hJ.nonneg _) (hbnd n y).2).trans
          (hJ.antitone_norm (by simp)))
      (.of_forall fun y ↦ (hlim y).const_mul (J (x.1 - y.1)))
  have heq_w : ∀ x : closure Ω,
      (∫ y : closure Ω, J (x.1 - y.1) * w_fn y ∂domainMeasure Ω) + complementIntegral Ω J x.1 =
        w_fn x + lam * (z_fn x) ^ (-p) * (w_fn x) ^ (-alpha) := by
    intro x
    have hl1 := (h_int_lim (fun n y ↦ ⟨(hm_w_pos.trans_le (hwz_bnds n y).1).le, (hwz_bnds n y).2.1⟩)
      hw_lim x).add (tendsto_const_nhds (x := complementIntegral Ω J x.1))
    have hl2 : Tendsto (fun n : ℕ ↦
        (∫ y : closure Ω, J (x.1 - y.1) * w_seq n y ∂domainMeasure Ω) + complementIntegral Ω J x.1)
        atTop (nhds (w_fn x + lam * (z_fn x) ^ (-p) * (w_fn x) ^ (-alpha))) :=
      ((hw_lim x).add (((hr_lam.mul
        ((hz_lim x).rpow_const (Or.inl (hz_pos x).ne'))).mul
        ((hw_lim x).rpow_const (Or.inl (hw_pos x).ne'))))).congr fun n ↦ by
          have heqn := ((isStationarySolution_iff Ω J (r n * lam) (r n * mu) p q alpha beta
            (w_seq n) (z_seq n)).mp (hwz_seq n).1.1).2 x
          have hdiff : nonlocalDiff Ω J (w_seq n) x =
              (∫ y : closure Ω, J (x.1 - y.1) * w_seq n y ∂domainMeasure Ω) +
                complementIntegral Ω J x.1 - w_seq n x := by
            rw [nonlocalDiff_def, ← kernelOp_apply Ω hΩ.isBounded J hJ.continuous (w_seq n) x,
              kernelOp_def]
          rw [hdiff] at heqn; linarith [heqn.1]
    exact tendsto_nhds_unique hl1 hl2
  have heq_z : ∀ x : closure Ω,
      (∫ y : closure Ω, J (x.1 - y.1) * z_fn y ∂domainMeasure Ω) + complementIntegral Ω J x.1 =
        z_fn x + mu * (w_fn x) ^ (-q) * (z_fn x) ^ (-beta) := by
    intro x
    have hl1 := (h_int_lim (fun n y ↦ ⟨(hm_z_pos.trans_le (hwz_bnds n y).2.2.1).le,
        (hwz_bnds n y).2.2.2⟩) hz_lim x).add (tendsto_const_nhds (x := complementIntegral Ω J x.1))
    have hl2 : Tendsto (fun n : ℕ ↦
        (∫ y : closure Ω, J (x.1 - y.1) * z_seq n y ∂domainMeasure Ω) + complementIntegral Ω J x.1)
        atTop (nhds (z_fn x + mu * (w_fn x) ^ (-q) * (z_fn x) ^ (-beta))) :=
      ((hz_lim x).add (((hr_mu.mul
        ((hw_lim x).rpow_const (Or.inl (hw_pos x).ne'))).mul
        ((hz_lim x).rpow_const (Or.inl (hz_pos x).ne'))))).congr fun n ↦ by
          have heqn := ((isStationarySolution_iff Ω J (r n * lam) (r n * mu) p q alpha beta
            (w_seq n) (z_seq n)).mp (hwz_seq n).1.1).2 x
          have hdiff : nonlocalDiff Ω J (z_seq n) x =
              (∫ y : closure Ω, J (x.1 - y.1) * z_seq n y ∂domainMeasure Ω) +
                complementIntegral Ω J x.1 - z_seq n x := by
            rw [nonlocalDiff_def, ← kernelOp_apply Ω hΩ.isBounded J hJ.continuous (z_seq n) x,
              kernelOp_def]
          rw [hdiff] at heqn; linarith [heqn.2]
    exact tendsto_nhds_unique hl1 hl2
  obtain ⟨w, z, -, hstat⟩ := stationary_of_measurable_eq_and_jac_nonneg hΩ hJ hp_lim
    (Measurable.iInf fun n ↦ (w_seq n).continuous.measurable)
    (Measurable.iInf fun n ↦ (z_seq n).continuous.measurable)
    hw_pos hz_pos hw_le1 hz_le1 heq_w heq_z
    (fun x ↦ ge_of_tendsto
      (tendsto_const_nhds.sub
        ((((hr_mu.mul_const beta).mul
          ((hw_lim x).rpow_const (Or.inl (hw_pos x).ne'))).mul
          ((hz_lim x).rpow_const (Or.inl (hz_pos x).ne'))) :
          Tendsto (fun n ↦ (r n * mu) * beta * (w_seq n x) ^ (-q) * (z_seq n x) ^ (-beta - 1))
            atTop (nhds (mu * beta * (w_fn x) ^ (-q) * (z_fn x) ^ (-beta - 1)))))
      (.of_forall fun n ↦ ((hwz_seq n).2 x).1))
    (fun x ↦ ge_of_tendsto (tendsto_stationaryDet hr_lam hr_mu
        (hw_lim x) (hz_lim x) (hw_pos x).ne' (hz_pos x).ne')
      (.of_forall fun n ↦ ((hwz_seq n).2 x).2))
  exact ⟨w, z, hstat⟩

/-- Theorem 1.1 (`teo.estacionarias`): there exists a bounded open neighborhood $U \subset
\mathbb{R}^2$ of $(0, 0)$ such that:
1. stationary solutions exist for $(\lambda, \mu) \in (0, \infty)^2$ if and only if
   $(\lambda, \mu) \in \overline{U} \cap ((0, \infty) \times (0, \infty))$;
2. for $(\lambda, \mu) \in \overline{U} \cap ((0, \infty) \times (0, \infty))$, both global
   classical solutions and finite-time quenching solutions exist;
3. for $(\lambda, \mu) \in ((0, \infty) \times (0, \infty)) \setminus \overline{U}$, every
   classical solution with positive initial data quenches in finite time;
4. if $(\lambda_0, \mu_0) \in \overline{U} \cap ((0, \infty) \times (0, \infty))$, then
   $(0, \lambda_0] \times (0, \mu_0] \subseteq \overline{U}$;
5. $\overline{U} \cap ((0, \infty) \times (0, \infty)) \subseteq (0, 1) \times (0, 1)$;
6. if $(w_1, z_1)$ is a maximal stationary solution for $(\lambda_1, \mu_1)$ and $(w_2, z_2)$ is
   a stationary solution for $(\lambda_2, \mu_2)$ with $0 < \lambda_1 \le \lambda_2$ and
   $0 < \mu_1 \le \mu_2$, then $w_2(x) \le w_1(x)$ and $z_2(x) \le z_1(x)$ for all
   $x \in \overline{\Omega}$. -/
theorem existence_dichotomy_stationary_quenching {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {p q alpha beta : ℝ} (hp : 0 < p) (hq : 0 < q) (halpha : 0 < alpha) (hbeta : 0 < beta) :
    ∃ U : Set (ℝ × ℝ),
      IsOpen U ∧
      Bornology.IsBounded U ∧
      (0, 0) ∈ U ∧
      (∀ lam mu : ℝ, 0 < lam → 0 < mu →
        ((∃ w z : C(closure Ω, ℝ), IsStationarySolution Ω J lam mu p q alpha beta w z) ↔
          (lam, mu) ∈ closure U ∩ (Set.Ioi 0 ×ˢ Set.Ioi 0))) ∧
      (∀ lam mu : ℝ, (lam, mu) ∈ closure U ∩ (Set.Ioi 0 ×ˢ Set.Ioi 0) →
        (∃ u₀ v₀ : C(closure Ω, ℝ), ∃ u v : ℝ → C(closure Ω, ℝ),
          IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v) ∧
        (∃ u₀ v₀ : C(closure Ω, ℝ), ∃ (T_fin : ℝ) (u v : ℝ → C(closure Ω, ℝ)),
          IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ (T_fin : WithTop ℝ) u v ∧
          Quenches T_fin u v)) ∧
      (∀ lam mu : ℝ, (lam, mu) ∈ (Set.Ioi 0 ×ˢ Set.Ioi 0) \ closure U →
        ∀ u₀ v₀ : C(closure Ω, ℝ), (∀ x : closure Ω, 0 < u₀ x ∧ 0 < v₀ x) →
          ∃ (T_fin : ℝ) (u v : ℝ → C(closure Ω, ℝ)),
            IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
              (T_fin : WithTop ℝ) u v ∧
            Quenches T_fin u v) ∧
      (∀ lam₀ mu₀ : ℝ, (lam₀, mu₀) ∈ closure U ∩ (Set.Ioi 0 ×ˢ Set.Ioi 0) →
        Set.Ioc 0 lam₀ ×ˢ Set.Ioc 0 mu₀ ⊆ closure U) ∧
      (closure U ∩ (Set.Ioi 0 ×ˢ Set.Ioi 0) ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) ∧
      (∀ lam₁ mu₁ lam₂ mu₂ : ℝ, 0 < lam₁ → 0 < mu₁ → lam₁ ≤ lam₂ → mu₁ ≤ mu₂ →
        ∀ w₁ z₁ w₂ z₂ : C(closure Ω, ℝ),
          IsMaximalStationarySolution Ω J lam₁ mu₁ p q alpha beta w₁ z₁ →
          IsStationarySolution Ω J lam₂ mu₂ p q alpha beta w₂ z₂ →
          ∀ x : closure Ω, w₂ x ≤ w₁ x ∧ z₂ x ≤ z₁ x) := by
  let S : Set (ℝ × ℝ) := {P : ℝ × ℝ | 0 < P.1 ∧ 0 < P.2 ∧
    ∃ w z : C(closure Ω, ℝ), IsStationarySolution Ω J P.1 P.2 p q alpha beta w z}
  have hS_sub_unit : S ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := by
    rintro ⟨lam, mu⟩ ⟨hlam, hmu, hs⟩
    have hp_lm : IsPosParams lam mu p q alpha beta :=
      (isPosParams_iff _ _ _ _ _ _).mpr ⟨hlam, hmu, hp, hq, halpha, hbeta⟩
    have hnot := no_stationarySolution_of_ge_one hΩ hJ hp_lm
    refine ⟨⟨hlam, ?_⟩, ⟨hmu, ?_⟩⟩
    · by_contra hge; push Not at hge; exact hnot (Or.inl hge) hs
    · by_contra hge; push Not at hge; exact hnot (Or.inr hge) hs
  obtain ⟨U', hU'_open, h0_U', hU'_stat⟩ :=
    exists_stationarySolution_near_zero hΩ hJ (p := p) (q := q) (alpha := alpha) (beta := beta)
  obtain ⟨ε₀, hε₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU'_open (0, 0) h0_U'
  let ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (by norm_num)
  have hclosed_sub : Metric.closedBall ((0 : ℝ), (0 : ℝ)) ε ⊆ U' :=
    (Metric.closedBall_subset_ball
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos))).trans hball_sub
  let U : Set (ℝ × ℝ) := Metric.ball (0, 0) ε ∪ interior S
  have hS_down_rect : ∀ {lam₀ mu₀ : ℝ}, (lam₀, mu₀) ∈ S →
      Set.Ioc 0 lam₀ ×ˢ Set.Ioc 0 mu₀ ⊆ closure U := by
    intro lam₀ mu₀ hP₀
    obtain ⟨hlam₀, hmu₀, w₀, z₀, hs₀⟩ := hP₀
    have hopen_sub : Set.Ioo 0 lam₀ ×ˢ Set.Ioo 0 mu₀ ⊆ S := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      have hpa : IsPosParams a b p q alpha beta :=
        (isPosParams_iff _ _ _ _ _ _).mpr ⟨ha.1, hb.1, hp, hq, halpha, hbeta⟩
      obtain ⟨w₁, z₁, hmax₁, -⟩ := downward_maximal_stationary hΩ hJ hpa ha.2.le hb.2.le hs₀
      exact ⟨ha.1, hb.1, w₁, z₁, hmax₁.1⟩
    have hint_sub : Set.Ioo 0 lam₀ ×ˢ Set.Ioo 0 mu₀ ⊆ U :=
      Set.Subset.trans (interior_maximal hopen_sub (isOpen_Ioo.prod isOpen_Ioo))
        Set.subset_union_right
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine (closure_mono hint_sub) (Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_)
    let a' : ℝ := max (a / 2) (a - δ / 2)
    let b' : ℝ := max (b / 2) (b - δ / 2)
    refine ⟨(a', b'), ⟨⟨lt_of_lt_of_le (half_pos ha.1) (le_max_left _ _),
      lt_of_lt_of_le (max_lt (half_lt_self ha.1) (by linarith)) ha.2⟩,
      ⟨lt_of_lt_of_le (half_pos hb.1) (le_max_left _ _),
      lt_of_lt_of_le (max_lt (half_lt_self hb.1) (by linarith)) hb.2⟩⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have ha'_le : a' ≤ a := max_le (half_le_self ha.1.le) (by linarith)
    have hb'_le : b' ≤ b := max_le (half_le_self hb.1.le) (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr ha'_le), abs_of_nonneg (sub_nonneg.mpr hb'_le)]
    exact ⟨by linarith [le_max_right (a / 2) (a - δ / 2)],
           by linarith [le_max_right (b / 2) (b - δ / 2)]⟩
  have h_eq_S : closure U ∩ (Set.Ioi 0 ×ˢ Set.Ioi 0) = S := by
    ext ⟨lam, mu⟩
    constructor
    · rintro ⟨hclU, hlam, hmu⟩
      rw [closure_union] at hclU
      rcases hclU with hball | hint
      · have hmem_U' : (lam, mu) ∈ U' := hclosed_sub
          ((closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall) hball)
        exact ⟨hlam, hmu, hU'_stat lam mu ⟨hmem_U', hlam, hmu⟩⟩
      · exact ⟨hlam, hmu, closed_pos_stationary hΩ hJ hp hq halpha hbeta hlam hmu
          ((closure_mono interior_subset) hint)⟩
    · intro hP
      exact ⟨hS_down_rect hP ⟨⟨hP.1, le_rfl⟩, ⟨hP.2.1, le_rfl⟩⟩, hP.1, hP.2.1⟩
  refine ⟨U, Metric.isOpen_ball.union isOpen_interior, ?_, Or.inl (Metric.mem_ball_self hε_pos),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Metric.isBounded_ball.union (Metric.isBounded_ball (x := (0, 0)) (r := 2) |>.subset ?_)
    rintro ⟨a, b⟩ hP
    obtain ⟨ha, hb⟩ := hS_sub_unit (interior_subset hP)
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg ha.1.le, abs_of_nonneg hb.1.le, max_lt_iff]
    exact ⟨by linarith [ha.2], by linarith [hb.2]⟩
  · intro lam mu hlam hmu
    rw [h_eq_S]
    exact ⟨fun hs ↦ ⟨hlam, hmu, hs⟩, fun hP ↦ hP.2.2⟩
  · intro lam mu hmem
    have hP : (lam, mu) ∈ S := h_eq_S ▸ hmem
    obtain ⟨hlam, hmu, w, z, hs⟩ := hP
    have hp_lm : IsPosParams lam mu p q alpha beta :=
      (isPosParams_iff _ _ _ _ _ _).mpr ⟨hlam, hmu, hp, hq, halpha, hbeta⟩
    exact ⟨⟨w, z, fun _ ↦ w, fun _ ↦ z,
        (isStationarySolution_iff_isClassicalSolution hΩ.isBounded).mp hs⟩,
      exists_quenching_of_pos_params hΩ hJ hp_lm⟩
  · intro lam mu hmem u₀ v₀ hpos₀
    have hlam : 0 < lam := hmem.1.1
    have hmu : 0 < mu := hmem.1.2
    have hp_lm : IsPosParams lam mu p q alpha beta :=
      (isPosParams_iff _ _ _ _ _ _).mpr ⟨hlam, hmu, hp, hq, halpha, hbeta⟩
    have hno_stat : ¬∃ w z : C(closure Ω, ℝ),
        IsStationarySolution Ω J lam mu p q alpha beta w z := by
      intro hs
      have hmemS : (lam, mu) ∈ S := ⟨hlam, hmu, hs⟩
      rw [← h_eq_S] at hmemS
      exact hmem.2 hmemS.1
    have hwp := (afjWellPosednessHypothesis_iff Ω J lam mu p q alpha beta).mp
      (afjWellPosedness Ω J lam mu p q alpha beta)
    obtain ⟨T, u₁, v₁, hsol₁, hdich, -⟩ := hwp hΩ hJ hp_lm 1 1 (fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩)
    rcases hdich with rfl | ⟨T₁, rfl, hq₁⟩
    · obtain ⟨w, z, hs, -⟩ := unit_init_global_converges_to_stationary hΩ hJ hp_lm hsol₁
      exact False.elim (hno_stat ⟨w, z, hs⟩)
    · exact unit_init_quenching_implies_all_quench hΩ hJ hp_lm hsol₁ hq₁ hpos₀
  · intro lam₀ mu₀ hmem
    exact hS_down_rect (h_eq_S ▸ hmem)
  · rw [h_eq_S]; exact hS_sub_unit
  · intro lam₁ mu₁ lam₂ mu₂ hlam₁ hmu₁ hle_lam hle_mu w₁ z₁ w₂ z₂ hmax₁ hs₂ x
    have hp₁ : IsPosParams lam₁ mu₁ p q alpha beta :=
      (isPosParams_iff _ _ _ _ _ _).mpr ⟨hlam₁, hmu₁, hp, hq, halpha, hbeta⟩
    obtain ⟨w₁', z₁', hmax₁', hle', -⟩ := downward_maximal_stationary hΩ hJ hp₁ hle_lam hle_mu hs₂
    have hle_max := hmax₁.2 w₁' z₁' hmax₁'.1 x
    exact ⟨(hle' x).1.trans hle_max.1, (hle' x).2.trans hle_max.2⟩

end ExistenceDichotomy

end Papers.arxiv_2512_13291
