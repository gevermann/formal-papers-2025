module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_11122.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Papers.arxiv_2511_11122.BellmanProps
import Papers.arxiv_2511_11122.ClarkeSquaredDist
import Papers.arxiv_2511_11122.CostAndLipschitz
import Papers.arxiv_2511_11122.Gronwall
import Papers.arxiv_2511_11122.TailExpIntegral

/-!
# Practical Stability, Riccati Value Structure, and Quadratic Sandwich Bounds

Section 4.1--4.2 and Appendix C (`main.tex:1054-1295, 2402-2517`) of Yuyang Huang, Dante Kalise,
and Hicham Kouhkouh, *Non-Convex Global Optimization as an Optimal Stabilization Problem:
Convergence Rates* (`arXiv:2511.11122`), formalized under standard Lean axioms:

1. **Compact-minimizer energy-gap equivalence** (`\eqref{equiv to stab}`): equivalence between
   the uniform energy-gap condition and strict coercivity at infinity for compact minimizer sets.
2. **Practical stability**: eventual entry and trapping of
   quasi-optimal and optimal trajectories near `globalMinimizers f`, plus a `Fin 1` counterexample
   for constant-`ε` trajectories (`ε > 0`) at a fixed initial time.
3. **Riccati-type value function** (`\eqref{OCP riccati}`): universal lower
   bound via Clarke generalized gradients of squared distance, closed-form evaluation for
   unbounded controls and locally for bounded controls, and a `Fin 1` counterexample for fixed `M`.
4. **Quadratic value sandwich and trajectory-wise Polyak--Łojasiewicz bound**: asymptotic
quadratic bounds
   for `shiftedValueFun` and objective domination along quasi-optimal and optimal trajectories.
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2511_11122
variable {n : ℕ}

/-! ### 1. Compact-Minimizer Energy-Gap Equivalence -/

section EnergyGapEquiv

/-- When `globalMinimizers f` is nonempty and compact, `∃ γ, HasEnergyGap f γ` is equivalent to
`∃ c > globalMinVal f, ∃ R > 0, ∀ x, R ≤ ‖x‖ → c ≤ f x`. -/
theorem exists_hasEnergyGap_iff_exists_norm_ge {fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hcomp : IsCompact (globalMinimizers f)) :
    (∃ γ, HasEnergyGap f γ) ↔ ∃ c > globalMinVal f, ∃ R > 0, ∀ x, R ≤ ‖x‖ → c ≤ f x := by
  classical
  constructor
  · rintro ⟨γ, hgap⟩
    obtain ⟨B, _, hB⟩ := hcomp.isBounded.exists_pos_norm_le
    have hγ1 : 0 < γ 1 := ((hasEnergyGap_iff.1 hgap) 1 one_pos).1
    refine ⟨globalMinVal f + γ 1, by linarith, B + 2, by linarith, fun x hx ↦ ?_⟩
    have hinf : (2 : ℝ) ≤ Metric.infDist x (globalMinimizers f) :=
      (Metric.le_infDist (hasMinimizer_iff.1 hmin)).2 fun z hz ↦ by
        rw [dist_eq_norm]; linarith [norm_sub_norm_le x z, hB z hz]
    linarith [((hasEnergyGap_iff.1 hgap) 1 one_pos).2 x (by linarith)]
  · rintro ⟨c, hc, R, _, hfar⟩
    let K : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun δ ↦
      Metric.closedBall 0 R ∩ {x | δ ≤ Metric.infDist x (globalMinimizers f)}
    have hK_comp : ∀ δ, IsCompact (K δ) := fun δ ↦ (isCompact_closedBall 0 R).inter_right
      (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    let γ : ℝ → ℝ := fun δ ↦ if (K δ).Nonempty then
      min (c - globalMinVal f) (sInf ((fun x ↦ f x - globalMinVal f) '' K δ))
      else c - globalMinVal f
    refine ⟨γ, hasEnergyGap_iff.2 fun δ hδ ↦ ?_⟩
    have hc_pos : 0 < c - globalMinVal f := sub_pos.2 hc
    by_cases hne : (K δ).Nonempty
    · obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
        (hK_comp δ).exists_isMinOn hne (hf.continuous.sub continuous_const).continuousOn
      have hx₀_notMem : x₀ ∉ globalMinimizers f := fun hmem ↦ by
        have h0 : Metric.infDist x₀ (globalMinimizers f) ≤ 0 := by
          simpa using Metric.infDist_le_dist_of_mem hmem (x := x₀)
        linarith [show δ ≤ Metric.infDist x₀ (globalMinimizers f) from hx₀K.2]
      have hx₀_pos : 0 < f x₀ - globalMinVal f := lt_of_le_of_ne
        (sub_nonneg.2 (hf.low_eq_globalMinVal ▸ hf.le_apply x₀))
        (sub_ne_zero.2 (fun heq ↦ hx₀_notMem (mem_globalMinimizers_iff.2 heq))).symm
      have hinf_ge : f x₀ - globalMinVal f ≤ sInf ((fun x ↦ f x - globalMinVal f) '' K δ) :=
        le_csInf (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hx₀_min hy)
      have hbdd : BddBelow ((fun x ↦ f x - globalMinVal f) '' K δ) :=
        ⟨0, by rintro _ ⟨y, _, rfl⟩; exact sub_nonneg.2 (hf.low_eq_globalMinVal ▸ hf.le_apply y)⟩
      refine ⟨by simp only [γ, hne, ↓reduceIte]; exact lt_min hc_pos (hx₀_pos.trans_le hinf_ge),
        fun x hx ↦ ?_⟩
      simp only [γ, hne, ↓reduceIte]
      by_cases hxR : ‖x‖ ≤ R
      · exact (min_le_right _ _).trans
          (csInf_le hbdd ⟨x, ⟨mem_closedBall_zero_iff.2 hxR, hx.le⟩, rfl⟩)
      · exact (min_le_left _ _).trans (sub_le_sub_right (hfar x (not_le.1 hxR).le) _)
    · refine ⟨by simp [γ, hne, hc_pos], fun x hx ↦ ?_⟩
      simp only [γ, hne, ↓reduceIte]
      have hxR : R < ‖x‖ := by
        by_contra hle; exact hne ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 hle), hx.le⟩
      exact sub_le_sub_right (hfar x hxR.le) _

/-- When `0 < n` and `globalMinimizers f` is nonempty and compact, `∃ γ, HasEnergyGap f γ` is
equivalent to `globalMinVal f < Filter.liminf f (Filter.cocompact (EuclideanSpace ℝ (Fin n)))`. -/
theorem exists_hasEnergyGap_iff_liminf_cocompact (hn : 0 < n) {fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hcomp : IsCompact (globalMinimizers f)) :
    (∃ γ, HasEnergyGap f γ) ↔
      globalMinVal f < Filter.liminf f (Filter.cocompact (EuclideanSpace ℝ (Fin n))) := by
  rw [exists_hasEnergyGap_iff_exists_norm_ge hf hmin hcomp]
  let l := Filter.cocompact (EuclideanSpace ℝ (Fin n))
  let S : Set ℝ := {a : ℝ | ∀ᶠ x in l, a ≤ f x}
  have hl_neBot : l.NeBot := by
    rw [Filter.cocompact_neBot_iff, ← not_compactSpace_iff]; intro hC
    obtain ⟨B, hB⟩ := (@isCompact_univ _ _ hC).isBounded.exists_norm_le
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have hle := hB ((max B 0 + 1) • e₀) (mem_univ _)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), show ‖e₀‖ = 1 by simp [e₀], mul_one] at hle
    linarith [le_max_left B 0]
  have hS_ne : S.Nonempty := ⟨fLow, Eventually.of_forall fun x ↦ hf.le_apply x⟩
  have hS_bdd : BddAbove S := ⟨fHigh, fun a ha ↦ by
    obtain ⟨x, hx⟩ := (ha.and (Eventually.of_forall hf.apply_le)).exists; exact hx.1.trans hx.2⟩
  rw [Filter.liminf_eq, lt_csSup_iff hS_bdd hS_ne]
  constructor
  · rintro ⟨c, hc, R, _, hfar⟩
    refine ⟨c, Filter.Eventually.mono (isCompact_closedBall 0 R).compl_mem_cocompact fun x hx ↦
      hfar x (not_le.1 (mt mem_closedBall_zero_iff.2 hx)).le, hc⟩
  · rintro ⟨c, hcS, hc⟩
    obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.1 hcS
    obtain ⟨B, hB_pos, hB⟩ := hK_comp.isBounded.exists_pos_norm_le
    exact ⟨c, hc, B + 1, by linarith, fun x hx ↦ hK_sub fun hxK ↦ by linarith [hB x hxK]⟩

end EnergyGapEquiv

/-! ### 2. Practical Stability of Global Minimizers -/

section PracticalStability

private lemma exists_last_le_of_continuousOn {a b c : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ha : g a ≤ c) (hb : c < g b) :
    ∃ t ∈ Icc a b, g t = c ∧ ∀ s ∈ Ioc t b, c < g s := by
  let S : Set ℝ := Icc a b ∩ {s | g s ≤ c}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hS_closed : IsClosed S := isSeqClosed_iff_isClosed.1 fun u s₀ hu hlim ↦ by
    have hs₀ : s₀ ∈ Icc a b := isClosed_Icc.mem_of_tendsto hlim (.of_forall fun k ↦ (hu k).1)
    have hw := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (.of_forall fun k ↦ (hu k).1)
    exact ⟨hs₀, le_of_tendsto ((hg s₀ hs₀).tendsto.comp hw) (.of_forall fun k ↦ (hu k).2)⟩
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  let t : ℝ := sSup S
  have ht_mem : t ∈ S := hS_comp.sSup_mem hS_ne
  have hout : ∀ s ∈ Ioc t b, c < g s := fun s hs ↦ by
    by_contra hle
    exact hs.1.not_ge (le_csSup hS_comp.bddAbove ⟨⟨ht_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.1 hle⟩)
  have htb : t < b := lt_of_le_of_ne ht_mem.1.2 fun h ↦ hb.not_ge (h ▸ ht_mem.2)
  refine ⟨t, ht_mem.1, le_antisymm ht_mem.2 ?_, hout⟩
  by_contra hlt
  have hev := (hg t ht_mem.1).eventually (Iio_mem_nhds (not_le.1 hlt))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  set s₁ := min (t + δ / 2) b
  have hs₁_gt : t < s₁ := lt_min (by linarith) htb
  have hs₁_dist : dist s₁ t < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs₁_gt)]; linarith [min_le_left (t + δ / 2) b]
  exact (hball hs₁_dist ⟨ht_mem.1.1.trans hs₁_gt.le, min_le_right _ _⟩).not_gt
    (hout s₁ ⟨hs₁_gt, min_le_right _ _⟩)

private lemma one_sub_exp_neg_div_ge {lam Δ : ℝ} (hlam : 0 < lam) (hΔ : 0 < Δ)
    (hle : lam * Δ ≤ 1) : Δ / 2 ≤ (1 - Real.exp (-lam * Δ)) / lam := by
  have hx1 : Real.exp (-lam * Δ) * (1 + lam * Δ) ≤ 1 := by
    calc Real.exp (-lam * Δ) * (1 + lam * Δ)
        ≤ Real.exp (-lam * Δ) * Real.exp (lam * Δ) := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (lam * Δ)]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hx2 : 1 ≤ (1 - lam * Δ / 2) * (1 + lam * Δ) := by nlinarith [mul_pos hlam hΔ]
  have h3 := le_of_mul_le_mul_right (hx1.trans hx2) (by positivity : 0 < 1 + lam * Δ)
  exact (le_div_iff₀ hlam).2 (by linarith [show Δ / 2 * lam = lam * Δ / 2 by ring])

private lemma integral_interval_exp_neg_mul {lam T : ℝ} (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) = (1 - Real.exp (-lam * T)) / lam := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ Real.exp (-lam * r) / (-lam)) (Real.exp (-lam * s)) s := fun s _ ↦ by
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.2 hlam.ne')] using
      (((hasDerivAt_id s).const_mul (-lam)).exp.div_const (-lam))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 T), mul_zero, Real.exp_zero]
  have hne := hlam.ne'; field_simp; ring

/-- Linear-in-distance upper bound on `shiftedValueFun`: steering directly to any global minimizer
at speed `M > 0` and resting there bounds `shiftedValueFun lam M f z` by
`((1 / 2) * M + (fHigh - fLow) / M) * Metric.infDist z (globalMinimizers f)`. -/
theorem shiftedValueFun_le_mul_infDist {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 < M)
    (hf : IsNiceObj f fLow fHigh) (hmin : HasMinimizer f) (z : EuclideanSpace ℝ (Fin n)) :
    shiftedValueFun lam M f z ≤
      ((1 / 2 : ℝ) * M + (fHigh - fLow) / M) * Metric.infDist z (globalMinimizers f) := by
  set C_M : ℝ := (1 / 2 : ℝ) * M + (fHigh - fLow) / M
  have hCM_pos : 0 < C_M :=
    add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (sub_nonneg.2 hf.low_le_high) hM.le)
  suffices hpt : ∀ zstar ∈ globalMinimizers f, shiftedValueFun lam M f z ≤ C_M * dist z zstar by
    have hdiv : shiftedValueFun lam M f z / C_M ≤ Metric.infDist z (globalMinimizers f) :=
      (Metric.le_infDist (hasMinimizer_iff.1 hmin)).2 fun zstar hz ↦
        (div_le_iff₀ hCM_pos).2 (by simpa [mul_comm] using hpt zstar hz)
    exact (div_le_iff₀ hCM_pos).1 hdiv |>.trans_eq (mul_comm _ _)
  intro zstar hzstar
  rcases eq_or_ne z zstar with rfl | hne
  · rw [dist_self, mul_zero, (shiftedValueFun_eq_zero_iff hf hlam hM.le z).2 hzstar]
  · set d := ‖z - zstar‖
    have hd_pos : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
    set T := d / M
    have hT_nn : 0 ≤ T := div_nonneg hd_pos.le hM.le
    set w : EuclideanSpace ℝ (Fin n) := (M / d) • (zstar - z)
    have hw_norm : ‖w‖ = M := by
      simp only [w, norm_smul, Real.norm_of_nonneg (div_nonneg hM.le hd_pos.le),
        norm_sub_rev zstar z]
      exact div_mul_cancel₀ M hd_pos.ne'
    have hα_adm : IsAdmissibleCtrl M (fun s ↦ if s < T then w else 0) :=
      (IsAdmissibleCtrl.const hw_norm.le).piecewise (IsAdmissibleCtrl.zero hM.le) (T := T)
    have hreach : ctrlTrajectory z (fun _ ↦ w) T = zstar := by
      rw [ctrlTrajectory_const]; simp only [T, w, smul_smul]
      rw [show d / M * (M / d) = 1 by field_simp, one_smul, add_sub_cancel]
    have hpw := costFunctional_piecewise hlam hT_nn hf.shiftedObj z
      (IsAdmissibleCtrl.const hw_norm.le) (IsAdmissibleCtrl.zero hM.le) (T := T)
    rw [hreach, costFunctional_zero_ctrl hlam (shiftedObj f) zstar,
      shiftedObj_eq_zero_iff.2 hzstar, zero_div, mul_zero, add_zero] at hpw
    have hle_val := valueFun_le_costFunctional hlam hf.shiftedObj (x := z) hα_adm
    rw [← shiftedValueFun_def, hpw] at hle_val
    have hfn : Continuous fun s : ℝ ↦ ((1 / 2 : ℝ) * ‖w‖ ^ 2 +
        shiftedObj f (ctrlTrajectory z (fun _ ↦ w) s)) * Real.exp (-lam * s) := by
      simp_rw [ctrlTrajectory_const]
      exact (continuous_const.add (hf.shiftedObj.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const)))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hconst := intervalIntegral.integral_const (a := (0 : ℝ)) (b := T)
      ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow))
    simp only [sub_zero, smul_eq_mul, mul_comm T _] at hconst
    have hhead : ∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖w‖ ^ 2 +
        shiftedObj f (ctrlTrajectory z (fun _ ↦ w) s)) * Real.exp (-lam * s) ≤
        ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)) * T := by
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hT_nn (hfn.intervalIntegrable 0 T)
        intervalIntegrable_const fun s hs ↦ ?_
      have h1 : 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 + shiftedObj f (ctrlTrajectory z (fun _ ↦ w) s) := by
        linarith [sq_nonneg ‖w‖, hf.shiftedObj.le_apply (ctrlTrajectory z (fun _ ↦ w) s)]
      have h2 : (1 / 2 : ℝ) * ‖w‖ ^ 2 + shiftedObj f (ctrlTrajectory z (fun _ ↦ w) s) ≤
          (1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow) := by
        rw [hw_norm]; linarith [hf.shiftedObj.apply_le (ctrlTrajectory z (fun _ ↦ w) s)]
      have hexp1 : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
      nlinarith [Real.exp_pos (-lam * s)]
    have halg : ((1 / 2 : ℝ) * M ^ 2 + (fHigh - fLow)) * T = C_M * dist z zstar := by
      rw [dist_eq_norm]; dsimp only [T, C_M, d]; field_simp
    linarith

private lemma shiftedCostFunctional_le_of_isQuasiOptCtrl {lam M fLow fHigh ε₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ → ℝ} (hlam : 0 < lam)
    (hf : IsNiceObj f fLow fHigh) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hq : IsQuasiOptCtrl lam M f x α η ε₀)
    {t : ℝ} (ht : 0 ≤ t) :
    shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun s ↦ α (s + t)) ≤
      (1 + (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal) *
        shiftedValueFun lam M f (ctrlTrajectory x α t) + ε₀ := by
  set C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
  have hM := hq.admissible.nonneg_bound
  have hη_le : ∀ᵐ s ∂volume.restrict (Ici 0), η s ≤ C_eta := by
    have hlt := hq.eta_memLp.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hq.eta_memLp.aestronglyMeasurable] at hlt
    rw [show C_eta = (eLpNormEssSup η (volume.restrict (Ici 0))).toReal by
      simp [C_eta, eLpNorm_exponent_top hq.eta_memLp.aestronglyMeasurable]]
    filter_upwards [ae_le_eLpNormEssSup (f := η) (μ := volume.restrict (Ici 0))] with s hs
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).1 ((ENNReal.ofReal_le_ofReal
      (le_abs_self _)).trans (by simpa [Real.eNorm_eq_ofReal_abs] using hs))
  have hpt : ∀ᵐ s ∂volume.restrict (Ici 0),
      shiftedCostFunctional lam f (ctrlTrajectory x α s) (fun r ↦ α (r + s)) ≤
        (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α s) + ε₀ := by
    filter_upwards [hq.ae_cost_le, hη_le] with s hqs hηs
    nlinarith [shiftedValueFun_nonneg hlam hM hf (ctrlTrajectory x α s)]
  have hfreq : ∀ k : ℕ, ∃ s ∈ Ioo t (t + 1 / ((k : ℝ) + 1)),
      shiftedCostFunctional lam f (ctrlTrajectory x α s) (fun r ↦ α (r + s)) ≤
        (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α s) + ε₀ := by
    intro k; rw [ae_iff] at hpt; by_contra hnot
    have hvol : (0 : ℝ≥0∞) < volume.restrict (Ici 0) (Ioo t (t + 1 / ((k : ℝ) + 1))) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (fun _ (h : _ ∈ Ioo t _) ↦ ht.trans h.1.le), Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    exact hvol.ne' (measure_mono_null (s := Ioo t (t + 1 / ((k : ℝ) + 1)))
      (t := {s | ¬ shiftedCostFunctional lam f (ctrlTrajectory x α s) (fun r ↦ α (r + s)) ≤
        (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α s) + ε₀})
      (fun s hs hle ↦ hnot ⟨s, hs, hle⟩) hpt)
  choose s hs_mem hs_ineq using hfreq
  have hs_within : Tendsto s atTop (𝓝[Ici 0] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (.of_forall fun k ↦ ht.trans (hs_mem k).1.le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (.of_forall fun k ↦ (hs_mem k).1.le) (.of_forall fun k ↦ (hs_mem k).2.le)
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let φ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * ‖α r‖ ^ 2 + shiftedObj f (ctrlTrajectory x α r)
  have hφ_int := hq.admissible.costFunctional_integrableOn hlam hf.shiftedObj x
  have hL_eq : EqOn (fun u ↦ shiftedCostFunctional lam f (ctrlTrajectory x α u)
      (fun r ↦ α (r + u))) (tailExpIntegral lam φ) (Ici 0) := fun u hu ↦ by
    have hsp := costFunctional_split hlam hu hf.shiftedObj x hq.admissible
    simp only [← shiftedCostFunctional_def] at hsp
    have htail := tailExpIntegral_eq_exp_mul_sub hφ_int hu
    rw [show tailExpIntegral lam φ 0 = shiftedCostFunctional lam f x α by
      simp [tailExpIntegral_def, φ]] at htail
    dsimp only [φ] at htail ⊢
    rw [htail, ← show Real.exp (-lam * u) *
        shiftedCostFunctional lam f (ctrlTrajectory x α u) (fun r ↦ α (r + u)) =
        shiftedCostFunctional lam f x α - ∫ r in (0 : ℝ)..u,
          ((1 / 2 : ℝ) * ‖α r‖ ^ 2 + shiftedObj f (ctrlTrajectory x α r)) *
            Real.exp (-lam * r) by linarith, ← mul_assoc, ← Real.exp_add]
    simp
  have hL_cont := (tailExpIntegral_continuousOn hφ_int).congr hL_eq
  have hR_cont : ContinuousOn (fun u ↦
      (1 + C_eta) * shiftedValueFun lam M f (ctrlTrajectory x α u) + ε₀) (Ici 0) := by
    simp_rw [shiftedValueFun_def]
    exact (continuousOn_const.mul ((continuous_valueFun hlam hM hf.shiftedObj).comp_continuousOn
      (ctrlTrajectory_continuousOn x hq.admissible))).add continuousOn_const
  exact le_of_tendsto_of_tendsto ((hL_cont t ht).tendsto.comp hs_within)
    ((hR_cont t ht).tendsto.comp hs_within) (.of_forall hs_ineq)

private lemma shiftedCostFunctional_split_lower_of_gap {lam M fLow fHigh δ T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hgap : HasEnergyGap f γ) (hδ : 0 < δ) (hT : 0 ≤ T)
    {z : EuclideanSpace ℝ (Fin n)} {β : ℝ → EuclideanSpace ℝ (Fin n)} (hβ : IsAdmissibleCtrl M β)
    (hout : ∀ u ∈ Ioc (0 : ℝ) T, δ < Metric.infDist (ctrlTrajectory z β u) (globalMinimizers f)) :
    γ δ * (1 - Real.exp (-lam * T)) / lam +
      Real.exp (-lam * T) * shiftedCostFunctional lam f (ctrlTrajectory z β T) (fun s ↦ β (s + T)) ≤
      shiftedCostFunctional lam f z β := by
  have hsp := costFunctional_split hlam hT hf.shiftedObj z hβ
  simp only [← shiftedCostFunctional_def] at hsp
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    ((hβ.costFunctional_integrableOn hlam hf.shiftedObj z).mono_set Ioc_subset_Ioi_self)
  have hc_int : IntervalIntegrable (fun u ↦ γ δ * Real.exp (-lam * u)) volume 0 T :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hint := intervalIntegral.integral_mono_ae_restrict hT hc_int hI (by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hgu := ((hasEnergyGap_iff.1 hgap) δ hδ).2 (ctrlTrajectory z β u) (hout u hu)
    exact mul_le_mul_of_nonneg_right
      (by simp only [shiftedObj_apply]; linarith [sq_nonneg ‖β u‖]) (Real.exp_pos _).le)
  rw [intervalIntegral.integral_const_mul, integral_interval_exp_neg_mul hlam] at hint
  linarith [mul_div_assoc (γ δ) (1 - Real.exp (-lam * T)) lam]

private lemma shiftedCostFunctional_interval_lower_of_gap {lam M fLow fHigh δ T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hgap : HasEnergyGap f γ) (hδ : 0 < δ) (hT : 0 ≤ T)
    {z : EuclideanSpace ℝ (Fin n)} {β : ℝ → EuclideanSpace ℝ (Fin n)} (hβ : IsAdmissibleCtrl M β)
    (hout : ∀ u ∈ Ioc (0 : ℝ) T, δ < Metric.infDist (ctrlTrajectory z β u) (globalMinimizers f)) :
    γ δ * (1 - Real.exp (-lam * T)) / lam ≤ shiftedCostFunctional lam f z β := by
  have hsp := shiftedCostFunctional_split_lower_of_gap hlam hf hgap hδ hT hβ hout
  have htail_nn : 0 ≤ Real.exp (-lam * T) *
      shiftedCostFunctional lam f (ctrlTrajectory z β T) (fun s ↦ β (s + T)) :=
    mul_nonneg (Real.exp_pos _).le (by
      rw [shiftedCostFunctional_def]
      simpa [zero_div] using le_costFunctional hlam hf.shiftedObj _ (hβ.shift hT))
  linarith

/-- **Practical stability of `globalMinimizers f` for quasi-optimal trajectories**:
under `IsNiceObj`, `HasMinimizer`, `HasEnergyGap`, and `M > 0`, for any initial state `x`,
target radius `r > 0`, and upper bound `η₀_max ≥ 0`, there exist thresholds `lam₀ > 0` and
`ε_max > 0` such that whenever `0 < lam ≤ lam₀`, `IsQuasiOptCtrl lam M f x α η ε₀`,
`‖η‖_{L^∞([0,∞))} ≤ η₀_max`, and `ε₀ ≤ ε_max`, there exists `τ > 0` with
`Metric.infDist (ctrlTrajectory x α s) (globalMinimizers f) ≤ r` for all `s ≥ τ`. -/
theorem practical_stability_of_isQuasiOptCtrl {M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ) (hM : 0 < M)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {η₀_max : ℝ} (hη₀_max : 0 ≤ η₀_max) :
    ∃ lam₀ > 0, ∃ ε_max > 0,
      ∀ {lam ε₀ : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ},
        0 < lam → lam ≤ lam₀ → IsQuasiOptCtrl lam M f x α η ε₀ →
        (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal ≤ η₀_max → ε₀ ≤ ε_max →
        ∃ τ > 0, ∀ s ≥ τ, Metric.infDist (ctrlTrajectory x α s) (globalMinimizers f) ≤ r := by
  set C_M : ℝ := (1 / 2 : ℝ) * M + (fHigh - fLow) / M
  have hCM_pos : 0 < C_M :=
    add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (sub_nonneg.2 hf.low_le_high) hM.le)
  set Δ : ℝ := r / (4 * M)
  have hΔ_pos : 0 < Δ := by positivity
  have hγ_r3 : 0 < γ (r / 3) := ((hasEnergyGap_iff.1 hgap) (r / 3) (by positivity)).1
  set B_cross : ℝ := γ (r / 3) * (Δ / 2)
  have hB_pos : 0 < B_cross := by positivity
  have h1η_pos : 0 < 1 + η₀_max := by linarith
  set r₀ : ℝ := min (r / 4) (B_cross / (4 * (1 + η₀_max) * C_M))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le_r4 : r₀ ≤ r / 4 := min_le_left _ _
  have hCM_r₀ : (1 + η₀_max) * C_M * r₀ ≤ B_cross / 4 := by
    calc (1 + η₀_max) * C_M * r₀
        ≤ (1 + η₀_max) * C_M * (B_cross / (4 * (1 + η₀_max) * C_M)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = B_cross / 4 := by field_simp
  have hγ_r₀ : 0 < γ r₀ := ((hasEnergyGap_iff.1 hgap) r₀ hr₀_pos).1
  set ε_max : ℝ := B_cross / 4
  set J₀_bd : ℝ := (1 + η₀_max) * C_M * Metric.infDist x (globalMinimizers f) + ε_max + 1
  have hJ₀_pos : 0 < J₀_bd := add_pos
    (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) Metric.infDist_nonneg) (by positivity))
    one_pos
  set lam₀ : ℝ := min (1 / Δ) (min (γ r₀ / B_cross) (γ r₀ / (2 * J₀_bd)))
  refine ⟨lam₀, by positivity, ε_max, by positivity,
    fun {lam ε₀ α η} hlam hlam_le hq hη_le hε_le ↦ ?_⟩
  have hlam_Δ : lam * Δ ≤ 1 :=
    (le_div_iff₀ hΔ_pos).1 (by simpa [one_div] using hlam_le.trans (min_le_left _ _))
  have hlam_B : lam * (B_cross / 2) ≤ γ r₀ := by
    have h2 := (le_div_iff₀ hB_pos).1 (hlam_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hlam_J₀ : lam * J₀_bd ≤ γ r₀ / 2 := by
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * J₀_bd)).1
      (hlam_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  let g : ℝ → ℝ := fun s ↦ Metric.infDist (ctrlTrajectory x α s) (globalMinimizers f)
  have hg_cont : ContinuousOn g (Ici 0) :=
    (Metric.continuous_infDist_pt _).comp_continuousOn (ctrlTrajectory_continuousOn x hq.admissible)
  have hex_entry : ∃ τ₀ ∈ Icc (0 : ℝ) (1 / lam), g τ₀ ≤ r₀ := by
    by_contra hnone; push Not at hnone
    have hlb := shiftedCostFunctional_interval_lower_of_gap (T := 1 / lam) hlam hf hgap hr₀_pos
      (by positivity) hq.admissible fun u hu ↦ hnone u ⟨hu.1.le, hu.2⟩
    have hexp1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-lam * (1 / lam)) := by
      have h1 := one_sub_exp_neg_div_ge one_pos one_pos (by norm_num)
      rw [neg_mul, mul_one_div_cancel hlam.ne']
      linarith
    have hJ0_ge : γ r₀ / (2 * lam) ≤ shiftedCostFunctional lam f x α := by
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hγ_r₀.le) hlam.le
      linarith [show γ r₀ / (2 * lam) = γ r₀ * (1 / 2) / lam by ring]
    have hJ0_le : shiftedCostFunctional lam f x α < J₀_bd := by
      have hq0 := shiftedCostFunctional_le_of_isQuasiOptCtrl hlam hf hq le_rfl
      simp only [ctrlTrajectory_zero, add_zero] at hq0
      have hv0 := shiftedValueFun_le_mul_infDist hlam hM hf hmin x
      have hnn := shiftedValueFun_nonneg hlam hM.le hf x
      have hmul := (mul_le_mul_of_nonneg_right (by linarith [hη_le] :
        1 + (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal ≤ 1 + η₀_max) hnn).trans
        (mul_le_mul_of_nonneg_left hv0 h1η_pos.le)
      dsimp only [J₀_bd, C_M] at *; linarith [hε_le]
    have hmul_lt := (mul_lt_mul_of_pos_left hJ0_le hlam).trans_le hlam_J₀
    have hmul_ge := mul_le_mul_of_nonneg_left hJ0_ge hlam.le
    rw [show lam * (γ r₀ / (2 * lam)) = γ r₀ / 2 by field_simp] at hmul_ge
    linarith
  obtain ⟨τ₀, hτ₀_mem, hτ₀_le⟩ := hex_entry
  refine ⟨τ₀ + 1, by linarith [hτ₀_mem.1], fun t₂ ht₂ ↦ ?_⟩
  by_contra hgt
  have hgt' : r < g t₂ := not_le.1 hgt
  obtain ⟨t₁, ht₁_mem, ht₁_eq, ht₁_out⟩ := exists_last_le_of_continuousOn (a := τ₀) (b := t₂)
    (c := r₀) (by linarith [ht₂]) (hg_cont.mono fun _ hs ↦ hτ₀_mem.1.trans hs.1) hτ₀_le
    (by linarith)
  have ht₁_nn : 0 ≤ t₁ := hτ₀_mem.1.trans ht₁_mem.1
  obtain ⟨t_mid, htmid_mem, htmid_eq, htmid_out⟩ := exists_last_le_of_continuousOn (c := r / 2)
    ht₁_mem.2 (hg_cont.mono fun _ hs ↦ ht₁_nn.trans hs.1) (by linarith) (by linarith)
  have htmid_nn : 0 ≤ t_mid := ht₁_nn.trans htmid_mem.1
  have hJt₁_le : shiftedCostFunctional lam f (ctrlTrajectory x α t₁) (fun s ↦ α (s + t₁)) ≤
      B_cross / 2 := by
    have hq1 := shiftedCostFunctional_le_of_isQuasiOptCtrl hlam hf hq ht₁_nn
    have hv1 := shiftedValueFun_le_mul_infDist hlam hM hf hmin (ctrlTrajectory x α t₁)
    rw [show Metric.infDist (ctrlTrajectory x α t₁) (globalMinimizers f) = r₀ from ht₁_eq] at hv1
    have hnn := shiftedValueFun_nonneg hlam hM.le hf (ctrlTrajectory x α t₁)
    have hmul := (mul_le_mul_of_nonneg_right (by linarith [hη_le] :
      1 + (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal ≤ 1 + η₀_max) hnn).trans
      (mul_le_mul_of_nonneg_left hv1 h1η_pos.le)
    dsimp only [C_M, ε_max] at *; linarith [hCM_r₀, hε_le]
  have hJmid_le_Jt₁ :
      shiftedCostFunctional lam f (ctrlTrajectory x α t_mid) (fun s ↦ α (s + t_mid)) ≤
        shiftedCostFunctional lam f (ctrlTrajectory x α t₁) (fun s ↦ α (s + t₁)) := by
    set δt := t_mid - t₁
    have hδt : 0 ≤ δt := sub_nonneg.2 htmid_mem.1
    have hsp := shiftedCostFunctional_split_lower_of_gap (T := δt) hlam hf hgap hr₀_pos hδt
      (hq.admissible.shift ht₁_nn) fun u hu ↦ by
        rw [ctrlTrajectory_shift x hq.admissible ht₁_nn hu.1.le]
        exact ht₁_out (u + t₁) ⟨by linarith [hu.1],
          by linarith [hu.2, htmid_mem.2, show δt = t_mid - t₁ from rfl]⟩
    have hshift_eq : ctrlTrajectory (ctrlTrajectory x α t₁) (fun s ↦ α (s + t₁)) δt =
        ctrlTrajectory x α t_mid := by
      rw [ctrlTrajectory_shift x hq.admissible ht₁_nn hδt]; dsimp [δt]; ring_nf
    rw [hshift_eq, show (fun s ↦ α (s + δt + t₁)) = (fun s ↦ α (s + t_mid)) from
      funext fun s ↦ by dsimp [δt]; congr 1; ring] at hsp
    have hJt₁_lt_gap : shiftedCostFunctional lam f (ctrlTrajectory x α t₁) (fun s ↦ α (s + t₁)) ≤
        γ r₀ / lam := (le_div_iff₀' hlam).2
      ((mul_le_mul_of_nonneg_left hJt₁_le hlam.le).trans hlam_B)
    have hdiff : Real.exp (-lam * δt) *
        (shiftedCostFunctional lam f (ctrlTrajectory x α t_mid) (fun s ↦ α (s + t_mid)) -
          γ r₀ / lam) ≤
        shiftedCostFunctional lam f (ctrlTrajectory x α t₁) (fun s ↦ α (s + t₁)) -
          γ r₀ / lam := by
      linarith [show γ r₀ * (1 - Real.exp (-lam * δt)) / lam =
        γ r₀ / lam - Real.exp (-lam * δt) * (γ r₀ / lam) by ring]
    have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (lam * δt)).le
    rw [← mul_assoc, ← Real.exp_add, show lam * δt + -lam * δt = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    have hneg := mul_le_mul_of_nonpos_right (Real.one_le_exp (by positivity : 0 ≤ lam * δt))
      (sub_nonpos.2 hJt₁_lt_gap)
    linarith
  have hΔ_le : Δ ≤ t₂ - t_mid := by
    have h1 : g t₂ ≤ g t_mid + dist (ctrlTrajectory x α t₂) (ctrlTrajectory x α t_mid) :=
      Metric.infDist_le_infDist_add_dist
    have h2 := norm_ctrlTrajectory_sub_le x hq.admissible htmid_nn (htmid_nn.trans htmid_mem.2)
    rw [abs_of_nonneg (sub_nonneg.2 htmid_mem.2), ← dist_eq_norm] at h2
    have htime : r / (2 * M) < t₂ - t_mid :=
      (div_lt_iff₀ (mul_pos two_pos hM)).2 (by linarith [htmid_eq])
    exact (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)).trans htime.le
  have hJmid_ge := shiftedCostFunctional_interval_lower_of_gap (T := Δ) hlam hf hgap
    (by positivity : 0 < r / 3) hΔ_pos.le (hq.admissible.shift htmid_nn) fun u hu ↦ by
      rw [ctrlTrajectory_shift x hq.admissible htmid_nn hu.1.le]
      have hgt_r2 := htmid_out (u + t_mid) ⟨by linarith [hu.1], by linarith [hu.2, hΔ_le]⟩
      change r / 2 < Metric.infDist _ (globalMinimizers f) at hgt_r2
      linarith
  have hexp_ge := mul_le_mul_of_nonneg_left (one_sub_exp_neg_div_ge hlam hΔ_pos hlam_Δ) hγ_r3.le
  dsimp only [B_cross] at hJt₁_le hB_pos
  linarith [show γ (r / 3) * ((1 - Real.exp (-lam * Δ)) / lam) =
    γ (r / 3) * (1 - Real.exp (-lam * Δ)) / lam by ring]

/-- **Practical stability for optimal controls**: under `IsNiceObj`, `HasMinimizer`, `HasEnergyGap`,
and `M > 0`, for any initial state `x` and target radius `r > 0`, there exists `lam₀ > 0` such that
whenever `0 < lam ≤ lam₀` and `IsOptimalCtrl lam M f x α`, there exists `τ > 0` with
`Metric.infDist (ctrlTrajectory x α s) (globalMinimizers f) ≤ r` for all `s ≥ τ`. -/
theorem practical_stability_of_isOptimalCtrl {M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ) (hM : 0 < M)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      ∃ τ > 0, ∀ s ≥ τ, Metric.infDist (ctrlTrajectory x α s) (globalMinimizers f) ≤ r := by
  obtain ⟨lam₀, hlam₀, ε_max, hε_pos, hstab⟩ :=
    practical_stability_of_isQuasiOptCtrl hf hmin hgap hM x hr (η₀_max := 0) le_rfl
  refine ⟨lam₀, hlam₀, fun {lam α} hlam hlam_le hopt ↦ hstab hlam hlam_le
    (hopt.isQuasiOptCtrl hlam hf) (by simp) hε_pos.le⟩

/-- **Counterexample for constant-`ε` trajectories (`ε > 0`) at `t = 0`**:
for `f(z) = min ‖z‖ 1` on `EuclideanSpace ℝ (Fin 1)` (satisfying `IsNiceObj`, `HasMinimizer`,
compact `globalMinimizers f = {0}`, and `HasEnergyGap`), for *every* `lam > 0`, `M > 0`, and
`ε > 0`, there exists an `ε`-optimal control `α` at `x = 0` (`IsEpsOptimalTrajectory lam M f 0 α ε`)
whose trajectory permanently escapes to distance `2 > 1` from `globalMinimizers f`. -/
theorem exists_isEpsOptimalTrajectory_not_eventually_near_min :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (γ : ℝ → ℝ),
      IsNiceObj f 0 1 ∧ HasMinimizer f ∧ IsCompact (globalMinimizers f) ∧ HasEnergyGap f γ ∧
      ∀ {lam M ε : ℝ}, 0 < lam → 0 < M → 0 < ε →
        ∃ α : ℝ → EuclideanSpace ℝ (Fin 1), IsEpsOptimalTrajectory lam M f 0 α ε ∧
          ∀ τ ≥ 0, ∃ s ≥ τ,
            (1 : ℝ) < Metric.infDist (ctrlTrajectory 0 α s) (globalMinimizers f) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ min ‖z‖ 1
  have hf_nice : IsNiceObj f 0 1 := by
    have hb : ∀ z, 0 ≤ f z ∧ f z ≤ 1 := fun z ↦
      ⟨le_min (norm_nonneg z) zero_le_one, min_le_right ‖z‖ 1⟩
    exact isNiceObj_iff.2 ⟨continuous_norm.min continuous_const, hb,
      le_antisymm (le_globalMinVal fun z ↦ (hb z).1)
        (by simpa [f] using globalMinVal_le ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ (hb z).1⟩ 0)⟩
  have hmin_eq : globalMinimizers f = {0} := by
    ext z; rw [mem_globalMinimizers_iff, ← hf_nice.low_eq_globalMinVal, mem_singleton_iff]
    exact ⟨fun hz ↦ by by_contra hne; linarith [lt_min (norm_pos_iff.2 hne) one_pos],
      by rintro rfl; simp [f]⟩
  have hgap : HasEnergyGap f (fun δ ↦ min δ 1) := hasEnergyGap_iff.2 fun δ hδ ↦
    ⟨lt_min hδ one_pos, fun z hz ↦ by
      rw [hmin_eq, Metric.infDist_singleton, dist_zero_right] at hz
      rw [← hf_nice.low_eq_globalMinVal, sub_zero]; exact min_le_min_right 1 hz.le⟩
  refine ⟨f, fun δ ↦ min δ 1, hf_nice, hasMinimizer_iff.2 (hmin_eq ▸ singleton_nonempty 0),
    hmin_eq ▸ isCompact_singleton, hgap, fun {lam M ε} hlam hM hε ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hMe₀_norm : ‖M • e₀‖ ≤ M := by rw [norm_smul, Real.norm_of_nonneg hM.le, he₀_norm, mul_one]
  let α_mid : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ if s < 2 / M then M • e₀ else 0
  have hα_mid_adm : IsAdmissibleCtrl M α_mid :=
    (IsAdmissibleCtrl.const hMe₀_norm).piecewise (IsAdmissibleCtrl.zero hM.le) (T := 2 / M)
  set C_ub : ℝ := ((1 / 2 : ℝ) * M ^ 2 + 1) / lam
  have hC_pos : 0 < C_ub := by positivity
  set T : ℝ := C_ub / (lam * ε) + 1
  have hT_pos : 0 < T := by positivity
  let α : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ if s < T then 0 else α_mid (s - T)
  have hα_adm : IsAdmissibleCtrl M α :=
    (IsAdmissibleCtrl.zero hM.le).piecewise hα_mid_adm (T := T)
  refine ⟨α, isEpsOptimalTrajectory_iff.2 ⟨hα_adm, ?_⟩, fun τ _ ↦ ?_⟩
  · have hv0 : valueFun lam M f 0 = 0 := le_antisymm
      (by simpa [f] using valueFun_le_div hlam hM.le hf_nice 0)
      (by simpa using le_valueFun hlam hM.le hf_nice 0)
    have hpw := costFunctional_piecewise hlam hT_pos.le hf_nice 0
      (IsAdmissibleCtrl.zero hM.le) hα_mid_adm (T := T)
    have hhead0 : (∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
        f (ctrlTrajectory 0 (fun _ ↦ 0) s)) * Real.exp (-lam * s)) = 0 := by simp [f]
    rw [hv0, zero_add, show α = (fun s ↦ if s < T then (0 : EuclideanSpace ℝ (Fin 1))
      else α_mid (s - T)) from rfl, hpw, hhead0, zero_add, ctrlTrajectory_zero_ctrl]
    have hmid_le : costFunctional lam f 0 α_mid ≤ C_ub := by
      rw [costFunctional_apply]
      have hmono := setIntegral_mono_on (hα_mid_adm.costFunctional_integrableOn hlam hf_nice 0)
        ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).const_mul ((1 / 2 : ℝ) * M ^ 2 + 1))
        measurableSet_Ioi fun s hs ↦ mul_le_mul_of_nonneg_right (by
          have hns := sq_le_sq' (by linarith [norm_nonneg (α_mid s)]) (hα_mid_adm.norm_le hs.out.le)
          linarith [hf_nice.apply_le (ctrlTrajectory 0 α_mid s)]) (Real.exp_pos _).le
      rw [integral_const_mul, setIntegral_Ioi_exp_neg_mul hlam 0, mul_zero, Real.exp_zero] at hmono
      exact hmono.trans_eq (by dsimp [C_ub]; ring)
    have hexp_gt : C_ub / ε < Real.exp (lam * T) := by
      have h : lam * T = C_ub / ε + lam := by dsimp [T]; field_simp
      linarith [Real.add_one_le_exp (lam * T)]
    have hexp_lt : Real.exp (-lam * T) * C_ub < ε := by
      rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul]
      exact (div_lt_iff₀ (Real.exp_pos _)).2
        ((div_lt_iff₀ hε).1 hexp_gt |>.trans_eq (mul_comm _ _))
    exact (mul_le_mul_of_nonneg_left hmid_le (Real.exp_pos _).le).trans hexp_lt.le
  · set s := max τ (T + 2 / M)
    set u := s - (T + 2 / M)
    have hu_nn : 0 ≤ u := sub_nonneg.2 (le_max_right _ _)
    refine ⟨s, le_max_left _ _, ?_⟩
    have htr1 : ctrlTrajectory 0 α s = ctrlTrajectory 0 α_mid (2 / M + u) := by
      rw [show s = T + (2 / M + u) by dsimp [u]; ring]
      simpa only [ctrlTrajectory_zero_ctrl] using ctrlTrajectory_piecewise_right 0
        (IsAdmissibleCtrl.zero hM.le) hα_mid_adm hT_pos.le (by positivity : 0 ≤ 2 / M + u)
    have htr2 : ctrlTrajectory 0 α_mid (2 / M + u) = (2 : ℝ) • e₀ := by
      have h := ctrlTrajectory_piecewise_right 0 (IsAdmissibleCtrl.const hMe₀_norm)
        (IsAdmissibleCtrl.zero hM.le) (by positivity : 0 ≤ 2 / M) hu_nn
      change ctrlTrajectory 0 (fun r ↦ if r < 2 / M then M • e₀ else 0) (2 / M + u) = _ at h ⊢
      rw [h, ctrlTrajectory_zero_ctrl, ctrlTrajectory_const, zero_add, smul_smul,
        div_mul_cancel₀ _ hM.ne']
    rw [htr1, htr2, hmin_eq, Metric.infDist_singleton, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
    norm_num

end PracticalStability

/-! ### 3. Riccati-Type Value Function -/

section RiccatiValue

/-- Discounted Riccati running cost associated with a target set `O`. -/
def riccatiCost (lam c : ℝ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s in Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
    (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α s) O ^ 2) * Real.exp (-lam * s)

lemma riccatiCost_def (lam c : ℝ) (O : Set (EuclideanSpace ℝ (Fin n))) :
    riccatiCost lam c O = fun x α ↦ ∫ s in Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
      (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α s) O ^ 2) * Real.exp (-lam * s) := by rfl

@[simp, grind =] lemma riccatiCost_apply (lam c : ℝ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    riccatiCost lam c O x α = ∫ s in Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
      (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α s) O ^ 2) * Real.exp (-lam * s) := by rfl

/-- Bounded-control Riccati value function over `M`-admissible controls. -/
def riccatiValueFun (lam M c : ℝ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {v | ∃ α, IsAdmissibleCtrl M α ∧ v = riccatiCost lam c O x α}

lemma riccatiValueFun_def (lam M c : ℝ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : riccatiValueFun lam M c O x =
      sInf {v | ∃ α, IsAdmissibleCtrl M α ∧ v = riccatiCost lam c O x α} := by rfl

/-- Unbounded-control Riccati value function over discounted-$L^2$ controls. -/
def unboundedRiccatiValueFun (lam c : ℝ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {v | ∃ α, IsUnboundedCtrl lam α ∧ v = riccatiCost lam c O x α}

lemma unboundedRiccatiValueFun_def (lam c : ℝ) (O : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : unboundedRiccatiValueFun lam c O x =
      sInf {v | ∃ α, IsUnboundedCtrl lam α ∧ v = riccatiCost lam c O x α} := by rfl

/-- Algebraic Riccati value coefficient `(-lam + √(lam^2 + 4 * c)) / 4`. -/
def riccatiCoeff (lam c : ℝ) : ℝ := (-lam + √(lam ^ 2 + 4 * c)) / 4

lemma riccatiCoeff_def (lam c : ℝ) : riccatiCoeff lam c = (-lam + √(lam ^ 2 + 4 * c)) / 4 := by rfl

/-- Stabilizing algebraic Riccati feedback rate `(-lam + √(lam^2 + 4 * c)) / 2`. -/
def riccatiRate (lam c : ℝ) : ℝ := (-lam + √(lam ^ 2 + 4 * c)) / 2

lemma riccatiRate_def (lam c : ℝ) : riccatiRate lam c = (-lam + √(lam ^ 2 + 4 * c)) / 2 := by rfl

lemma riccatiCoeff_eq_rate_div_two (lam c : ℝ) : riccatiCoeff lam c = riccatiRate lam c / 2 := by
  rw [riccatiCoeff_def, riccatiRate_def]; ring

lemma riccatiRate_pos {lam c : ℝ} (hc : 0 < c) : 0 < riccatiRate lam c := by
  rw [riccatiRate_def]
  have hlt : lam < √(lam ^ 2 + 4 * c) := (le_abs_self lam).trans_lt
    ((Real.sqrt_sq_eq_abs lam).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg lam) (by linarith))
  linarith

lemma riccatiCoeff_pos {lam c : ℝ} (hc : 0 < c) : 0 < riccatiCoeff lam c := by
  rw [riccatiCoeff_eq_rate_div_two]; exact half_pos (riccatiRate_pos hc)

lemma riccatiRate_sq_add_mul_sub {lam c : ℝ} (hc : 0 ≤ c) :
    riccatiRate lam c ^ 2 + lam * riccatiRate lam c - c = 0 := by
  rw [riccatiRate_def]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ lam ^ 2 + 4 * c)]

lemma riccatiRate_le_sqrt {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    riccatiRate lam c ≤ √c := by
  rw [riccatiRate_def]
  have hle : √(lam ^ 2 + 4 * c) ≤ lam + 2 * √c := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ lam + 2 * √c)]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt hc, mul_nonneg hlam (Real.sqrt_nonneg c)])
  linarith

private lemma discounted_halfInfDistSq_interval_eq {lam T : ℝ}
    (O : Set (EuclideanSpace ℝ (Fin n))) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) (hT : 0 ≤ T) :
    ∃ q : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t ∈ Icc 0 T, q t ∈ VariationalAnalysis.clarkeGradSubdiff
        (VariationalAnalysis.halfInfDistSq O) (ctrlTrajectory x α t)) ∧
      IntervalIntegrable (fun t ↦ -lam * (Real.exp (-lam * t) *
        VariationalAnalysis.halfInfDistSq O (ctrlTrajectory x α t)) +
        Real.exp (-lam * t) * ⟪q t, α t⟫_ℝ) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, (-lam * (Real.exp (-lam * t) *
        VariationalAnalysis.halfInfDistSq O (ctrlTrajectory x α t)) +
        Real.exp (-lam * t) * ⟪q t, α t⟫_ℝ)) =
        Real.exp (-lam * T) * VariationalAnalysis.halfInfDistSq O (ctrlTrajectory x α T) -
          VariationalAnalysis.halfInfDistSq O x := by
  let φ := VariationalAnalysis.halfInfDistSq O
  let y := ctrlTrajectory x α
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * φ (y t)
  have hy_ac := hα.ctrlTrajectory_absolutelyContinuousOnInterval x le_rfl hT
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-lam * t)) 0 T :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn)
      |>.absolutelyContinuousOnInterval
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 T :=
    hexp_ac.mul (absolutelyContinuousOnInterval_halfInfDistSq_comp O hy_ac)
  obtain ⟨q, hq_mem, hq_der⟩ :=
    exists_mem_clarkeGradSubdiff_ae_hasDerivAt_halfInfDistSq_comp O hy_ac
  have hy_der := (ae_restrict_iff' measurableSet_Ici).1 (hα.ctrlTrajectory_ae_hasDerivAt x)
  have hψ_der : ∀ᵐ t, t ∈ uIoc 0 T →
      HasDerivAt ψ (-lam * ψ t + Real.exp (-lam * t) * ⟪q t, α t⟫_ℝ) t := by
    rw [uIoc_of_le hT]
    filter_upwards [hq_der, hy_der] with t hqt hyt ht
    have hφt : HasDerivAt (fun s ↦ φ (y s)) ⟪q t, α t⟫_ℝ t := (hyt ht.1.le).deriv ▸ hqt ht
    have hexpt : HasDerivAt (fun s ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
      convert ((hasDerivAt_id' t).const_mul (-lam)).exp using 1; ring
    convert hexpt.mul hφt using 1; dsimp [ψ]; ring
  exact ⟨q, hq_mem, hψ_ac.intervalIntegrable_of_ae_hasDerivAt hψ_der,
    by simpa [ψ, y, φ, ctrlTrajectory_zero] using hψ_ac.integral_eq_sub_of_ae_hasDerivAt hψ_der⟩

private lemma integrableOn_halfInfDistSq_mul_exp {lam : ℝ} (hlam : 0 < lam)
    (O : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) *
      VariationalAnalysis.halfInfDistSq O (ctrlTrajectory x α t)) (Ioi 0) := by
  let φ := VariationalAnalysis.halfInfDistSq O
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * φ (ctrlTrajectory x α t)
  have hψ_cont : ContinuousOn ψ (Ici 0) := (Continuous.continuousOn (by fun_prop)).mul
    ((locallyLipschitz_halfInfDistSq O).continuous.comp_continuousOn
      (hα.ctrlTrajectory_continuousOn x))
  have hψ_nn : ∀ t, 0 ≤ ψ t := fun t ↦ mul_nonneg (Real.exp_pos _).le
    (by dsimp only [φ]; rw [VariationalAnalysis.halfInfDistSq_def]; positivity)
  set B : ℝ := (2 / lam) * (ψ 0 + (1 / lam) * ∫ t in Ioi (0 : ℝ), ‖α t‖ ^ 2 * Real.exp (-lam * t))
  have hbd : ∀ T : ℝ, 0 ≤ T → (∫ t in (0 : ℝ)..T, ‖ψ t‖) ≤ B := fun T hT ↦ by
    obtain ⟨q, hq_mem, hD_int, hD_eq⟩ := discounted_halfInfDistSq_interval_eq O hα hT
    have hψ_int : IntervalIntegrable ψ volume 0 T :=
      (hψ_cont.mono (by rw [uIcc_of_le hT]; exact fun _ ht ↦ ht.1)).intervalIntegrable
    have hα_int : IntervalIntegrable (fun t ↦ ‖α t‖ ^ 2 * Real.exp (-lam * t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
        (hα.integrableOn_sq_mul_exp.mono_set Ioc_subset_Ioi_self)
    have hint := intervalIntegral.integral_mono_on hT
      ((hψ_int.const_mul (lam / 2)).sub (hα_int.const_mul (1 / lam))) (hD_int.const_mul (-1))
      fun t ht ↦ by
        have hq_norm := norm_le_infDist_of_mem_clarkeGradSubdiff_halfInfDistSq (hq_mem t ht)
        have hq_sq : ‖q t‖ ^ 2 ≤ 2 * φ (ctrlTrajectory x α t) := by
          dsimp only [φ]; rw [VariationalAnalysis.halfInfDistSq_def]
          linarith [pow_le_pow_left₀ (norm_nonneg (q t)) hq_norm 2]
        have hcs : ⟪q t, α t⟫_ℝ ≤ (lam / 4) * ‖q t‖ ^ 2 + (1 / lam) * ‖α t‖ ^ 2 := by
          have hexp : (lam / 4) * (‖q t‖ - (2 / lam) * ‖α t‖) ^ 2 =
              (lam / 4) * ‖q t‖ ^ 2 + (1 / lam) * ‖α t‖ ^ 2 - ‖q t‖ * ‖α t‖ := by field_simp; ring
          linarith [real_inner_le_norm (q t) (α t),
            show 0 ≤ (lam / 4) * (‖q t‖ - (2 / lam) * ‖α t‖) ^ 2 by positivity]
        have hmul := mul_le_mul_of_nonneg_left
          (by nlinarith : ⟪q t, α t⟫_ℝ ≤ (lam / 2) * φ (ctrlTrajectory x α t) +
            (1 / lam) * ‖α t‖ ^ 2) (Real.exp_pos (-lam * t)).le
        dsimp only [ψ] at *; linarith
    rw [intervalIntegral.integral_sub (hψ_int.const_mul _) (hα_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hD_eq] at hint
    have hα_le : (∫ t in (0 : ℝ)..T, ‖α t‖ ^ 2 * Real.exp (-lam * t)) ≤
        ∫ t in Ioi (0 : ℝ), ‖α t‖ ^ 2 * Real.exp (-lam * t) := by
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set hα.integrableOn_sq_mul_exp
        (.of_forall fun t ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    rw [intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (hψ_nn t)]
    have hψ0 : ψ 0 = VariationalAnalysis.halfInfDistSq O x := by simp [ψ, φ]
    have h1 : (lam / 2) * (∫ t in (0 : ℝ)..T, ψ t) ≤
        ψ 0 + (1 / lam) * ∫ t in Ioi (0 : ℝ), ‖α t‖ ^ 2 * Real.exp (-lam * t) := by
      linarith [hψ_nn T, mul_le_mul_of_nonneg_left hα_le (by positivity : 0 ≤ 1 / lam)]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / lam)
    rwa [← mul_assoc, show (2 / lam) * (lam / 2) = 1 by field_simp, one_mul] at h2
  exact integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0
    (fun k : ℕ ↦ (hψ_cont.mono fun _ (ht : _ ∈ Icc 0 (k : ℝ)) ↦ ht.1).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    tendsto_natCast_atTop_atTop (.of_forall fun k ↦ hbd k (Nat.cast_nonneg k))

lemma IsUnboundedCtrl.riccatiCost_integrableOn {lam : ℝ} (hlam : 0 < lam) (c : ℝ)
    (O : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) :
    IntegrableOn (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
      (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α s) O ^ 2) * Real.exp (-lam * s))
      (Ioi 0) := by
  refine Integrable.congr ((hα.integrableOn_sq_mul_exp.const_mul (1 / 2 : ℝ)).add
    ((integrableOn_halfInfDistSq_mul_exp hlam O x hα).const_mul c)) (.of_forall fun s ↦ ?_)
  dsimp only [Pi.add_apply, VariationalAnalysis.halfInfDistSq_def]; ring

private lemma riccati_interval_lower_bound {lam c T : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hT : 0 ≤ T) (O : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) :
    riccatiRate lam c * (VariationalAnalysis.halfInfDistSq O x -
      Real.exp (-lam * T) * VariationalAnalysis.halfInfDistSq O (ctrlTrajectory x α T)) ≤
      ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖α t‖ ^ 2 +
        (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α t) O ^ 2) * Real.exp (-lam * t) := by
  set p := riccatiRate lam c
  have hp_pos : 0 < p := riccatiRate_pos hc
  have hp_eq : p ^ 2 + lam * p - c = 0 := riccatiRate_sq_add_mul_sub hc.le
  obtain ⟨q, hq_mem, hD_int, hD_eq⟩ := discounted_halfInfDistSq_interval_eq O hα hT
  have hR_int : IntervalIntegrable (fun t ↦ ((1 / 2 : ℝ) * ‖α t‖ ^ 2 +
      (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α t) O ^ 2) * Real.exp (-lam * t))
      volume 0 T := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    ((hα.riccatiCost_integrableOn hlam c O x).mono_set Ioc_subset_Ioi_self)
  have hint := intervalIntegral.integral_mono_on hT (hD_int.const_mul (-p)) hR_int fun t ht ↦ by
    have hq_norm := norm_le_infDist_of_mem_clarkeGradSubdiff_halfInfDistSq (hq_mem t ht)
    have hq_sq : ‖q t‖ ^ 2 ≤ Metric.infDist (ctrlTrajectory x α t) O ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (q t)) hq_norm 2
    have hexp_sq : ‖α t + p • q t‖ ^ 2 =
        ‖α t‖ ^ 2 + 2 * p * ⟪q t, α t⟫_ℝ + p ^ 2 * ‖q t‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm (q t) (α t), norm_smul,
        Real.norm_of_nonneg hp_pos.le, mul_pow]; ring
    have hineq2 : -p * (-lam * VariationalAnalysis.halfInfDistSq O (ctrlTrajectory x α t) +
        ⟪q t, α t⟫_ℝ) ≤ (1 / 2 : ℝ) * ‖α t‖ ^ 2 +
        (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α t) O ^ 2 := by
      rw [VariationalAnalysis.halfInfDistSq_def]
      nlinarith [mul_le_mul_of_nonneg_left hq_sq (sq_nonneg p),
        show 0 ≤ (1 / 2 : ℝ) * ‖α t + p • q t‖ ^ 2 by positivity]
    have hmul := mul_le_mul_of_nonneg_right hineq2 (Real.exp_pos (-lam * t)).le
    linarith [show -p * (-lam * (Real.exp (-lam * t) *
        VariationalAnalysis.halfInfDistSq O (ctrlTrajectory x α t)) +
        Real.exp (-lam * t) * ⟪q t, α t⟫_ℝ) =
      (-p * (-lam * VariationalAnalysis.halfInfDistSq O (ctrlTrajectory x α t) +
        ⟪q t, α t⟫_ℝ)) * Real.exp (-lam * t) by ring]
  rw [intervalIntegral.integral_const_mul, hD_eq] at hint
  linarith

private lemma riccatiCoeff_mul_infDist_sq_le_riccatiCost {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (O : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsUnboundedCtrl lam α) :
    riccatiCoeff lam c * Metric.infDist x O ^ 2 ≤ riccatiCost lam c O x α := by
  set p := riccatiRate lam c
  have hp_pos : 0 < p := riccatiRate_pos hc
  let ψ : ℝ → ℝ := fun t ↦
    Real.exp (-lam * t) * VariationalAnalysis.halfInfDistSq O (ctrlTrajectory x α t)
  have hψ_int : IntegrableOn ψ (Ioi 0) := integrableOn_halfInfDistSq_mul_exp hlam O x hα
  have hψ_cont : ContinuousOn ψ (Ici 0) := (Continuous.continuousOn (by fun_prop)).mul
    ((locallyLipschitz_halfInfDistSq O).continuous.comp_continuousOn
      (hα.ctrlTrajectory_continuousOn x))
  have hψ_nn : ∀ t, 0 ≤ ψ t := fun t ↦ mul_nonneg (Real.exp_pos _).le
    (by rw [VariationalAnalysis.halfInfDistSq_def]; positivity)
  rw [show riccatiCoeff lam c * Metric.infDist x O ^ 2 = p * VariationalAnalysis.halfInfDistSq O x
    by rw [riccatiCoeff_eq_rate_div_two, VariationalAnalysis.halfInfDistSq_def]; ring]
  by_contra hlt
  set δ := (p * VariationalAnalysis.halfInfDistSq O x - riccatiCost lam c O x α) / p
  have hδ_pos : 0 < δ := div_pos (sub_pos.2 (not_le.1 hlt)) hp_pos
  have hψ_ge : ∀ T ≥ 0, δ ≤ ψ T := fun T hT ↦ by
    have h1 := riccati_interval_lower_bound hlam hc hT O x hα
    have h2 : (∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖α t‖ ^ 2 +
        (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α t) O ^ 2) * Real.exp (-lam * t)) ≤
        riccatiCost lam c O x α := by
      rw [intervalIntegral.integral_of_le hT, riccatiCost_apply]
      exact setIntegral_mono_set (hα.riccatiCost_integrableOn hlam c O x)
        (.of_forall fun s ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    have hpδ := mul_div_cancel₀ (p * VariationalAnalysis.halfInfDistSq O x -
      riccatiCost lam c O x α) hp_pos.ne'
    exact le_of_mul_le_mul_left (by dsimp [ψ, δ] at *; linarith : p * δ ≤ p * ψ T) hp_pos
  set I_ψ := ∫ t in Ioi (0 : ℝ), ψ t
  have hI_nn : 0 ≤ I_ψ := setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hψ_nn t
  set T₀ := (I_ψ + 1) / δ
  have hT₀_nn : 0 ≤ T₀ := by positivity
  have hc_eq := intervalIntegral.integral_const (a := (0 : ℝ)) (b := T₀) δ
  simp only [sub_zero, smul_eq_mul, mul_comm T₀ δ] at hc_eq
  have hconst_int : δ * T₀ ≤ ∫ t in (0 : ℝ)..T₀, ψ t := hc_eq ▸ intervalIntegral.integral_mono_on
    hT₀_nn intervalIntegrable_const
    ((hψ_cont.mono (by rw [uIcc_of_le hT₀_nn]; exact fun _ ht ↦ ht.1)).intervalIntegrable)
    fun t ht ↦ hψ_ge t ht.1
  have hle_I : (∫ t in (0 : ℝ)..T₀, ψ t) ≤ I_ψ := by
    rw [intervalIntegral.integral_of_le hT₀_nn]
    exact setIntegral_mono_set hψ_int (.of_forall hψ_nn) (Eventually.of_forall Ioc_subset_Ioi_self)
  linarith [mul_div_cancel₀ (I_ψ + 1) hδ_pos.ne']

/-- **Universal Riccati lower bound (unbounded controls)**: for all `lam > 0`, `c > 0`, and `x`,
`riccatiCoeff lam c * Metric.infDist x O ^ 2 ≤ unboundedRiccatiValueFun lam c O x`. -/
theorem riccatiCoeff_mul_infDist_sq_le_unboundedRiccatiValueFun {lam c : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (O : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    riccatiCoeff lam c * Metric.infDist x O ^ 2 ≤ unboundedRiccatiValueFun lam c O x := by
  rw [unboundedRiccatiValueFun_def]
  exact le_csInf ⟨_, _, IsUnboundedCtrl.zero hlam, rfl⟩ fun _ ⟨α, hα, hv⟩ ↦
    hv ▸ riccatiCoeff_mul_infDist_sq_le_riccatiCost hlam hc O x hα

/-- **Universal Riccati lower bound (bounded controls)**: for all `M ≥ 0`, `lam > 0`, `c > 0`,
and `x`, `riccatiCoeff lam c * Metric.infDist x O ^ 2 ≤ riccatiValueFun lam M c O x`. -/
theorem riccatiCoeff_mul_infDist_sq_le_riccatiValueFun {lam M c : ℝ}
    (hM : 0 ≤ M) (hlam : 0 < lam) (hc : 0 < c) (O : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    riccatiCoeff lam c * Metric.infDist x O ^ 2 ≤ riccatiValueFun lam M c O x := by
  rw [riccatiValueFun_def]
  exact le_csInf ⟨_, _, IsAdmissibleCtrl.zero hM, rfl⟩ fun _ ⟨α, hα, hv⟩ ↦
    hv ▸ riccatiCoeff_mul_infDist_sq_le_riccatiCost hlam hc O x (hα.isUnboundedCtrl hlam)

private lemma feedback_ctrl_props {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO_ne : O.Nonempty) (hO_comp : IsCompact O)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ z ∈ O, dist x z = Metric.infDist x O ∧
      let α := fun t ↦ (-riccatiRate lam c * Real.exp (-riccatiRate lam c * t)) • (x - z)
      IsUnboundedCtrl lam α ∧
      (∀ t ≥ 0, ctrlTrajectory x α t = z + Real.exp (-riccatiRate lam c * t) • (x - z)) ∧
      (∀ t ≥ 0, ‖α t‖ ≤ riccatiRate lam c * Metric.infDist x O) ∧
      riccatiCost lam c O x α ≤ riccatiCoeff lam c * Metric.infDist x O ^ 2 := by
  obtain ⟨z, hz_mem⟩ := nonempty_distProjSet hO_ne hO_comp x
  obtain ⟨hzO, hdist⟩ := mem_distProjSet_iff.1 hz_mem
  refine ⟨z, hzO, hdist, ?_⟩
  set p := riccatiRate lam c
  have hp_pos : 0 < p := riccatiRate_pos hc
  have hp_eq : p ^ 2 + lam * p - c = 0 := riccatiRate_sq_add_mul_sub hc.le
  let α : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (-p * Real.exp (-p * t)) • (x - z)
  have hα_cont : Continuous α :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul
      continuous_const
  have hα_norm_sq : ∀ t : ℝ, ‖α t‖ ^ 2 * Real.exp (-lam * t) =
      (p ^ 2 * ‖x - z‖ ^ 2) * Real.exp (-(lam + 2 * p) * t) := fun t ↦ by
    simp only [α, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, ← Real.exp_nat_mul]
    calc p ^ 2 * Real.exp ((2 : ℕ) * (-p * t)) * ‖x - z‖ ^ 2 * Real.exp (-lam * t)
        = p ^ 2 * ‖x - z‖ ^ 2 * (Real.exp ((2 : ℕ) * (-p * t)) * Real.exp (-lam * t)) := by ring
      _ = (p ^ 2 * ‖x - z‖ ^ 2) * Real.exp (-(lam + 2 * p) * t) := by
          rw [← Real.exp_add]; congr 2; push_cast; ring
  have hα_unb : IsUnboundedCtrl lam α := isUnboundedCtrl_iff.2 ⟨hα_cont.measurable,
    Integrable.congr ((integrableOn_exp_mul_Ioi (by linarith : -(lam + 2 * p) < 0) 0).const_mul
      (p ^ 2 * ‖x - z‖ ^ 2)) (.of_forall fun t ↦ (hα_norm_sq t).symm)⟩
  have htraj : ∀ t ≥ 0, ctrlTrajectory x α t = z + Real.exp (-p * t) • (x - z) := fun t _ ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r ↦ Real.exp (-p * r) • (x - z)) (α s) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r ↦ Real.exp (-p * r)) (-p * Real.exp (-p * s)) s := by
        convert ((hasDerivAt_id' s).const_mul (-p)).exp using 1; ring
      exact h1.smul_const (x - z)
    rw [ctrlTrajectory_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hα_cont.intervalIntegrable 0 t), neg_mul, mul_zero, Real.exp_zero, one_smul]
    abel
  have hα_bd : ∀ t ≥ 0, ‖α t‖ ≤ p * Metric.infDist x O := fun t ht ↦ by
    simp only [α, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp_pos,
      abs_of_pos (Real.exp_pos _), ← dist_eq_norm, hdist]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.2 (by nlinarith)) hp_pos.le) Metric.infDist_nonneg).trans_eq (by ring)
  have hcost : riccatiCost lam c O x α ≤ riccatiCoeff lam c * Metric.infDist x O ^ 2 := by
    rw [riccatiCost_apply]
    have hrate_pos : 0 < lam + 2 * p := by linarith
    have hmono := setIntegral_mono_on (hα_unb.riccatiCost_integrableOn hlam c O x)
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hrate_pos) 0).const_mul
        ((1 / 2 : ℝ) * (p ^ 2 + c) * ‖x - z‖ ^ 2)) measurableSet_Ioi fun s hs ↦ by
        have hd_le : Metric.infDist (ctrlTrajectory x α s) O ≤ Real.exp (-p * s) * ‖x - z‖ := by
          refine (Metric.infDist_le_dist_of_mem hzO).trans ?_
          rw [htraj s hs.out.le, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (Real.exp_pos _).le]
        have hd_sq : Metric.infDist (ctrlTrajectory x α s) O ^ 2 ≤
            Real.exp (-2 * p * s) * ‖x - z‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hd_le 2
          rw [mul_pow, ← Real.exp_nat_mul] at hsq
          exact hsq.trans_eq (by congr 2; push_cast; ring)
        have hexp_comb : Real.exp (-2 * p * s) * Real.exp (-lam * s) =
            Real.exp (-(lam + 2 * p) * s) := by rw [← Real.exp_add]; congr 1; ring
        calc ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
              (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α s) O ^ 2) * Real.exp (-lam * s)
            = (1 / 2 : ℝ) * (‖α s‖ ^ 2 * Real.exp (-lam * s)) +
              (c / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α s) O ^ 2 *
                Real.exp (-lam * s) := by ring
          _ ≤ (1 / 2 : ℝ) * ((p ^ 2 * ‖x - z‖ ^ 2) * Real.exp (-(lam + 2 * p) * s)) +
              (c / 2 : ℝ) * (Real.exp (-2 * p * s) * ‖x - z‖ ^ 2) * Real.exp (-lam * s) := by
              rw [hα_norm_sq s]; gcongr
          _ = ((1 / 2 : ℝ) * (p ^ 2 + c) * ‖x - z‖ ^ 2) * Real.exp (-(lam + 2 * p) * s) := by
              linear_combination (c / 2) * ‖x - z‖ ^ 2 * hexp_comb
    rw [integral_const_mul, setIntegral_Ioi_exp_neg_mul hrate_pos 0, mul_zero,
      Real.exp_zero] at hmono
    refine hmono.trans_eq ?_
    rw [← dist_eq_norm, hdist, riccatiCoeff_eq_rate_div_two,
      show p ^ 2 + c = p * (lam + 2 * p) by linarith [hp_eq]]
    field_simp [hrate_pos.ne']; dsimp [p]; ring
  exact ⟨hα_unb, htraj, hα_bd, hcost⟩

/-- **Exact closed-form evaluation of `unboundedRiccatiValueFun`**: for all `lam > 0`, `c > 0`,
nonempty compact `O`, and `x`,
`unboundedRiccatiValueFun lam c O x = riccatiCoeff lam c * Metric.infDist x O ^ 2`. -/
theorem unboundedRiccatiValueFun_eq {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO_ne : O.Nonempty) (hO_comp : IsCompact O)
    (x : EuclideanSpace ℝ (Fin n)) :
    unboundedRiccatiValueFun lam c O x = riccatiCoeff lam c * Metric.infDist x O ^ 2 := by
  refine le_antisymm ?_ (riccatiCoeff_mul_infDist_sq_le_unboundedRiccatiValueFun hlam hc O x)
  obtain ⟨z, _, _, hα_unb, _, _, hcost⟩ := feedback_ctrl_props hlam hc hO_ne hO_comp x
  have hbdd : BddBelow {v | ∃ β, IsUnboundedCtrl lam β ∧ v = riccatiCost lam c O x β} :=
    ⟨0, fun _ ⟨β, _, hv⟩ ↦ hv ▸ setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      mul_nonneg (by positivity) (Real.exp_pos _).le⟩
  rw [unboundedRiccatiValueFun_def]
  exact (csInf_le hbdd ⟨_, hα_unb, rfl⟩).trans hcost

/-- **Exact closed-form evaluation of `riccatiValueFun` when `riccatiRate lam c * infDist ≤ M`**:
whenever `riccatiRate lam c * Metric.infDist x O ≤ M`, the stabilizing feedback control is
`M`-admissible and `riccatiValueFun lam M c O x = riccatiCoeff lam c * Metric.infDist x O ^ 2`. -/
theorem riccatiValueFun_eq_of_rate_mul_infDist_le {lam M c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO_ne : O.Nonempty) (hO_comp : IsCompact O)
    {x : EuclideanSpace ℝ (Fin n)} (hxM : riccatiRate lam c * Metric.infDist x O ≤ M) :
    riccatiValueFun lam M c O x = riccatiCoeff lam c * Metric.infDist x O ^ 2 := by
  have hM0 : 0 ≤ M := (mul_nonneg (riccatiRate_pos hc).le Metric.infDist_nonneg).trans hxM
  refine le_antisymm ?_ (riccatiCoeff_mul_infDist_sq_le_riccatiValueFun hM0 hlam hc O x)
  obtain ⟨z, _, _, hα_unb, _, hα_bd, hcost⟩ := feedback_ctrl_props hlam hc hO_ne hO_comp x
  have hα_adm : IsAdmissibleCtrl M
      (fun t ↦ (-riccatiRate lam c * Real.exp (-riccatiRate lam c * t)) • (x - z)) :=
    isAdmissibleCtrl_iff.2 ⟨hα_unb.measurable, fun t ht ↦ (hα_bd t ht).trans hxM⟩
  have hbdd : BddBelow {v | ∃ β, IsAdmissibleCtrl M β ∧ v = riccatiCost lam c O x β} :=
    ⟨0, fun _ ⟨β, _, hv⟩ ↦ hv ▸ setIntegral_nonneg measurableSet_Ioi fun s _ ↦
      mul_nonneg (by positivity) (Real.exp_pos _).le⟩
  rw [riccatiValueFun_def]
  exact (csInf_le hbdd ⟨_, hα_adm, rfl⟩).trans hcost

/-- **Counterexample for fixed `M` and large `‖x‖`**: on `EuclideanSpace ℝ (Fin 1)` with
`lam = 1`, `M = 1`, `c = 12`, and nonempty compact `O = {0}`, there exists `x` such that
`riccatiValueFun 1 1 12 {0} x ≠ riccatiCoeff 1 12 * Metric.infDist x {0} ^ 2`. -/
theorem exists_riccatiValueFun_ne_riccatiCoeff_mul_infDist_sq :
    ∃ x : EuclideanSpace ℝ (Fin 1),
      riccatiValueFun 1 1 12 {0} x ≠ riccatiCoeff 1 12 * Metric.infDist x {0} ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin 1) := (10 : ℝ) • e₀
  have hx_norm : ‖x‖ = 10 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), show ‖e₀‖ = 1 by simp [e₀], mul_one]
  refine ⟨x, ?_⟩
  have hcoeff : riccatiCoeff 1 12 * Metric.infDist x {0} ^ 2 = 150 := by
    rw [riccatiCoeff_def, Metric.infDist_singleton, dist_zero_right, hx_norm,
      show (1 : ℝ) ^ 2 + 4 * 12 = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num
  have hlb : (243 : ℝ) ≤ riccatiValueFun 1 1 12 {0} x := by
    rw [riccatiValueFun_def]
    refine le_csInf ⟨_, _, IsAdmissibleCtrl.zero (by norm_num), rfl⟩ fun _ ⟨α, hα, hv⟩ ↦ ?_
    rw [hv, riccatiCost_apply]
    have hI := (hα.isUnboundedCtrl one_pos).riccatiCost_integrableOn one_pos 12 {0} x
    have hle_Ioi : (∫ s in (0 : ℝ)..1, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
        (12 / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α s) {0} ^ 2) * Real.exp (-1 * s)) ≤
        ∫ s in Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖α s‖ ^ 2 +
          (12 / 2 : ℝ) * Metric.infDist (ctrlTrajectory x α s) {0} ^ 2) * Real.exp (-1 * s) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set hI
        (.of_forall fun s ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      ((Continuous.continuousOn (f := fun s : ℝ ↦ (486 : ℝ) * Real.exp (-1 * s))
        (by fun_prop)).intervalIntegrable)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        (hI.mono_set Ioc_subset_Ioi_self)) fun s hs ↦ by
        have hnb := norm_ctrlTrajectory_sub_le x hα le_rfl hs.1
        rw [ctrlTrajectory_zero, sub_zero, abs_of_nonneg hs.1] at hnb
        have htri := norm_sub_norm_le x (ctrlTrajectory x α s)
        rw [norm_sub_rev] at htri
        have hy_ge : (9 : ℝ) ≤ ‖ctrlTrajectory x α s‖ := by linarith [hs.2]
        have hsq : (81 : ℝ) ≤ Metric.infDist (ctrlTrajectory x α s) {0} ^ 2 := by
          rw [Metric.infDist_singleton, dist_zero_right]; nlinarith
        exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖α s‖]) (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul, integral_interval_exp_neg_mul one_pos] at hmono
    linarith [one_sub_exp_neg_div_ge one_pos one_pos (by norm_num)]
  linarith

end RiccatiValue

/-! ### 4. Quadratic Value Sandwich and Trajectory-Wise Polyak--Łojasiewicz Inequality -/

section SandwichAndPL

private lemma shiftedValueFun_le_riccatiCoeff_mul_infDist_sq {lam M fLow fHigh r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hcomp : IsCompact (globalMinimizers f))
    (hQG : HasQuadGrowth f r c₁ c₂) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ_r : Metric.infDist ξ (globalMinimizers f) ≤ r)
    (hξ_M : riccatiRate lam c₂ * Metric.infDist ξ (globalMinimizers f) ≤ M) :
    shiftedValueFun lam M f ξ ≤
      riccatiCoeff lam c₂ * Metric.infDist ξ (globalMinimizers f) ^ 2 := by
  obtain ⟨hr_pos, hc₁_pos, hc₁_le_c₂, hQG_bd⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  obtain ⟨z, hzO, hdist, hβ_unb, htraj, hβ_bd, hcost⟩ :=
    feedback_ctrl_props hlam hc₂_pos (hasMinimizer_iff.1 hmin) hcomp ξ
  let β : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ (-riccatiRate lam c₂ * Real.exp (-riccatiRate lam c₂ * t)) • (ξ - z)
  have hβ_adm : IsAdmissibleCtrl M β :=
    isAdmissibleCtrl_iff.2 ⟨hβ_unb.measurable, fun t ht ↦ (hβ_bd t ht).trans hξ_M⟩
  have hv_le := valueFun_le_costFunctional hlam hf.shiftedObj (x := ξ) hβ_adm
  rw [← shiftedValueFun_def] at hv_le
  have hcost_le : costFunctional lam (shiftedObj f) ξ β ≤
      riccatiCost lam c₂ (globalMinimizers f) ξ β := by
    rw [costFunctional_apply, riccatiCost_apply]
    refine setIntegral_mono_on (hβ_adm.costFunctional_integrableOn hlam hf.shiftedObj ξ)
      (hβ_unb.riccatiCost_integrableOn hlam c₂ (globalMinimizers f) ξ) measurableSet_Ioi
      fun s hs ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hinf_le : Metric.infDist (ctrlTrajectory ξ β s) (globalMinimizers f) ≤ r := by
      refine (Metric.infDist_le_dist_of_mem hzO).trans ?_
      rw [htraj s hs.out.le, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm, hdist]
      have hs0 : 0 < s := hs.out
      have hp₂_pos : 0 < riccatiRate lam c₂ := riccatiRate_pos hc₂_pos
      have hexp1 : Real.exp (-riccatiRate lam c₂ * s) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith)
      exact (mul_le_of_le_one_left Metric.infDist_nonneg hexp1).trans hξ_r
    rw [shiftedObj_apply]
    linarith [(hQG_bd _ hinf_le).2]
  exact (hv_le.trans hcost_le).trans hcost

private lemma riccatiCoeff_mul_infDist_sq_le_shiftedValueFun {lam M fLow fHigh r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hf : IsNiceObj f fLow fHigh) (hQG : HasQuadGrowth f r c₁ c₂)
    (hlam_c₁ : lam ≤ √c₁ / 4) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ_r4 : Metric.infDist ξ (globalMinimizers f) ≤ r / 4) :
    riccatiCoeff lam c₁ * Metric.infDist ξ (globalMinimizers f) ^ 2 ≤
      shiftedValueFun lam M f ξ := by
  obtain ⟨hr_pos, hc₁_pos, _, hQG_bd⟩ := hasQuadGrowth_iff.1 hQG
  let O := globalMinimizers f
  rw [shiftedValueFun_def]
  refine le_valueFun_of_forall hM fun β hβ ↦ ?_
  by_cases hall : ∀ s ≥ 0, Metric.infDist (ctrlTrajectory ξ β s) O ≤ r
  · have hrc := riccatiCoeff_mul_infDist_sq_le_riccatiCost hlam hc₁_pos O ξ
      (hβ.isUnboundedCtrl hlam)
    refine hrc.trans ?_
    rw [riccatiCost_apply, costFunctional_apply]
    refine setIntegral_mono_on
      ((hβ.isUnboundedCtrl hlam).riccatiCost_integrableOn hlam c₁ O ξ)
      (hβ.costFunctional_integrableOn hlam hf.shiftedObj ξ) measurableSet_Ioi
      fun s hs ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [shiftedObj_apply]
    linarith [(hQG_bd _ (hall s hs.out.le)).1]
  · push Not at hall
    obtain ⟨s₁, hs₁_nn, hs₁_gt⟩ := hall
    let g : ℝ → ℝ := fun s ↦ Metric.infDist (ctrlTrajectory ξ β s) O
    have hg_cont : ContinuousOn g (Ici 0) :=
      (Metric.continuous_infDist_pt O).comp_continuousOn (ctrlTrajectory_continuousOn ξ hβ)
    have hg0 : g 0 ≤ r / 4 := by simpa [g, O, ctrlTrajectory_zero] using hξ_r4
    have hrev_cont : ContinuousOn (fun u ↦ -g (s₁ - u)) (Icc 0 s₁) :=
      (hg_cont.comp (continuousOn_const.sub continuousOn_id)
        fun u (hu : u ∈ Icc 0 s₁) ↦ show 0 ≤ s₁ - u from sub_nonneg.2 hu.2).neg
    obtain ⟨u₀, hu₀_mem, hu₀_eq, hu₀_out⟩ :=
      exists_last_le_of_continuousOn (g := fun u ↦ -g (s₁ - u)) (c := -r) hs₁_nn hrev_cont
        (by rw [sub_zero]; linarith [show r < g s₁ from hs₁_gt])
        (by rw [sub_self]; linarith)
    set T := s₁ - u₀
    have hT_nn : 0 ≤ T := sub_nonneg.2 hu₀_mem.2
    have hgT : g T = r := by change -g T = -r at hu₀_eq; linarith
    have hg_le_r : ∀ s ∈ Icc 0 T, g s ≤ r := fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact hgT.le
      · have hout := hu₀_out (s₁ - s) ⟨by dsimp [T] at hlt; linarith, by linarith [hs.1]⟩
        change -r < -g (s₁ - (s₁ - s)) at hout
        rw [sub_sub_cancel] at hout; linarith
    obtain ⟨s₀, hs₀_mem, hs₀_eq, hs₀_out⟩ :=
      exists_last_le_of_continuousOn (c := r / 4) hT_nn
        (hg_cont.mono fun _ hs ↦ hs.1) hg0 (by linarith)
    have hsp := costFunctional_split hlam hT_nn hf.shiftedObj ξ hβ
    have htail_nn : 0 ≤ Real.exp (-lam * T) *
        costFunctional lam (shiftedObj f) (ctrlTrajectory ξ β T) (fun s ↦ β (s + T)) :=
      mul_nonneg (Real.exp_pos _).le
        (by simpa [zero_div] using le_costFunctional hlam hf.shiftedObj _ (hβ.shift hT_nn))
    let F : ℝ → ℝ := fun s ↦ ((1 / 2 : ℝ) * ‖β s‖ ^ 2 +
      shiftedObj f (ctrlTrajectory ξ β s)) * Real.exp (-lam * s)
    have hF_int : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable F volume a b := fun a b ha hab ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        ((hβ.costFunctional_integrableOn hlam hf.shiftedObj ξ).mono_set
          fun _ hs ↦ ha.trans_lt hs.1)
    have hsplit_0T : (∫ s in (0 : ℝ)..T, F s) =
        (∫ s in (0 : ℝ)..s₀, F s) + ∫ s in s₀..T, F s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF_int 0 s₀ le_rfl hs₀_mem.1) (hF_int s₀ T hs₀_mem.1 hs₀_mem.2)).symm
    have hp₁_le : riccatiRate lam c₁ ≤ √c₁ := riccatiRate_le_sqrt hlam.le hc₁_pos.le
    have hhead : riccatiCoeff lam c₁ * Metric.infDist ξ O ^ 2 -
        (√c₁ / 32) * r ^ 2 * Real.exp (-lam * s₀) ≤ ∫ s in (0 : ℝ)..s₀, F s := by
      have hricc := riccati_interval_lower_bound hlam hc₁_pos hs₀_mem.1 O ξ
        (hβ.isUnboundedCtrl hlam)
      have hR_int : IntervalIntegrable (fun s ↦ ((1 / 2 : ℝ) * ‖β s‖ ^ 2 +
          (c₁ / 2 : ℝ) * Metric.infDist (ctrlTrajectory ξ β s) O ^ 2) * Real.exp (-lam * s))
          volume 0 s₀ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀_mem.1).2
          (((hβ.isUnboundedCtrl hlam).riccatiCost_integrableOn hlam c₁ O ξ).mono_set
            Ioc_subset_Ioi_self)
      have hmono := intervalIntegral.integral_mono_on hs₀_mem.1 hR_int
        (hF_int 0 s₀ le_rfl hs₀_mem.1) fun s hs ↦
          mul_le_mul_of_nonneg_right (by
            have hsr : g s ≤ r := hg_le_r s ⟨hs.1, hs.2.trans hs₀_mem.2⟩
            rw [shiftedObj_apply]; linarith [(hQG_bd _ hsr).1]) (Real.exp_pos _).le
      have hφ0 : riccatiRate lam c₁ * VariationalAnalysis.halfInfDistSq O ξ =
          riccatiCoeff lam c₁ * Metric.infDist ξ O ^ 2 := by
        rw [riccatiCoeff_eq_rate_div_two, VariationalAnalysis.halfInfDistSq_def]; ring
      have hφs₀ : VariationalAnalysis.halfInfDistSq O (ctrlTrajectory ξ β s₀) = r ^ 2 / 32 := by
        rw [VariationalAnalysis.halfInfDistSq_def, show Metric.infDist (ctrlTrajectory ξ β s₀) O =
          r / 4 from hs₀_eq]
        ring
      rw [hφs₀] at hricc
      have hbd_tail : riccatiRate lam c₁ * (Real.exp (-lam * s₀) * (r ^ 2 / 32)) ≤
          (√c₁ / 32) * r ^ 2 * Real.exp (-lam * s₀) := by
        calc riccatiRate lam c₁ * (Real.exp (-lam * s₀) * (r ^ 2 / 32))
            ≤ √c₁ * (Real.exp (-lam * s₀) * (r ^ 2 / 32)) :=
              mul_le_mul_of_nonneg_right hp₁_le (by positivity)
          _ = (√c₁ / 32) * r ^ 2 * Real.exp (-lam * s₀) := by ring
      linarith
    have htail_seg : (√c₁ / 32) * r ^ 2 * Real.exp (-lam * s₀) ≤ ∫ s in s₀..T, F s := by
      have hexp_half : ∀ s, s₀ ≤ s → s ≤ s₀ + 1 / (2 * lam) →
          (1 / 2 : ℝ) * Real.exp (-lam * s₀) ≤ Real.exp (-lam * s) := fun s hs1 hs2 ↦ by
        have h1 : 1 - lam * (s - s₀) ≤ Real.exp (-lam * (s - s₀)) := by
          linarith [Real.add_one_le_exp (-lam * (s - s₀))]
        have h2 : lam * (s - s₀) ≤ 1 / 2 := by
          have : s - s₀ ≤ 1 / (2 * lam) := by linarith
          calc lam * (s - s₀) ≤ lam * (1 / (2 * lam)) :=
                mul_le_mul_of_nonneg_left this hlam.le
            _ = 1 / 2 := by field_simp
        have h3 : (1 / 2 : ℝ) * Real.exp (-lam * s₀) ≤
            Real.exp (-lam * (s - s₀)) * Real.exp (-lam * s₀) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        exact h3.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
      have hf_ge_on : ∀ s ∈ Icc s₀ T,
          (c₁ / 32) * r ^ 2 ≤ shiftedObj f (ctrlTrajectory ξ β s) := fun s hs ↦ by
        have hgs_ge : r / 4 ≤ g s := by
          rcases hs.1.eq_or_lt with h_eq | h_lt
          · exact h_eq ▸ hs₀_eq.symm.le
          · exact (hs₀_out s ⟨h_lt, hs.2⟩).le
        have hqg := (hQG_bd _ (hg_le_r s ⟨hs₀_mem.1.trans hs.1, hs.2⟩)).1
        have hsq_g : (r / 4) ^ 2 ≤ g s ^ 2 := sq_le_sq' (by linarith) hgs_ge
        rw [shiftedObj_apply]; nlinarith
      by_cases hshort : T ≤ s₀ + 1 / (2 * lam)
      · have hnorm_int : IntervalIntegrable (fun s ↦ ‖β s‖) volume s₀ T :=
          (hβ.intervalIntegrable hs₀_mem.1 hT_nn).norm
        have hmono := intervalIntegral.integral_mono_on hs₀_mem.2
          (hnorm_int.const_mul ((√c₁ / 8) * r * Real.exp (-lam * s₀)))
          (hF_int s₀ T hs₀_mem.1 hs₀_mem.2) fun s hs ↦ by
            have hf_s := hf_ge_on s hs
            have hcsq : √c₁ ^ 2 = c₁ := Real.sq_sqrt hc₁_pos.le
            have ham : (√c₁ / 4) * r * ‖β s‖ ≤ (1 / 2 : ℝ) * ‖β s‖ ^ 2 + (c₁ / 32) * r ^ 2 := by
              have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (‖β s‖ - (√c₁ / 4) * r) ^ 2 := by positivity
              nlinarith
            have hexp_ge := hexp_half s hs.1 (hs.2.trans hshort)
            have hprod : ((√c₁ / 4) * r * ‖β s‖) * ((1 / 2 : ℝ) * Real.exp (-lam * s₀)) ≤
                ((1 / 2 : ℝ) * ‖β s‖ ^ 2 + shiftedObj f (ctrlTrajectory ξ β s)) *
                  Real.exp (-lam * s) :=
              mul_le_mul (by linarith) hexp_ge (by positivity)
                (add_nonneg (by positivity) (hf.shiftedObj.le_apply _))
            dsimp only [F]; linarith
        rw [intervalIntegral.integral_const_mul] at hmono
        have hdisp : 3 * r / 4 ≤ ∫ s in s₀..T, ‖β s‖ := by
          have heq_sub : ctrlTrajectory ξ β T - ctrlTrajectory ξ β s₀ = ∫ s in s₀..T, β s := by
            simp only [ctrlTrajectory_apply, add_sub_add_left_eq_sub]
            exact intervalIntegral.integral_interval_sub_left
              (hβ.intervalIntegrable le_rfl hT_nn)
              (hβ.intervalIntegrable le_rfl hs₀_mem.1)
          have htri : g T - g s₀ ≤ ‖ctrlTrajectory ξ β T - ctrlTrajectory ξ β s₀‖ := by
            have h1 : g T ≤ g s₀ + dist (ctrlTrajectory ξ β T) (ctrlTrajectory ξ β s₀) :=
              Metric.infDist_le_infDist_add_dist
            rw [dist_eq_norm] at h1; linarith
          have hni : ‖∫ s in s₀..T, β s‖ ≤ ∫ s in s₀..T, ‖β s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs₀_mem.2
          rw [← heq_sub] at hni
          linarith [hgT, hs₀_eq]
        have hmul_d := mul_le_mul_of_nonneg_left hdisp
          (by positivity : 0 ≤ (√c₁ / 8) * r * Real.exp (-lam * s₀))
        have h3_32 : (√c₁ / 32) * r ^ 2 * Real.exp (-lam * s₀) ≤
            ((√c₁ / 8) * r * Real.exp (-lam * s₀)) * (3 * r / 4) := by
          have : 0 ≤ √c₁ * r ^ 2 * Real.exp (-lam * s₀) := by positivity
          linarith [show ((√c₁ / 8) * r * Real.exp (-lam * s₀)) * (3 * r / 4) -
            (√c₁ / 32) * r ^ 2 * Real.exp (-lam * s₀) =
            (1 / 16 : ℝ) * (√c₁ * r ^ 2 * Real.exp (-lam * s₀)) by ring]
        linarith
      · set τ₁ := s₀ + 1 / (2 * lam)
        have hτ₁_lt : τ₁ < T := not_le.1 hshort
        have hs₀_τ₁ : s₀ ≤ τ₁ := by dsimp [τ₁]; linarith [show 0 < 1 / (2 * lam) by positivity]
        have hsub_int : (∫ s in s₀..τ₁, F s) ≤ ∫ s in s₀..T, F s := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hF_int s₀ τ₁ hs₀_mem.1 hs₀_τ₁) (hF_int τ₁ T (hs₀_mem.1.trans hs₀_τ₁) hτ₁_lt.le)]
          have hnn_rest : 0 ≤ ∫ s in τ₁..T, F s :=
            intervalIntegral.integral_nonneg hτ₁_lt.le fun s _ ↦
              mul_nonneg (add_nonneg (by positivity) (hf.shiftedObj.le_apply _)) (Real.exp_pos _).le
          linarith
        have hmono := intervalIntegral.integral_mono_ae_restrict hs₀_τ₁
          (intervalIntegrable_const (c := (c₁ / 64) * r ^ 2 * Real.exp (-lam * s₀)))
          (hF_int s₀ τ₁ hs₀_mem.1 hs₀_τ₁) (by
            rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hf_s := hf_ge_on s ⟨hs.1.le, hs.2.trans hτ₁_lt.le⟩
            have hexp_ge := hexp_half s hs.1.le hs.2
            have hsum : (c₁ / 32) * r ^ 2 ≤
                (1 / 2 : ℝ) * ‖β s‖ ^ 2 + shiftedObj f (ctrlTrajectory ξ β s) := by
              linarith [sq_nonneg ‖β s‖]
            have hprod := mul_le_mul hsum hexp_ge (by positivity)
              (add_nonneg (by positivity) (hf.shiftedObj.le_apply _))
            dsimp only [F]; linarith)
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show τ₁ - s₀ = 1 / (2 * lam) by dsimp [τ₁]; ring] at hmono
        have hcsq : √c₁ * √c₁ = c₁ := Real.mul_self_sqrt hc₁_pos.le
        have hlam_bound : (√c₁ / 32) * r ^ 2 * Real.exp (-lam * s₀) ≤
            (1 / (2 * lam)) * ((c₁ / 64) * r ^ 2 * Real.exp (-lam * s₀)) := by
          have h1 : √c₁ / 32 ≤ c₁ / (128 * lam) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left hlam_c₁ (Real.sqrt_nonneg c₁)
            nlinarith
          have h2 := mul_le_mul_of_nonneg_right h1
            (by positivity : 0 ≤ r ^ 2 * Real.exp (-lam * s₀))
          have halg : (c₁ / (128 * lam)) * (r ^ 2 * Real.exp (-lam * s₀)) =
              (1 / (2 * lam)) * ((c₁ / 64) * r ^ 2 * Real.exp (-lam * s₀)) := by
            field_simp [hlam.ne']; ring
          linarith
        linarith
    linarith

/-- **Quadratic sandwich for `shiftedValueFun` along quasi-optimal trajectories**: under `(A1)`--
`(A3)`, compact minimizers, `(C)`, and `(D)`, for any `η₀_max ≥ 0`, `0 < lam ≤ lam₀`,
`‖η‖_∞ ≤ η₀_max`, and `ε₀ ≤ ε_max`, both two-sided quadratic sandwich bounds hold for all
`t ≥ τ`. -/
theorem proposition_sandwich_valueFun {M fLow fHigh r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ) (hcomp : IsCompact (globalMinimizers f))
    (hQG : HasQuadGrowth f r c₁ c₂) (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n))
    {η₀_max : ℝ} (hη₀_max : 0 ≤ η₀_max) :
    ∃ lam₀ > 0, ∃ ε_max > 0,
      ∀ {lam ε₀ : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ},
        0 < lam → lam ≤ lam₀ → IsQuasiOptCtrl lam M f x α η ε₀ →
        (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal ≤ η₀_max → ε₀ ≤ ε_max →
        ∃ τ > 0, ∀ t ≥ τ,
          let y := ctrlTrajectory x α t
          let u := shiftedValueFun lam M f y
          let d := Metric.infDist y (globalMinimizers f)
          let εt := η t * u + ε₀
          (riccatiCoeff lam c₁ * d ^ 2 ≤ u + εt ∧
            u + εt ≤ riccatiCoeff lam c₂ * d ^ 2 + εt + ε₀) ∧
          (riccatiCoeff lam c₁ * d ^ 2 ≤ (1 + η t) * u + ε₀ ∧
            (1 + η t) * u + ε₀ ≤
              (1 + η t) * (riccatiCoeff lam c₂ * d ^ 2) + (2 + η t) * ε₀) := by
  obtain ⟨hr_pos, hc₁_pos, hc₁_le_c₂, _⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  set r' : ℝ := min (r / 4) (M / √c₂)
  have hr'_pos : 0 < r' := lt_min (by positivity) (div_pos hM (Real.sqrt_pos.2 hc₂_pos))
  obtain ⟨lam₁, hlam₁_pos, ε_max, hε_pos, hstab⟩ :=
    practical_stability_of_isQuasiOptCtrl hf hmin hgap hM x hr'_pos hη₀_max
  refine ⟨min lam₁ (√c₁ / 4), lt_min hlam₁_pos (div_pos (Real.sqrt_pos.2 hc₁_pos) (by norm_num)),
    ε_max, hε_pos,
    fun {lam ε₀ α η} hlam hlam_le hq hη_le hε_le ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hτ⟩ := hstab hlam (hlam_le.trans (min_le_left _ _)) hq hη_le hε_le
  refine ⟨τ, hτ_pos, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := hτ_pos.le.trans ht
  have hd_r' : Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤ r' := hτ t ht
  have hd_r4 : Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤ r / 4 :=
    hd_r'.trans (min_le_left _ _)
  have hd_r : Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤ r := by linarith
  have hd_M : riccatiRate lam c₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤
      M := by
    calc riccatiRate lam c₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f)
        ≤ √c₂ * (M / √c₂) := mul_le_mul (riccatiRate_le_sqrt hlam.le hc₂_pos.le)
          (hd_r'.trans (min_le_right _ _)) Metric.infDist_nonneg (Real.sqrt_nonneg _)
      _ = M := mul_div_cancel₀ M (Real.sqrt_pos.2 hc₂_pos).ne'
  have hlo := riccatiCoeff_mul_infDist_sq_le_shiftedValueFun hlam hM.le hf hQG
    (hlam_le.trans (min_le_right _ _)) hd_r4
  have hhi := shiftedValueFun_le_riccatiCoeff_mul_infDist_sq hlam hf hmin hcomp hQG hd_r hd_M
  have hη_nn : 0 ≤ η t := hq.eta_nonneg ht_nn
  have hε_nn : 0 ≤ ε₀ := hq.eps0_nonneg
  have hu_nn : 0 ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) :=
    shiftedValueFun_nonneg hlam hM.le hf _
  dsimp only
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- **Specialization of `proposition_sandwich_valueFun` for constant additive error (`η = 0`)**:
along `hq : IsQuasiOptCtrl lam M f x α 0 ε`, `C₁ * d(t)^2 - ε ≤ ũ(y t) ≤ C₂ * d(t)^2 + ε`
for all `t ≥ τ`. -/
theorem proposition_sandwich_valueFun_const_eps {M fLow fHigh r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ) (hcomp : IsCompact (globalMinimizers f))
    (hQG : HasQuadGrowth f r c₁ c₂) (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∃ ε_max > 0,
      ∀ {lam ε : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
        0 < lam → lam ≤ lam₀ → IsQuasiOptCtrl lam M f x α 0 ε → ε ≤ ε_max →
        ∃ τ > 0, ∀ t ≥ τ,
          riccatiCoeff lam c₁ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 -
              ε ≤ shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
            shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
              riccatiCoeff lam c₂ *
                Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 + ε := by
  obtain ⟨lam₀, hlam₀, ε_max, hε_pos, hsand⟩ :=
    proposition_sandwich_valueFun hf hmin hgap hcomp hQG hM x (η₀_max := 0) le_rfl
  refine ⟨lam₀, hlam₀, ε_max, hε_pos, fun {lam ε α} hlam hlam_le hq hε_le ↦ ?_⟩
  have hη0 : (eLpNorm (0 : ℝ → ℝ) ⊤ (volume.restrict (Ici 0))).toReal ≤ 0 := by simp
  obtain ⟨τ, hτ_pos, hτ⟩ := hsand hlam hlam_le hq hη0 hε_le
  refine ⟨τ, hτ_pos, fun t ht ↦ ?_⟩
  have h1 := (hτ t ht).1
  simp only [Pi.zero_apply, zero_mul, zero_add] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **Exact quadratic sandwich for optimal controls (`ε = 0`)**: along `IsOptimalCtrl lam M f x α`,
`C₁ * d(t)^2 ≤ ũ(y t) ≤ C₂ * d(t)^2` for all `t ≥ τ`. -/
theorem proposition_sandwich_valueFun_optimal {M fLow fHigh r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ) (hcomp : IsCompact (globalMinimizers f))
    (hQG : HasQuadGrowth f r c₁ c₂) (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      ∃ τ > 0, ∀ t ≥ τ,
        riccatiCoeff lam c₁ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
            shiftedValueFun lam M f (ctrlTrajectory x α t) ∧
          shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
            riccatiCoeff lam c₂ *
              Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 := by
  obtain ⟨lam₀, hlam₀, ε_max, hε_pos, hsand⟩ :=
    proposition_sandwich_valueFun_const_eps hf hmin hgap hcomp hQG hM x
  refine ⟨lam₀, hlam₀, fun {lam α} hlam hlam_le hopt ↦ ?_⟩
  obtain ⟨τ, hτ_pos, hτ⟩ := hsand hlam hlam_le (hopt.isQuasiOptCtrl hlam hf) hε_pos.le
  refine ⟨τ, hτ_pos, fun t ht ↦ ?_⟩
  simpa using hτ t ht

/-- **Trajectory-wise value Polyak--Łojasiewicz inequality**: under `(A1)`--`(A3)`, compact
minimizers, `(C)`, and `(D)`, for any `η₀_max ≥ 0`, `0 < lam ≤ lam₀`, `‖η‖_∞ ≤ η₀_max`, and
`ε₀ ≤ ε_max`, `lam < c₁ / (2 * C₂)` and `(c₁ / (2 * C₂)) * ũ(y t) ≤ f̃(y t) + (c₁ / (2 * C₂)) * ε₀`
for all `t ≥ τ`. -/
theorem proposition_valuePL_along_traj {M fLow fHigh r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ) (hcomp : IsCompact (globalMinimizers f))
    (hQG : HasQuadGrowth f r c₁ c₂) (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n))
    {η₀_max : ℝ} (hη₀_max : 0 ≤ η₀_max) :
    ∃ lam₀ > 0, ∃ ε_max > 0,
      ∀ {lam ε₀ : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ},
        0 < lam → lam ≤ lam₀ → IsQuasiOptCtrl lam M f x α η ε₀ →
        (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal ≤ η₀_max → ε₀ ≤ ε_max →
        lam < c₁ / (2 * riccatiCoeff lam c₂) ∧
        ∃ τ > 0, ∀ t ≥ τ,
          (c₁ / (2 * riccatiCoeff lam c₂)) * shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
            shiftedObj f (ctrlTrajectory x α t) + (c₁ / (2 * riccatiCoeff lam c₂)) * ε₀ := by
  obtain ⟨hr_pos, hc₁_pos, hc₁_le_c₂, hQG_bd⟩ := hasQuadGrowth_iff.1 hQG
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  set r' : ℝ := min r (M / √c₂)
  have hr'_pos : 0 < r' := lt_min hr_pos (div_pos hM (Real.sqrt_pos.2 hc₂_pos))
  obtain ⟨lam₁, hlam₁_pos, ε_max, hε_pos, hstab⟩ :=
    practical_stability_of_isQuasiOptCtrl hf hmin hgap hM x hr'_pos hη₀_max
  have hK_lb_pos : 0 < c₁ / (2 * √c₂) :=
    div_pos hc₁_pos (mul_pos two_pos (Real.sqrt_pos.2 hc₂_pos))
  refine ⟨min lam₁ (c₁ / (2 * √c₂)), lt_min hlam₁_pos hK_lb_pos,
    ε_max, hε_pos,
    fun {lam ε₀ α η} hlam hlam_le hq hη_le hε_le ↦ ?_⟩
  have hC₂_pos : 0 < riccatiCoeff lam c₂ := riccatiCoeff_pos hc₂_pos
  have h2C₂_le : 2 * riccatiCoeff lam c₂ ≤ √c₂ := by
    rw [riccatiCoeff_eq_rate_div_two]
    linarith [riccatiRate_le_sqrt hlam.le hc₂_pos.le]
  have hlam_lt_K : lam < c₁ / (2 * riccatiCoeff lam c₂) := by
    have h1 : lam ≤ c₁ / (2 * √c₂) := hlam_le.trans (min_le_right _ _)
    have h2 : c₁ / (2 * √c₂) < c₁ / √c₂ :=
      div_lt_div_of_pos_left hc₁_pos (Real.sqrt_pos.2 hc₂_pos)
        (by linarith [Real.sqrt_pos.2 hc₂_pos])
    have h3 : c₁ / √c₂ ≤ c₁ / (2 * riccatiCoeff lam c₂) :=
      div_le_div_of_nonneg_left hc₁_pos.le (by positivity) h2C₂_le
    exact (h1.trans_lt h2).trans_le h3
  refine ⟨hlam_lt_K, ?_⟩
  obtain ⟨τ, hτ_pos, hτ⟩ := hstab hlam (hlam_le.trans (min_le_left _ _)) hq hη_le hε_le
  refine ⟨τ, hτ_pos, fun t ht ↦ ?_⟩
  have hd_r' := hτ t ht
  have hd_r : Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤ r :=
    hd_r'.trans (min_le_left _ _)
  have hd_M : riccatiRate lam c₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ≤
      M := by
    calc riccatiRate lam c₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f)
        ≤ √c₂ * (M / √c₂) := mul_le_mul (riccatiRate_le_sqrt hlam.le hc₂_pos.le)
          (hd_r'.trans (min_le_right _ _)) Metric.infDist_nonneg (Real.sqrt_nonneg _)
      _ = M := mul_div_cancel₀ M (Real.sqrt_pos.2 hc₂_pos).ne'
  have hu_le := shiftedValueFun_le_riccatiCoeff_mul_infDist_sq hlam hf hmin hcomp hQG hd_r hd_M
  have hf_ge : (c₁ / 2) * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 ≤
      shiftedObj f (ctrlTrajectory x α t) := by
    rw [shiftedObj_apply]; exact (hQG_bd _ hd_r).1
  have hmul := mul_le_mul_of_nonneg_left hu_le
    (by positivity : 0 ≤ c₁ / (2 * riccatiCoeff lam c₂))
  have halg : (c₁ / (2 * riccatiCoeff lam c₂)) *
      (riccatiCoeff lam c₂ * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2) =
      (c₁ / 2) * Metric.infDist (ctrlTrajectory x α t) (globalMinimizers f) ^ 2 := by
    field_simp [hC₂_pos.ne']
  have hε_term : 0 ≤ (c₁ / (2 * riccatiCoeff lam c₂)) * ε₀ :=
    mul_nonneg (by positivity) hq.eps0_nonneg
  linarith

/-- **Exact trajectory-wise value Polyak--Łojasiewicz inequality for optimal controls**:
along `IsOptimalCtrl lam M f x α`, `lam < c₁ / (2 * C₂)` and
`(c₁ / (2 * C₂)) * shiftedValueFun lam M f (y t) ≤ shiftedObj f (y t)` for all `t ≥ τ`. -/
theorem proposition_valuePL_along_traj_optimal {M fLow fHigh r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hmin : HasMinimizer f) (hgap : HasEnergyGap f γ) (hcomp : IsCompact (globalMinimizers f))
    (hQG : HasQuadGrowth f r c₁ c₂) (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ lam₀ > 0, ∀ {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)},
      0 < lam → lam ≤ lam₀ → IsOptimalCtrl lam M f x α →
      lam < c₁ / (2 * riccatiCoeff lam c₂) ∧
      ∃ τ > 0, ∀ t ≥ τ,
        (c₁ / (2 * riccatiCoeff lam c₂)) * shiftedValueFun lam M f (ctrlTrajectory x α t) ≤
          shiftedObj f (ctrlTrajectory x α t) := by
  obtain ⟨lam₀, hlam₀, ε_max, hε_pos, hpl⟩ :=
    proposition_valuePL_along_traj hf hmin hgap hcomp hQG hM x (η₀_max := 0) le_rfl
  refine ⟨lam₀, hlam₀, fun {lam α} hlam hlam_le hopt ↦ ?_⟩
  obtain ⟨hlam_lt, τ, hτ_pos, hτ⟩ :=
    hpl hlam hlam_le (hopt.isQuasiOptCtrl hlam hf) (by simp) hε_pos.le
  exact ⟨hlam_lt, τ, hτ_pos, fun t ht ↦ by simpa using hτ t ht⟩

end SandwichAndPL
end Papers.arxiv_2511_11122
end
