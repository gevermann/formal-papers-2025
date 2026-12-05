module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.SubmanifoldReach

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat

/-!
# Monge Charts, Second Fundamental Form, and Surface Area Factor

This module constructs and analyzes Monge (graph) charts $\psi_p$ on closed embedded Euclidean
submanifolds of positive Federer reach under standard Lean axioms, establishing ray continuation,
local two-sided inverse identities, normal graph decomposition $\psi_p(z) = p + z + W_p(z)$,
identification of $\psi_p''(0)$ with the extrinsic second fundamental form, and first-order
stationarity of the surface area distortion factor $J_p(z)$ at the origin.

## Main declarations

- `mongeCurve_lift`, `injOn_mongeProj_mongeSourceSet`, `mongeChart_local_props`,
  `norm_tangentProj_sub_le`: global ray continuation, injectivity of $\mathrm{pr}_p$ on
  `mongeSourceSet M p`, and $C^r$ smoothness of `mongeChart M p` on $B_{3R/10}(0)$.
- `mongeRadius_pos`, `mongeChart_apply_zero`, `mongeChart_ball_props`, `mongeChart_mem`,
  `mongeProj_mongeChart`, `mongeChart_mongeProj`, `injOn_mongeChart_ball`,
  `lem_divolManifold_part1`: chart-domain radius, two-sided inverse identities, and metric ball
  inclusions.
- `mongeGraphNormal`, `fderiv_mongeChart_zero`, `norm_fderiv_mongeChart_zero_le`,
  `secondFDeriv_mongeChart_zero_eq_secondFundamentalForm`,
  `norm_secondFDeriv_mongeChart_zero_le_invReach`, `lem_divolManifold_part2`,
  `norm_mongeGraphNormal_le_invReach`: normal graph decomposition $\psi_p(z) = p + z + W_p(z)$,
  identification of $\psi_p''(0)$ with $W_p''(0)$ and the second fundamental form, and quadratic
  normal bounds.
- `mongeAreaFactor`, `mongeAreaFactor_eq_sqrt_det`, `injective_fderiv_mongeChart`,
  `contDiffOn_mongeAreaFactor`, `lem_divolManifold_part3`: surface area distortion factor
  $J_p(z) = \det(\psi_p'(z)^\top \psi_p'(z))^{1/2}$, its $C^{r-1}$ regularity, and first-order
  stationarity at the origin.

## Source correspondence

- Section 2.1 (`sec:manifoldsDistanceFunctions`) and Appendix B (`sec:manifoldConcepts`,
  Lemma 9 `lem:divolManifold`, lines 924–936, and eq. (20) `eq:derivativesChartProjection`,
  lines 938–942) of `arXiv:2509.23357v2`.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function Manifold MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Gradient Manifold Nat NNReal RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Ray Continuation, Chart Smoothness, and Inverse Identities -/

/-- Pointwise ray continuation: for every closed $C^2$ embedded submanifold $\mathcal{M} \subseteq
\mathbb{R}^d$ with Federer reach at least $R > 0$, every $p \in \mathcal{M}$, and every
$z \in \mathrm{T}_p\mathcal{M}$ with $\|z\| < R / 3$, there exists $q \in \mathcal{M} \cap
B_{2R/5}(p)$ satisfying $\mathrm{pr}_p(q) = z$ and
$\|\mathrm{P}_{\mathrm{T}_p\mathcal{M}} - \mathrm{P}_{\mathrm{T}_q\mathcal{M}}\| \le
\frac{5}{4}\frac{\|z\|}{R}$. -/
theorem mongeCurve_lift {d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_closed : IsClosed M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 k M)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ Metric.federerReachEdist M)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) {z : tangentSubspace M p} (hz : ‖z‖ < R / 3) :
    ∃ q ∈ M ∩ Metric.ball p (2 * R / 5),
      mongeProj M p q = z ∧
      ‖tangentProj M p - tangentProj M q‖ ≤ (5 / 4 : ℝ) * (‖z‖ / R) := by
  have hr1 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  by_cases hz0 : z = 0
  · subst hz0
    exact ⟨p, ⟨hp, Metric.mem_ball_self (by positivity)⟩, by simp [mongeProj_def], by simp⟩
  set L : ℝ := ‖z‖
  have hL_pos : 0 < L := norm_pos_iff.mpr hz0
  set u : tangentSubspace M p := L⁻¹ • z
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hz0
  let K : Set (EuclideanSpace ℝ (Fin d)) := M ∩ Metric.closedBall p (2 * R / 5)
  have hK_comp : IsCompact K := (isCompact_closedBall p (2 * R / 5)).inter_left hM_closed
  let P_good : ℝ → EuclideanSpace ℝ (Fin d) → Prop := fun s q ↦
    q ∈ K ∧ mongeProj M p q = s • u ∧
      ‖tangentProj M p - tangentProj M q‖ ≤ (5 / 4 : ℝ) * (s / R)
  set S : Set ℝ := {t ∈ Icc 0 L | ∀ s ∈ Icc 0 t, ∃ q, P_good s q}
  have h0_S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hL_pos.le⟩, fun s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    exact ⟨p, ⟨hp, Metric.mem_closedBall_self (by positivity)⟩,
      by simp [mongeProj_def], by simp⟩⟩
  have hS_ne : S.Nonempty := ⟨0, h0_S⟩
  have hS_bdd : BddAbove S := ⟨L, fun _ ht ↦ ht.1.2⟩
  set T_star : ℝ := sSup S
  have hT_nonneg : 0 ≤ T_star := le_csSup hS_bdd h0_S
  have hT_le_L : T_star ≤ L := csSup_le hS_ne fun _ ht ↦ ht.1.2
  have hT_mem_S : T_star ∈ S := by
    refine ⟨⟨hT_nonneg, hT_le_L⟩, fun s hs ↦ ?_⟩
    rcases hs.2.lt_or_eq with hs_lt | rfl
    · obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hS_ne hs_lt
      exact htS.2 s ⟨hs.1, hst.le⟩
    · rcases eq_or_lt_of_le hT_nonneg with h0 | hT_pos
      · rw [← h0]
        exact h0_S.2 0 ⟨le_rfl, le_rfl⟩
      · let s_seq : ℕ → ℝ := fun n ↦ T_star * (1 - ((n : ℝ) + 2)⁻¹)
        have hs_in : ∀ n, s_seq n ∈ Ico 0 T_star := fun n ↦ by
          have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
          have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          exact ⟨mul_nonneg hT_pos.le (sub_nonneg.mpr hinv_lt.le),
            mul_lt_of_lt_one_right hT_pos (sub_lt_self 1 hinv_pos)⟩
        have hs_tend : Tendsto s_seq atTop (𝓝 T_star) := by
          have h1 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa only [Function.comp_def, one_div] using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          have h2 : Tendsto (fun n : ℕ ↦ T_star * (1 - (((n + 1 : ℕ) : ℝ) + 1)⁻¹))
              atTop (𝓝 (T_star * (1 - 0))) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
          rw [sub_zero, mul_one] at h2
          exact h2.congr fun n ↦ by simp [s_seq, add_assoc, one_add_one_eq_two]
        have hex_q : ∀ n, ∃ q, P_good (s_seq n) q := fun n ↦ by
          obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hS_ne (hs_in n).2
          exact htS.2 (s_seq n) ⟨(hs_in n).1, hst.le⟩
        choose q_seq hq_seq using hex_q
        obtain ⟨q_lim, hq_limK, ns, hns_mono, hq_tend⟩ :=
          hK_comp.tendsto_subseq (x := q_seq) fun n ↦ (hq_seq n).1
        have hsns_tend : Tendsto (s_seq ∘ ns) atTop (𝓝 T_star) :=
          hs_tend.comp hns_mono.tendsto_atTop
        have hproj_cont : Continuous (mongeProj M p) := by
          have heq : mongeProj M p = fun q ↦
              (tangentSubspace M p).orthogonalProjectionOnto (q - p) :=
            funext (mongeProj_def M p)
          rw [heq]
          exact (tangentSubspace M p).orthogonalProjectionOnto.continuous.comp
            (continuous_id.sub continuous_const)
        have hproj_lim : mongeProj M p q_lim = T_star • u := by
          refine tendsto_nhds_unique (hproj_cont.continuousAt.tendsto.comp hq_tend) ?_
          exact (hsns_tend.smul_const u).congr fun n ↦ ((hq_seq (ns n)).2.1).symm
        have htan_cont := (continuousOn_tangentProj hM hr1).mono (inter_subset_left : K ⊆ M)
        have hangle_lim :
            ‖tangentProj M p - tangentProj M q_lim‖ ≤ (5 / 4 : ℝ) * (T_star / R) := by
          have ht1 : Tendsto (fun n ↦ ‖tangentProj M p - tangentProj M (q_seq (ns n))‖) atTop
              (𝓝 ‖tangentProj M p - tangentProj M q_lim‖) := by
            have hq_nhds : Tendsto (q_seq ∘ ns) atTop (𝓝[K] q_lim) :=
              tendsto_nhdsWithin_iff.mpr ⟨hq_tend, Eventually.of_forall fun n ↦ (hq_seq (ns n)).1⟩
            exact (continuousWithinAt_const.sub
              (htan_cont q_lim hq_limK)).norm.tendsto.comp hq_nhds
          have ht2 : Tendsto (fun n ↦ (5 / 4 : ℝ) * (s_seq (ns n) / R)) atTop
              (𝓝 ((5 / 4 : ℝ) * (T_star / R))) :=
            (hsns_tend.div_const R).const_mul (5 / 4)
          exact le_of_tendsto_of_tendsto ht1 ht2
            (Eventually.of_forall fun n ↦ (hq_seq (ns n)).2.2)
        exact ⟨q_lim, hq_limK, hproj_lim, hangle_lim⟩
  have hball_of_K :
      ∀ s, 0 ≤ s → s < R / 3 → ∀ q, P_good s q → q ∈ Metric.ball p (2 * R / 5) := by
    intro s hs0 hs_lt q ⟨⟨hqM, hq_cb⟩, hproj, _⟩
    set dqp : ℝ := ‖q - p‖
    have hdqp0 : 0 ≤ dqp := norm_nonneg (q - p)
    have hqp_le : dqp ≤ 2 * R / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm, dqp] using hq_cb
    have hfed := norm_normalProj_sub_le hM hr1 hR hreach hp hqM
    have hnorm_le : ‖normalProj M p (q - p)‖ ≤ (1 / 5 : ℝ) * dqp := by
      calc ‖normalProj M p (q - p)‖ ≤ dqp ^ 2 / (2 * R) := hfed
        _ = (dqp / (2 * R)) * dqp := by ring
        _ ≤ ((2 * R / 5) / (2 * R)) * dqp :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hqp_le (by positivity)) hdqp0
        _ = (1 / 5 : ℝ) * dqp := by field_simp [hR.ne']
    set np : ℝ := ‖mongeProj M p q‖
    have hnp0 : 0 ≤ np := norm_nonneg _
    have hpyth : dqp ^ 2 = np ^ 2 + ‖normalProj M p (q - p)‖ ^ 2 := by
      have htan : np = ‖tangentProj M p (q - p)‖ := by
        change ‖(mongeProj M p q : EuclideanSpace ℝ (Fin d))‖ = _
        rw [coe_mongeProj_apply]
      rw [htan]
      dsimp [dqp]
      nth_rw 1 [← tangentProj_add_normalProj_apply M p (q - p)]
      have horth : ⟪tangentProj M p (q - p), normalProj M p (q - p)⟫ = 0 := by
        rw [real_inner_comm, tangentProj_def, normalProj_def, normalSubspace_def]
        exact (Submodule.mem_orthogonal' _ _).mp (Submodule.starProjection_apply_mem _ _) _
          (Submodule.starProjection_apply_mem _ _)
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    have hproj_norm : np ^ 2 < (R / 3) ^ 2 := by
      have hle : np ≤ s := by
        dsimp [np]
        rw [hproj]
        change ‖s • u‖ ≤ s
        rw [norm_smul, Real.norm_of_nonneg hs0, hu_norm, mul_one]
      exact sq_lt_sq' (by linarith) (hle.trans_lt hs_lt)
    have hnorm_sq : ‖normalProj M p (q - p)‖ ^ 2 ≤ (1 / 25 : ℝ) * dqp ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg _) hnorm_le
      nlinarith
    have hqp_sq : dqp ^ 2 < (2 * R / 5) ^ 2 := by nlinarith
    rw [Metric.mem_ball, dist_eq_norm]
    change dqp < 2 * R / 5
    nlinarith
  have hT_eq : T_star = L := by
    refine le_antisymm hT_le_L ?_
    by_contra! hT_lt
    obtain ⟨q_star, hq_star⟩ := hT_mem_S.2 T_star ⟨hT_nonneg, le_rfl⟩
    have hq_star_M : q_star ∈ M := hq_star.1.1
    have hq_star_ball : q_star ∈ Metric.ball p (2 * R / 5) :=
      hball_of_K T_star hT_nonneg (hT_lt.trans hz) q_star hq_star
    have hangle_star : ‖tangentProj M p - tangentProj M q_star‖ ≤ 5 / 12 :=
      hq_star.2.2.trans (by
        have : T_star / R < 1 / 3 := by rw [div_lt_iff₀ hR]; linarith [hz]
        linarith)
    obtain ⟨δ₀, δ₁, γ, hδ₀_pos, hδ₁_pos, hγ_cd, hγ_zstar, hγ_ball, -⟩ :=
      exists_local_mongeGraph_at hM hr1 hp hq_star_M (hangle_star.trans_lt (by norm_num))
    obtain ⟨δ_ang, hδ_ang_pos, hang_rate⟩ := exists_angle_rate_at hM hR hreach hq_star_M
    set z_star : tangentSubspace M p := T_star • u
    have hz_star_eq : mongeProj M p q_star = z_star := hq_star.2.1
    rw [hz_star_eq] at hγ_cd hγ_zstar hγ_ball
    have hdγ_bound : ‖fderiv ℝ γ z_star‖ ≤ 10 / 9 := by
      have hγ_diff : DifferentiableAt ℝ γ z_star :=
        (hγ_cd.contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos))).differentiableAt (by simp)
      have hleft_id : (tangentSubspace M p).orthogonalProjectionOnto.comp (fderiv ℝ γ z_star) =
          ContinuousLinearMap.id ℝ _ := by
        have hc := (tangentSubspace M p).orthogonalProjectionOnto.hasFDerivAt.comp z_star
          (hγ_diff.hasFDerivAt.sub_const p)
        have hev : (fun z' ↦ mongeProj M p (γ z')) =ᶠ[𝓝 z_star] id := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos)] with w hw
          exact (hγ_ball w hw).2.1
        exact (hc.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id z_star)
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      set w := fderiv ℝ γ z_star v
      have hw_Tq : w ∈ tangentSubspace M q_star := by
        have hbilat := isBilateralTangentSubspace_of_isEmbeddedSubmanifold hM hr1 hq_star_M
        rw [← SetLike.mem_coe, ← Metric.isBilateralTangentSubspace_iff.mp hbilat]
        refine Metric.range_fderiv_subset_posTangentConeAt hγ_diff.hasFDerivAt hγ_zstar ?_ ⟨v, rfl⟩
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos)] with z' hz'
        exact (hγ_ball z' hz').1
      have hw_Tp : tangentProj M p w = v.1 := by
        have hc := congrArg (Subtype.val : tangentSubspace M p → EuclideanSpace ℝ (Fin d))
          (DFunLike.congr_fun hleft_id v)
        simpa [tangentProj_def, Submodule.coe_orthogonalProjectionOnto_apply] using hc
      have hw_Np : ‖normalProj M p w‖ ≤ (5 / 12 : ℝ) * ‖w‖ := by
        have heq' : normalProj M p w = -(tangentProj M p - tangentProj M q_star) w := by
          calc normalProj M p w
              = (tangentProj M p w + normalProj M p w) - tangentProj M p w := by abel
            _ = w - tangentProj M p w := by rw [tangentProj_add_normalProj_apply]
            _ = tangentProj M q_star w - tangentProj M p w := by
                  rw [tangentProj_def M q_star, Submodule.starProjection_eq_self_iff.mpr hw_Tq]
            _ = -(tangentProj M p - tangentProj M q_star) w := by
                  simp [sub_apply]
        rw [heq', norm_neg]
        exact (ContinuousLinearMap.le_opNorm _ w).trans
          (mul_le_mul_of_nonneg_right hangle_star (norm_nonneg w))
      set nw : ℝ := ‖w‖
      set nv : ℝ := ‖v‖
      have hnw0 : 0 ≤ nw := norm_nonneg w
      have hnv0 : 0 ≤ nv := norm_nonneg v
      have hpyth : nw ^ 2 = nv ^ 2 + ‖normalProj M p w‖ ^ 2 := by
        dsimp [nw]
        nth_rw 1 [← tangentProj_add_normalProj_apply M p w]
        have horth : ⟪tangentProj M p w, normalProj M p w⟫ = 0 := by
          rw [real_inner_comm, tangentProj_def, normalProj_def, normalSubspace_def]
          exact (Submodule.mem_orthogonal' _ _).mp (Submodule.starProjection_apply_mem _ w) _
            (Submodule.starProjection_apply_mem _ w)
        rw [norm_add_sq_real, horth, mul_zero, add_zero, hw_Tp]
        rfl
      have hw_Np_sq : ‖normalProj M p w‖ ^ 2 ≤ (25 / 144 : ℝ) * nw ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) hw_Np
        nlinarith
      have hsq : ((9 / 10 : ℝ) * nw) ^ 2 ≤ nv ^ 2 := by nlinarith [sq_nonneg nw]
      have h9 : (9 / 10 : ℝ) * nw ≤ nv := by nlinarith
      change nw ≤ (10 / 9 : ℝ) * nv
      linarith
    have hcont_dγ : ContinuousAt (fun z' ↦ ‖fderiv ℝ γ z'‖) z_star :=
      ((hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hδ₁_pos))).continuousAt_fderiv (by simp)).norm
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_dγ (8 / 7 - 10 / 9) (by norm_num)
    set r_ball : ℝ := 2 * R / 5 - ‖q_star - p‖
    have hr_ball_pos : 0 < r_ball :=
      sub_pos.mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hq_star_ball)
    set r_q : ℝ := min δ_ang r_ball
    have hr_q_pos : 0 < r_q := lt_min hδ_ang_pos hr_ball_pos
    set Δ : ℝ := min ((L - T_star) / 2) (min (δ₁ / 2) (min (δ₂ / 2) ((7 / 16 : ℝ) * r_q)))
    have hΔ_pos : 0 < Δ := lt_min (by linarith)
      (lt_min (half_pos hδ₁_pos) (lt_min (half_pos hδ₂_pos) (by positivity)))
    have hTΔ_le_L : T_star + Δ ≤ L := by
      have : Δ ≤ (L - T_star) / 2 := min_le_left _ _; linarith
    have hmem_ext : T_star + Δ ∈ S := by
      refine ⟨⟨by linarith, hTΔ_le_L⟩, fun s hs ↦ ?_⟩
      by_cases hs_le : s ≤ T_star
      · exact hT_mem_S.2 s ⟨hs.1, hs_le⟩
      push Not at hs_le
      set dt := s - T_star
      have hdt_pos : 0 < dt := sub_pos.mpr hs_le
      have hdt_le : dt ≤ Δ := by linarith [hs.2]
      have hdt_δ₁ : dt < δ₁ :=
        hdt_le.trans_lt
          (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos))
      have hdt_δ₂ : dt < δ₂ :=
        hdt_le.trans_lt ((((min_le_right _ _).trans (min_le_right _ _)).trans
          (min_le_left _ _)).trans_lt (half_lt_self hδ₂_pos))
      set z_s : tangentSubspace M p := s • u
      have hzs_sub : z_s - z_star = dt • u := by dsimp [z_s, z_star, dt]; rw [sub_smul]
      have hzs_dist : ‖z_s - z_star‖ = dt := by
        rw [hzs_sub, norm_smul, Real.norm_of_nonneg hdt_pos.le, hu_norm, mul_one]
      have hzs_ball1 : z_s ∈ Metric.ball z_star δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm, hzs_dist]; exact hdt_δ₁
      have hzs_ball2 : z_s ∈ Metric.ball z_star δ₂ := by
        rw [Metric.mem_ball, dist_eq_norm, hzs_dist]; exact hdt_δ₂
      have hseg_lip : ∀ w ∈ segment ℝ z_star z_s, ‖fderiv ℝ γ w‖ ≤ 8 / 7 := fun w hw ↦ by
        have hw2 :=
          (convex_ball z_star δ₂).segment_subset (Metric.mem_ball_self hδ₂_pos) hzs_ball2 hw
        have hd := hδ₂ hw2
        rw [Real.dist_eq] at hd
        linarith [abs_lt.mp hd, hdγ_bound]
      have hseg_diff : ∀ w ∈ segment ℝ z_star z_s, DifferentiableAt ℝ γ w := fun w hw ↦ by
        have hw1 :=
          (convex_ball z_star δ₁).segment_subset (Metric.mem_ball_self hδ₁_pos) hzs_ball1 hw
        exact (hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw1)).differentiableAt (by simp)
      have hmv := (convex_segment z_star z_s).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := γ) (fun w hw ↦ (hseg_diff w hw).hasFDerivAt.hasFDerivWithinAt)
        hseg_lip (left_mem_segment ℝ z_star z_s) (right_mem_segment ℝ z_star z_s)
      rw [hγ_zstar, hzs_dist] at hmv
      set q_s := γ z_s
      have hqs_rq : ‖q_s - q_star‖ < r_q := by
        have : dt ≤ (7 / 16 : ℝ) * r_q :=
          hdt_le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
        linarith
      have hqs_M : q_s ∈ M := (hγ_ball z_s hzs_ball1).1
      have hqs_cb : q_s ∈ Metric.closedBall p (2 * R / 5) := by
        rw [Metric.mem_closedBall, dist_eq_norm,
          show q_s - p = (q_s - q_star) + (q_star - p) by abel]
        have : ‖q_s - q_star‖ < r_ball := hqs_rq.trans_le (min_le_right _ _)
        dsimp [r_ball] at this
        linarith [norm_add_le (q_s - q_star) (q_star - p)]
      have hqs_ang_step : ‖tangentProj M q_star - tangentProj M q_s‖ ≤
          (5 / 4 : ℝ) * (dt / R) := by
        have hang := hang_rate q_s ⟨hqs_M, by
          rw [Metric.mem_ball, dist_eq_norm]; exact hqs_rq.trans_le (min_le_left _ _)⟩
        calc ‖tangentProj M q_star - tangentProj M q_s‖
            ≤ (101 / 100 : ℝ) * R⁻¹ * ‖q_s - q_star‖ := hang
          _ ≤ (101 / 100 : ℝ) * R⁻¹ * ((8 / 7 : ℝ) * dt) :=
              mul_le_mul_of_nonneg_left hmv (by positivity)
          _ = (202 / 175 : ℝ) * (dt / R) := by ring
          _ ≤ (5 / 4 : ℝ) * (dt / R) := by
              have : 0 ≤ dt / R := div_nonneg hdt_pos.le hR.le
              linarith
      have hqs_ang : ‖tangentProj M p - tangentProj M q_s‖ ≤ (5 / 4 : ℝ) * (s / R) := by
        calc ‖tangentProj M p - tangentProj M q_s‖
            = ‖(tangentProj M p - tangentProj M q_star) +
                (tangentProj M q_star - tangentProj M q_s)‖ := by congr 1; abel
          _ ≤ ‖tangentProj M p - tangentProj M q_star‖ +
              ‖tangentProj M q_star - tangentProj M q_s‖ := norm_add_le _ _
          _ ≤ (5 / 4 : ℝ) * (T_star / R) + (5 / 4 : ℝ) * (dt / R) :=
              add_le_add hq_star.2.2 hqs_ang_step
          _ = (5 / 4 : ℝ) * (s / R) := by dsimp [dt]; ring
      exact ⟨q_s, ⟨hqs_M, hqs_cb⟩, (hγ_ball z_s hzs_ball1).2.1, hqs_ang⟩
    linarith [le_csSup hS_bdd hmem_ext]
  obtain ⟨q, hq⟩ := hT_mem_S.2 L ⟨hL_pos.le, hT_eq.symm.le⟩
  have hLu : L • u = z := by dsimp [u, L]; exact smul_inv_smul₀ hL_pos.ne' z
  exact ⟨q, ⟨hq.1.1, hball_of_K L hL_pos.le hz q hq⟩, hLu ▸ hq.2.1, hq.2.2⟩

/-- Lipschitz control of orthogonal tangent projections on $\mathcal{M} \cap B_{R/3}(p)$: for any
closed $C^2$ embedded submanifold $\mathcal{M} \subseteq \mathbb{R}^d$ with Federer reach at least
$R > 0$, any $p \in \mathcal{M}$, and any $q \in \mathcal{M} \cap B_{R/3}(p)$,
$\|\mathrm{P}_{\mathrm{T}_p\mathcal{M}} - \mathrm{P}_{\mathrm{T}_q\mathcal{M}}\| \le
\frac{5}{4}\frac{\|q - p\|}{R}$. -/
theorem norm_tangentProj_sub_le {d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_closed : IsClosed M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 2 k M)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ Metric.federerReachEdist M)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (hq : q ∈ M ∩ Metric.ball p (R / 3)) :
    ‖tangentProj M p - tangentProj M q‖ ≤ (5 / 4 : ℝ) * (‖q - p‖ / R) := by
  have hqp_lt : ‖q - p‖ < R / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hq.2
  have hz_le : ‖mongeProj M p q‖ ≤ ‖q - p‖ := norm_mongeProj_le M p q
  have hz_lt : ‖mongeProj M p q‖ < R / 3 := hz_le.trans_lt hqp_lt
  obtain ⟨q_star, hq_star, hproj_star, hang_star⟩ :=
    mongeCurve_lift hM_closed hM hR hreach hp hz_lt
  have hang_le : ‖tangentProj M p - tangentProj M q_star‖ ≤ 5 / 12 := by
    have hdiv : ‖mongeProj M p q‖ / R < 1 / 3 := (div_lt_iff₀ hR).mpr (by linarith)
    linarith
  have heq : q_star = q := eq_of_mongeProj_eq_of_angle hM hR hreach
    ⟨hq_star.1, Metric.ball_subset_closedBall hq_star.2⟩
    ⟨hq.1, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩
    hang_le hproj_star
  rw [heq] at hang_star
  exact hang_star.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz_le hR.le) (by norm_num))

/-- Injectivity of $\mathrm{pr}_p$ on `mongeSourceSet M p` for any closed $C^r$ ($2 \le r$)
embedded submanifold $\mathcal{M} \subseteq \mathbb{R}^d$ with positive Federer reach and any
$p \in \mathcal{M}$. -/
theorem injOn_mongeProj_mongeSourceSet {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_closed : IsClosed M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M)
    (hr : 2 ≤ r) (hreach : 0 < Metric.federerReachEdist M)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    Set.InjOn (mongeProj M p) (mongeSourceSet M p) := by
  have hM2 := Manifold.isEmbeddedSubmanifold_mono_regularity hr hM
  intro q₁ hq₁ q₂ hq₂ hproj
  rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
  · rw [mongeSourceSet_of_eq_top htop] at hq₁ hq₂
    set R : ℝ := 4 * (max ‖q₁ - p‖ ‖q₂ - p‖ + 1)
    have hR_pos : 0 < R := by
      dsimp [R]; linarith [le_max_left ‖q₁ - p‖ ‖q₂ - p‖, norm_nonneg (q₁ - p)]
    have hR_reach : ENNReal.ofReal R ≤ Metric.federerReachEdist M := htop ▸ le_top
    have hq₁_lt : ‖q₁ - p‖ < R / 3 := by
      dsimp [R]; linarith [le_max_left ‖q₁ - p‖ ‖q₂ - p‖, norm_nonneg (q₁ - p)]
    have hq₂_lt : ‖q₂ - p‖ < R / 3 := by
      dsimp [R]; linarith [le_max_right ‖q₁ - p‖ ‖q₂ - p‖, norm_nonneg (q₁ - p)]
    have hz_lt : ‖mongeProj M p q₁‖ < R / 3 := (norm_mongeProj_le M p q₁).trans_lt hq₁_lt
    obtain ⟨q_star, hq_star, hproj_star, hang_star⟩ :=
      mongeCurve_lift hM_closed hM2 hR_pos hR_reach hp hz_lt
    have hang_le : ‖tangentProj M p - tangentProj M q_star‖ ≤ 5 / 12 := by
      have : ‖mongeProj M p q₁‖ / R < 1 / 3 := (div_lt_iff₀ hR_pos).mpr (by linarith)
      linarith
    have hq_star_K : q_star ∈ M ∩ Metric.closedBall p (2 * R / 5) :=
      ⟨hq_star.1, Metric.ball_subset_closedBall hq_star.2⟩
    have h1 := eq_of_mongeProj_eq_of_angle hM2 hR_pos hR_reach hq_star_K
      ⟨hq₁, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩ hang_le hproj_star
    have h2 := eq_of_mongeProj_eq_of_angle hM2 hR_pos hR_reach hq_star_K
      ⟨hq₂, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩ hang_le (hproj_star.trans hproj)
    exact h1.symm.trans h2
  · rw [mongeSourceSet_of_ne_top htop] at hq₁ hq₂
    set R := Metric.federerReach M
    have hR_pos : 0 < R := by
      dsimp [R]; rw [Metric.federerReach_def]; exact ENNReal.toReal_pos hreach.ne' htop
    have hR_reach : ENNReal.ofReal R ≤ Metric.federerReachEdist M :=
      (Metric.ofReal_federerReach htop).le
    have hq₁_lt : ‖q₁ - p‖ < R / 3 := by simpa [Metric.mem_ball, dist_eq_norm, R] using hq₁.2
    have hq₂_lt : ‖q₂ - p‖ < R / 3 := by simpa [Metric.mem_ball, dist_eq_norm, R] using hq₂.2
    have hz_lt : ‖mongeProj M p q₁‖ < R / 3 := (norm_mongeProj_le M p q₁).trans_lt hq₁_lt
    obtain ⟨q_star, hq_star, hproj_star, hang_star⟩ :=
      mongeCurve_lift hM_closed hM2 hR_pos hR_reach hp hz_lt
    have hang_le : ‖tangentProj M p - tangentProj M q_star‖ ≤ 5 / 12 := by
      have : ‖mongeProj M p q₁‖ / R < 1 / 3 := (div_lt_iff₀ hR_pos).mpr (by linarith)
      linarith
    have hq_star_K : q_star ∈ M ∩ Metric.closedBall p (2 * R / 5) :=
      ⟨hq_star.1, Metric.ball_subset_closedBall hq_star.2⟩
    have h1 := eq_of_mongeProj_eq_of_angle hM2 hR_pos hR_reach hq_star_K
      ⟨hq₁.1, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩ hang_le hproj_star
    have h2 := eq_of_mongeProj_eq_of_angle hM2 hR_pos hR_reach hq_star_K
      ⟨hq₂.1, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩ hang_le
      (hproj_star.trans hproj)
    exact h1.symm.trans h2

/-- Local chart bridge on $B_{3R/10}(0) \subseteq \mathrm{T}_p\mathcal{M}$: for any valid finite
reach scale $R > 0$ (equal to $\tau_{\mathcal{M}}$ when $\mathrm{reach}_{\mathrm{e}}(\mathcal{M})
< \infty$), `mongeChart M p` is $C^r$ on $B_{3R/10}(0)$, maps $B_{3R/10}(0)$ into
`mongeSourceSet M p`, right-inverts `mongeProj M p`, and satisfies $\|\psi_p(z) - p\| < R / 3$,
$\|\psi_p(z) - p\| \le \frac{8}{7}\|z\|$, and
$\|\mathrm{P}_{\mathrm{T}_p\mathcal{M}} - \mathrm{P}_{\mathrm{T}_{\psi_p(z)}\mathcal{M}}\| \le
\frac{5}{4}\frac{\|z\|}{R}$. -/
theorem mongeChart_local_props {d k : ℕ} {r : ℕ∞ω}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_closed : IsClosed M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) r k M)
    (hr : 2 ≤ r) (hreach_pos : 0 < Metric.federerReachEdist M)
    {R : ℝ} (hR_pos : 0 < R) (hR_reach : ENNReal.ofReal R ≤ Metric.federerReachEdist M)
    (hR_eq : Metric.federerReachEdist M ≠ ⊤ → R = Metric.federerReach M)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    ContDiffOn ℝ r (mongeChart M p) (Metric.ball 0 (3 * R / 10)) ∧
    ∀ z ∈ Metric.ball (0 : tangentSubspace M p) (3 * R / 10),
      mongeChart M p z ∈ mongeSourceSet M p ∧
      mongeChart M p z ∈ M ∧
      mongeProj M p (mongeChart M p z) = z ∧
      ‖mongeChart M p z - p‖ < R / 3 ∧
      ‖mongeChart M p z - p‖ ≤ (8 / 7 : ℝ) * ‖z‖ ∧
      ‖tangentProj M p - tangentProj M (mongeChart M p z)‖ ≤ (5 / 4 : ℝ) * (‖z‖ / R) := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hM2 := Manifold.isEmbeddedSubmanifold_mono_regularity hr hM
  have hinj := injOn_mongeProj_mongeSourceSet hM_closed hM hr hreach_pos hp
  have hpt : ∀ z ∈ Metric.ball (0 : tangentSubspace M p) (3 * R / 10),
      mongeChart M p z ∈ mongeSourceSet M p ∧
      mongeChart M p z ∈ M ∧
      mongeProj M p (mongeChart M p z) = z ∧
      ‖mongeChart M p z - p‖ < R / 3 ∧
      ‖mongeChart M p z - p‖ ≤ (8 / 7 : ℝ) * ‖z‖ ∧
      ‖tangentProj M p - tangentProj M (mongeChart M p z)‖ ≤ (5 / 4 : ℝ) * (‖z‖ / R) := by
    intro z hz
    set nz : ℝ := ‖z‖
    have hnz0 : 0 ≤ nz := norm_nonneg z
    have hz_norm : nz < 3 * R / 10 := by simpa [Metric.mem_ball, dist_zero_right, nz] using hz
    have hz_lt3 : ‖z‖ < R / 3 := by change nz < R / 3; linarith
    obtain ⟨q, ⟨hqM, hq_ball⟩, hproj_q, hang_q⟩ :=
      mongeCurve_lift hM_closed hM2 hR_pos hR_reach hp hz_lt3
    set dqp : ℝ := ‖q - p‖
    have hdqp0 : 0 ≤ dqp := norm_nonneg (q - p)
    have hqp_25 : dqp < 2 * R / 5 := by simpa [Metric.mem_ball, dist_eq_norm, dqp] using hq_ball
    have hfed := norm_normalProj_sub_le hM2 (by norm_num) hR_pos hR_reach hp hqM
    have hpyth : dqp ^ 2 = nz ^ 2 + ‖normalProj M p (q - p)‖ ^ 2 := by
      have htan : nz = ‖tangentProj M p (q - p)‖ := by
        dsimp [nz]
        rw [← hproj_q]
        change ‖(mongeProj M p q : EuclideanSpace ℝ (Fin d))‖ = _
        rw [coe_mongeProj_apply]
      rw [htan]
      dsimp [dqp]
      nth_rw 1 [← tangentProj_add_normalProj_apply M p (q - p)]
      have horth : ⟪tangentProj M p (q - p), normalProj M p (q - p)⟫ = 0 := by
        rw [real_inner_comm, tangentProj_def, normalProj_def, normalSubspace_def]
        exact (Submodule.mem_orthogonal' _ _).mp (Submodule.starProjection_apply_mem _ _) _
          (Submodule.starProjection_apply_mem _ _)
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    have hqp_lt3 : dqp < R / 3 := by
      have hnorm_5 : ‖normalProj M p (q - p)‖ ≤ (1 / 5 : ℝ) * dqp := by
        calc ‖normalProj M p (q - p)‖ ≤ dqp ^ 2 / (2 * R) := hfed
          _ = (dqp / (2 * R)) * dqp := by ring
          _ ≤ ((2 * R / 5) / (2 * R)) * dqp :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hqp_25.le (by positivity)) hdqp0
          _ = (1 / 5 : ℝ) * dqp := by field_simp [hR_pos.ne']
      have hsq5 : ‖normalProj M p (q - p)‖ ^ 2 ≤ (1 / 25 : ℝ) * dqp ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) hnorm_5
        nlinarith
      have hz_sq : nz ^ 2 < (3 * R / 10) ^ 2 := sq_lt_sq' (by linarith) hz_norm
      have hqp_sq : dqp ^ 2 < (R / 3) ^ 2 := by nlinarith
      nlinarith
    have hqp_87 : dqp ≤ (8 / 7 : ℝ) * nz := by
      have hnorm_6 : ‖normalProj M p (q - p)‖ ≤ (1 / 6 : ℝ) * dqp := by
        calc ‖normalProj M p (q - p)‖ ≤ dqp ^ 2 / (2 * R) := hfed
          _ = (dqp / (2 * R)) * dqp := by ring
          _ ≤ ((R / 3) / (2 * R)) * dqp :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hqp_lt3.le (by positivity)) hdqp0
          _ = (1 / 6 : ℝ) * dqp := by field_simp [hR_pos.ne']; ring
      have hsq6 : ‖normalProj M p (q - p)‖ ^ 2 ≤ (1 / 36 : ℝ) * dqp ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg _) hnorm_6
        nlinarith
      have hsq87 : dqp ^ 2 ≤ ((8 / 7 : ℝ) * nz) ^ 2 := by nlinarith [sq_nonneg dqp]
      nlinarith
    have hq_src : q ∈ mongeSourceSet M p := by
      rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
      · rw [mongeSourceSet_of_eq_top htop]; exact hqM
      · rw [mongeSourceSet_of_ne_top htop, ← hR_eq htop]
        exact ⟨hqM, by simpa [Metric.mem_ball, dist_eq_norm, dqp] using hqp_lt3⟩
    have hex : ∃ q' ∈ mongeSourceSet M p, mongeProj M p q' = z := ⟨q, hq_src, hproj_q⟩
    have hchart_mem : mongeChart M p z ∈ mongeSourceSet M p := by
      rw [mongeChart_apply]; exact Function.invFunOn_mem hex
    have hchart_proj : mongeProj M p (mongeChart M p z) = z := by
      rw [mongeChart_apply]; exact Function.invFunOn_eq hex
    have hchart_eq_q : mongeChart M p z = q :=
      hinj hchart_mem hq_src (hchart_proj.trans hproj_q.symm)
    rw [hchart_eq_q]
    exact ⟨hq_src, hqM, hproj_q, hqp_lt3, hqp_87, hang_q⟩
  refine ⟨fun z hz ↦ ?_, hpt⟩
  obtain ⟨hz_src, hz_M, hz_proj, hqp_lt3, -, hz_ang⟩ := hpt z hz
  have hz_norm : ‖z‖ < 3 * R / 10 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hang_lt1 : ‖tangentProj M p - tangentProj M (mongeChart M p z)‖ < 1 :=
    hz_ang.trans_lt (by
      have : ‖z‖ / R < 3 / 10 := (div_lt_iff₀ hR_pos).mpr (by linarith)
      linarith)
  obtain ⟨δ₀, δ₁, γ, hδ₀_pos, hδ₁_pos, hγ_cd, hγ_z, hγ_ball, -⟩ :=
    exists_local_mongeGraph_at hM hr1 hp hz_M hang_lt1
  rw [hz_proj] at hγ_cd hγ_z hγ_ball
  set r_src : ℝ := min δ₀ (R / 3 - ‖mongeChart M p z - p‖)
  have hr_src_pos : 0 < r_src := lt_min hδ₀_pos (sub_pos.mpr hqp_lt3)
  have hγ_cont : ContinuousAt γ z :=
    (hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁_pos))).continuousAt
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hγ_cont r_src hr_src_pos
  rw [hγ_z] at hδ₂
  set δ_in : ℝ := min δ₁ δ₂
  have hδ_in_pos : 0 < δ_in := lt_min hδ₁_pos hδ₂_pos
  have hev_eq : mongeChart M p =ᶠ[𝓝 z] γ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_in_pos)] with w hw
    have hw1 : w ∈ Metric.ball z δ₁ := Metric.ball_subset_ball (min_le_left _ _) hw
    have hw2 : w ∈ Metric.ball z δ₂ := Metric.ball_subset_ball (min_le_right _ _) hw
    obtain ⟨hγw_M, hγw_proj, -⟩ := hγ_ball w hw1
    have hγw_dist : ‖γ w - mongeChart M p z‖ < r_src := by simpa [dist_eq_norm] using hδ₂ hw2
    have hγw_p : ‖γ w - p‖ < R / 3 := by
      rw [show γ w - p = (γ w - mongeChart M p z) + (mongeChart M p z - p) by abel]
      have : ‖γ w - mongeChart M p z‖ < R / 3 - ‖mongeChart M p z - p‖ :=
        hγw_dist.trans_le (min_le_right _ _)
      linarith [norm_add_le (γ w - mongeChart M p z) (mongeChart M p z - p)]
    have hγw_src : γ w ∈ mongeSourceSet M p := by
      rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
      · rw [mongeSourceSet_of_eq_top htop]; exact hγw_M
      · rw [mongeSourceSet_of_ne_top htop, ← hR_eq htop]
        exact ⟨hγw_M, by simpa [Metric.mem_ball, dist_eq_norm] using hγw_p⟩
    have hex : ∃ q' ∈ mongeSourceSet M p, mongeProj M p q' = w := ⟨γ w, hγw_src, hγw_proj⟩
    rw [mongeChart_apply]
    exact hinj (Function.invFunOn_mem hex) hγw_src ((Function.invFunOn_eq hex).trans hγw_proj.symm)
  exact ((hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hδ₁_pos))).congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- Positivity of `mongeRadius M M_bound` for $\mathcal{M} \in
\mathbf{\mathcal{M}}_r(\tau, M_{\mathrm{bound}})$. -/
theorem mongeRadius_pos {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) :
    0 < mongeRadius M M_bound := by
  obtain ⟨-, -, -, _, hτ_lt, hMb_pos, -⟩ := hM
  have hreach_pos : 0 < Metric.federerReachEdist M :=
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hτ_lt
  have hmin_pos : 0 < min (Metric.federerReachEdist M) (ENNReal.ofReal M_bound) :=
    lt_min hreach_pos (ENNReal.ofReal_pos.mpr hMb_pos)
  have hmin_ne_top : min (Metric.federerReachEdist M) (ENNReal.ofReal M_bound) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  rw [mongeRadius_def]
  exact div_pos (ENNReal.toReal_pos hmin_pos.ne' hmin_ne_top) (by norm_num)

/-- Extraction of a valid finite reach scale $R > 0$ with `mongeRadius M M_bound ≤ R / 4`. -/
private theorem exists_valid_reach_scale {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) :
    ∃ R > 0, ENNReal.ofReal R ≤ Metric.federerReachEdist M ∧
      (Metric.federerReachEdist M ≠ ⊤ → R = Metric.federerReach M) ∧
      mongeRadius M M_bound ≤ R / 4 := by
  obtain ⟨-, -, -, _, hτ_lt, hMb_pos, -⟩ := hM
  have hreach_pos : 0 < Metric.federerReachEdist M :=
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hτ_lt
  rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
  · refine ⟨M_bound, hMb_pos, htop ▸ le_top, fun h ↦ (h htop).elim, ?_⟩
    simp [mongeRadius_def, htop, ENNReal.toReal_ofReal hMb_pos.le]
  · refine ⟨Metric.federerReach M,
      by rw [Metric.federerReach_def]; exact ENNReal.toReal_pos hreach_pos.ne' htop,
      (Metric.ofReal_federerReach htop).le, fun _ ↦ rfl, ?_⟩
    rw [mongeRadius_def, Metric.federerReach_def]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono htop (min_le_left _ _)) (by norm_num)

/-- At the origin, the Monge chart evaluates to $\psi_p(0) = p$. -/
theorem mongeChart_apply_zero {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    mongeChart M p 0 = p := by
  obtain ⟨R, hR_pos, hR_reach, hR_eq, -⟩ := exists_valid_reach_scale hM
  have hr' : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hreach_pos : 0 < Metric.federerReachEdist M :=
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hM.2.2.2.2.1
  obtain ⟨-, hpt⟩ := mongeChart_local_props hM.2.1.isClosed hM.2.2.1 hr' hreach_pos
    hR_pos hR_reach hR_eq hp
  have h0 := (hpt 0 (Metric.mem_ball_self (by positivity))).2.2.2.2.1
  exact sub_eq_zero.mp (by simpa using h0)

/-- Combined membership and right-inverse properties of `mongeChart M p` on
$B_{\mathrm{mongeRadius}}(0)$. -/
theorem mongeChart_ball_props {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    {z : tangentSubspace M p} (hz : z ∈ Metric.ball 0 (mongeRadius M M_bound)) :
    mongeChart M p z ∈ mongeSourceSet M p ∧
    mongeChart M p z ∈ M ∧
    mongeProj M p (mongeChart M p z) = z := by
  obtain ⟨R, hR_pos, hR_reach, hR_eq, hrad_le⟩ := exists_valid_reach_scale hM
  have hr' : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hreach_pos : 0 < Metric.federerReachEdist M :=
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hM.2.2.2.2.1
  have hz' : z ∈ Metric.ball 0 (3 * R / 10) :=
    Metric.ball_subset_ball (hrad_le.trans (by linarith)) hz
  obtain ⟨hsrc, hmem, hproj, -⟩ := (mongeChart_local_props hM.2.1.isClosed hM.2.2.1 hr' hreach_pos
    hR_pos hR_reach hR_eq hp).2 z hz'
  exact ⟨hsrc, hmem, hproj⟩

/-- On $B_{\mathrm{mongeRadius}}(0)$, the Monge chart takes values in $\mathcal{M}$. -/
theorem mongeChart_mem {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    {z : tangentSubspace M p} (hz : z ∈ Metric.ball 0 (mongeRadius M M_bound)) :
    mongeChart M p z ∈ M :=
  (mongeChart_ball_props hM hr hp hz).2.1

/-- Right-inverse identity $\mathrm{pr}_p(\psi_p(z)) = z$ on $B_{\mathrm{mongeRadius}}(0)$. -/
theorem mongeProj_mongeChart {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    {z : tangentSubspace M p} (hz : z ∈ Metric.ball 0 (mongeRadius M M_bound)) :
    mongeProj M p (mongeChart M p z) = z :=
  (mongeChart_ball_props hM hr hp hz).2.2

/-- Injectivity of `mongeChart M p` on $B_{\mathrm{mongeRadius}}(0)$. -/
theorem injOn_mongeChart_ball {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    Set.InjOn (mongeChart M p) (Metric.ball 0 (mongeRadius M M_bound)) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [← mongeProj_mongeChart hM hr hp hz₁, ← mongeProj_mongeChart hM hr hp hz₂, heq]

/-- Left-inverse identity $\psi_p(\mathrm{pr}_p(q)) = q$ for $q \in \mathcal{M} \cap
B_{\mathrm{mongeRadius}}(p)$. -/
theorem mongeChart_mongeProj {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    (hq : q ∈ M ∩ Metric.ball p (mongeRadius M M_bound)) :
    mongeChart M p (mongeProj M p q) = q := by
  obtain ⟨R, hR_pos, hR_reach, hR_eq, hrad_le⟩ := exists_valid_reach_scale hM
  have hr' : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hreach_pos : 0 < Metric.federerReachEdist M :=
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hM.2.2.2.2.1
  have hinj := injOn_mongeProj_mongeSourceSet hM.2.1.isClosed hM.2.2.1 hr' hreach_pos hp
  have hq_src : q ∈ mongeSourceSet M p := by
    rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
    · rw [mongeSourceSet_of_eq_top htop]; exact hq.1
    · rw [mongeSourceSet_of_ne_top htop, ← hR_eq htop]
      exact ⟨hq.1, Metric.ball_subset_ball (hrad_le.trans (by linarith)) hq.2⟩
  rw [mongeChart_apply]
  exact hinj.leftInvOn_invFunOn hq_src

/-- Ball inclusion and distortion bounds for the Monge chart: for $0 < \rho \le
\mathrm{mongeRadius}(\mathcal{M}, M_{\mathrm{bound}})$,
$B_\rho(p) \cap \mathcal{M} \subseteq \psi_p(B_\rho(0)) \subseteq B_{8\rho/7}(p) \cap \mathcal{M}$,
and $\|z\| \le \|\psi_p(z) - p\| \le \frac{8}{7}\|z\|$ for all $z \in
B_{\mathrm{mongeRadius}}(0)$. -/
theorem lem_divolManifold_part1 {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ mongeRadius M M_bound →
      Metric.ball p ρ ∩ M ⊆ mongeChart M p '' Metric.ball 0 ρ ∧
      mongeChart M p '' Metric.ball 0 ρ ⊆ Metric.ball p (8 * ρ / 7) ∩ M) ∧
    (∀ z ∈ Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound),
      ‖z‖ ≤ ‖mongeChart M p z - p‖ ∧ ‖mongeChart M p z - p‖ ≤ (8 / 7 : ℝ) * ‖z‖) := by
  obtain ⟨R, hR_pos, hR_reach, hR_eq, hrad_le⟩ := exists_valid_reach_scale hM
  have hr' : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hreach_pos : 0 < Metric.federerReachEdist M :=
    (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hM.2.2.2.2.1
  have hpt := (mongeChart_local_props hM.2.1.isClosed hM.2.2.1 hr' hreach_pos
    hR_pos hR_reach hR_eq hp).2
  have hdist : ∀ z ∈ Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound),
      ‖z‖ ≤ ‖mongeChart M p z - p‖ ∧ ‖mongeChart M p z - p‖ ≤ (8 / 7 : ℝ) * ‖z‖ := fun z hz ↦ by
    have hz' : z ∈ Metric.ball 0 (3 * R / 10) :=
      Metric.ball_subset_ball (hrad_le.trans (by linarith)) hz
    obtain ⟨-, -, hproj, -, h87, -⟩ := hpt z hz'
    refine ⟨?_, h87⟩
    nth_rw 1 [← hproj]
    exact norm_mongeProj_le M p (mongeChart M p z)
  refine ⟨fun ρ _ hρ_le ↦ ⟨fun q ⟨hq_ball, hqM⟩ ↦ ?_, ?_⟩, hdist⟩
  · refine ⟨mongeProj M p q, ?_, mongeChart_mongeProj hM hr hp
      ⟨hqM, Metric.ball_subset_ball hρ_le hq_ball⟩⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_mongeProj_le M p q).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hq_ball)
  · rintro _ ⟨z, hz_ball, rfl⟩
    have hz_rad : z ∈ Metric.ball 0 (mongeRadius M M_bound) :=
      Metric.ball_subset_ball hρ_le hz_ball
    refine ⟨?_, mongeChart_mem hM hr hp hz_rad⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hz_lt : ‖z‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    linarith [(hdist z hz_rad).2]

/-! ### 2. Normal Graph Component, Second Fundamental Form, and Surface Area Factor -/

/-- Normal graph component $W_p(z) := \psi_p(z) - p - z \in \mathrm{N}_p\mathcal{M}$ of the Monge
chart $\psi_p$. -/
def mongeGraphNormal {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (z : tangentSubspace M p) : EuclideanSpace ℝ (Fin d) :=
  mongeChart M p z - p - (z : EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `mongeGraphNormal`. -/
theorem mongeGraphNormal_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (z : tangentSubspace M p) :
    mongeGraphNormal M p z = mongeChart M p z - p - (z : EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- The first derivative of `mongeChart M p` at the origin is the canonical isometric inclusion of
$\mathrm{T}_p\mathcal{M}$ into $\mathbb{R}^d$. -/
theorem fderiv_mongeChart_zero {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    fderiv ℝ (mongeChart M p) 0 = (tangentSubspace M p).subtypeL := by
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hr)
  exact fderiv_local_mongeGraph_zero hM.2.2.1 hr1 hp (mongeRadius_pos hM) (hM.2.2.2.2.2.2 p hp).1
    (mongeChart_apply_zero hM hr hp)
    fun z hz ↦ ⟨mongeChart_mem hM hr hp hz, mongeProj_mongeChart hM hr hp hz⟩

/-- Operator-norm bound $\|\psi_p'(0)\| \le 1$ at the origin of the Monge chart. -/
theorem norm_fderiv_mongeChart_zero_le {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    ‖fderiv ℝ (mongeChart M p) 0‖ ≤ 1 := by
  rw [fderiv_mongeChart_zero hM hr hp]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp

/-- Normal-space membership and quadratic Taylor estimate for the Monge graph decomposition
$\psi_p(z) = p + z + W_p(z)$: on $B_{\mathrm{mongeRadius}}(0)$, $W_p(0) = 0$, $W_p'(0) = 0$,
$W_p(z) \in \mathrm{N}_p\mathcal{M}$, and $\|W_p(z)\| \le M_{\mathrm{bound}} \|z\|^2$. -/
theorem lem_divolManifold_part2 {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    mongeGraphNormal M p 0 = 0 ∧
    fderiv ℝ (mongeGraphNormal M p) 0 = 0 ∧
    ∀ z ∈ Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound),
      mongeChart M p z = p + (z : EuclideanSpace ℝ (Fin d)) + mongeGraphNormal M p z ∧
      mongeGraphNormal M p z ∈ normalSubspace M p ∧
      ‖mongeGraphNormal M p z‖ ≤ M_bound * ‖z‖ ^ 2 := by
  let T := tangentSubspace M p
  let U := Metric.ball (0 : T) (mongeRadius M M_bound)
  have h0_U : (0 : T) ∈ U := Metric.mem_ball_self (mongeRadius_pos hM)
  have hW0 : mongeGraphNormal M p 0 = 0 := by
    simp [mongeGraphNormal_def, mongeChart_apply_zero hM hr hp]
  have hr2 : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hcd_ψ : ContDiffOn ℝ 2 (mongeChart M p) U := ((hM.2.2.2.2.2.2 p hp).1).of_le hr2
  have hψ_diff0 : DifferentiableAt ℝ (mongeChart M p) 0 :=
    (hcd_ψ.contDiffAt (Metric.isOpen_ball.mem_nhds h0_U)).differentiableAt (by simp)
  have hW_deriv0 :
      HasFDerivAt (mongeGraphNormal M p) (0 : T →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 := by
    have h1 := (hψ_diff0.hasFDerivAt.sub_const p).sub T.subtypeL.hasFDerivAt
    rw [fderiv_mongeChart_zero hM hr hp, sub_self] at h1
    exact h1
  refine ⟨hW0, hW_deriv0.fderiv, fun z hz ↦ ⟨by simp [mongeGraphNormal_def], ?_, ?_⟩⟩
  · have hproj := congrArg (Subtype.val : T → EuclideanSpace ℝ (Fin d))
      (mongeProj_mongeChart hM hr hp hz)
    rw [coe_mongeProj_apply] at hproj
    have hW_eq : mongeGraphNormal M p z = normalProj M p (mongeChart M p z - p) := by
      rw [mongeGraphNormal_def, ← hproj]
      have := tangentProj_add_normalProj_apply M p (mongeChart M p z - p)
      calc mongeChart M p z - p - tangentProj M p (mongeChart M p z - p)
          = (tangentProj M p (mongeChart M p z - p) + normalProj M p (mongeChart M p z - p)) -
              tangentProj M p (mongeChart M p z - p) := by rw [this]
        _ = normalProj M p (mongeChart M p z - p) := add_sub_cancel_left _ _
    rw [hW_eq, normalProj_def]
    exact (normalSubspace M p).starProjection_apply_mem _
  · have hcd_W : ContDiffOn ℝ 2 (mongeGraphNormal M p) U :=
      (hcd_ψ.sub contDiffOn_const).sub T.subtypeL.contDiff.contDiffOn
    have hf_at : ∀ w ∈ U, ContDiffAt ℝ (1 + 1 : ℕ) (mongeGraphNormal M p) w :=
      fun w hw ↦ hcd_W.contDiffAt (Metric.isOpen_ball.mem_nhds hw)
    have hd2_W : ∀ w ∈ U, ‖iteratedFDeriv ℝ (1 + 1) (mongeGraphNormal M p) w‖ ≤ M_bound :=
      fun w hw ↦ by
        have hw_nhds := Metric.isOpen_ball.mem_nhds hw
        have hψ_at : ContDiffAt ℝ 2 (mongeChart M p) w := hcd_ψ.contDiffAt hw_nhds
        have hlin_cd : ContDiff ℝ 2 (fun u : T ↦ p + (u : EuclideanSpace ℝ (Fin d))) :=
          contDiff_const.add T.subtypeL.contDiff
        have heq_fn : mongeGraphNormal M p = mongeChart M p - fun u : T ↦ p + u.1 := by
          ext u; simp [mongeGraphNormal_def]; abel
        have hd2_aff :
            iteratedFDeriv ℝ 2 (fun u : T ↦ p + (u : EuclideanSpace ℝ (Fin d))) w = 0 := by
          have h1 : fderiv ℝ (fun u : T ↦ p + (u : EuclideanSpace ℝ (Fin d))) =
              fun _ ↦ T.subtypeL := by
            ext u v
            exact (((hasFDerivAt_const p u).add T.subtypeL.hasFDerivAt).fderiv.symm ▸ by simp)
          ext m
          rw [iteratedFDeriv_two_apply, h1, fderiv_const_apply]
          rfl
        change ‖iteratedFDeriv ℝ 2 (mongeGraphNormal M p) w‖ ≤ M_bound
        rw [heq_fn, iteratedFDeriv_sub_apply hψ_at hlin_cd.contDiffAt, hd2_aff, sub_zero]
        exact (hM.2.2.2.2.2.2 p hp).2 2 (by decide) hr w hw
    have hflat := TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero (k := 1)
      hf_at (convex_ball (0 : T) (mongeRadius M M_bound)) h0_U hz hd2_W
      (fun j hj1 hj2 ↦ by
        have hj : j = 1 := le_antisymm hj2 hj1
        subst hj
        exact norm_eq_zero.mp (by rw [norm_iteratedFDeriv_one, hW_deriv0.fderiv, norm_zero]))
    simpa [hW0] using hflat

/-- Reach-controlled normal-component bound $\|W_p(z)\| \le \frac{32}{49}\,\mathrm{invReach}
(\mathcal{M})\,\|z\|^2$ on $B_{\mathrm{mongeRadius}}(0)$. -/
theorem norm_mongeGraphNormal_le_invReach {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    {z : tangentSubspace M p} (hz : z ∈ Metric.ball 0 (mongeRadius M M_bound)) :
    ‖mongeGraphNormal M p z‖ ≤ (32 / 49 : ℝ) * invReach M * ‖z‖ ^ 2 := by
  have hr2 : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hM2 := Manifold.isEmbeddedSubmanifold_mono_regularity hr2 hM.2.2.1
  have hqM : mongeChart M p z ∈ M := mongeChart_mem hM hr hp hz
  have h87 : ‖mongeChart M p z - p‖ ≤ (8 / 7 : ℝ) * ‖z‖ :=
    ((lem_divolManifold_part1 hM hr hp).2 z hz).2
  have hproj := congrArg (Subtype.val : tangentSubspace M p → EuclideanSpace ℝ (Fin d))
    (mongeProj_mongeChart hM hr hp hz)
  rw [coe_mongeProj_apply] at hproj
  have hW_eq : mongeGraphNormal M p z = normalProj M p (mongeChart M p z - p) := by
    rw [mongeGraphNormal_def, ← hproj]
    have := tangentProj_add_normalProj_apply M p (mongeChart M p z - p)
    calc mongeChart M p z - p - tangentProj M p (mongeChart M p z - p)
        = (tangentProj M p (mongeChart M p z - p) + normalProj M p (mongeChart M p z - p)) -
            tangentProj M p (mongeChart M p z - p) := by rw [this]
      _ = normalProj M p (mongeChart M p z - p) := add_sub_cancel_left _ _
  rw [hW_eq]
  set nz : ℝ := ‖z‖
  have hnz0 : 0 ≤ nz := norm_nonneg z
  have hsq87 : ‖mongeChart M p z - p‖ ^ 2 ≤ ((8 / 7 : ℝ) * nz) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (mongeChart M p z - p)]) h87
  rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
  · rw [invReach_of_eq_top htop, mul_zero, zero_mul]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    set R : ℝ := (‖mongeChart M p z - p‖ ^ 2 + 1) / ε
    have hR_pos : 0 < R := div_pos (by positivity) hε
    have hfed := norm_normalProj_sub_le hM2 (by norm_num) hR_pos (htop ▸ le_top) hp hqM
    have hlt : ‖mongeChart M p z - p‖ ^ 2 / (2 * R) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hR_eq : ε * (2 * R) = 2 * (‖mongeChart M p z - p‖ ^ 2 + 1) := by
        dsimp [R]; field_simp [hε.ne']
      linarith [sq_nonneg ‖mongeChart M p z - p‖]
    exact hfed.trans_lt hlt
  · have hreach_pos : 0 < Metric.federerReachEdist M :=
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hM.2.2.2.2.1
    set R := Metric.federerReach M
    have hR_pos : 0 < R := by
      dsimp [R]; rw [Metric.federerReach_def]; exact ENNReal.toReal_pos hreach_pos.ne' htop
    have hfed := norm_normalProj_sub_le hM2 (by norm_num) hR_pos
      (Metric.ofReal_federerReach htop).le hp hqM
    rw [invReach_eq_inv_federerReach]
    calc ‖normalProj M p (mongeChart M p z - p)‖
        ≤ ‖mongeChart M p z - p‖ ^ 2 / (2 * R) := hfed
      _ ≤ ((8 / 7 : ℝ) * nz) ^ 2 / (2 * R) :=
          div_le_div_of_nonneg_right hsq87 (by positivity)
      _ = (32 / 49 : ℝ) * R⁻¹ * nz ^ 2 := by field_simp [hR_pos.ne']; ring

/-- At the origin, the second Fréchet derivative of `mongeChart M p` coincides both with the second
Fréchet derivative of its normal graph component `mongeGraphNormal M p` and with the extrinsic
second fundamental form `TauCeti.secondFundamentalForm ℝ (mongeChart M p) 0`. -/
theorem secondFDeriv_mongeChart_zero_eq_secondFundamentalForm {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    fderiv ℝ (fderiv ℝ (mongeChart M p)) 0 = fderiv ℝ (fderiv ℝ (mongeGraphNormal M p)) 0 ∧
    fderiv ℝ (fderiv ℝ (mongeChart M p)) 0 =
      TauCeti.secondFundamentalForm ℝ (mongeChart M p) 0 := by
  let T := tangentSubspace M p
  let E := EuclideanSpace ℝ (Fin d)
  let U := Metric.ball (0 : T) (mongeRadius M M_bound)
  have h0_U : (0 : T) ∈ U := Metric.mem_ball_self (mongeRadius_pos hM)
  have hr2 : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hcd_ψ : ContDiffOn ℝ 2 (mongeChart M p) U := ((hM.2.2.2.2.2.2 p hp).1).of_le hr2
  have hcd_W : ContDiffOn ℝ 2 (mongeGraphNormal M p) U :=
    (hcd_ψ.sub contDiffOn_const).sub T.subtypeL.contDiff.contDiffOn
  have hdψ_diff0 : DifferentiableAt ℝ (fderiv ℝ (mongeChart M p)) 0 :=
    ((hcd_ψ.contDiffAt (Metric.isOpen_ball.mem_nhds h0_U)).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hdW_ev : fderiv ℝ (mongeGraphNormal M p) =ᶠ[𝓝 0]
      fun z ↦ fderiv ℝ (mongeChart M p) z - T.subtypeL := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_U] with z hz
    have hψ_d : DifferentiableAt ℝ (mongeChart M p) z :=
      (hcd_ψ.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    exact ((hψ_d.hasFDerivAt.sub_const p).sub T.subtypeL.hasFDerivAt).fderiv
  have heq_W :
      fderiv ℝ (fderiv ℝ (mongeChart M p)) 0 = fderiv ℝ (fderiv ℝ (mongeGraphNormal M p)) 0 := by
    have hsub := hdψ_diff0.hasFDerivAt.sub_const T.subtypeL
    exact (hsub.congr_of_eventuallyEq hdW_ev).fderiv.symm
  refine ⟨heq_W, ?_⟩
  obtain ⟨-, -, hW_pt⟩ := lem_divolManifold_part2 hM hr hp
  have hdW_diff0 : DifferentiableAt ℝ (fderiv ℝ (mongeGraphNormal M p)) 0 :=
    ((hcd_W.contDiffAt (Metric.isOpen_ball.mem_nhds h0_U)).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hrange_eq : LinearMap.range (fderiv ℝ (mongeChart M p) 0 : T →ₗ[ℝ] E) = T := by
    rw [fderiv_mongeChart_zero hM hr hp]
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.subtypeL_apply,
      Subtype.exists, exists_prop, exists_eq_right]
    rfl
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [TauCeti.secondFundamentalForm_apply, hrange_eq]
  have hmem_N : fderiv ℝ (fderiv ℝ (mongeGraphNormal M p)) 0 v w ∈ normalSubspace M p := by
    have h1 : ∀ z ∈ U, normalProj M p (fderiv ℝ (mongeGraphNormal M p) z w) =
        fderiv ℝ (mongeGraphNormal M p) z w := fun z hz ↦ by
      have hz_nhds := Metric.isOpen_ball.mem_nhds hz
      have hW_d : DifferentiableAt ℝ (mongeGraphNormal M p) z :=
        (hcd_W.contDiffAt hz_nhds).differentiableAt (by simp)
      have hcomp := (normalProj M p).hasFDerivAt.comp z hW_d.hasFDerivAt
      have hev : (fun u : T ↦ normalProj M p (mongeGraphNormal M p u)) =ᶠ[𝓝 z]
          mongeGraphNormal M p := by
        filter_upwards [hz_nhds] with u hu
        rw [normalProj_def]
        exact Submodule.starProjection_eq_self_iff.mpr (hW_pt u hu).2.1
      have hfix := (hcomp.congr_of_eventuallyEq hev.symm).unique hW_d.hasFDerivAt
      simpa using DFunLike.congr_fun hfix w
    let ev_w : (T →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E w
    have hd_ev : HasFDerivAt (fun z : T ↦ fderiv ℝ (mongeGraphNormal M p) z w)
        (ev_w.comp (fderiv ℝ (fderiv ℝ (mongeGraphNormal M p)) 0)) 0 :=
      ev_w.hasFDerivAt.comp 0 hdW_diff0.hasFDerivAt
    have hcomp2 := (normalProj M p).hasFDerivAt.comp 0 hd_ev
    have hev2 : (fun z : T ↦ normalProj M p (fderiv ℝ (mongeGraphNormal M p) z w)) =ᶠ[𝓝 0]
        fun z : T ↦ fderiv ℝ (mongeGraphNormal M p) z w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_U] with z hz
      exact h1 z hz
    have hfix2 := (hcomp2.congr_of_eventuallyEq hev2.symm).unique hd_ev
    have hv_eq := DFunLike.congr_fun hfix2 v
    simp only [ev_w, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      normalProj_def] at hv_eq
    rw [← hv_eq]
    exact (normalSubspace M p).starProjection_apply_mem _
  rw [heq_W]
  exact (Submodule.starProjection_eq_self_iff.mpr hmem_N).symm

/-- Sharp second-derivative operator-norm bound $\|\psi_p''(0)\| \le \mathrm{invReach}
(\mathcal{M})$ at the origin of the Monge chart. -/
theorem norm_secondFDeriv_mongeChart_zero_le_invReach {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    ‖fderiv ℝ (fderiv ℝ (mongeChart M p)) 0‖ ≤ invReach M := by
  have hr2 : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hM2 := Manifold.isEmbeddedSubmanifold_mono_regularity hr2 hM.2.2.1
  have hcd2 : ContDiffOn ℝ 2 (mongeChart M p) (Metric.ball 0 (mongeRadius M M_bound)) :=
    ((hM.2.2.2.2.2.2 p hp).1).of_le hr2
  rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
  · rw [invReach_of_eq_top htop]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    have hle := norm_secondFDeriv_local_mongeGraph_zero hM2
      (R := (ε / 2)⁻¹) (inv_pos.mpr (half_pos hε)) (htop ▸ le_top) hp (mongeRadius_pos hM) hcd2
      (mongeChart_apply_zero hM hr hp)
      fun z hz ↦ ⟨mongeChart_mem hM hr hp hz, mongeProj_mongeChart hM hr hp hz⟩
    rw [inv_inv] at hle
    exact hle.trans_lt (half_lt_self hε)
  · have hreach_pos : 0 < Metric.federerReachEdist M :=
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal τ).trans_lt hM.2.2.2.2.1
    have hR_pos : 0 < Metric.federerReach M := by
      rw [Metric.federerReach_def]; exact ENNReal.toReal_pos hreach_pos.ne' htop
    rw [invReach_eq_inv_federerReach]
    exact norm_secondFDeriv_local_mongeGraph_zero hM2 hR_pos
      (Metric.ofReal_federerReach htop).le hp (mongeRadius_pos hM) hcd2
      (mongeChart_apply_zero hM hr hp)
      fun z hz ↦ ⟨mongeChart_mem hM hr hp hz, mongeProj_mongeChart hM hr hp hz⟩

/-- Surface area distortion factor $J_p(z) := \det(\psi_p'(z)^\top \psi_p'(z))^{1/2}$ of the Monge
chart $\psi_p$, realized canonically via `(fderiv ℝ (mongeChart M p) z).normDet`. -/
def mongeAreaFactor {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (z : tangentSubspace M p) : ℝ :=
  (fderiv ℝ (mongeChart M p) z).normDet

/-- Definitional unfolding of `mongeAreaFactor`. -/
theorem mongeAreaFactor_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (z : tangentSubspace M p) :
    mongeAreaFactor M p z = (fderiv ℝ (mongeChart M p) z).normDet := by
  rfl

/-- Identification of `mongeAreaFactor` with
$\sqrt{\det(\mathrm{D}\psi_p(z)^\dagger \mathrm{D}\psi_p(z))}$. -/
theorem mongeAreaFactor_eq_sqrt_det {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (z : tangentSubspace M p) :
    mongeAreaFactor M p z =
      Real.sqrt (((fderiv ℝ (mongeChart M p) z).adjoint.comp
        (fderiv ℝ (mongeChart M p) z)).det) := by
  rw [mongeAreaFactor_def, ← ContinuousLinearMap.normDet_sq (fderiv ℝ (mongeChart M p) z)]
  exact (Real.sqrt_sq (LinearMap.normDet_nonneg _)).symm

/-- Injectivity of `fderiv ℝ (mongeChart M p) z` for $z \in B_{\mathrm{mongeRadius}}(0)$. -/
theorem injective_fderiv_mongeChart {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M)
    {z : tangentSubspace M p} (hz : z ∈ Metric.ball 0 (mongeRadius M M_bound)) :
    Injective (fderiv ℝ (mongeChart M p) z) := by
  let T := tangentSubspace M p
  have hr1 : (1 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hr)
  have hψ_diff : DifferentiableAt ℝ (mongeChart M p) z :=
    (((hM.2.2.2.2.2.2 p hp).1).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt
      (ENat.one_le_iff_ne_zero_withTop.mp hr1)
  have hcomp := T.orthogonalProjectionOnto.hasFDerivAt.comp z (hψ_diff.hasFDerivAt.sub_const p)
  have hev : (fun w : T ↦ mongeProj M p (mongeChart M p w)) =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact mongeProj_mongeChart hM hr hp hw
  have hleft := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id z)
  intro v₁ v₂ hv
  have h1 := DFunLike.congr_fun hleft v₁
  have h2 := DFunLike.congr_fun hleft v₂
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hv] at h1
  exact h1.symm.trans h2

/-- Smoothness and strict positivity of `mongeAreaFactor M p` on $B_{\mathrm{mongeRadius}}(0)$:
$J_p \in C^{r-1}(B_{\mathrm{mongeRadius}}(0))$ and $J_p(z) > 0$. -/
theorem contDiffOn_mongeAreaFactor {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    ContDiffOn ℝ (r - 1 : ℕ) (mongeAreaFactor M p) (Metric.ball 0 (mongeRadius M M_bound)) ∧
    ∀ z ∈ Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound),
      0 < mongeAreaFactor M p z := by
  let T := tangentSubspace M p
  let U := Metric.ball (0 : T) (mongeRadius M M_bound)
  have hpos : ∀ z ∈ U, 0 < mongeAreaFactor M p z := fun z hz ↦ by
    have hinj := injective_fderiv_mongeChart hM hr hp hz
    have hne : (fderiv ℝ (mongeChart M p) z).toLinearMap.normDet ≠ 0 := by
      rw [ne_eq, LinearMap.normDet_eq_zero_iff_ker_ne_bot, not_not]
      exact LinearMap.ker_eq_bot.mpr hinj
    rw [mongeAreaFactor_def]
    exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm hne)
  refine ⟨?_, hpos⟩
  have hdψ_cd : ContDiffOn ℝ (r - 1 : ℕ) (fderiv ℝ (mongeChart M p)) U := by
    have h1 := ((hM.2.2.2.2.2.2 p hp).1).fderivWithin Metric.isOpen_ball.uniqueDiffOn
      (m := (r - 1 : ℕ)) (by exact_mod_cast (show (r - 1) + 1 ≤ r by omega))
    exact h1.congr fun z hz ↦ (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm
  let adjMap : (T →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] T) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := T)
      (F := EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
  have hgram_cd : ContDiffOn ℝ (r - 1 : ℕ)
      (fun z : T ↦ ((fderiv ℝ (mongeChart M p) z).adjoint.comp (fderiv ℝ (mongeChart M p) z))) U :=
    (ContinuousLinearMap.compL ℝ T (EuclideanSpace ℝ (Fin d))
      T).isBoundedBilinearMap.contDiff.comp₂_contDiffOn
      (adjMap.contDiff.comp_contDiffOn hdψ_cd) hdψ_cd
  have hdet_cd : ContDiffOn ℝ (r - 1 : ℕ)
      (fun z : T ↦
        (((fderiv ℝ (mongeChart M p) z).adjoint.comp (fderiv ℝ (mongeChart M p) z)).det)) U :=
    ContinuousLinearMap.contDiff_det.comp_contDiffOn hgram_cd
  have heq : mongeAreaFactor M p = fun z ↦
      Real.sqrt (((fderiv ℝ (mongeChart M p) z).adjoint.comp (fderiv ℝ (mongeChart M p) z)).det) :=
    funext (mongeAreaFactor_eq_sqrt_det M p)
  rw [heq]
  intro z hz
  have hdet_pos :
      0 < ((fderiv ℝ (mongeChart M p) z).adjoint.comp (fderiv ℝ (mongeChart M p) z)).det := by
    rw [← ContinuousLinearMap.normDet_sq (fderiv ℝ (mongeChart M p) z)]
    exact sq_pos_of_pos (hpos z hz)
  exact ((contDiffAt_sqrt hdet_pos.ne').of_le le_top).comp_contDiffWithinAt z (hdet_cd z hz)

/-- Value and first derivative of `mongeAreaFactor` at the origin: $J_p(0) = 1$, $J_p'(0) = 0$,
and $\nabla J_p(0) = 0$. -/
theorem lem_divolManifold_part3 {d k r : ℕ} {τ M_bound : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    mongeAreaFactor M p 0 = 1 ∧
    fderiv ℝ (mongeAreaFactor M p) 0 = 0 ∧
    ∇ (mongeAreaFactor M p) 0 = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let U := Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound)
  have h0_U : (0 : tangentSubspace M p) ∈ U := Metric.mem_ball_self (mongeRadius_pos hM)
  have hJ0 : mongeAreaFactor M p 0 = 1 := by
    rw [mongeAreaFactor_def, fderiv_mongeChart_zero hM hr hp]
    exact LinearMap.normDet_subtype (tangentSubspace M p)
  obtain ⟨-, hW'_0, hW_pt⟩ := lem_divolManifold_part2 hM hr hp
  have hr2 : (2 : ℕ∞ω) ≤ (r : ℕ∞ω) := by exact_mod_cast hr
  have hcd_ψ : ContDiffOn ℝ 2 (mongeChart M p) U := ((hM.2.2.2.2.2.2 p hp).1).of_le hr2
  have hcd_W : ContDiffOn ℝ 2 (mongeGraphNormal M p) U :=
    (hcd_ψ.sub contDiffOn_const).sub (tangentSubspace M p).subtypeL.contDiff.contDiffOn
  have hdW_diff0 : DifferentiableAt ℝ (fderiv ℝ (mongeGraphNormal M p)) 0 :=
    ((hcd_W.contDiffAt (Metric.isOpen_ball.mem_nhds h0_U)).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hgram_eq : ∀ z ∈ U,
      (fderiv ℝ (mongeChart M p) z).adjoint.comp (fderiv ℝ (mongeChart M p) z) =
        ContinuousLinearMap.id ℝ (tangentSubspace M p) +
          (fderiv ℝ (mongeGraphNormal M p) z).adjoint.comp
            (fderiv ℝ (mongeGraphNormal M p) z) := by
    intro z hz
    have hz_nhds := Metric.isOpen_ball.mem_nhds hz
    have hψ_d : DifferentiableAt ℝ (mongeChart M p) z :=
      (hcd_ψ.contDiffAt hz_nhds).differentiableAt (by simp)
    have hdψ_eq : fderiv ℝ (mongeChart M p) z =
        (tangentSubspace M p).subtypeL + fderiv ℝ (mongeGraphNormal M p) z := by
      have h1 := ((hψ_d.hasFDerivAt.sub_const p).sub
        (tangentSubspace M p).subtypeL.hasFDerivAt).fderiv
      change fderiv ℝ (mongeGraphNormal M p) z =
        fderiv ℝ (mongeChart M p) z - (tangentSubspace M p).subtypeL at h1
      rw [h1, add_sub_cancel]
    have hrange_W : ∀ v : tangentSubspace M p,
        fderiv ℝ (mongeGraphNormal M p) z v ∈ normalSubspace M p := fun v ↦ by
      have hW_d : DifferentiableAt ℝ (mongeGraphNormal M p) z :=
        (hcd_W.contDiffAt hz_nhds).differentiableAt (by simp)
      have hcomp := (normalProj M p).hasFDerivAt.comp z hW_d.hasFDerivAt
      have hev : (fun w : tangentSubspace M p ↦ normalProj M p (mongeGraphNormal M p w)) =ᶠ[𝓝 z]
          mongeGraphNormal M p := by
        filter_upwards [hz_nhds] with w hw
        rw [normalProj_def]
        exact Submodule.starProjection_eq_self_iff.mpr (hW_pt w hw).2.1
      have hfix := (hcomp.congr_of_eventuallyEq hev.symm).unique hW_d.hasFDerivAt
      have hv_eq := DFunLike.congr_fun hfix v
      simp only [ContinuousLinearMap.comp_apply, normalProj_def] at hv_eq
      rw [← hv_eq]
      exact (normalSubspace M p).starProjection_apply_mem _
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
      inner_add_left, ContinuousLinearMap.adjoint_inner_left]
    rw [hdψ_eq]
    simp only [add_apply, Submodule.subtypeL_apply]
    have horth1 : ⟪(u : E), fderiv ℝ (mongeGraphNormal M p) z v⟫ = 0 :=
      mem_normalSubspace_iff.mp (hrange_W v) u.1 u.2
    have horth2 : ⟪fderiv ℝ (mongeGraphNormal M p) z u, (v : E)⟫ = 0 := by
      rw [real_inner_comm]
      exact mem_normalSubspace_iff.mp (hrange_W u) v.1 v.2
    rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2, add_zero, zero_add]
    rfl
  let adjMap : (tangentSubspace M p →L[ℝ] E) →L[ℝ] (E →L[ℝ] tangentSubspace M p) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := tangentSubspace M p)
      (F := E)).toContinuousLinearMap
  have hquad_d0 : HasFDerivAt
      (fun z : tangentSubspace M p ↦ (fderiv ℝ (mongeGraphNormal M p) z).adjoint.comp
        (fderiv ℝ (mongeGraphNormal M p) z))
      (0 : tangentSubspace M p →L[ℝ] tangentSubspace M p →L[ℝ] tangentSubspace M p) 0 := by
    have h1 : HasFDerivAt (fun z : tangentSubspace M p ↦
        (fderiv ℝ (mongeGraphNormal M p) z).adjoint)
        (adjMap.comp (fderiv ℝ (fderiv ℝ (mongeGraphNormal M p)) 0)) 0 :=
      adjMap.hasFDerivAt.comp 0 hdW_diff0.hasFDerivAt
    have hclm := h1.clm_comp hdW_diff0.hasFDerivAt
    refine hclm.congr_fderiv ?_
    simp [hW'_0]
  have hgram_d0 : HasFDerivAt
      (fun z : tangentSubspace M p ↦
        (fderiv ℝ (mongeChart M p) z).adjoint.comp (fderiv ℝ (mongeChart M p) z))
      (0 : tangentSubspace M p →L[ℝ] tangentSubspace M p →L[ℝ] tangentSubspace M p) 0 := by
    have hc := (hasFDerivAt_const (ContinuousLinearMap.id ℝ (tangentSubspace M p))
      (0 : tangentSubspace M p)).add hquad_d0
    rw [zero_add] at hc
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_U] with z hz
    exact hgram_eq z hz
  have hdet_d0 : HasFDerivAt
      (fun z : tangentSubspace M p ↦
        ((fderiv ℝ (mongeChart M p) z).adjoint.comp (fderiv ℝ (mongeChart M p) z)).det)
      (0 : tangentSubspace M p →L[ℝ] ℝ) 0 := by
    have hd := ((ContinuousLinearMap.contDiff_det (r := 1)).differentiable
      one_ne_zero _).hasFDerivAt.comp (0 : tangentSubspace M p) hgram_d0
    exact hd.congr_fderiv (ContinuousLinearMap.comp_zero _)
  have hdet0_val :
      ((fderiv ℝ (mongeChart M p) 0).adjoint.comp (fderiv ℝ (mongeChart M p) 0)).det = 1 := by
    rw [← ContinuousLinearMap.normDet_sq (fderiv ℝ (mongeChart M p) 0)]
    change (mongeAreaFactor M p 0) ^ 2 = 1
    rw [hJ0, one_pow]
  have hsqrt_d0 : HasFDerivAt (mongeAreaFactor M p) (0 : tangentSubspace M p →L[ℝ] ℝ) 0 := by
    have hs := (hasDerivAt_sqrt
      (by rw [hdet0_val]; exact one_ne_zero)).comp_hasFDerivAt 0 hdet_d0
    have heq : mongeAreaFactor M p = fun z ↦
        Real.sqrt
          (((fderiv ℝ (mongeChart M p) z).adjoint.comp (fderiv ℝ (mongeChart M p) z)).det) :=
      funext (mongeAreaFactor_eq_sqrt_det M p)
    rw [heq]
    exact hs.congr_fderiv (smul_zero _)
  refine ⟨hJ0, hsqrt_d0.fderiv, ?_⟩
  have hgrad : HasGradientAt (mongeAreaFactor M p) 0 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hsqrt_d0
  exact hgrad.gradient

end

end Papers.arxiv_2509_23357
