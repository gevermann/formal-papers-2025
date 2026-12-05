module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew M. Lin, Bing-Ze Lu, "Optimizing
   Mixed Quantum Channels via Projected Gradient Dynamics", arXiv:2506.21830v1,
   https://arxiv.org/abs/2506.21830v1, DOI: https://doi.org/10.1007/s11128-025-04995-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21830.LyapunovAndGauge
public import Papers.arxiv_2506_21830.SemialgebraicEmbedding

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Deterministic Global Convergence via Semialgebraic Kurdyka–Łojasiewicz

This module establishes deterministic global convergence (Theorem 3.5) for every trajectory of
Eq. (2.11) with an `ω`-limit point (and in particular every `stdSimplexSet r × U(n)^r`-feasible
flow and every Algorithm 1 restart output) via the nonsmooth semialgebraic Kurdyka–Łojasiewicz
(`KL`) inequality, proving convergence deterministically for every feasible trajectory under
standard Lean axioms (for Hermitian `ρ, σ`) despite the `U(1)^r` gauge non-isolation of equilibria
(`not_isolated_equilibria_flow`).

## Main declarations

* `Papers.arxiv_2506_21830.tendsto_omegaLimitPoint_of_isDescentFlowSolution`: every trajectory
  starting in `U(n)^r` with an `ω`-limit point converges to that point, which is an equilibrium.
* `Papers.arxiv_2506_21830.tendsto_equilibrium_of_feasible_simplex`: every
  `stdSimplexSet r × U(n)^r`-feasible trajectory converges to a feasible equilibrium.
* `Papers.arxiv_2506_21830.algorithm1_converges_to_equilibrium`: end-to-end deterministic
  convergence of Algorithm 1 (Theorem 3.5).

## Source correspondence

* Theorem 3.5 and Algorithm 1: `tendsto_omegaLimitPoint_of_isDescentFlowSolution`,
  `tendsto_equilibrium_of_feasible_simplex`, `algorithm1_converges_to_equilibrium`.

Because Eq. (2.11) is invariant under `U(1)^r` phase rotations (`not_isolated_equilibria_flow`),
its equilibria are never isolated when `n ≥ 1, r ≥ 1`. Using the nonsmooth semialgebraic KL
inequality on `{∑ p_k = c} × U(n)^r`, `tendsto_omegaLimitPoint_of_isDescentFlowSolution` and
`tendsto_equilibrium_of_feasible_simplex` prove Theorem 3.5 deterministically for every trajectory
without genericity or almost-sure assumptions.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21830

open Filter Finset Matrix Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Semialgebraic KL Global Convergence -/

section SemialgebraicKLConvergence

/-- Deterministic global KL convergence (`\label{thm:mainasymp0}`, `main0303.tex:549-556`):
for Hermitian `ρ, σ`, `0 < r`, and any `IsDescentFlowSolution ρ σ (Ici 0) γ` starting in `U(n)^r`,
every `ω`-limit point `γ_star ∈ ODE.omegaLimitSet γ` is an equilibrium of `\label{eq:dyflow}`,
satisfies `ODE.omegaLimitSet γ = {γ_star}`, and is the full limit `Tendsto γ atTop (𝓝 γ_star)`. -/
theorem tendsto_omegaLimitPoint_of_isDescentFlowSolution {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ)
    (hU₀ : ∀ k : Fin r, (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {γ_star : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ_star : γ_star ∈ ODE.omegaLimitSet γ) :
    IsEquilibrium ρ σ γ_star ∧ ODE.omegaLimitSet γ = {γ_star} ∧ Tendsto γ atTop (𝓝 γ_star) := by
  let c : ℝ := ∑ k : Fin r, (γ 0).1 k
  let y : ℝ → EuclideanSpace ℝ (Fin (stateDim n r)) := fun t ↦ stateToE (γ t)
  let y_star : EuclideanSpace ℝ (Fin (stateDim n r)) := stateToE γ_star
  let g : ℝ → ℝ := fun t ↦ channelObj ρ σ (γ t).1 (γ t).2
  have hγ_S : ∀ t ∈ Ici (0 : ℝ), γ t ∈ S_state n r c := fun t ht ↦
    (mem_S_state_iff c (γ t)).2
      ⟨isDescentFlowSolution_sum_p_const hr hγ t ht,
       fun k ↦ isDescentFlowSolution_unitary_mem hγ (hU₀ k) t ht⟩
  have hy_S : ∀ t ∈ Ici (0 : ℝ), y t ∈ S_E n r c := fun t ht ↦
    (stateToE_mem_S_E_iff c (γ t)).2 (hγ_S t ht)
  have hy_star_S : y_star ∈ S_E n r c := by
    have hS := (isClosed_S_state n r c).mem_of_mapClusterPt hγ_star
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hγ_S t ht)
    exact (stateToE_mem_S_E_iff c γ_star).2 hS
  have hy_star_omega : y_star ∈ ODE.omegaLimitSet y :=
    hγ_star.map continuous_stateToE.continuousAt tendsto_map
  have hg_anti : AntitoneOn g (Ici 0) := channelObj_antitone_along_flow hr hρ hσ hγ hU₀
  have hg_cont : ContinuousOn g (Ici 0) := fun t ht ↦
    (hasDerivWithinAt_channelObj_along_flow hr hρ hσ hγ hU₀ ht).continuousWithinAt
  have hfE_cont : Continuous (f_E n r ρ σ) := continuous_f_E hρ hσ
  have hg_bdd : BddBelow (g '' Ici 0) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; exact channelObj_nonneg _ _ _ _⟩
  let c_star : ℝ := f_E n r ρ σ y_star
  have hg_lim_inf : Tendsto g atTop (𝓝 (sInf (g '' Ici 0))) := by
    have hne : (g '' Ici 0).Nonempty := ⟨g 0, 0, le_rfl, rfl⟩
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact (eventually_ge_atTop 0).mono fun t ht ↦ ha.trans_le (csInf_le hg_bdd ⟨t, ht, rfl⟩)
    · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
      exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hg_anti ht₁ (ht₁.trans ht) ht).trans_lt hlt
  have hc_star_eq : c_star = sInf (g '' Ici 0) := by
    have hc_om : c_star ∈ ODE.omegaLimitSet g := by
      rw [show g = f_E n r ρ σ ∘ y from funext fun t ↦ (f_E_stateToE ρ σ (γ t)).symm]
      exact hy_star_omega.map hfE_cont.continuousAt tendsto_map
    exact Set.mem_singleton_iff.1 ((ODE.omegaLimitSet_eq_singleton_of_tendsto hg_lim_inf) ▸ hc_om)
  have hc_le : ∀ t ∈ Ici (0 : ℝ), c_star ≤ g t := fun t ht ↦
    hc_star_eq ▸ csInf_le hg_bdd ⟨t, ht, rfl⟩
  have hg_lim : Tendsto g atTop (𝓝 c_star) := hc_star_eq ▸ hg_lim_inf
  have hγ_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (flowField ρ σ (γ t)) (Ici 0) t := by
    rwa [isDescentFlowSolution_def] at hγ
  have hy_cont : ContinuousOn y (Ici 0) := fun s hs ↦
    (hasDerivWithinAt_stateToE_along_flow (hγ_sol s hs)).continuousWithinAt
  have hy_lim : Tendsto y atTop (𝓝 y_star) := by
    by_cases hhit : ∃ T ∈ Ici (0 : ℝ), g T = c_star
    · rcases hhit with ⟨T, hT0, hTg⟩
      have hg_const : ∀ t ∈ Ici T, g t = c_star := fun t ht ↦
        le_antisymm ((hg_anti hT0 (hT0.trans ht) ht).trans_eq hTg) (hc_le t (hT0.trans ht))
      have hy'_zero : ∀ t ∈ Ici T, stateToE (flowField ρ σ (γ t)) = 0 := fun t ht ↦ by
        have hd0 : HasDerivWithinAt g 0 (Ici T) t :=
          (hasDerivWithinAt_const t (Ici T) c_star).congr (fun s hs ↦ hg_const s hs) (hg_const t ht)
        have hd1 := (hasDerivWithinAt_channelObj_along_flow hr hρ hσ hγ hU₀ (hT0.trans ht)).mono
          (Set.Ici_subset_Ici.2 hT0)
        have heq := (uniqueDiffOn_Ici T t ht).eq_deriv (Ici T) hd1 hd0
        rw [← flowField_fst, ← flowField_snd, ← norm_sq_stateToE] at heq
        rwa [neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at heq
      have hy_diff : DifferentiableOn ℝ y (Ici T) := fun s hs ↦
        (hasDerivWithinAt_stateToE_along_flow
          ((hγ_sol s (hT0.trans hs)).mono (Set.Ici_subset_Ici.2 hT0))).differentiableWithinAt
      have hy_fderiv : ∀ s ∈ Ici T, fderivWithin ℝ y (Ici T) s = 0 := fun s hs ↦ by
        have hd := (hasDerivWithinAt_stateToE_along_flow
          ((hγ_sol s (hT0.trans hs)).mono (Set.Ici_subset_Ici.2 hT0))).congr_deriv
          (hy'_zero s hs)
        rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici T s hs),
          ContinuousLinearMap.toSpanSingleton_zero]
      have hy_const : ∀ t ∈ Ici T, y t = y T := fun t ht ↦
        (convex_Ici T).is_const_of_fderivWithin_eq_zero hy_diff hy_fderiv ht le_rfl
      have hlim_T : Tendsto y atTop (𝓝 (y T)) := tendsto_const_nhds.congr'
        ((eventually_ge_atTop T).mono fun t ht ↦ (hy_const t ht).symm)
      have hy_eq : y_star = y T := Set.mem_singleton_iff.1
        ((ODE.omegaLimitSet_eq_singleton_of_tendsto hlim_T) ▸ hy_star_omega)
      exact hy_eq ▸ hlim_T
    · push Not at hhit
      have hgt : ∀ t ∈ Ici (0 : ℝ), c_star < g t := fun t ht ↦
        lt_of_le_of_ne (hc_le t ht) (Ne.symm (hhit t ht))
      obtain ⟨_, _, U, hU_nhds, η, ψ, hdes, hkl⟩ := hasLocalSubdiffKLAt_φ_E c ρ σ hy_star_S
      have hphi_star : (φ_E n r c ρ σ y_star).toReal = c_star := by
        rw [φ_E_eq_coe_of_mem_S_E hy_star_S, EReal.toReal_coe]
      rw [hphi_star] at hkl
      obtain ⟨ε₀, hε₀_pos, hball_U⟩ := Metric.mem_nhds_iff.1 hU_nhds
      let δ : ℝ := ε₀ / 2
      have hδ_pos : 0 < δ := half_pos hε₀_pos
      have hcb_U : Metric.closedBall y_star δ ⊆ U :=
        (Metric.closedBall_subset_ball (half_lt_self hε₀_pos)).trans hball_U
      let v : ℝ → ℝ := fun t ↦ ψ (g t - c_star)
      have hv_lim : Tendsto v atTop (𝓝 0) := by
        have hnhds : 𝓝[Ici (0 : ℝ)] 0 ≤ 𝓝[Ico 0 η] 0 := nhdsWithin_le_iff.2 <| by
          rw [← Set.Ici_inter_Iio]
          exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hdes.eta_pos))
        have hψ0 : Tendsto ψ (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
          simpa only [hdes.map_zero] using
            (hdes.continuousOn 0 ⟨le_rfl, hdes.eta_pos⟩).tendsto.mono_left hnhds
        exact hψ0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [sub_self] using hg_lim.sub_const c_star)
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ sub_nonneg.2 (hc_le t ht)))
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
        ((hg_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right c_star hdes.eta_pos))).and
          (hv_lim.eventually (Iio_mem_nhds (half_pos hδ_pos)))))
      obtain ⟨t₀, ht₀_ge, ht₀_ball⟩ := Filter.frequently_atTop.1
        (mapClusterPt_iff_frequently.1 hy_star_omega (Metric.ball y_star (δ / 2))
          (Metric.ball_mem_nhds y_star (half_pos hδ_pos))) T₁
      have ht₀_nn : 0 ≤ t₀ := (hT₁ T₁ le_rfl).1.trans ht₀_ge
      have hkl_len : ∀ {a b : ℝ}, t₀ ≤ a → a ≤ b →
          (∀ s ∈ Icc t₀ b, y s ∈ Metric.closedBall y_star δ) → ‖y b - y a‖ ≤ v a - v b :=
        fun {a b} hta hab hcb ↦ by
        rcases eq_or_lt_of_le hab with rfl | hab_lt
        · simp
        let w : EuclideanSpace ℝ (Fin (stateDim n r)) := y b - y a
        by_cases hw : w = 0
        · have hba : g b - c_star ≤ g a - c_star := sub_le_sub_right
            (hg_anti (ht₀_nn.trans hta) (ht₀_nn.trans (hta.trans hab)) hab) c_star
          have haη : g a - c_star < η := sub_lt_iff_lt_add'.2 (hT₁ a (ht₀_ge.trans hta)).2.1
          rw [show ‖y b - y a‖ = 0 by simp [w, hw], sub_nonneg]
          exact hdes.strictMonoOn.monotoneOn
            ⟨sub_nonneg.2 (hc_le b (ht₀_nn.trans (hta.trans hab))), hba.trans_lt haη⟩
            ⟨sub_nonneg.2 (hc_le a (ht₀_nn.trans hta)), haη⟩ hba
        · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
          let hfun : ℝ → ℝ := fun s ↦ ⟪w, y s⟫_ℝ + ‖w‖ * v s
          have hsub0 : Icc a b ⊆ Ici (0 : ℝ) := fun _ hs ↦ ht₀_nn.trans (hta.trans hs.1)
          have hgap : ∀ s ∈ Icc a b, g s - c_star ∈ Ioo 0 η := fun s hs ↦
            ⟨sub_pos.2 (hgt s (hsub0 hs)), sub_lt_iff_lt_add'.2
              ((hg_anti (ht₀_nn.trans hta) (hsub0 hs) hs.1).trans_lt
                (hT₁ a (ht₀_ge.trans hta)).2.1)⟩
          have hcont : ContinuousOn hfun (Icc a b) :=
            ((innerSL ℝ w).continuous.comp_continuousOn (hy_cont.mono hsub0)).add
              (continuousOn_const.mul (hdes.continuousOn.comp
                ((hg_cont.mono hsub0).sub continuousOn_const)
                fun s hs ↦ Ioo_subset_Ico_self (hgap s hs)))
          have hderiv : ∀ s ∈ interior (Icc a b), HasDerivWithinAt hfun
              (⟪w, stateToE (flowField ρ σ (γ s))⟫_ℝ +
                ‖w‖ * (deriv ψ (g s - c_star) * -(‖stateToE (flowField ρ σ (γ s))‖ ^ 2)))
              (interior (Icc a b)) s := fun s hs ↦ by
            rw [interior_Icc] at hs
            have hs0 : (0 : ℝ) < s := lt_of_le_of_lt (ht₀_nn.trans hta) hs.1
            have hy_d := (hasDerivWithinAt_stateToE_along_flow
              (hγ_sol s hs0.le)).hasDerivAt (Ici_mem_nhds hs0)
            have hg_d : HasDerivAt g (-(‖stateToE (flowField ρ σ (γ s))‖ ^ 2)) s := by
              refine ((hasDerivWithinAt_channelObj_along_flow hr hρ hσ hγ hU₀ hs0.le).congr_deriv
                ?_).hasDerivAt (Ici_mem_nhds hs0)
              rw [← flowField_fst, ← flowField_snd, ← norm_sq_stateToE]
            have hv_d := (hdes.differentiableAt (hgap s (Ioo_subset_Icc_self hs))).hasDerivAt.comp
              s (hg_d.sub_const c_star)
            exact (((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s hy_d).add
              (hv_d.const_mul ‖w‖)).hasDerivWithinAt
          have hnonpos : ∀ s ∈ interior (Icc a b),
              ⟪w, stateToE (flowField ρ σ (γ s))⟫_ℝ + ‖w‖ * (deriv ψ (g s - c_star) *
                -(‖stateToE (flowField ρ σ (γ s))‖ ^ 2)) ≤ 0 := fun s hs ↦ by
            rw [interior_Icc] at hs
            have hs_ab := Ioo_subset_Icc_self hs; have hs0 := hsub0 hs_ab
            have hφ_eq : φ_E n r c ρ σ (y s) = (g s : EReal) := by
              rw [φ_E_eq_coe_of_mem_S_E (hy_S s hs0), f_E_stateToE]
            let ξ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (stateDim n r)))
              (stateToE (-flowField ρ σ (γ s)))
            have hkl_s := hkl (y s) (hcb_U (hcb s ⟨hta.trans hs_ab.1, hs_ab.2⟩))
              (by rw [hφ_eq]; exact EReal.coe_ne_bot _) (by rw [hφ_eq]; exact EReal.coe_ne_top _)
              (by rw [hφ_eq, EReal.toReal_coe]
                  exact ⟨sub_pos.1 (hgap s hs_ab).1, lt_add_of_sub_left_lt (hgap s hs_ab).2⟩)
              ξ (neg_flowField_mem_limitingSubdiff_phiE c hρ hσ (hγ_S s hs0))
            have hξ_norm : ‖ξ‖ = ‖stateToE (flowField ρ σ (γ s))‖ := by
              rw [LinearIsometryEquiv.norm_map, stateToE_neg, norm_neg]
            rw [hφ_eq, EReal.toReal_coe, hξ_norm] at hkl_s
            have h1 : ‖stateToE (flowField ρ σ (γ s))‖ ≤
                deriv ψ (g s - c_star) * ‖stateToE (flowField ρ σ (γ s))‖ ^ 2 := by
              nlinarith [norm_nonneg (stateToE (flowField ρ σ (γ s)))]
            nlinarith [real_inner_le_norm w (stateToE (flowField ρ σ (γ s))), norm_nonneg w]
          have hba := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont hderiv hnonpos
            ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
          have hsq : ‖w‖ * ‖w‖ ≤ ‖w‖ * (v a - v b) := by
            calc ‖w‖ * ‖w‖ = ⟪w, y b - y a⟫_ℝ := by rw [← sq, ← real_inner_self_eq_norm_sq]
              _ = ⟪w, y b⟫_ℝ - ⟪w, y a⟫_ℝ := inner_sub_right _ _ _
              _ ≤ ‖w‖ * (v a - v b) := by dsimp [hfun] at hba; linarith
          exact (mul_le_mul_iff_right₀ hw_pos).1 hsq
      have hstay_ball : ∀ t ∈ Ici t₀, y t ∈ Metric.ball y_star δ := fun t ht ↦ by
        by_contra hnot
        let E_exit : Set ℝ := {s ∈ Ici t₀ | δ ≤ ‖y s - y_star‖}
        have hE_closed : IsClosed E_exit :=
          ((hy_cont.mono (Set.Ici_subset_Ici.2 ht₀_nn)).sub
            continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
        let t_exit : ℝ := sInf E_exit
        have htex_mem : t_exit ∈ E_exit := hE_closed.csInf_mem
          ⟨t, ht, not_lt.1 (by simpa [Metric.mem_ball, dist_eq_norm] using hnot)⟩
          ⟨t₀, fun _ hs ↦ hs.1⟩
        have ht0_norm : ‖y t₀ - y_star‖ < δ / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using ht₀_ball
        have ht₀_lt : t₀ < t_exit := lt_of_le_of_ne htex_mem.1 fun heq ↦ by
          have := htex_mem.2; rw [← heq] at this; linarith
        have hlt_before : ∀ s ∈ Ico t₀ t_exit, ‖y s - y_star‖ < δ := fun s hs ↦ by
          by_contra! hge; exact (not_le_of_gt hs.2) (csInf_le ⟨t₀, fun _ hz ↦ hz.1⟩ ⟨hs.1, hge⟩)
        have hcb_exit : ∀ s ∈ Icc t₀ t_exit, y s ∈ Metric.closedBall y_star δ := fun s hs ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm]
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · have hc_s : ContinuousWithinAt (fun u ↦ ‖y u - y_star‖) (Ico t₀ t_exit) t_exit :=
              (((hy_cont t_exit (ht₀_nn.trans htex_mem.1)).sub continuousWithinAt_const).norm).mono
                fun u hu ↦ ht₀_nn.trans hu.1
            have hne : (𝓝[Ico t₀ t_exit] t_exit).NeBot := by
              rw [nhdsWithin_Ico_eq_nhdsLT ht₀_lt]; infer_instance
            exact le_of_tendsto hc_s
              (eventually_nhdsWithin_of_forall fun u hu ↦ (hlt_before u hu).le)
          · exact (hlt_before s ⟨hs.1, hlt⟩).le
        have hlen := hkl_len le_rfl ht₀_lt.le hcb_exit
        have hvex_nn : 0 ≤ v t_exit := hdes.nonneg
          ⟨sub_nonneg.2 (hc_le t_exit (ht₀_nn.trans htex_mem.1)),
           sub_lt_iff_lt_add'.2 (hT₁ t_exit (ht₀_ge.trans htex_mem.1)).2.1⟩
        have htri := norm_sub_le_norm_sub_add_norm_sub (y t_exit) (y t₀) y_star
        linarith [htex_mem.2, (hT₁ t₀ ht₀_ge).2.2]
      have hbound_y : ∀ a ≥ t₀, ‖y a - y_star‖ ≤ v a := fun a ha ↦ by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨b, hba, hb_ball⟩ := Filter.frequently_atTop.1
          (mapClusterPt_iff_frequently.1 hy_star_omega (Metric.ball y_star ε)
            (Metric.ball_mem_nhds y_star hε)) a
        have hlen := hkl_len ha hba fun s hs ↦ Metric.ball_subset_closedBall (hstay_ball s hs.1)
        have hvb_nn : 0 ≤ v b := hdes.nonneg ⟨sub_nonneg.2 (hc_le b (ht₀_nn.trans (ha.trans hba))),
          sub_lt_iff_lt_add'.2 (hT₁ b (ht₀_ge.trans (ha.trans hba))).2.1⟩
        have hdist_b : ‖y b - y_star‖ ≤ ε := (Metric.mem_ball.1 hb_ball).le
        have htri : ‖y a - y_star‖ ≤ ‖y b - y a‖ + ‖y b - y_star‖ := by
          rw [norm_sub_rev (y b) (y a)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith
      exact tendsto_iff_norm_sub_tendsto_zero.2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv_lim
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop t₀).mono hbound_y))
  have hγ_lim : Tendsto γ atTop (𝓝 γ_star) := by
    simpa only [Function.comp_def, y, y_star, eToState_stateToE] using
      (continuous_eToState.tendsto y_star).comp hy_lim
  exact ⟨isEquilibrium_of_tendsto_flow hγ hγ_lim,
    ODE.omegaLimitSet_eq_singleton_of_tendsto hγ_lim, hγ_lim⟩

/-- Every `stdSimplexSet r × U(n)^r`-feasible global projected gradient flow (`0 < r`,
Hermitian `ρ, σ`) converges as `t → ∞` to a feasible equilibrium `γ_star` with
`ODE.omegaLimitSet γ = {γ_star}`. -/
theorem tendsto_equilibrium_of_feasible_simplex {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hγ : IsDescentFlowSolution ρ σ (Ici 0) γ)
    (hp_feas : ∀ t ∈ Ici (0 : ℝ), (γ t).1 ∈ stdSimplexSet r)
    (hU₀ : ∀ k : Fin r, (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ γ_star : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ),
      γ_star.1 ∈ stdSimplexSet r ∧
      (∀ k : Fin r, γ_star.2 k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      IsEquilibrium ρ σ γ_star ∧
      ODE.omegaLimitSet γ = {γ_star} ∧
      Tendsto γ atTop (𝓝 γ_star) := by
  let K : Set ((Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) := stdSimplexSet r ×ˢ
    Set.univ.pi fun _ : Fin r ↦ (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))
  have hK_comp : IsCompact K := (isCompact_stdSimplexSet r).prod
    (isCompact_univ_pi fun _ ↦ TauCeti.Matrix.isCompact_unitaryGroup)
  have hγ_sub : ∀ t ∈ Ici (0 : ℝ), γ t ∈ K := fun t ht ↦
    ⟨hp_feas t ht, fun k _ ↦ isDescentFlowSolution_unitary_mem hγ (hU₀ k) t ht⟩
  have hcomp : IsCompact (closure (γ '' Ici 0)) := hK_comp.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_subset_iff.2 hγ_sub) hK_comp.isClosed)
  obtain ⟨γ_star, hγ_star⟩ := ODE.nonempty_omegaLimitSet_of_isCompact_closure hcomp
  have hγ_star_K : γ_star ∈ K :=
    hK_comp.isClosed.mem_of_mapClusterPt hγ_star ((eventually_ge_atTop (0 : ℝ)).mono hγ_sub)
  obtain ⟨heq, hω, hlim⟩ := tendsto_omegaLimitPoint_of_isDescentFlowSolution hr hρ hσ hγ hU₀ hγ_star
  exact ⟨γ_star, hγ_star_K.1, fun k ↦ hγ_star_K.2 k (Set.mem_univ k), heq, hω, hlim⟩

/-- End-to-end deterministic convergence of Algorithm 1: from any `p₀ ∈ stdSimplexSet r` and `U₀
∈ U(n)^r` (`0 < r`), Algorithm 1
terminates after `m ≤ r - 1` zero-weight drops at a feasible rank `r' ∈ [1, r]` whose flow `γ'`
converges to a feasible equilibrium `(p_star, U_star)` with objective value at most
`channelObj ρ σ p₀ U₀`. -/
theorem algorithm1_converges_to_equilibrium {n r : ℕ} (hr : 0 < r)
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {p₀ : Fin r → ℝ} (hp₀ : p₀ ∈ stdSimplexSet r)
    {U₀ : Fin r → Matrix (Fin n) (Fin n) ℂ}
    (hU₀ : ∀ k : Fin r, U₀ k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ (r' m : ℕ) (p' : Fin r' → ℝ) (U' : Fin r' → Matrix (Fin n) (Fin n) ℂ)
      (γ' : ℝ → (Fin r' → ℝ) × (Fin r' → Matrix (Fin n) (Fin n) ℂ))
      (p_star : Fin r' → ℝ) (U_star : Fin r' → Matrix (Fin n) (Fin n) ℂ),
      0 < r' ∧ r' + m = r ∧ m ≤ r - 1 ∧
      IsRestartReachable ρ σ p₀ U₀ p' U' m ∧
      γ' 0 = (p', U') ∧
      IsDescentFlowSolution ρ σ (Ici 0) γ' ∧
      p_star ∈ stdSimplexSet r' ∧
      (∀ k : Fin r', U_star k ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      IsEquilibrium ρ σ (p_star, U_star) ∧
      ODE.omegaLimitSet γ' = {(p_star, U_star)} ∧
      Tendsto γ' atTop (𝓝 (p_star, U_star)) ∧
      channelObj ρ σ p_star U_star ≤ channelObj ρ σ p₀ U₀ := by
  obtain ⟨r', m, p', U', γ', hr', hrank, hm, _, _, hreach, hobj_le, hγ'0, hγ'_sol, hγ'_inv⟩ :=
    algorithm1_terminates hr hρ hσ hp₀ hU₀
  obtain ⟨γ_star, hp_star, hU_star, heq, hω, hlim⟩ := tendsto_equilibrium_of_feasible_simplex hr'
    hρ hσ hγ'_sol (fun t ht ↦ (hγ'_inv t ht).1) fun k ↦ (hγ'_inv 0 le_rfl).2 k
  have hf_le : channelObj ρ σ γ_star.1 γ_star.2 ≤ channelObj ρ σ p' U' := by
    have hf_cont : Continuous (fun x : (Fin r' → ℝ) × (Fin r' → Matrix (Fin n) (Fin n) ℂ) ↦
        channelObj ρ σ x.1 x.2) :=
      continuous_iff_continuousAt.2 fun x ↦
        (hasFDerivAt_channelObj_of_isHermitian hρ hσ x.1 x.2).continuousAt
    exact le_of_tendsto ((hf_cont.tendsto γ_star).comp hlim)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        simpa [hγ'0] using (channelObj_antitone_along_flow hr' hρ hσ hγ'_sol
          (fun k ↦ (hγ'_inv 0 le_rfl).2 k)) (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) ht ht)
  exact ⟨r', m, p', U', γ', γ_star.1, γ_star.2, hr', hrank, hm, hreach, hγ'0, hγ'_sol,
    hp_star, hU_star, by simpa only [Prod.mk.eta] using heq, by simpa only [Prod.mk.eta] using hω,
    by simpa only [Prod.mk.eta] using hlim, hf_le.trans hobj_le⟩

end SemialgebraicKLConvergence

end Papers.arxiv_2506_21830
