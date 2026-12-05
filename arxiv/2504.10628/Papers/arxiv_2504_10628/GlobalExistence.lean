module

public import Papers.arxiv_2504_10628.GlobalWellPosedness

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Existence on $\mathbb{R} \times \mathbb{R}^+$

This module establishes global existence (`isGlobalSolution_globalSol`) in
$W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ for the nonlocal
reaction-diffusion initial-value problem of Efendiev–Vougalter
(`arXiv:2504.10628`) by concatenating local Theorem 1.3 solutions across time slabs
$[nT, (n+1)T]$.

## Main declarations

* `isGlobalSolution_globalSol` — global existence of `(globalSolVal, globalSolDx6, globalSolDt)`
  in $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Sections 1–2:
  * Corollary 1.4 (`main.tex:394-400`, `main.tex:1059-1067`): `isGlobalSolution_globalSol`.

## Formalization Notes

* Corollary 1.4 states that $w \in W^{1,(6,2)}(\mathbb{R} \times \mathbb{R}^+)$ without the
  $\mathrm{loc}$ subscript, whereas the slab iteration on $[nT, (n+1)T]$ establishes membership in
  $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ (`IsGlobalW162Loc`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Space-Time Weak Derivatives from Slice-Wise Fourier and Bochner FTC Identities -/

private lemma isWeakSpaceTimeDeriv6_of_slice_fourier {T' : ℝ} (_hT' : 0 ≤ T')
    (u u6 : Lp ℝ 2 (μStrip T'))
    (hae6 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T')),
      (⇑(fourier1DRealLp (stripSliceLp T' u6 t)) : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) * fourier1DRealLp (stripSliceLp T' u t) p) :
    ∀ φ : ℝ × ℝ → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ →
      tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T' →
      ∫ p : ℝ × ℝ, u p * iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T') =
        ∫ p : ℝ × ℝ, u6 p * φ p ∂(μStrip T') := by
  intro φ hφ hsupp _
  let d6φ : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1
  have hd6_cont : Continuous d6φ := by
    have hcd : ∀ (n : ℕ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ (↑(⊤ : ℕ∞)) g →
        ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun x : ℝ ↦ g (x, p.2)) p.1) := by
      intro n
      induction n with
      | zero => intro g hg; simpa [iteratedDeriv_zero] using hg
      | succ n ih =>
          intro g hg
          have hd : ContDiff ℝ (↑(⊤ : ℕ∞))
              (fun p : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ g (x, p.2)) p.1) := by
            have heq : (fun p : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ g (x, p.2)) p.1) =
                fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0) := by
              ext ⟨x, t⟩
              have hf := ((hg.differentiable (by simp)) (x, t)).hasFDerivAt
              have hg_line : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
                (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
              exact (hf.comp_hasDerivAt x hg_line).deriv
            rw [heq]
            exact (hg.fderiv_right (m := (↑(⊤ : ℕ∞))) (by simp)).clm_apply contDiff_const
          simpa [iteratedDeriv_succ'] using ih hd
    exact (hcd 6 hφ).continuous
  have hd6_supp : HasCompactSupport d6φ := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun ⟨x, t⟩ hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    have hzero : (fun y : ℝ ↦ φ (y, t)) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen ((tsupport φ)ᶜ) := (isClosed_tsupport (f := φ)).isOpen_compl
      have hnhds : (fun y : ℝ ↦ (y, t)) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 x :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hopen.mem_nhds hnot)
      filter_upwards [hnhds] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd0 : iteratedDeriv 6 (fun y : ℝ ↦ φ (y, t)) x = 0 := by
      rw [hzero.iteratedDeriv_eq]; simp
    exact hx hd0
  have hint_L : Integrable (fun p : ℝ × ℝ ↦ u p * d6φ p) (μStrip T') := by
    have hd6_mem : MemLp d6φ 2 (μStrip T') := by
      rw [memLp_two_iff_integrable_sq_norm hd6_cont.aestronglyMeasurable]
      exact ((continuous_pow 2).comp hd6_cont.norm).integrable_of_hasCompactSupport
        (hd6_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp))
    exact (Lp.memLp u).integrable_mul hd6_mem
  have hint_R : Integrable (fun p : ℝ × ℝ ↦ u6 p * φ p) (μStrip T') := by
    have hφ_mem : MemLp φ 2 (μStrip T') := by
      rw [memLp_two_iff_integrable_sq_norm hφ.continuous.aestronglyMeasurable]
      exact ((continuous_pow 2).comp hφ.continuous.norm).integrable_of_hasCompactSupport
        (hsupp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp))
    exact (Lp.memLp u6).integrable_mul hφ_mem
  change ∫ p : ℝ × ℝ, u p * d6φ p ∂((volume : Measure ℝ).prod
    ((volume : Measure ℝ).restrict (Set.Ioc 0 T'))) =
    ∫ p : ℝ × ℝ, u6 p * φ p ∂((volume : Measure ℝ).prod
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T')))
  rw [integral_prod_symm _ hint_L, integral_prod_symm _ hint_R]
  refine integral_congr_ae ?_
  filter_upwards [hae6, ae_coeFn_stripSliceLp T' u, ae_coeFn_stripSliceLp T' u6]
    with t ht6 htu htu6
  have h1 : (∫ x : ℝ, u (x, t) * d6φ (x, t)) =
      ∫ x : ℝ, (stripSliceLp T' u t) x * iteratedDeriv 6 (fun y : ℝ ↦ φ (y, t)) x := by
    refine integral_congr_ae ?_
    filter_upwards [htu] with x hx
    rw [hx]; rfl
  have h2 : (∫ x : ℝ, u6 (x, t) * φ (x, t)) =
      ∫ x : ℝ, (stripSliceLp T' u6 t) x * φ (x, t) := by
    refine integral_congr_ae ?_
    filter_upwards [htu6] with x hx
    rw [hx]; rfl
  rw [h1, h2]
  let ψ : ℝ → ℝ := fun x ↦ φ (x, t)
  have hψ_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image continuous_fst) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    exact ⟨(x, t), subset_tsupport φ hx, rfl⟩
  have hψ_int : Integrable ψ volume := hψ_smooth.continuous.integrable_of_hasCompactSupport hψ_supp
  have hψ_mem2 : MemLp ψ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hψ_smooth.continuous.aestronglyMeasurable]
    exact (((continuous_pow 2).comp hψ_smooth.continuous.norm).integrable_of_hasCompactSupport
      (hψ_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)))
  have hψ6_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv 6 ψ) := by
    have h1' : ∀ (n : ℕ) {g : ℝ → ℝ}, ContDiff ℝ (↑(⊤ : ℕ∞)) g →
        ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv n g) := by
      intro n
      induction n with
      | zero => intro g hg; simpa [iteratedDeriv_zero] using hg
      | succ n ih =>
          intro g hg
          simpa [iteratedDeriv_succ'] using ih (contDiff_infty_iff_deriv.mp hg).2
    exact h1' 6 hψ_smooth
  have hψ6_supp : HasCompactSupport (iteratedDeriv 6 ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    have hzero : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport (f := ψ)).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd0 : iteratedDeriv 6 ψ x = 0 := by rw [hzero.iteratedDeriv_eq]; simp
    exact hx hd0
  have hψ6_int : Integrable (iteratedDeriv 6 ψ) volume :=
    hψ6_smooth.continuous.integrable_of_hasCompactSupport hψ6_supp
  have hψ6_mem2 : MemLp (iteratedDeriv 6 ψ) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hψ6_smooth.continuous.aestronglyMeasurable]
    exact (((continuous_pow 2).comp hψ6_smooth.continuous.norm).integrable_of_hasCompactSupport
      (hψ6_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp)))
  have hiter : HasWeakIterDeriv1D 6 ψ (iteratedDeriv 6 ψ) :=
    ContDiff.hasWeakIterDeriv1D (hψ_smooth.of_le (by simp))
  rw [integral_mul_eq_re_integral_star_fourier1DRealLp _ hψ6_int hψ6_mem2,
    integral_mul_eq_re_integral_star_fourier1DRealLp _ hψ_int hψ_mem2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ht6] with p hp
  rw [hp, fourier1DReal_of_hasWeakIterDeriv1D hψ_int hψ6_int hiter p]
  have hpow : (Complex.I * (p : ℂ)) ^ 6 = ((-p ^ 6 : ℝ) : ℂ) := by
    calc (Complex.I * (p : ℂ)) ^ 6 = (Complex.I ^ 2) ^ 3 * (p : ℂ) ^ 6 := by ring
      _ = (-1 : ℂ) ^ 3 * (p : ℂ) ^ 6 := by rw [Complex.I_sq]
      _ = ((-p ^ 6 : ℝ) : ℂ) := by push_cast; ring
  rw [hpow, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma isWeakSpaceTimeDerivTime_of_slice_ftc {T' : ℝ} (hT' : 0 ≤ T')
    (u₀_val : Lp ℝ 2 (volume : Measure ℝ))
    (u ut : Lp ℝ 2 (μStrip T'))
    (hut_int : IntervalIntegrable (stripSliceLp T' ut) volume 0 T')
    (hftc : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T')),
      stripSliceLp T' u t = u₀_val + ∫ s in (0 : ℝ)..t, stripSliceLp T' ut s) :
    ∀ φ : ℝ × ℝ → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ →
      tsupport φ ⊆ Set.univ ×ˢ Set.Ioo 0 T' →
      ∫ p : ℝ × ℝ, u p * deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 ∂(μStrip T') =
        -∫ p : ℝ × ℝ, ut p * φ p ∂(μStrip T') := by
  intro φ hφ hsupp htsupp
  let dφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun t : ℝ ↦ φ (p.1, t)) p.2
  have hdφ_cont : Continuous dφ := by
    have heq : dφ = fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1) := by
      ext ⟨x, t⟩
      have hf := ((hφ.differentiable (by simp)) (x, t)).hasFDerivAt
      have hg_line : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact (hf.comp_hasDerivAt t hg_line).deriv
    rw [heq]
    exact ((hφ.fderiv_right (m := (↑(⊤ : ℕ∞))) (by simp)).clm_apply contDiff_const).continuous
  have hdφ_supp : HasCompactSupport dφ := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun ⟨x, t⟩ hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    have hzero : (fun s : ℝ ↦ φ (x, s)) =ᶠ[𝓝 t] 0 := by
      have hopen : IsOpen ((tsupport φ)ᶜ) := (isClosed_tsupport (f := φ)).isOpen_compl
      have hnhds : (fun s : ℝ ↦ (x, s)) ⁻¹' (tsupport φ)ᶜ ∈ 𝓝 t :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hopen.mem_nhds hnot)
      filter_upwards [hnhds] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have hd0 : deriv (fun s : ℝ ↦ φ (x, s)) t = 0 := by rw [hzero.deriv_eq]; simp
    exact hx hd0
  have hint_L : Integrable (fun p : ℝ × ℝ ↦ u p * dφ p) (μStrip T') := by
    have hdφ_mem : MemLp dφ 2 (μStrip T') := by
      rw [memLp_two_iff_integrable_sq_norm hdφ_cont.aestronglyMeasurable]
      exact ((continuous_pow 2).comp hdφ_cont.norm).integrable_of_hasCompactSupport
        (hdφ_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp))
    exact (Lp.memLp u).integrable_mul hdφ_mem
  have hint_R : Integrable (fun p : ℝ × ℝ ↦ ut p * φ p) (μStrip T') := by
    have hφ_mem : MemLp φ 2 (μStrip T') := by
      rw [memLp_two_iff_integrable_sq_norm hφ.continuous.aestronglyMeasurable]
      exact ((continuous_pow 2).comp hφ.continuous.norm).integrable_of_hasCompactSupport
        (hsupp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp))
    exact (Lp.memLp ut).integrable_mul hφ_mem
  let μ_T : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T')
  have hfin_T : IsFiniteMeasure μ_T := ⟨by simp [μ_T]⟩
  have hL_slice : (∫ p : ℝ × ℝ, u p * dφ p ∂(μStrip T')) =
      ∫ t in (0 : ℝ)..T', ∫ x : ℝ, (stripSliceLp T' u t) x * dφ (x, t) := by
    change ∫ p : ℝ × ℝ, u p * dφ p ∂((volume : Measure ℝ).prod μ_T) = _
    rw [integral_prod_symm _ hint_L, intervalIntegral.integral_of_le hT']
    refine integral_congr_ae ?_
    filter_upwards [ae_coeFn_stripSliceLp T' u] with t ht
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    rw [hx]; rfl
  have hR_slice : (∫ p : ℝ × ℝ, ut p * φ p ∂(μStrip T')) =
      ∫ t in (0 : ℝ)..T', ∫ x : ℝ, (stripSliceLp T' ut t) x * φ (x, t) := by
    change ∫ p : ℝ × ℝ, ut p * φ p ∂((volume : Measure ℝ).prod μ_T) = _
    rw [integral_prod_symm _ hint_R, intervalIntegral.integral_of_le hT']
    refine integral_congr_ae ?_
    filter_upwards [ae_coeFn_stripSliceLp T' ut] with t ht
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    rw [hx]; rfl
  rw [hL_slice, hR_slice]
  let u_t : ℝ → Lp ℝ 2 (volume : Measure ℝ) := stripSliceLp T' ut
  let Ψ : Lp (Lp ℝ 2 (volume : Measure ℝ)) 2 μ_T :=
    (memLp_testSliceLp T' hdφ_cont hdφ_supp).toLp (testSliceLp hdφ_cont hdφ_supp)
  have hΨ_ae : Ψ =ᵐ[μ_T] testSliceLp hdφ_cont hdφ_supp :=
    (memLp_testSliceLp T' hdφ_cont hdφ_supp).coeFn_toLp
  have hpair_test : ∀ (t : ℝ) (g : Lp ℝ 2 (volume : Measure ℝ)),
      (∫ x : ℝ, g x * dφ (x, t)) = ⟪testSliceLp hdφ_cont hdφ_supp t, g⟫_ℝ := by
    intro t g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_slice_fst hdφ_cont hdφ_supp t).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  let T_tri : Set (ℝ × ℝ) := { q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T' }
  have hT_tri : MeasurableSet T_tri :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  let K2 : ℝ × ℝ → ℝ := fun q ↦ T_tri.indicator (fun p : ℝ × ℝ ↦ ⟪Ψ p.1, u_t p.2⟫_ℝ) q
  have hK2_int : Integrable K2 (μ_T.prod μ_T) := by
    have hasm_K2 : AEStronglyMeasurable K2 (μ_T.prod μ_T) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ⟪Ψ p.1, u_t p.2⟫_ℝ) (μ_T.prod μ_T) :=
        continuous_inner.comp_aestronglyMeasurable
          (((Lp.aestronglyMeasurable Ψ).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).prodMk
            ((aestronglyMeasurable_stripSliceLp T' ut).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd))
      exact h1.indicator hT_tri
    have hut_mem : MemLp u_t 2 μ_T := by
      rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_stripSliceLp T' ut)]
      refine ((Lp.memLp ut).integrable_sq.integral_prod_right).congr ?_
      filter_upwards [ae_coeFn_stripSliceLp T' ut] with t ht
      rw [← Lp.integral_norm_sq_eq_norm_sq (stripSliceLp T' ut t)]
      refine integral_congr_ae ?_
      filter_upwards [ht] with x hx
      rw [hx, stripSlice_def, Real.norm_eq_abs, sq_abs]
    have hdom_K2 : Integrable (fun q : ℝ × ℝ ↦ ‖Ψ q.1‖ * ‖u_t q.2‖) (μ_T.prod μ_T) :=
      ((Lp.memLp Ψ).norm.integrable one_le_two).mul_prod (hut_mem.norm.integrable one_le_two)
    refine hdom_K2.mono' hasm_K2 (.of_forall fun ⟨t, s⟩ ↦ ?_)
    dsimp only [K2]
    by_cases hq : (t, s) ∈ T_tri
    · simp only [hq, Set.indicator_of_mem]
      exact norm_inner_le_norm (Ψ t) (u_t s)
    · simp only [hq, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
      positivity
  obtain ⟨R, hR_pos, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport dφ ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    obtain ⟨B, hB⟩ := hdφ_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨max B 1, by positivity, fun p hp ↦ ?_⟩
    have hpB := hB hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hpB
    exact ⟨abs_le.mp ((le_max_left _ _).trans (hpB.trans (le_max_left _ _))),
      abs_le.mp ((le_max_right _ _).trans (hpB.trans (le_max_left _ _)))⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ q : ℝ × ℝ, ‖dφ q‖ ≤ M := by
    have hne_box : (Set.Icc (-R) R ×ˢ Set.Icc (-R) R).Nonempty :=
      ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    obtain ⟨q₀, _, hq₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      hne_box hdφ_cont.norm.continuousOn
    refine ⟨max ‖dφ q₀‖ 0, fun q ↦ ?_⟩
    by_cases hq : q ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    · exact (hq₀ hq).trans (le_max_left _ _)
    · have h0 : dφ q = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hq (hR hm)
      simp [h0]
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ ∫ x : ℝ, u₀_val x * dφ (x, t)) volume 0 T' := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT']
    have hcont : Continuous (fun t : ℝ ↦ ∫ x : ℝ, u₀_val x * dφ (x, t)) := by
      refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
      refine continuousAt_of_dominated (bound := fun x : ℝ ↦
          ‖u₀_val x‖ * (Set.Icc (-R) R).indicator (fun _ ↦ M) x)
        (.of_forall fun t ↦ ((Lp.aestronglyMeasurable u₀_val).mul
          (hdφ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable))
        (.of_forall fun t ↦ .of_forall fun x ↦ ?_) ?_ (.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul]
        by_cases hx : x ∈ Set.Icc (-R) R
        · simp only [hx, Set.indicator_of_mem]
          exact mul_le_mul_of_nonneg_left (hM (x, t)) (abs_nonneg _)
        · have h0 : dφ (x, t) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hR hm).1
          simp [hx, h0]
      · have hmem_ind : MemLp ((Set.Icc (-R) R).indicator (fun _ ↦ M)) 2 volume := by
          rw [memLp_two_iff_integrable_sq_norm
            (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable]
          have heq_sq : (fun x : ℝ ↦ ‖(Set.Icc (-R) R).indicator (fun _ ↦ M) x‖ ^ 2) =
              (Set.Icc (-R) R).indicator (fun _ ↦ M ^ 2) := by
            ext x; by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx]
          rw [heq_sq]
          exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
            measurableSet_Icc
        exact (Lp.memLp u₀_val).norm.integrable_mul hmem_ind
      · exact Continuous.continuousAt (by fun_prop)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hK2_slice : ∀ᵐ t ∂μ_T,
      (∫ s in (0 : ℝ)..t, ∫ x : ℝ, (u_t s) x * dφ (x, t)) = ∫ s : ℝ, K2 (t, s) ∂μ_T := by
    have hΨ_ae' : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T')),
        Ψ t = testSliceLp hdφ_cont hdφ_supp t := hΨ_ae
    rw [ae_restrict_iff' measurableSet_Ioc] at hΨ_ae' ⊢
    filter_upwards [hΨ_ae'] with t htΨ ht_mem
    have h1 : (∫ s : ℝ, K2 (t, s) ∂μ_T) =
        ∫ s in (0 : ℝ)..T', T_tri.indicator (fun p : ℝ × ℝ ↦ ⟪Ψ p.1, u_t p.2⟫_ℝ) (t, s) := by
      rw [intervalIntegral.integral_of_le hT']
    rw [h1, intervalIntegral.integral_of_le ht_mem.1.le, intervalIntegral.integral_of_le hT']
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hst_ne
    by_cases ht_tri : (t, s) ∈ T_tri
    · have hs_T' : s ∈ Set.Ioc 0 T' := ⟨ht_tri.1, ht_tri.2.1.le.trans ht_tri.2.2⟩
      have hmem_s : s ∈ Set.Ioc 0 t := ⟨ht_tri.1, ht_tri.2.1.le⟩
      simp only [hs_T', hmem_s, ht_tri, Set.indicator_of_mem, htΨ ht_mem, hpair_test]
    · have h_rhs0 : (Set.Ioc 0 T').indicator
          (fun x ↦ T_tri.indicator (fun p ↦ ⟪Ψ p.1, u_t p.2⟫_ℝ) (t, x)) s = 0 := by
        by_cases hsT : s ∈ Set.Ioc 0 T'
        · rw [Set.indicator_of_mem hsT]; exact Set.indicator_of_notMem ht_tri _
        · exact Set.indicator_of_notMem hsT _
      have hnot_s : s ∉ Set.Ioc 0 t := fun h ↦
        hst_ne (le_antisymm h.2 (not_lt.mp fun hlt ↦ ht_tri ⟨h.1, hlt, ht_mem.2⟩))
      rw [Set.indicator_of_notMem hnot_s, h_rhs0]
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (u_t s) x * dφ (x, t)) volume 0 T' := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT']
    exact hK2_int.integral_prod_left.congr (EventuallyEq.symm hK2_slice)
  have hsplit : (∫ t in (0 : ℝ)..T', ∫ x : ℝ, (stripSliceLp T' u t) x * dφ (x, t)) =
      (∫ t in (0 : ℝ)..T', ∫ x : ℝ, u₀_val x * dφ (x, t)) +
        ∫ t in (0 : ℝ)..T', ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (u_t s) x * dφ (x, t) := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hT']
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hftc] with t ht_eq ht
    rw [hpair_test, ht_eq ht, inner_add_right, ← hpair_test t u₀_val]
    congr 1
    let L_ψ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] ℝ :=
      innerSL ℝ (testSliceLp hdφ_cont hdφ_supp t)
    have hsub_0t : Set.uIcc 0 t ⊆ Set.uIcc 0 T' := by
      rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le hT']
      exact Set.Icc_subset_Icc_right ht.2
    change L_ψ (∫ s in (0 : ℝ)..t, u_t s) = _
    rw [← L_ψ.intervalIntegral_comp_comm (hut_int.mono_set hsub_0t)]
    refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
    exact (hpair_test t (u_t s)).symm
  have hterm1 : (∫ t in (0 : ℝ)..T', ∫ x : ℝ, u₀_val x * dφ (x, t)) = 0 := by
    have hprod_u0 : Integrable (fun p : ℝ × ℝ ↦ u₀_val p.1 * dφ p) (μStrip T') := by
      have hdφ_mem : MemLp dφ 2 (μStrip T') := by
        rw [memLp_two_iff_integrable_sq_norm hdφ_cont.aestronglyMeasurable]
        exact ((continuous_pow 2).comp hdφ_cont.norm).integrable_of_hasCompactSupport
          (hdφ_supp.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp))
      have hu0_mem : MemLp (fun p : ℝ × ℝ ↦ u₀_val p.1) 2 (μStrip T') := by
        change MemLp (u₀_val ∘ Prod.fst) 2
          ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc 0 T')))
        rw [memLp_two_iff_integrable_sq_norm
          ((Lp.aestronglyMeasurable u₀_val).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)]
        exact ((Lp.memLp u₀_val).integrable_sq.mul_prod (integrable_const (1 : ℝ))).congr
          (.of_forall fun p ↦ by simp)
      exact hu0_mem.integrable_mul hdφ_mem
    rw [intervalIntegral.integral_of_le hT', ← integral_prod_symm _ hprod_u0,
      integral_prod _ hprod_u0]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hT']
    have hftc_x := intervalIntegral.integral_deriv_eq_sub
      (a := (0 : ℝ)) (b := T') (f := fun t : ℝ ↦ φ (x, t))
      (fun t _ ↦ ((hφ.differentiable (by simp)).comp
        ((differentiable_const x).prodMk differentiable_id)) t)
      ((hdφ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T')
    have hφ0 : φ (x, 0) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      not_lt.mpr le_rfl (htsupp hm).2.1
    have hφT : φ (x, T') = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      not_lt.mpr le_rfl (htsupp hm).2.2
    rw [hftc_x, hφT, hφ0, sub_self, mul_zero]; rfl
  have hterm2 : (∫ t in (0 : ℝ)..T', ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (u_t s) x * dφ (x, t)) =
      -∫ t in (0 : ℝ)..T', ∫ x : ℝ, (u_t t) x * φ (x, t) := by
    have hK2_lhs : (∫ t in (0 : ℝ)..T', ∫ s in (0 : ℝ)..t, ∫ x : ℝ, (u_t s) x * dφ (x, t)) =
        ∫ q : ℝ × ℝ, K2 q ∂(μ_T.prod μ_T) := by
      rw [integral_prod _ hK2_int, intervalIntegral.integral_of_le hT']
      exact setIntegral_congr_ae measurableSet_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mp hK2_slice)
    rw [hK2_lhs, integral_prod_symm _ hK2_int, intervalIntegral.integral_of_le hT', ← integral_neg]
    have hΨ_ae' : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T')),
        Ψ t = testSliceLp hdφ_cont hdφ_supp t := hΨ_ae
    rw [ae_restrict_iff' measurableSet_Ioc] at hΨ_ae'
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards with s hs
    have h1 : (∫ t : ℝ, K2 (t, s) ∂μ_T) =
        ∫ t in (0 : ℝ)..T', T_tri.indicator (fun p : ℝ × ℝ ↦ ⟪Ψ p.1, u_t p.2⟫_ℝ) (t, s) := by
      rw [intervalIntegral.integral_of_le hT']
    rw [h1, intervalIntegral.integral_of_le hT', ← integral_indicator measurableSet_Ioc]
    have heq_ind : (Set.Ioc 0 T').indicator
        (fun t : ℝ ↦ T_tri.indicator (fun p : ℝ × ℝ ↦ ⟪Ψ p.1, u_t p.2⟫_ℝ) (t, s)) =ᵐ[volume]
        (Set.Ioc s T').indicator (fun t : ℝ ↦ ∫ x : ℝ, (u_t s) x * dφ (x, t)) := by
      filter_upwards [hΨ_ae'] with t htΨ_t
      by_cases ht_tri : (t, s) ∈ T_tri
      · have ht0 : t ∈ Set.Ioc 0 T' := ⟨hs.1.trans ht_tri.2.1, ht_tri.2.2⟩
        have hts : t ∈ Set.Ioc s T' := ⟨ht_tri.2.1, ht_tri.2.2⟩
        simp only [ht0, hts, ht_tri, Set.indicator_of_mem]
        have hΨt : Ψ t = testSliceLp hdφ_cont hdφ_supp t := htΨ_t ht0
        rw [hΨt, hpair_test]
      · have hnot_s' : t ∉ Set.Ioc s T' := fun h ↦ ht_tri ⟨hs.1, h.1, h.2⟩
        simp [ht_tri, hnot_s']
    rw [integral_congr_ae heq_ind, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hs.2]
    have hprod_s : Integrable (fun q : ℝ × ℝ ↦ (u_t s) q.2 * dφ (q.2, q.1))
        (((volume : Measure ℝ).restrict (Set.Ioc s T')).prod volume) := by
      have hdφ_mem : MemLp (fun q : ℝ × ℝ ↦ dφ (q.2, q.1)) 2
          (((volume : Measure ℝ).restrict (Set.Ioc s T')).prod volume) := by
        have hc : Continuous (fun q : ℝ × ℝ ↦ dφ (q.2, q.1)) :=
          hdφ_cont.comp (continuous_snd.prodMk continuous_fst)
        have hs' : HasCompactSupport (fun q : ℝ × ℝ ↦ dφ (q.2, q.1)) :=
          hdφ_supp.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
        rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
        exact ((continuous_pow 2).comp hc.norm).integrable_of_hasCompactSupport
          (hs'.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp))
      have hut_mem' : MemLp (fun q : ℝ × ℝ ↦ (u_t s) q.2) 2
          (((volume : Measure ℝ).restrict (Set.Ioc s T')).prod volume) := by
        change MemLp ((u_t s) ∘ Prod.snd) 2
          (((volume : Measure ℝ).restrict (Set.Ioc s T')).prod volume)
        rw [memLp_two_iff_integrable_sq_norm
          ((Lp.aestronglyMeasurable (u_t s)).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)]
        exact ((integrable_const (1 : ℝ)).mul_prod (Lp.memLp (u_t s)).integrable_sq).congr
          (.of_forall fun q ↦ by simp)
      exact hut_mem'.integrable_mul hdφ_mem
    rw [intervalIntegral.integral_of_le hs.2,
      ← integral_prod (fun q : ℝ × ℝ ↦ (u_t s) q.2 * dφ (q.2, q.1)) hprod_s,
      integral_prod_symm _ hprod_s, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hs.2]
    have hftc_x := intervalIntegral.integral_deriv_eq_sub
      (a := s) (b := T') (f := fun t : ℝ ↦ φ (x, t))
      (fun t _ ↦ ((hφ.differentiable (by simp)).comp
        ((differentiable_const x).prodMk differentiable_id)) t)
      ((hdφ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable s T')
    have hφT : φ (x, T') = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      not_lt.mpr le_rfl (htsupp hm).2.2
    rw [hftc_x, hφT, zero_sub]
    ring
  rw [hsplit, hterm1, zero_add, hterm2]

/-! ### 2. Global Existence (`isGlobalSolution_globalSol`) -/

/-- **Global existence on $\mathbb{R} \times \mathbb{R}^+$**: under the hypotheses of Theorem 1.3,
`(globalSolVal, globalSolDx6, globalSolDt)` is a global solution in
$W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$. -/
theorem isGlobalSolution_globalSol {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) :
    IsGlobalSolution (a := a) b G hG.integrable hF u₀
      (globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr)
      (globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr)
      (globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr) := by
  have hmem_all : ∀ (T' : ℝ) (hT' : 0 < T'),
      MemLp (globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr) 2 (μStrip T') ∧
      MemLp (globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr) 2 (μStrip T') ∧
      MemLp (globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr) 2 (μStrip T') := by
    intro T' hT'
    let N : ℕ := Int.toNat (Int.ceil (T' / T))
    have hN_ge : T' ≤ ((N + 1 : ℕ) : ℝ) * T := by
      have hdiv : T' / T ≤ (N : ℝ) := by
        dsimp only [N]
        by_cases h0 : 0 ≤ Int.ceil (T' / T)
        · exact (Int.le_ceil (T' / T)).trans (by exact_mod_cast (Int.toNat_of_nonneg h0).ge)
        · push Not at h0
          have : (Int.ceil (T' / T) : ℝ) ≤ 0 := by exact_mod_cast h0.le
          exact (Int.le_ceil (T' / T)).trans (this.trans (Nat.cast_nonneg _))
      have h1 : T' ≤ (N : ℝ) * T := (div_le_iff₀ hT).mp hdiv
      push_cast; nlinarith
    have hcover : ∀ p : ℝ × ℝ, p ∈ Set.univ ×ˢ Set.Ioc 0 T' →
        ∃ k ∈ Finset.range (N + 1), p.2 ∈ Set.Ioc ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
      intro ⟨x, t⟩ ⟨_, ht⟩
      refine ⟨slabIndex T t, Finset.mem_range.mpr ?_, slabIndex_mem_Ioc hT ht.1⟩
      have hlt : (slabIndex T t : ℝ) * T < ((N + 1 : ℕ) : ℝ) * T :=
        (slabIndex_mem_Ioc hT ht.1).1.trans_le (ht.2.trans hN_ge)
      have hlt' : (slabIndex T t : ℝ) < (N + 1 : ℕ) :=
        (mul_lt_mul_iff_of_pos_right hT).mp hlt
      exact_mod_cast hlt'
    have hcongr_val : (fun p : ℝ × ℝ ↦
        ∑ k ∈ Finset.range (N + 1),
          slabShift T k (W162.val (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)) p)
        =ᵐ[μStrip T'] globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr := by
      have hμ : μStrip T' = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.univ ×ˢ Set.Ioc 0 T') := by
        rw [μStrip_def, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hμ]
      refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc) fun p hp ↦ ?_
      obtain ⟨k₀, hk₀_mem, hk₀_ioc⟩ := hcover p hp
      dsimp only
      rw [Finset.sum_eq_single k₀]
      · rw [slabShift_def, globalSolVal_def]
        have hp2 : 0 < p.2 := hp.2.1
        have hidx : slabIndex T p.2 = k₀ := slabIndex_eq_of_mem_Ioc hT hk₀_ioc.1 hk₀_ioc.2
        simp only [hk₀_ioc, hp2, ite_true, hidx]
      · intro k _ hne
        rw [slabShift_def, ite_eq_right_iff]
        intro hk_ioc
        have h1 := slabIndex_eq_of_mem_Ioc hT hk_ioc.1 hk_ioc.2
        have h2 := slabIndex_eq_of_mem_Ioc hT hk₀_ioc.1 hk₀_ioc.2
        exact absurd (h1.symm.trans h2) hne
      · intro hnot; exact absurd hk₀_mem hnot
    have hcongr_dx6 : (fun p : ℝ × ℝ ↦
        ∑ k ∈ Finset.range (N + 1),
          slabShift T k (W162.dx6 (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)) p)
        =ᵐ[μStrip T'] globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr := by
      have hμ : μStrip T' = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.univ ×ˢ Set.Ioc 0 T') := by
        rw [μStrip_def, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hμ]
      refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc) fun p hp ↦ ?_
      obtain ⟨k₀, hk₀_mem, hk₀_ioc⟩ := hcover p hp
      dsimp only
      rw [Finset.sum_eq_single k₀]
      · rw [slabShift_def, globalSolDx6_def]
        have hp2 : 0 < p.2 := hp.2.1
        have hidx : slabIndex T p.2 = k₀ := slabIndex_eq_of_mem_Ioc hT hk₀_ioc.1 hk₀_ioc.2
        simp only [hk₀_ioc, hp2, ite_true, hidx]
      · intro k _ hne
        rw [slabShift_def, ite_eq_right_iff]
        intro hk_ioc
        exact absurd ((slabIndex_eq_of_mem_Ioc hT hk_ioc.1 hk_ioc.2).symm.trans
          (slabIndex_eq_of_mem_Ioc hT hk₀_ioc.1 hk₀_ioc.2)) hne
      · intro hnot; exact absurd hk₀_mem hnot
    have hcongr_dt : (fun p : ℝ × ℝ ↦
        ∑ k ∈ Finset.range (N + 1),
          slabShift T k (W162.dt (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k)) p)
        =ᵐ[μStrip T'] globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr := by
      have hμ : μStrip T' = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.univ ×ˢ Set.Ioc 0 T') := by
        rw [μStrip_def, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hμ]
      refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc) fun p hp ↦ ?_
      obtain ⟨k₀, hk₀_mem, hk₀_ioc⟩ := hcover p hp
      dsimp only
      rw [Finset.sum_eq_single k₀]
      · rw [slabShift_def, globalSolDt_def]
        have hp2 : 0 < p.2 := hp.2.1
        have hidx : slabIndex T p.2 = k₀ := slabIndex_eq_of_mem_Ioc hT hk₀_ioc.1 hk₀_ioc.2
        simp only [hk₀_ioc, hp2, ite_true, hidx]
      · intro k _ hne
        rw [slabShift_def, ite_eq_right_iff]
        intro hk_ioc
        exact absurd ((slabIndex_eq_of_mem_Ioc hT hk_ioc.1 hk_ioc.2).symm.trans
          (slabIndex_eq_of_mem_Ioc hT hk₀_ioc.1 hk₀_ioc.2)) hne
      · intro hnot; exact absurd hk₀_mem hnot
    have hfin_memLp : ∀ (s : Finset ℕ) (f : ℕ → ℝ × ℝ → ℝ),
        (∀ k ∈ s, MemLp (f k) 2 (μStrip T')) →
        MemLp (fun p : ℝ × ℝ ↦ ∑ k ∈ s, f k p) 2 (μStrip T') := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha_not ih =>
          have hsum : (fun p : ℝ × ℝ ↦ ∑ k ∈ insert a s', f k p) =
              f a + fun p : ℝ × ℝ ↦ ∑ k ∈ s', f k p := by
            ext p; simp [Finset.sum_insert ha_not]
          rw [hsum]
          exact (hf a (Finset.mem_insert_self a s')).add
            (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    exact ⟨(hfin_memLp _ _ fun k _ ↦ memLp_slabShift T T' k _).ae_eq hcongr_val,
      (hfin_memLp _ _ fun k _ ↦ memLp_slabShift T T' k _).ae_eq hcongr_dx6,
      (hfin_memLp _ _ fun k _ ↦ memLp_slabShift T T' k _).ae_eq hcongr_dt⟩
  have hstep : ∀ (T' : ℝ) (hT' : 0 < T'),
      ∃ (hu : MemLp (globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr) 2 (μStrip T'))
        (hu6 : MemLp (globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr) 2 (μStrip T'))
        (hut : MemLp (globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr) 2 (μStrip T'))
        (hw : IsWeakSpaceTimeDeriv6AndTime T' (hu.toLp _) (hu6.toLp _) (hut.toLp _)),
        IsSolutionOnStrip (a := a) b G hG.integrable hF u₀
          (W162.mk' (hu.toLp _) (hu6.toLp _) (hut.toLp _) hw) := by
    intro T' hT'
    obtain ⟨hu, hu6, hut⟩ := hmem_all T' hT'
    let u_Lp := hu.toLp (globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr)
    let u6_Lp := hu6.toLp (globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr)
    let ut_Lp := hut.toLp (globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr)
    let μ_T' : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T')
    have hfin_T' : IsFiniteMeasure μ_T' := ⟨by simp [μ_T']⟩
    let N : ℕ := Int.toNat (Int.ceil (T' / T))
    have hslab_ae : ∀ k : ℕ,
        ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc ((k : ℝ) * T) (((k : ℝ) + 1) * T))),
          ((∀ᵐ x : ℝ, (W162.val (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k))
            (x, t - (k : ℝ) * T) = globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t x) ∧
          (∀ᵐ x : ℝ, (W162.dx6 (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k))
            (x, t - (k : ℝ) * T) = globalU6Slice ha hT b hG hG6 hG6_int hF u₀ h_contr t x) ∧
          (∀ᵐ x : ℝ, (W162.dt (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k))
            (x, t - (k : ℝ) * T) = globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t x)) ∧
          (globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t =
            globalU6Slice ha hT b hG hG6 hG6_int hF u₀ h_contr t +
              b • invFourierRealSlice
                (freqFirstOfPair
                  (fourier1DRealLp (globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t))
                  (fourier1DRealLp (globalU6Slice ha hT b hG hG6 hG6_int hF u₀ h_contr t))) +
              a • globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t +
              realConvLp hG.integrable
                (nemytskiiSliceLp hF
                  (Lp.memLp (globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t)))) := by
      intro k
      let w_k := slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k
      let u_k := slabState ha hT b hG hG6 hG6_int hF u₀ h_contr k
      have hfix := localStripSol_fixedPoint ha hT b hG hG6 hG6_int hF u_k h_contr
      have hsol_k := (duhamelOp_fixedPoint_iff_isSolutionOnStrip (a := a) ha hT.le b G G6
        hG.integrable hG6 hG6_int hF u_k w_k).mp hfix
      rw [isSolutionOnStrip_iff] at hsol_k
      have hval_k : W162.val w_k = duhamelU ha b G hG.integrable hF u_k w_k :=
        congrArg W162.val hfix.symm
      have hdx6_k : W162.dx6 w_k = duhamelU6 ha b G G6 hG.integrable hG6 hG6_int hF u_k w_k :=
        congrArg W162.dx6 hfix.symm
      have hdt_k : W162.dt w_k = duhamelUt ha b G G6 hG.integrable hG6 hG6_int hF u_k w_k :=
        congrArg W162.dt hfix.symm
      have hs1 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
          stripSliceLp T (W162.val w_k) t =
            duhamelUSlice a b ha G hG.integrable hF T u_k w_k t := by
        rw [hval_k]
        exact stripSliceLp_liftSliceLp_ae _ (memLp_duhamelUSlice ha b G hG.integrable hF u_k w_k)
      have hs2 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
          stripSliceLp T (W162.dx6 w_k) t =
            duhamelU6Slice a b ha G G6 hG.integrable hG6 hG6_int hF T u_k w_k t := by
        rw [hdx6_k]
        exact stripSliceLp_liftSliceLp_ae _
          (memLp_duhamelU6Slice ha b G G6 hG.integrable hG6 hG6_int hF u_k w_k)
      have hs3 : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
          stripSliceLp T (W162.dt w_k) t =
            duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T u_k w_k t := by
        rw [hdt_k]
        exact stripSliceLp_liftSliceLp_ae _
          (memLp_duhamelUtSlice ha b G G6 hG.integrable hG6 hG6_int hF u_k w_k)
      have hcomb : ∀ᵐ τ ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
          ((∀ᵐ x : ℝ, (W162.val w_k) (x, τ) =
            duhamelUSlice a b ha G hG.integrable hF T u_k w_k τ x) ∧
          (∀ᵐ x : ℝ, (W162.dx6 w_k) (x, τ) =
            duhamelU6Slice a b ha G G6 hG.integrable hG6 hG6_int hF T u_k w_k τ x) ∧
          (∀ᵐ x : ℝ, (W162.dt w_k) (x, τ) =
            duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T u_k w_k τ x)) ∧
          (duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T u_k w_k τ =
            duhamelU6Slice a b ha G G6 hG.integrable hG6 hG6_int hF T u_k w_k τ +
              b • invFourierRealSlice
                (freqFirstOfPair
                  (fourier1DRealLp (duhamelUSlice a b ha G hG.integrable hF T u_k w_k τ))
                  (fourier1DRealLp
                    (duhamelU6Slice a b ha G G6 hG.integrable hG6 hG6_int hF T u_k w_k τ))) +
              a • duhamelUSlice a b ha G hG.integrable hF T u_k w_k τ +
              realConvLp hG.integrable
                (nemytskiiSliceLp hF
                  (Lp.memLp (duhamelUSlice a b ha G hG.integrable hF T u_k w_k τ)))) := by
        filter_upwards [hs1, hs2, hs3, hsol_k.1, ae_coeFn_stripSliceLp T (W162.val w_k),
          ae_coeFn_stripSliceLp T (W162.dx6 w_k), ae_coeFn_stripSliceLp T (W162.dt w_k)]
          with τ h1 h2 h3 hpde c1 c2 c3
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · filter_upwards [c1, Lp.ext_iff.mp h1] with x hx1 hx2; exact hx1.symm.trans hx2
        · filter_upwards [c2, Lp.ext_iff.mp h2] with x hx1 hx2; exact hx1.symm.trans hx2
        · filter_upwards [c3, Lp.ext_iff.mp h3] with x hx1 hx2; exact hx1.symm.trans hx2
        · have hnem : nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val w_k) τ)) =
              nemytskiiSliceLp hF
                (Lp.memLp (duhamelUSlice a b ha G hG.integrable hF T u_k w_k τ)) := by
            rw [h1]
          refine h3.symm.trans (hpde.trans ?_)
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h2 ?_) ?_) ?_
          · exact congrArg (b • ·) (congrArg invFourierRealSlice
              (congrArg₂ freqFirstOfPair (congrArg fourier1DRealLp h1)
                (congrArg fourier1DRealLp h2)))
          · exact congrArg (a • ·) h1
          · exact congrArg (realConvLp hG.integrable) hnem
      have hmp : MeasurePreserving (fun t : ℝ ↦ t - (k : ℝ) * T)
          ((volume : Measure ℝ).restrict (Set.Ioc ((k : ℝ) * T) (((k : ℝ) + 1) * T)))
          ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
        have h1 := (measurePreserving_sub_right (volume : Measure ℝ)
          ((k : ℝ) * T)).restrict_preimage (s := Set.Ioc 0 T)
          measurableSet_Ioc
        have hpre : (fun t : ℝ ↦ t - (k : ℝ) * T) ⁻¹' Set.Ioc 0 T =
            Set.Ioc ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro h <;>
            constructor <;> linarith [h.1, h.2]
        rwa [hpre] at h1
      have hcomp := (hmp.quasiMeasurePreserving.tendsto_ae).eventually hcomb
      rw [ae_restrict_iff' measurableSet_Ioc] at hcomp ⊢
      filter_upwards [hcomp] with t ht ht_mem
      have hidx : slabIndex T t = k := slabIndex_eq_of_mem_Ioc hT ht_mem.1 ht_mem.2
      have ht' := ht ht_mem
      rw [globalUSlice_def, globalU6Slice_def, globalUtSlice_def]
      dsimp only [Function.comp_apply, w_k, u_k] at ht' ⊢
      cases hidx
      exact ht'
    have hslice_all : ∀ᵐ t ∂μ_T',
        (stripSliceLp T' u_Lp t = globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t ∧
         stripSliceLp T' u6_Lp t = globalU6Slice ha hT b hG hG6 hG6_int hF u₀ h_contr t ∧
         stripSliceLp T' ut_Lp t = globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t) ∧
        (globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t =
          globalU6Slice ha hT b hG hG6 hG6_int hF u₀ h_contr t +
            b • invFourierRealSlice
              (freqFirstOfPair
                (fourier1DRealLp (globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t))
                (fourier1DRealLp (globalU6Slice ha hT b hG hG6 hG6_int hF u₀ h_contr t))) +
            a • globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t +
            realConvLp hG.integrable
              (nemytskiiSliceLp hF
                (Lp.memLp (globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t)))) := by
      have hu_prod : u_Lp =ᵐ[μStrip T'] globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr :=
        hu.coeFn_toLp
      have hu6_prod : u6_Lp =ᵐ[μStrip T'] globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr :=
        hu6.coeFn_toLp
      have hut_prod : ut_Lp =ᵐ[μStrip T'] globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr :=
        hut.coeFn_toLp
      have h1_s := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := μ_T') (ν :=
          (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp hu_prod)
      have h2_s := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := μ_T') (ν :=
          (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp hu6_prod)
      have h3_s := Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := μ_T') (ν :=
          (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp hut_prod)
      have hfin_k : ∀ᵐ t ∂μ_T', ∀ k : ℕ,
          t ∈ Set.Ioc ((k : ℝ) * T) (((k : ℝ) + 1) * T) →
          ((∀ᵐ x : ℝ, (W162.val (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k))
            (x, t - (k : ℝ) * T) = globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t x) ∧
          (∀ᵐ x : ℝ, (W162.dx6 (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k))
            (x, t - (k : ℝ) * T) = globalU6Slice ha hT b hG hG6 hG6_int hF u₀ h_contr t x) ∧
          (∀ᵐ x : ℝ, (W162.dt (slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr k))
            (x, t - (k : ℝ) * T) = globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t x)) ∧
          (globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t =
            globalU6Slice ha hT b hG hG6 hG6_int hF u₀ h_contr t +
              b • invFourierRealSlice
                (freqFirstOfPair
                  (fourier1DRealLp (globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t))
                  (fourier1DRealLp (globalU6Slice ha hT b hG hG6 hG6_int hF u₀ h_contr t))) +
              a • globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t +
              realConvLp hG.integrable
                (nemytskiiSliceLp hF
                  (Lp.memLp (globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t)))) := by
        rw [ae_all_iff]
        intro k
        have hk := (ae_restrict_iff' measurableSet_Ioc).mp (hslab_ae k)
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hk] with t ht _ ht_k
        exact ht ht_k
      rw [ae_restrict_iff' measurableSet_Ioc] at h1_s h2_s h3_s hfin_k ⊢
      filter_upwards [h1_s, h2_s, h3_s, hfin_k,
        (ae_restrict_iff' measurableSet_Ioc).mp (ae_coeFn_stripSliceLp T' u_Lp),
        (ae_restrict_iff' measurableSet_Ioc).mp (ae_coeFn_stripSliceLp T' u6_Lp),
        (ae_restrict_iff' measurableSet_Ioc).mp (ae_coeFn_stripSliceLp T' ut_Lp)]
        with t h1 h2 h3 hk c1 c2 c3 ht_mem
      let k₀ := slabIndex T t
      have hk₀_ioc := slabIndex_mem_Ioc hT ht_mem.1
      obtain ⟨⟨hkv, hkd6, hkdt⟩, hpde_k⟩ := (hk ht_mem) k₀ hk₀_ioc
      refine ⟨⟨Lp.ext ?_, Lp.ext ?_, Lp.ext ?_⟩, hpde_k⟩
      · filter_upwards [c1 ht_mem, h1 ht_mem, hkv] with x hx1 hx2 hx3
        change u_Lp (x, t) = globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr (x, t) at hx2
        rw [hx1]; change u_Lp (x, t) = _; rw [hx2]
        rw [globalSolVal_def]; simp only [ht_mem.1, ite_true]
        exact hx3
      · filter_upwards [c2 ht_mem, h2 ht_mem, hkd6] with x hx1 hx2 hx3
        change u6_Lp (x, t) = globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr (x, t) at hx2
        rw [hx1]; change u6_Lp (x, t) = _; rw [hx2]
        rw [globalSolDx6_def]; simp only [ht_mem.1, ite_true]
        exact hx3
      · filter_upwards [c3 ht_mem, h3 ht_mem, hkdt] with x hx1 hx2 hx3
        change ut_Lp (x, t) = globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr (x, t) at hx2
        rw [hx1]; change ut_Lp (x, t) = _; rw [hx2]
        rw [globalSolDt_def]; simp only [ht_mem.1, ite_true]
        exact hx3
    have hae6 : ∀ᵐ t ∂μ_T',
        (⇑(fourier1DRealLp (stripSliceLp T' u6_Lp t)) : ℝ → ℂ) =ᵐ[volume]
          fun p : ℝ ↦ ((-p ^ 6 : ℝ) : ℂ) * fourier1DRealLp (stripSliceLp T' u_Lp t) p := by
      rw [ae_restrict_iff' measurableSet_Ioc] at hslice_all ⊢
      filter_upwards [hslice_all] with t ht ht_mem
      rw [(ht ht_mem).1.1, (ht ht_mem).1.2.1]
      rw [globalUSlice_def, globalU6Slice_def]
      let k := slabIndex T t
      have htau0 : 0 ≤ t - (k : ℝ) * T := by linarith [(slabIndex_mem_Ioc hT ht_mem.1).1]
      have htauT : t - (k : ℝ) * T ≤ T := by linarith [(slabIndex_mem_Ioc hT ht_mem.1).2]
      rw [fourier1DRealLp_duhamelUSlice ha htau0 htauT b G hG.integrable hF _ _,
        fourier1DRealLp_duhamelU6Slice ha htau0 htauT b G G6 hG.integrable hG6 hG6_int hF _ _]
      exact coeFn_duhamelU6Hat_ae ha htau0 htauT b G G6 hG.integrable hG6 hG6_int hF _ _
    have hftc : ∀ᵐ t ∂μ_T',
        stripSliceLp T' u_Lp t = h6Value u₀ + ∫ s in (0 : ℝ)..t, stripSliceLp T' ut_Lp s := by
      have hslice_all' := hslice_all
      rw [ae_restrict_iff' measurableSet_Ioc] at hslice_all hslice_all' ⊢
      filter_upwards [hslice_all] with t ht ht_mem
      rw [(ht ht_mem).1.1,
        globalUSlice_eq_add_intervalIntegral ha hT ht_mem.1.le b hG hG6 hG6_int hF u₀ h_contr]
      refine congrArg (h6Value u₀ + ·) (intervalIntegral.integral_congr_ae ?_)
      rw [Set.uIoc_of_le ht_mem.1.le]
      filter_upwards [hslice_all'] with s hs hs_mem
      exact (hs ⟨hs_mem.1, hs_mem.2.trans ht_mem.2⟩).1.2.2.symm
    have hut_int : IntervalIntegrable (stripSliceLp T' ut_Lp) volume 0 T' := by
      refine (intervalIntegrable_globalUtSlice ha hT hT'.le b hG hG6 hG6_int hF u₀
        h_contr).congr_ae ?_
      rw [Set.uIoc_of_le hT'.le]
      filter_upwards [hslice_all] with t ht
      exact ht.1.2.2.symm
    have hw_compat : IsWeakSpaceTimeDeriv6AndTime T' u_Lp u6_Lp ut_Lp :=
      fun φ hφ hsupp htsupp ↦
        ⟨isWeakSpaceTimeDeriv6_of_slice_fourier hT'.le u_Lp u6_Lp hae6 φ hφ hsupp htsupp,
         isWeakSpaceTimeDerivTime_of_slice_ftc hT'.le (h6Value u₀) u_Lp ut_Lp hut_int hftc
           φ hφ hsupp htsupp⟩
    refine ⟨hu, hu6, hut, hw_compat, ?_⟩
    rw [isSolutionOnStrip_iff]
    refine ⟨?_, hftc⟩
    filter_upwards [hslice_all] with t ⟨⟨ht1, ht2, ht3⟩, hpde⟩
    have hnem : nemytskiiSliceLp hF
        (Lp.memLp (stripSliceLp T' u_Lp t)) =
        nemytskiiSliceLp hF
          (Lp.memLp (globalUSlice ha hT b hG hG6 hG6_int hF u₀ h_contr t)) := by
      rw [ht1]
    refine ht3.trans (hpde.trans ?_)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ht2.symm ?_) ?_) ?_
    · exact congrArg (b • ·) (congrArg invFourierRealSlice
        (congrArg₂ freqFirstOfPair (congrArg fourier1DRealLp ht1.symm)
          (congrArg fourier1DRealLp ht2.symm)))
    · exact congrArg (a • ·) ht1.symm
    · exact congrArg (realConvLp hG.integrable) hnem.symm
  rw [isGlobalSolution_iff, isGlobalW162Loc_iff]
  refine ⟨fun T' hT' ↦ ?_, hstep⟩
  obtain ⟨hu, hu6, hut, hw, _⟩ := hstep T' hT'
  refine ⟨hu, hu6, hut, fun φ hφ hsupp htsupp ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hw φ hφ hsupp htsupp
  have hc1 : (∫ p : ℝ × ℝ,
      globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr p *
        iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T')) =
      ∫ p : ℝ × ℝ, (hu.toLp _) p * iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T') := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with p hp; rw [hp]
  have hc2 : (∫ p : ℝ × ℝ,
      globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr p * φ p ∂(μStrip T')) =
      ∫ p : ℝ × ℝ, (hu6.toLp _) p * φ p ∂(μStrip T') := by
    refine integral_congr_ae ?_
    filter_upwards [hu6.coeFn_toLp] with p hp; rw [hp]
  have hc3 : (∫ p : ℝ × ℝ,
      globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr p *
        deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 ∂(μStrip T')) =
      ∫ p : ℝ × ℝ, (hu.toLp _) p * deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 ∂(μStrip T') := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with p hp; rw [hp]
  have hc4 : (∫ p : ℝ × ℝ,
      globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr p * φ p ∂(μStrip T')) =
      ∫ p : ℝ × ℝ, (hut.toLp _) p * φ p ∂(μStrip T') := by
    refine integral_congr_ae ?_
    filter_upwards [hut.coeFn_toLp] with p hp; rw [hp]
  rw [hc1, hc2, hc3, hc4]
  exact ⟨h1, h2⟩

end Papers.arxiv_2504_10628

end
