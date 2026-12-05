module

public import Papers.arxiv_2504_10628.GlobalExistence

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Corollary 1.4: Global Uniqueness and Non-Vanishing on $\mathbb{R} \times \mathbb{R}^+$

This module completes **Corollary 1.4** (`corollary_1_4`) of Efendiev–Vougalter
(`arXiv:2504.10628`) on $\mathbb{R} \times \mathbb{R}^+$:

1. **Global uniqueness (`globalSolution_ae_eq`)**: by induction across successive slabs
   $[nT, (n+1)T]$ using Theorem 1.3 (`theorem_1_3`), any two global solutions in
   $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ with the same initial datum
   $u_0 \in H^6(\mathbb{R})$ coincide almost everywhere on $\mathbb{R} \times \mathbb{R}^+$.
2. **Non-vanishing (`corollary_1_4`)**: when
   $\mathrm{supp}\widehat{F(0, \cdot)} \cap \mathrm{supp}\widehat{G}$ has positive
   Lebesgue measure on $\mathbb{R}$, the unique global solution does not vanish almost everywhere
   on $\mathbb{R} \times \mathbb{R}^+$.

## Main declarations

* `globalSolution_ae_eq` — almost-everywhere uniqueness of global solutions on
  $\mathbb{R} \times \mathbb{R}^+$.
* `corollary_1_4` — **Corollary 1.4**: global existence, uniqueness in
  $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$, and non-vanishing under positive
  measure of $\mathrm{supp}\widehat{F(0, \cdot)} \cap \mathrm{supp}\widehat{G}$.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Sections 1–2:
  * Corollary 1.4 (`main.tex:394-400`, `main.tex:1059-1067`): `globalSolution_ae_eq`,
    `corollary_1_4`.

## Formalization Notes

* Corollary 1.4 states that $w \in W^{1,(6,2)}(\mathbb{R} \times \mathbb{R}^+)$ without the
  $\mathrm{loc}$ subscript, whereas the slab iteration on $[nT, (n+1)T]$ establishes membership in
  $W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ (`IsGlobalW162Loc`); global
  $L^2(\mathbb{R} \times \mathbb{R}^+)$ integrability (`IsGlobalW162`) can fail even for $a = 0$
  and time-independent forcing (see `README.md#formalization-notes` and
  `erratum_corollary_1_4_not_global_L2` in `WitnessesAndErrata.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology
/-! ### 3. Global Uniqueness (`globalSolution_ae_eq`) and Non-Vanishing (`corollary_1_4`) -/

private lemma intervalIntegrable_stripSliceLp {T : ℝ} (hT : 0 ≤ T)
    (f : Lp ℝ 2 (μStrip T)) :
    IntervalIntegrable (stripSliceLp T f) volume 0 T := by
  let μ_T : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin_T : IsFiniteMeasure μ_T := ⟨by simp [μ_T]⟩
  have hf_mem : MemLp (stripSliceLp T f) 2 μ_T := by
    rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_stripSliceLp T f)]
    refine ((Lp.memLp f).integrable_sq.integral_prod_right).congr ?_
    filter_upwards [ae_coeFn_stripSliceLp T f] with t ht
    rw [← Lp.integral_norm_sq_eq_norm_sq (stripSliceLp T f t)]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    rw [hx, stripSlice_def, Real.norm_eq_abs, sq_abs]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hf_mem.integrable one_le_two)

private lemma shifted_slab_isWeak {T : ℝ} (hT : 0 < T) (n : ℕ) {u u6 ut : ℝ × ℝ → ℝ}
    (hu : MemLp u 2 (μStrip (((n + 1 : ℕ) : ℝ) * T)))
    (hu6 : MemLp u6 2 (μStrip (((n + 1 : ℕ) : ℝ) * T)))
    (hut : MemLp ut 2 (μStrip (((n + 1 : ℕ) : ℝ) * T)))
    (hw : IsWeakSpaceTimeDeriv6AndTime (((n + 1 : ℕ) : ℝ) * T)
      (hu.toLp u) (hu6.toLp u6) (hut.toLp ut))
    {w_n : W162 (((n + 1 : ℕ) : ℝ) * T)}
    (hw_n1 : (W162.val w_n) =ᵐ[μStrip (((n + 1 : ℕ) : ℝ) * T)] u)
    (hw_n2 : (W162.dx6 w_n) =ᵐ[μStrip (((n + 1 : ℕ) : ℝ) * T)] u6)
    (hw_n3 : (W162.dt w_n) =ᵐ[μStrip (((n + 1 : ℕ) : ℝ) * T)] ut)
    (hsu : MemLp (fun p : ℝ × ℝ ↦ (W162.val w_n) (p.1, p.2 + (n : ℝ) * T)) 2 (μStrip T))
    (hsu6 : MemLp (fun p : ℝ × ℝ ↦ (W162.dx6 w_n) (p.1, p.2 + (n : ℝ) * T)) 2 (μStrip T))
    (hsut : MemLp (fun p : ℝ × ℝ ↦ (W162.dt w_n) (p.1, p.2 + (n : ℝ) * T)) 2 (μStrip T)) :
    IsWeakSpaceTimeDeriv6AndTime T (hsu.toLp _) (hsu6.toLp _) (hsut.toLp _) := by
  let T_n : ℝ := ((n + 1 : ℕ) : ℝ) * T
  intro φ hφ hsupp htsupp
  let ψ : ℝ × ℝ → ℝ := fun q ↦ φ (q.1, q.2 - (n : ℝ) * T)
  have hψ_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
    hφ.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  have hψ_supp : HasCompactSupport ψ :=
    hsupp.comp_homeomorph
      ((Homeomorph.refl ℝ).prodCongr (Homeomorph.subRight ((n : ℝ) * T)))
  have hψ_tsupp : tsupport ψ ⊆ Set.univ ×ˢ Set.Ioo 0 T_n := by
    intro ⟨x, t⟩ hmem
    have hmem' : (x, t - (n : ℝ) * T) ∈ tsupport φ := by
      have hcl : IsClosed ((fun q : ℝ × ℝ ↦ (q.1, q.2 - (n : ℝ) * T)) ⁻¹' tsupport φ) :=
        (isClosed_tsupport (f := φ)).preimage
          (continuous_fst.prodMk (continuous_snd.sub continuous_const))
      refine closure_minimal ?_ hcl hmem
      intro ⟨y, s⟩ hy
      rw [Function.mem_support] at hy
      exact subset_tsupport φ (Function.mem_support.mpr hy)
    obtain ⟨_, ht1, ht2⟩ := htsupp hmem'
    refine ⟨trivial, by linarith [show (0 : ℝ) ≤ (n : ℝ) * T by positivity], ?_⟩
    dsimp only [T_n]; push_cast; linarith
  obtain ⟨hw1, hw2⟩ := hw ψ hψ_smooth hψ_supp hψ_tsupp
  let τ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + (n : ℝ) * T)
  let e_prod : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight ((n : ℝ) * T))
  have hmp_prod : MeasurePreserving e_prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume ((n : ℝ) * T))
  have hμ_T : μStrip T = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (Set.univ ×ˢ Set.Ioc 0 T) := μStrip_eq_restrict T
  have hμ_Tn : μStrip T_n = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (Set.univ ×ˢ Set.Ioc 0 T_n) := μStrip_eq_restrict T_n
  have h_change : ∀ (g1 g2 : ℝ × ℝ → ℝ),
      (∀ᵐ q ∂(μStrip T_n), g1 q = g2 q) →
      ∀ (f_test : ℝ × ℝ → ℝ),
      tsupport f_test ⊆ Set.univ ×ˢ Set.Ioo 0 T →
      (∫ p : ℝ × ℝ, g1 (τ p) * f_test p ∂(μStrip T)) =
        ∫ q : ℝ × ℝ, g2 q * f_test (q.1, q.2 - (n : ℝ) * T) ∂(μStrip T_n) := by
    intro g1 g2 hg12 f_test hft_sub
    rw [hμ_T, hμ_Tn, ← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioc),
      ← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioc)]
    have h1_ind : (Set.univ ×ˢ Set.Ioc 0 T).indicator
        (fun p : ℝ × ℝ ↦ g1 (τ p) * f_test p) =
        (fun q : ℝ × ℝ ↦ (Set.univ ×ˢ Set.Ioc 0 T_n).indicator
          (fun r : ℝ × ℝ ↦ g1 r * f_test (r.1, r.2 - (n : ℝ) * T)) q) ∘ e_prod := by
      ext ⟨x, t⟩
      dsimp only [Function.comp_apply, e_prod, τ]
      have he : ((MeasurableEquiv.refl ℝ).prodCongr
          (MeasurableEquiv.addRight ((n : ℝ) * T))) (x, t) = (x, t + (n : ℝ) * T) := rfl
      rw [he]
      simp only [Set.indicator, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioc,
        add_sub_cancel_right]
      by_cases ht_ioc : 0 < t ∧ t ≤ T
      · have ht_Tn : 0 < t + (n : ℝ) * T ∧ t + (n : ℝ) * T ≤ T_n := by
          refine ⟨by linarith [show (0 : ℝ) ≤ (n : ℝ) * T by positivity], ?_⟩
          dsimp only [T_n]; push_cast; linarith
        simp [ht_ioc, ht_Tn]
      · have hf0 : f_test (x, t) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          ht_ioc ⟨(hft_sub hm).2.1, (hft_sub hm).2.2.le⟩
        simp [ht_ioc, hf0]
    rw [h1_ind]
    dsimp only [Function.comp_apply]
    rw [hmp_prod.integral_comp'
      (fun q : ℝ × ℝ ↦ (Set.univ ×ˢ Set.Ioc 0 T_n).indicator
        (fun r : ℝ × ℝ ↦ g1 r * f_test (r.1, r.2 - (n : ℝ) * T)) q)]
    refine integral_congr_ae ?_
    rw [hμ_Tn] at hg12
    refine ((ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)).mp hg12).mono
      fun q hq ↦ ?_
    by_cases hm : q ∈ Set.univ ×ˢ Set.Ioc 0 T_n
    · simp [hm, hq hm]
    · simp [hm]
  have h_d6 : ∀ q : ℝ × ℝ,
      iteratedDeriv 6 (fun x : ℝ ↦ ψ (x, q.2)) q.1 =
        iteratedDeriv 6 (fun x : ℝ ↦ φ (x, q.2 - (n : ℝ) * T)) q.1 := fun _ ↦ rfl
  have h_dt : ∀ q : ℝ × ℝ,
      deriv (fun t : ℝ ↦ ψ (q.1, t)) q.2 =
        deriv (fun s : ℝ ↦ φ (q.1, s)) (q.2 - (n : ℝ) * T) := by
    intro ⟨x, t⟩
    have h1 : (fun s : ℝ ↦ ψ (x, s)) =
      (fun r : ℝ ↦ φ (x, r)) ∘ (fun s : ℝ ↦ s - (n : ℝ) * T) :=
      rfl
    rw [h1]
    have hf := (((hφ.differentiable (by simp)).comp
      (differentiable_const x |>.prodMk differentiable_id)).differentiableAt
      (x := t - (n : ℝ) * T)).hasDerivAt
    have hg : HasDerivAt (fun s : ℝ ↦ s - (n : ℝ) * T) 1 t :=
      (hasDerivAt_id t).sub_const _
    have h2 := (hf.comp t hg).deriv
    simpa [Function.comp_def] using h2
  have hsupp_d6 : tsupport (fun p : ℝ × ℝ ↦ iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1) ⊆
      Set.univ ×ˢ Set.Ioo 0 T := by
    refine (closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport (f := φ))).trans htsupp
    rw [Function.mem_support] at hp
    by_contra hp_nmem
    have hzero_nbhd : ∀ᶠ y in nhds p.1, φ (y, p.2) = 0 := by
      have hopen : IsOpen ((fun y : ℝ ↦ (y, p.2)) ⁻¹' (tsupport φ)ᶜ) :=
        (isClosed_tsupport (f := φ)).isOpen_compl.preimage
          (continuous_id.prodMk continuous_const)
      filter_upwards [hopen.mem_nhds hp_nmem] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hp (by
      have hcongr : iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 =
          iteratedDeriv 6 (fun _ : ℝ ↦ (0 : ℝ)) p.1 :=
        Filter.EventuallyEq.iteratedDeriv_eq 6 hzero_nbhd
      simpa using hcongr)
  have hsupp_dt : tsupport (fun p : ℝ × ℝ ↦ deriv (fun s : ℝ ↦ φ (p.1, s)) p.2) ⊆
      Set.univ ×ˢ Set.Ioo 0 T := by
    refine (closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport (f := φ))).trans htsupp
    rw [Function.mem_support] at hp
    by_contra hp_nmem
    have hzero_nbhd : ∀ᶠ s in nhds p.2, φ (p.1, s) = 0 := by
      have hopen : IsOpen ((fun s : ℝ ↦ (p.1, s)) ⁻¹' (tsupport φ)ᶜ) :=
        (isClosed_tsupport (f := φ)).isOpen_compl.preimage
          (continuous_const.prodMk continuous_id)
      filter_upwards [hopen.mem_nhds hp_nmem] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    exact hp (by
      rw [Filter.EventuallyEq.deriv_eq hzero_nbhd]
      simp)
  refine ⟨?_, ?_⟩
  · have h1L : (∫ p : ℝ × ℝ, (hsu.toLp _) p *
        iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T)) =
        ∫ p : ℝ × ℝ, (W162.val w_n) (τ p) *
          iteratedDeriv 6 (fun x : ℝ ↦ φ (x, p.2)) p.1 ∂(μStrip T) :=
      integral_congr_ae (hsu.coeFn_toLp.mono fun p hp ↦ by dsimp; rw [hp])
    have h1R : (∫ p : ℝ × ℝ, (hsu6.toLp _) p * φ p ∂(μStrip T)) =
        ∫ p : ℝ × ℝ, (W162.dx6 w_n) (τ p) * φ p ∂(μStrip T) :=
      integral_congr_ae (hsu6.coeFn_toLp.mono fun p hp ↦ by dsimp; rw [hp])
    have hw1L : (∫ q : ℝ × ℝ, (hu.toLp u) q * iteratedDeriv 6 (fun x : ℝ ↦ ψ (x, q.2)) q.1
        ∂(μStrip T_n)) =
        ∫ q : ℝ × ℝ, u q * iteratedDeriv 6 (fun x : ℝ ↦ φ (x, q.2 - (n : ℝ) * T)) q.1
          ∂(μStrip T_n) :=
      integral_congr_ae (hu.coeFn_toLp.mono fun q hq ↦ by simp only [ψ, hq])
    have hw1R : (∫ q : ℝ × ℝ, (hu6.toLp u6) q * ψ q ∂(μStrip T_n)) =
        ∫ q : ℝ × ℝ, u6 q * φ (q.1, q.2 - (n : ℝ) * T) ∂(μStrip T_n) :=
      integral_congr_ae (hu6.coeFn_toLp.mono fun q hq ↦ by simp only [ψ, hq])
    rw [h1L, h1R, h_change (W162.val w_n) u hw_n1 _ hsupp_d6,
      h_change (W162.dx6 w_n) u6 hw_n2 φ htsupp, ← hw1L, ← hw1R]
    exact hw1
  · have h2L : (∫ p : ℝ × ℝ, (hsu.toLp _) p *
        deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 ∂(μStrip T)) =
        ∫ p : ℝ × ℝ, (W162.val w_n) (τ p) *
          deriv (fun t : ℝ ↦ φ (p.1, t)) p.2 ∂(μStrip T) :=
      integral_congr_ae (hsu.coeFn_toLp.mono fun p hp ↦ by dsimp; rw [hp])
    have h2R : (∫ p : ℝ × ℝ, (hsut.toLp _) p * φ p ∂(μStrip T)) =
        ∫ p : ℝ × ℝ, (W162.dt w_n) (τ p) * φ p ∂(μStrip T) :=
      integral_congr_ae (hsut.coeFn_toLp.mono fun p hp ↦ by dsimp; rw [hp])
    have hw2L : (∫ q : ℝ × ℝ, (hu.toLp u) q * deriv (fun t : ℝ ↦ ψ (q.1, t)) q.2
        ∂(μStrip T_n)) =
        ∫ q : ℝ × ℝ, u q * deriv (fun s : ℝ ↦ φ (q.1, s)) (q.2 - (n : ℝ) * T)
          ∂(μStrip T_n) :=
      integral_congr_ae (hu.coeFn_toLp.mono fun q hq ↦ by simp only [ψ, h_dt, hq])
    have hw2R : (∫ q : ℝ × ℝ, (hut.toLp ut) q * ψ q ∂(μStrip T_n)) =
        ∫ q : ℝ × ℝ, ut q * φ (q.1, q.2 - (n : ℝ) * T) ∂(μStrip T_n) :=
      integral_congr_ae (hut.coeFn_toLp.mono fun q hq ↦ by simp only [ψ, hq])
    rw [h2L, h2R, h_change (W162.val w_n) u hw_n1 _ hsupp_dt,
      h_change (W162.dt w_n) ut hw_n3 φ htsupp, ← hw2L, ← hw2R]
    exact hw2

private lemma shifted_slab_isSolutionOnStrip {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1)
    {u u6 ut : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSolution (a := a) b G hG.integrable hF u₀ u u6 ut) (n : ℕ)
    (ih : ∀ m < n,
      (u =ᵐ[((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.univ ×ˢ Set.Ioc ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T))]
        globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr) ∧
      (u6 =ᵐ[((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.univ ×ˢ Set.Ioc ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T))]
        globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr) ∧
      (ut =ᵐ[((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.univ ×ˢ Set.Ioc ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T))]
        globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr)) :
    ∃ w_shift : W162 T,
      ((W162.val w_shift) =ᵐ[μStrip T] fun p : ℝ × ℝ ↦ u (p.1, p.2 + (n : ℝ) * T)) ∧
      ((W162.dx6 w_shift) =ᵐ[μStrip T] fun p : ℝ × ℝ ↦ u6 (p.1, p.2 + (n : ℝ) * T)) ∧
      ((W162.dt w_shift) =ᵐ[μStrip T] fun p : ℝ × ℝ ↦ ut (p.1, p.2 + (n : ℝ) * T)) ∧
      IsSolutionOnStrip (a := a) b G hG.integrable hF
        (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n) w_shift := by
  let μ_slab : ℕ → Measure (ℝ × ℝ) := fun m ↦
    ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (Set.univ ×ˢ Set.Ioc ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T))
  let T_n : ℝ := ((n + 1 : ℕ) : ℝ) * T
  have hT_n : 0 < T_n := by dsimp only [T_n]; positivity
  obtain ⟨hu, hu6, hut, hw, hstrip⟩ := hsol.2 T_n hT_n
  let w_n : W162 T_n := W162.mk' (hu.toLp u) (hu6.toLp u6) (hut.toLp ut) hw
  have hw_n1 : (W162.val w_n) =ᵐ[μStrip T_n] u := hu.coeFn_toLp
  have hw_n2 : (W162.dx6 w_n) =ᵐ[μStrip T_n] u6 := hu6.coeFn_toLp
  have hw_n3 : (W162.dt w_n) =ᵐ[μStrip T_n] ut := hut.coeFn_toLp
  let τ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + (n : ℝ) * T)
  have hmp : MeasurePreserving τ (μStrip T) (μ_slab n) := by
    dsimp only [μ_slab, τ]
    rw [μStrip_eq_restrict]
    have h1 := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (measurePreserving_add_right (volume : Measure ℝ) ((n : ℝ) * T))).restrict_preimage
      (s := Set.univ ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T))
      (MeasurableSet.univ.prod measurableSet_Ioc)
    have hpre : (fun p : ℝ × ℝ ↦ (p.1, p.2 + (n : ℝ) * T)) ⁻¹'
        (Set.univ ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) =
        Set.univ ×ˢ Set.Ioc 0 T := by
      ext ⟨x, t⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioc]
      push_cast
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    change MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + (n : ℝ) * T))
      ((volume.prod volume).restrict
        ((fun p : ℝ × ℝ ↦ (p.1, p.2 + (n : ℝ) * T)) ⁻¹'
          (Set.univ ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T))))
      ((volume.prod volume).restrict
        (Set.univ ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T))) at h1
    rw [hpre] at h1
    exact h1
  have hle_sub : (Set.univ : Set ℝ) ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T) ⊆
      (Set.univ : Set ℝ) ×ˢ Set.Ioc 0 T_n := by
    intro ⟨x, t⟩ ⟨_, ht1, ht2⟩
    refine ⟨trivial, lt_of_le_of_lt (by positivity) ht1, ht2⟩
  have hmono : μ_slab n ≤ μStrip T_n := by
    dsimp only [μ_slab]
    rw [μStrip_eq_restrict]
    exact Measure.restrict_mono hle_sub le_rfl
  have hsu : MemLp (fun p : ℝ × ℝ ↦ (W162.val w_n) (p.1, p.2 + (n : ℝ) * T)) 2 (μStrip T) :=
    ((Lp.memLp (W162.val w_n)).mono_measure hmono).comp_measurePreserving hmp
  have hsu6 : MemLp (fun p : ℝ × ℝ ↦ (W162.dx6 w_n) (p.1, p.2 + (n : ℝ) * T)) 2 (μStrip T) :=
    ((Lp.memLp (W162.dx6 w_n)).mono_measure hmono).comp_measurePreserving hmp
  have hsut : MemLp (fun p : ℝ × ℝ ↦ (W162.dt w_n) (p.1, p.2 + (n : ℝ) * T)) 2 (μStrip T) :=
    ((Lp.memLp (W162.dt w_n)).mono_measure hmono).comp_measurePreserving hmp
  have h_shift_weak : IsWeakSpaceTimeDeriv6AndTime T (hsu.toLp _) (hsu6.toLp _)
      (hsut.toLp _) :=
    shifted_slab_isWeak hT n hu hu6 hut hw hw_n1 hw_n2 hw_n3 hsu hsu6 hsut
  let w_shift : W162 T := W162.mk' (hsu.toLp _) (hsu6.toLp _) (hsut.toLp _) h_shift_weak
  have hslice_shift : ∀ᵐ τ ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      stripSliceLp T (W162.val w_shift) τ =
        stripSliceLp T_n (W162.val w_n) (τ + (n : ℝ) * T) ∧
      stripSliceLp T (W162.dx6 w_shift) τ =
        stripSliceLp T_n (W162.dx6 w_n) (τ + (n : ℝ) * T) ∧
      stripSliceLp T (W162.dt w_shift) τ =
        stripSliceLp T_n (W162.dt w_n) (τ + (n : ℝ) * T) := by
    let μ_T : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
    have hfin_T : IsFiniteMeasure μ_T := ⟨by simp [μ_T]⟩
    have heq1 : (W162.val w_shift) =ᵐ[μStrip T]
        fun p : ℝ × ℝ ↦ (W162.val w_n) (p.1, p.2 + (n : ℝ) * T) := hsu.coeFn_toLp
    have heq2 : (W162.dx6 w_shift) =ᵐ[μStrip T]
        fun p : ℝ × ℝ ↦ (W162.dx6 w_n) (p.1, p.2 + (n : ℝ) * T) := hsu6.coeFn_toLp
    have heq3 : (W162.dt w_shift) =ᵐ[μStrip T]
        fun p : ℝ × ℝ ↦ (W162.dt w_n) (p.1, p.2 + (n : ℝ) * T) := hsut.coeFn_toLp
    have hs1 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ_T) (ν :=
        (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp heq1)
    have hs2 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ_T) (ν :=
        (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp heq2)
    have hs3 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ_T) (ν :=
        (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp heq3)
    have hmp_t : MeasurePreserving (fun τ : ℝ ↦ τ + (n : ℝ) * T) μ_T
        ((volume : Measure ℝ).restrict (Set.Ioc ((n : ℝ) * T) T_n)) := by
      have h1 := (measurePreserving_add_right (volume : Measure ℝ)
        ((n : ℝ) * T)).restrict_preimage
        (measurableSet_Ioc : MeasurableSet (Set.Ioc ((n : ℝ) * T) T_n))
      have hpre : (fun τ : ℝ ↦ τ + (n : ℝ) * T) ⁻¹' Set.Ioc ((n : ℝ) * T) T_n =
          Set.Ioc 0 T := by
        ext τ; simp only [Set.mem_preimage, Set.mem_Ioc, T_n]; push_cast
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      rwa [hpre] at h1
    have hmono_t : (volume : Measure ℝ).restrict (Set.Ioc ((n : ℝ) * T) T_n) ≤
        (volume : Measure ℝ).restrict (Set.Ioc 0 T_n) :=
      Measure.restrict_mono (fun t (ht : t ∈ Set.Ioc ((n : ℝ) * T) T_n) ↦
        Set.mem_Ioc.mpr ⟨lt_of_le_of_lt (by positivity) (Set.mem_Ioc.mp ht).1,
          (Set.mem_Ioc.mp ht).2⟩) le_rfl
    have hc1_n := hmp_t.quasiMeasurePreserving.ae_eq_comp
      (ae_mono hmono_t (ae_coeFn_stripSliceLp T_n (W162.val w_n)))
    have hc2_n := hmp_t.quasiMeasurePreserving.ae_eq_comp
      (ae_mono hmono_t (ae_coeFn_stripSliceLp T_n (W162.dx6 w_n)))
    have hc3_n := hmp_t.quasiMeasurePreserving.ae_eq_comp
      (ae_mono hmono_t (ae_coeFn_stripSliceLp T_n (W162.dt w_n)))
    filter_upwards [hs1, hs2, hs3, ae_coeFn_stripSliceLp T (W162.val w_shift),
      ae_coeFn_stripSliceLp T (W162.dx6 w_shift), ae_coeFn_stripSliceLp T (W162.dt w_shift),
      hc1_n, hc2_n, hc3_n] with τ e1 e2 e3 c1 c2 c3 cn1 cn2 cn3
    refine ⟨Lp.ext ?_, Lp.ext ?_, Lp.ext ?_⟩
    · filter_upwards [c1, e1, cn1] with x hx1 hx2 hx3
      rw [hx1, hx3, stripSlice_def, stripSlice_def]
      dsimp only [Function.comp_apply, Prod.swap] at hx2 ⊢
      exact hx2
    · filter_upwards [c2, e2, cn2] with x hx1 hx2 hx3
      rw [hx1, hx3, stripSlice_def, stripSlice_def]
      dsimp only [Function.comp_apply, Prod.swap] at hx2 ⊢
      exact hx2
    · filter_upwards [c3, e3, cn3] with x hx1 hx2 hx3
      rw [hx1, hx3, stripSlice_def, stripSlice_def]
      dsimp only [Function.comp_apply, Prod.swap] at hx2 ⊢
      exact hx2
  refine ⟨w_shift, hsu.coeFn_toLp.trans (hmp.quasiMeasurePreserving.ae_eq_comp
      (ae_mono hmono hw_n1)),
    hsu6.coeFn_toLp.trans (hmp.quasiMeasurePreserving.ae_eq_comp (ae_mono hmono hw_n2)),
    hsut.coeFn_toLp.trans (hmp.quasiMeasurePreserving.ae_eq_comp (ae_mono hmono hw_n3)), ?_⟩
  rw [isSolutionOnStrip_iff] at hstrip ⊢
  have hmp_t : MeasurePreserving (fun τ : ℝ ↦ τ + (n : ℝ) * T)
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T))
      ((volume : Measure ℝ).restrict (Set.Ioc ((n : ℝ) * T) T_n)) := by
    have h1 := (measurePreserving_add_right (volume : Measure ℝ)
      ((n : ℝ) * T)).restrict_preimage
      (measurableSet_Ioc : MeasurableSet (Set.Ioc ((n : ℝ) * T) T_n))
    have hpre : (fun τ : ℝ ↦ τ + (n : ℝ) * T) ⁻¹' Set.Ioc ((n : ℝ) * T) T_n =
        Set.Ioc 0 T := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ioc, T_n]; push_cast
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rwa [hpre] at h1
  have hmono_t : (volume : Measure ℝ).restrict (Set.Ioc ((n : ℝ) * T) T_n) ≤
      (volume : Measure ℝ).restrict (Set.Ioc 0 T_n) :=
    Measure.restrict_mono (fun t (ht : t ∈ Set.Ioc ((n : ℝ) * T) T_n) ↦
      Set.mem_Ioc.mpr ⟨lt_of_le_of_lt (by positivity) (Set.mem_Ioc.mp ht).1,
        (Set.mem_Ioc.mp ht).2⟩) le_rfl
  have hpde_t := hmp_t.quasiMeasurePreserving.ae_eq_comp (ae_mono hmono_t hstrip.1)
  have hic_t := hmp_t.quasiMeasurePreserving.ae_eq_comp (ae_mono hmono_t hstrip.2)
  refine ⟨?_, ?_⟩
  · filter_upwards [hslice_shift, hpde_t] with τ ⟨hs1, hs2, hs3⟩ hpde
    dsimp only [Function.comp_apply] at hpde
    have hnem : nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val w_shift) τ)) =
        nemytskiiSliceLp hF
          (Lp.memLp (stripSliceLp T_n (W162.val w_n) (τ + (n : ℝ) * T))) := by
      rw [hs1]
    rw [hnem, hs1, hs2, hs3]
    exact hpde
  · have hut_prev : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Set.Ioc 0 ((n : ℝ) * T))),
        stripSliceLp T_n (W162.dt w_n) s =
          globalUtSlice ha hT b hG hG6 hG6_int hF u₀ h_contr s := by
      rcases eq_or_ne n 0 with rfl | hn_pos
      · simp
      · have hsub_prev : Set.Ioc 0 ((n : ℝ) * T) =
            ⋃ m ∈ (Finset.range n : Set ℕ),
              Set.Ioc ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T) := by
          ext s
          simp only [Set.mem_Ioc, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, exists_prop]
          constructor
          · intro ⟨hs0, hsn⟩
            have hsi := slabIndex_mem_Ioc hT hs0
            refine ⟨slabIndex T s, ?_, hsi.1, by push_cast; exact hsi.2⟩
            have hlt : (slabIndex T s : ℝ) * T < (n : ℝ) * T :=
              hsi.1.trans_le hsn
            exact_mod_cast (mul_lt_mul_iff_of_pos_right hT).mp hlt
          · rintro ⟨m, hm, hm1, hm2⟩
            refine ⟨lt_of_le_of_lt (by positivity) hm1, hm2.trans ?_⟩
            have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
            exact mul_le_mul_of_nonneg_right hm_le hT.le
        rw [hsub_prev, ae_restrict_biUnion_iff _ (Finset.countable_toSet (Finset.range n))]
        intro m hm
        have hm_lt : m < n := Finset.mem_range.mp hm
        have hut_m := (ih m hm_lt).2.2
        have hmono_m : (volume : Measure ℝ).restrict (Set.Ioc ((m : ℝ) * T)
          (((m + 1 : ℕ) : ℝ) * T)) ≤
            (volume : Measure ℝ).restrict (Set.Ioc 0 T_n) := by
          refine Measure.restrict_mono (fun s hs ↦ ?_) le_rfl
          refine ⟨lt_of_le_of_lt (by positivity) hs.1, hs.2.trans ?_⟩
          have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.le_succ_of_le hm_lt)
          exact mul_le_mul_of_nonneg_right hm_le hT.le
        have hsub_m : (Set.univ : Set ℝ) ×ˢ Set.Ioc ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T) ⊆
            (Set.univ : Set ℝ) ×ˢ Set.Ioc 0 T_n := by
          intro ⟨x, s⟩ ⟨_, hs1, hs2⟩
          refine ⟨trivial, lt_of_le_of_lt (by positivity) hs1, hs2.trans ?_⟩
          have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.le_succ_of_le hm_lt)
          exact mul_le_mul_of_nonneg_right hm_le hT.le
        have hmono_mp : μ_slab m ≤ μStrip T_n := by
          dsimp only [μ_slab]
          rw [μStrip_eq_restrict]
          exact Measure.restrict_mono hsub_m le_rfl
        let μ_m : Measure ℝ := (volume : Measure ℝ).restrict
          (Set.Ioc ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T))
        have hfin_m : IsFiniteMeasure μ_m := ⟨by simp [μ_m]⟩
        have hut_m' : ut =ᵐ[μ_slab m]
            globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr := hut_m
        have hut_wn : (W162.dt w_n) =ᵐ[(volume : Measure ℝ).prod μ_m]
            globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr := by
          have hμ_eq : (volume : Measure ℝ).prod μ_m = μ_slab m := by
            dsimp only [μ_m, μ_slab]
            rw [← Measure.prod_restrict, Measure.restrict_univ]
          rw [hμ_eq]
          filter_upwards [ae_mono hmono_mp hw_n3, hut_m'] with x h1 h2
          exact h1.trans h2
        have hs_swap := Measure.ae_ae_of_ae_prod
          ((Measure.measurePreserving_swap (μ := μ_m) (ν :=
            (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp hut_wn)
        have hmp_m : MeasurePreserving (fun s : ℝ ↦ s - (m : ℝ) * T) μ_m
            ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
          have h1 := (measurePreserving_sub_right (volume : Measure ℝ)
            ((m : ℝ) * T)).restrict_preimage
            (measurableSet_Ioc : MeasurableSet (Set.Ioc 0 T))
          have hpre : (fun s : ℝ ↦ s - (m : ℝ) * T) ⁻¹' Set.Ioc 0 T =
              Set.Ioc ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T) := by
            ext s; simp only [Set.mem_preimage, Set.mem_Ioc]; push_cast
            constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
          rwa [hpre] at h1
        let w_m := slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr m
        let u_m := slabState ha hT b hG hG6 hG6_int hF u₀ h_contr m
        have hfix_m := localStripSol_fixedPoint ha hT b hG hG6 hG6_int hF u_m h_contr
        have hdt_m : W162.dt w_m =
          duhamelUt ha b G G6 hG.integrable hG6 hG6_int hF u_m w_m :=
          congrArg W162.dt hfix_m.symm
        rw [duhamelUt_def] at hdt_m
        have hs_du : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
            stripSliceLp T (W162.dt w_m) t =
              duhamelUtSlice a b ha G G6 hG.integrable hG6 hG6_int hF T u_m w_m t := by
          rw [hdt_m]
          exact stripSliceLp_liftSliceLp_ae _
            (memLp_duhamelUtSlice ha b G G6 hG.integrable hG6 hG6_int hF u_m w_m)
        have hdu_m := hmp_m.quasiMeasurePreserving.ae_eq_comp hs_du
        have hc_wm_ae := hmp_m.quasiMeasurePreserving.tendsto_ae.eventually
          (ae_coeFn_stripSliceLp T (W162.dt w_m))
        dsimp only [μ_m] at hdu_m hc_wm_ae
        change ∀ᵐ s ∂((volume : Measure ℝ).restrict
          (Set.Ioc ((m : ℝ) * T) (((m + 1 : ℕ) : ℝ) * T))), _ at hdu_m
        rw [ae_restrict_iff' measurableSet_Ioc] at hs_swap hdu_m hc_wm_ae ⊢
        filter_upwards [hs_swap, hdu_m, hc_wm_ae,
          (ae_restrict_iff' measurableSet_Ioc).mp
            (ae_mono hmono_m (ae_coeFn_stripSliceLp T_n (W162.dt w_n)))]
          with s hsw hdu hc_wm hc hs_mem
        have hidx : slabIndex T s = m :=
          slabIndex_eq_of_mem_Ioc hT hs_mem.1 (by simpa using hs_mem.2)
        have hdum_s := hdu hs_mem
        dsimp only [Function.comp_apply] at hdum_s
        rw [globalUtSlice_def, hidx, ← hdum_s]
        apply Lp.ext
        filter_upwards [hc hs_mem, hsw hs_mem, hc_wm hs_mem] with x hx1 hx2 hx3
        dsimp only [Function.comp_apply, Prod.swap] at hx2
        rw [hx1, hx3, stripSlice_def, stripSlice_def, hx2, globalSolDt_def]
        have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs_mem.1
        simp only [hs_pos, ↓reduceIte, hidx]
        rfl
    have h_base : h6Value u₀ + ∫ s in (0 : ℝ)..((n : ℝ) * T),
      stripSliceLp T_n (W162.dt w_n) s =
        h6Value (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n) := by
      rw [h6Value_slabState_eq_add_integral ha hT b hG hG6 hG6_int hF u₀ h_contr n]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le (by positivity), ← ae_restrict_iff' measurableSet_Ioc]
      exact hut_prev
    change ∀ᵐ τ ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)), _ = _ at hic_t
    have hslice_shift' := (ae_restrict_iff' measurableSet_Ioc).mp hslice_shift
    rw [ae_restrict_iff' measurableSet_Ioc] at hic_t ⊢
    filter_upwards [hslice_shift', hic_t] with τ hss hic hτ_mem
    obtain ⟨hs1, _, _⟩ := hss hτ_mem
    dsimp only [Function.comp_apply] at hic
    rw [hs1, hic hτ_mem]
    have hint_split :
        (∫ s in (0 : ℝ)..(τ + (n : ℝ) * T), stripSliceLp T_n (W162.dt w_n) s) =
        (∫ s in (0 : ℝ)..((n : ℝ) * T), stripSliceLp T_n (W162.dt w_n) s) +
          ∫ s in ((n : ℝ) * T)..(τ + (n : ℝ) * T), stripSliceLp T_n (W162.dt w_n) s := by
      have hsub1 : Set.uIcc 0 ((n : ℝ) * T) ⊆ Set.uIcc 0 T_n := by
        rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le hT_n.le]
        refine Set.Icc_subset_Icc_right ?_
        dsimp only [T_n]; push_cast; linarith
      have hsub2 : Set.uIcc ((n : ℝ) * T) (τ + (n : ℝ) * T) ⊆ Set.uIcc 0 T_n := by
        rw [Set.uIcc_of_le (by linarith [hτ_mem.1]), Set.uIcc_of_le hT_n.le]
        refine Set.Icc_subset_Icc (by positivity) ?_
        dsimp only [T_n]; push_cast; linarith [hτ_mem.2]
      have hint_all := intervalIntegrable_stripSliceLp hT_n.le (W162.dt w_n)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set hsub1) (hint_all.mono_set hsub2)).symm
    rw [hint_split, ← add_assoc, h_base]
    congr 1
    have hcomp_int := intervalIntegral.integral_comp_add_right
      (fun s : ℝ ↦ stripSliceLp T_n (W162.dt w_n) s) ((n : ℝ) * T)
      (a := (0 : ℝ)) (b := τ)
    simp only [zero_add] at hcomp_int
    rw [← hcomp_int]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hτ_mem.1.le]
    filter_upwards [hslice_shift'] with r hsr hr_mem
    exact (hsr ⟨hr_mem.1, hr_mem.2.trans hτ_mem.2⟩).2.2.symm

private lemma isGlobalSolution_ae_eq_globalSol {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1)
    {u u6 ut : ℝ × ℝ → ℝ}
    (hsol : IsGlobalSolution (a := a) b G hG.integrable hF u₀ u u6 ut) :
    (u =ᵐ[μHalfSpace] globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr) ∧
    (u6 =ᵐ[μHalfSpace] globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr) ∧
    (ut =ᵐ[μHalfSpace] globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr) := by
  let μ_slab : ℕ → Measure (ℝ × ℝ) := fun n ↦
    ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (Set.univ ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T))
  have hslab_ind : ∀ n : ℕ,
      (u =ᵐ[μ_slab n] globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr) ∧
      (u6 =ᵐ[μ_slab n] globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr) ∧
      (ut =ᵐ[μ_slab n] globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        obtain ⟨w_shift, hsu, hsu6, hsut, hshift_sol⟩ :=
          shifted_slab_isSolutionOnStrip ha hT b hG hG6 hG6_int hF u₀ h_contr hsol n ih
        have hw_eq : w_shift = slabSol ha hT b hG hG6 hG6_int hF u₀ h_contr n :=
          (theorem_1_3 ha hT b hG hG6 hG6_int hF
            (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n) h_contr).1.unique
            ((duhamelOp_fixedPoint_iff_isSolutionOnStrip (a := a) ha hT.le b G G6
              hG.integrable hG6 hG6_int hF _ w_shift).mpr hshift_sol)
            (localStripSol_fixedPoint ha hT b hG hG6 hG6_int hF
              (slabState ha hT b hG hG6 hG6_int hF u₀ h_contr n) h_contr)
        let τ_back : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.2 - (n : ℝ) * T)
        have hmp_back : MeasurePreserving τ_back (μ_slab n) (μStrip T) := by
          dsimp only [μ_slab, τ_back]
          rw [μStrip_eq_restrict]
          have h1' := ((MeasurePreserving.id (volume : Measure ℝ)).prod
            (measurePreserving_sub_right (volume : Measure ℝ) ((n : ℝ) * T))).restrict_preimage
            (s := Set.univ ×ˢ Set.Ioc 0 T) (MeasurableSet.univ.prod measurableSet_Ioc)
          have hpre : (fun q : ℝ × ℝ ↦ (q.1, q.2 - (n : ℝ) * T)) ⁻¹'
              (Set.univ ×ˢ Set.Ioc 0 T) =
              Set.univ ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T) := by
            ext ⟨x, t⟩
            simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioc]
            push_cast
            constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
          change MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1, q.2 - (n : ℝ) * T))
            ((volume.prod volume).restrict
              ((fun q : ℝ × ℝ ↦ (q.1, q.2 - (n : ℝ) * T)) ⁻¹' (Set.univ ×ˢ Set.Ioc 0 T)))
            ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioc 0 T)) at h1'
          rwa [hpre] at h1'
        have h1_back := hmp_back.quasiMeasurePreserving.ae_eq_comp hsu
        have h2_back := hmp_back.quasiMeasurePreserving.ae_eq_comp hsu6
        have h3_back := hmp_back.quasiMeasurePreserving.ae_eq_comp hsut
        have hu_back : (fun q : ℝ × ℝ ↦ (W162.val w_shift) (τ_back q)) =ᵐ[μ_slab n] u := by
          refine h1_back.trans ?_
          refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc)
            fun ⟨x, t⟩ _ ↦ ?_
          dsimp only [Function.comp_apply, τ_back]
          ring_nf
        have hu6_back : (fun q : ℝ × ℝ ↦ (W162.dx6 w_shift) (τ_back q)) =ᵐ[μ_slab n] u6 := by
          refine h2_back.trans ?_
          refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc)
            fun ⟨x, t⟩ _ ↦ ?_
          dsimp only [Function.comp_apply, τ_back]
          ring_nf
        have hut_back : (fun q : ℝ × ℝ ↦ (W162.dt w_shift) (τ_back q)) =ᵐ[μ_slab n] ut := by
          refine h3_back.trans ?_
          refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc)
            fun ⟨x, t⟩ _ ↦ ?_
          dsimp only [Function.comp_apply, τ_back]
          ring_nf
        refine ⟨hu_back.symm.trans ?_, hu6_back.symm.trans ?_, hut_back.symm.trans ?_⟩
        · refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc)
            fun ⟨x, t⟩ ⟨_, ht1, ht2⟩ ↦ ?_
          have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht1
          have hidx : slabIndex T t = n := slabIndex_eq_of_mem_Ioc hT ht1 (by simpa using ht2)
          dsimp only [Function.comp_apply, τ_back]
          rw [globalSolVal_def]
          simp only [ht_pos, ↓reduceIte, hidx, hw_eq]
        · refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc)
            fun ⟨x, t⟩ ⟨_, ht1, ht2⟩ ↦ ?_
          have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht1
          have hidx : slabIndex T t = n := slabIndex_eq_of_mem_Ioc hT ht1 (by simpa using ht2)
          dsimp only [Function.comp_apply, τ_back]
          rw [globalSolDx6_def]
          simp only [ht_pos, ↓reduceIte, hidx, hw_eq]
        · refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc)
            fun ⟨x, t⟩ ⟨_, ht1, ht2⟩ ↦ ?_
          have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht1
          have hidx : slabIndex T t = n := slabIndex_eq_of_mem_Ioc hT ht1 (by simpa using ht2)
          dsimp only [Function.comp_apply, τ_back]
          rw [globalSolDt_def]
          simp only [ht_pos, ↓reduceIte, hidx, hw_eq]
  have hunion : (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) =
      ⋃ n : ℕ, (Set.univ : Set ℝ) ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T) := by
    ext ⟨x, t⟩
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ht
      exact ⟨slabIndex T t, (slabIndex_mem_Ioc hT ht).1, by simpa using (slabIndex_mem_Ioc hT ht).2⟩
    · rintro ⟨n, hn1, _⟩
      exact lt_of_le_of_lt (by positivity) hn1
  have hμ_half : μHalfSpace = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (Set.univ ×ˢ Set.Ioi 0) := μHalfSpace_eq_restrict
  refine ⟨?_, ?_, ?_⟩
  · rw [hμ_half, hunion]
    change ∀ᵐ p ∂(((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (⋃ n : ℕ, (Set.univ : Set ℝ) ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T))),
      u p = globalSolVal ha hT b hG hG6 hG6_int hF u₀ h_contr p
    rw [ae_restrict_iUnion_iff]
    exact fun n ↦ (hslab_ind n).1
  · rw [hμ_half, hunion]
    change ∀ᵐ p ∂(((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (⋃ n : ℕ, (Set.univ : Set ℝ) ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T))),
      u6 p = globalSolDx6 ha hT b hG hG6 hG6_int hF u₀ h_contr p
    rw [ae_restrict_iUnion_iff]
    exact fun n ↦ (hslab_ind n).2.1
  · rw [hμ_half, hunion]
    change ∀ᵐ p ∂(((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (⋃ n : ℕ, (Set.univ : Set ℝ) ×ˢ Set.Ioc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T))),
      ut p = globalSolDt ha hT b hG hG6 hG6_int hF u₀ h_contr p
    rw [ae_restrict_iUnion_iff]
    exact fun n ↦ (hslab_ind n).2.2

/-- **Uniqueness of global solutions on $\mathbb{R} \times \mathbb{R}^+$**: any two global
solutions $(u, u_6, u_t)$ and $(u', u_6', u_t')$ in
$W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$ with the same initial datum
$u_0 \in H^6(\mathbb{R})$ coincide almost everywhere on $\mathbb{R} \times \mathbb{R}^+$. -/
theorem globalSolution_ae_eq {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1)
    {u u6 ut u' u6' ut' : ℝ × ℝ → ℝ}
    (hsol₁ : IsGlobalSolution (a := a) b G hG.integrable hF u₀ u u6 ut)
    (hsol₂ : IsGlobalSolution (a := a) b G hG.integrable hF u₀ u' u6' ut') :
    (u =ᵐ[μHalfSpace] u') ∧ (u6 =ᵐ[μHalfSpace] u6') ∧ (ut =ᵐ[μHalfSpace] ut') := by
  have h1 := isGlobalSolution_ae_eq_globalSol ha hT b hG hG6 hG6_int hF u₀ h_contr hsol₁
  have h2 := isGlobalSolution_ae_eq_globalSol ha hT b hG hG6 hG6_int hF u₀ h_contr hsol₂
  exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.trans h2.2.2.symm⟩

/-- **Corollary 1.4 (`main.tex:394-400`, `main.tex:1059-1067`)**: under the hypotheses of
Theorem 1.3, the nonlocal reaction-diffusion initial-value problem
admits a unique global solution in
$W^{1,(6,2)}_{\mathrm{loc}}(\mathbb{R} \times \mathbb{R}^+)$. Moreover, if the intersection of
supports $\mathrm{supp}\widehat{F(0, \cdot)} \cap \mathrm{supp}\widehat{G}$ has
positive Lebesgue measure on $\mathbb{R}$, then this global solution does not vanish identically
(almost everywhere) on $\mathbb{R} \times \mathbb{R}^+$. -/
theorem corollary_1_4 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (b : ℝ) {G : ℝ → ℝ} (hG : Assumption11 G)
    {G6 : ℝ → ℝ} (hG6 : HasWeakIterDeriv1D 6 G G6) (hG6_int : Integrable G6 volume)
    {F : ℝ → ℝ → ℝ} (hF : Assumption12 F) (u₀ : SpaceH6)
    (h_contr : contractionConst a b (kernelQ G G6) hF.l T < 1) :
    (∃ u u6 ut : ℝ × ℝ → ℝ,
      IsGlobalSolution (a := a) b G hG.integrable hF u₀ u u6 ut) ∧
    (∀ u u6 ut u' u6' ut' : ℝ × ℝ → ℝ,
      IsGlobalSolution (a := a) b G hG.integrable hF u₀ u u6 ut →
      IsGlobalSolution (a := a) b G hG.integrable hF u₀ u' u6' ut' →
      (u =ᵐ[μHalfSpace] u') ∧ (u6 =ᵐ[μHalfSpace] u6') ∧ (ut =ᵐ[μHalfSpace] ut')) ∧
    ((0 : ℝ≥0∞) < MeasureTheory.volume
        { p : ℝ |
          fourier1DRealLp (nemytskiiSliceLp hF (MemLp.zero (p := 2) (μ := volume))) p ≠ 0 ∧
            fourier1DReal G p ≠ 0 } →
      ∀ u u6 ut : ℝ × ℝ → ℝ,
        IsGlobalSolution (a := a) b G hG.integrable hF u₀ u u6 ut →
        ¬ (u =ᵐ[μHalfSpace] 0)) := by
  refine ⟨⟨_, _, _, isGlobalSolution_globalSol ha hT b hG hG6 hG6_int hF u₀ h_contr⟩,
    fun _ _ _ _ _ _ h1 h2 ↦ globalSolution_ae_eq ha hT b hG hG6 hG6_int hF u₀ h_contr h1 h2,
    ?_⟩
  intro hsupp_pos u u6 ut hsol hu_zero
  obtain ⟨hu, hu6, hut, hw, hstrip⟩ := hsol.2 T hT
  let w : W162 T := W162.mk' (hu.toLp u) (hu6.toLp u6) (hut.toLp ut) hw
  have hmono : μStrip T ≤ μHalfSpace := by
    rw [μStrip_def, μHalfSpace_def]
    exact Measure.prod_mono le_rfl (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
  have hw_val_zero : (W162.val w) =ᵐ[μStrip T] 0 :=
    (hu.coeFn_toLp : (W162.val w) =ᵐ[μStrip T] u).trans (ae_mono hmono hu_zero)
  let μ_T : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hfin_T : IsFiniteMeasure μ_T := ⟨by simp [μ_T]⟩
  have hslice_zero : ∀ᵐ t ∂μ_T, stripSliceLp T (W162.val w) t = 0 := by
    have hswap := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ_T) (ν :=
        (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp hw_val_zero)
    filter_upwards [hswap, ae_coeFn_stripSliceLp T (W162.val w)] with t ht1 ht2
    apply Lp.ext
    filter_upwards [ht1, ht2, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx1 hx2 hx0
    change (stripSliceLp T (W162.val w) t) x = (W162.val w) (x, t) at hx2
    rw [hx2, hx0]; exact hx1
  rw [isSolutionOnStrip_iff] at hstrip
  have hut_int := intervalIntegrable_stripSliceLp hT.le (W162.dt w)
  have hint_ind : Integrable ((Set.Ioc 0 T).indicator (stripSliceLp T (W162.dt w))) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hut_int).integrable_indicator
      measurableSet_Ioc
  let primFn : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun t ↦
    h6Value u₀ + ∫ s in (0 : ℝ)..t, (Set.Ioc 0 T).indicator (stripSliceLp T (W162.dt w)) s
  have hprim_cont : Continuous primFn :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hint_ind.intervalIntegrable) 0)
  have hprim_eq_on : ∀ t ∈ Set.Icc 0 T,
      primFn t = h6Value u₀ + ∫ s in (0 : ℝ)..t, stripSliceLp T (W162.dt w) s := by
    intro t ht
    dsimp only [primFn]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht.1]
    filter_upwards with s hs
    exact Set.indicator_of_mem
      (Set.mem_Ioc.mpr ⟨(Set.mem_Ioc.mp hs).1, (Set.mem_Ioc.mp hs).2.trans ht.2⟩) _
  have hprim_ae : ∀ᵐ t ∂μ_T, primFn t = 0 := by
    have h1 := hslice_zero
    have h2 := hstrip.2
    dsimp only [μ_T] at h1 ⊢
    rw [ae_restrict_iff' measurableSet_Ioc] at h1 h2 ⊢
    filter_upwards [h1, h2] with t ht0 htic ht_mem
    rw [hprim_eq_on t (Set.Ioc_subset_Icc_self ht_mem), ← htic ht_mem, ht0 ht_mem]
  have hprim_zero : ∀ t ∈ Set.Icc 0 T, primFn t = 0 := by
    have hioo : Set.EqOn primFn 0 (Set.Ioo 0 T) := by
      intro t₀ ht₀
      by_contra hne
      have hopen_nz : IsOpen { t : ℝ | primFn t ≠ 0 } :=
        isOpen_ne.preimage hprim_cont
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
        (hopen_nz.inter isOpen_Ioo) t₀ ⟨hne, ht₀⟩
      have hpos_vol : (0 : ℝ≥0∞) < MeasureTheory.volume (Metric.ball t₀ r) := by
        rw [Real.volume_ball]
        exact ENNReal.ofReal_pos.mpr (by positivity)
      have hzero_vol : MeasureTheory.volume (Metric.ball t₀ r) = 0 := by
        have hsub_null : Metric.ball t₀ r ⊆
            { t : ℝ | t ∈ Set.Ioc 0 T ∧ primFn t ≠ 0 } := by
          intro t ht
          obtain ⟨h1, h2⟩ := hr_sub ht
          exact ⟨⟨h2.1, h2.2.le⟩, h1⟩
        refine measure_mono_null hsub_null ?_
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff] at hprim_ae
        convert hprim_ae using 2
        ext t
        simp [and_assoc]
      exact hpos_vol.ne' hzero_vol
    have hcl : Set.Icc 0 T ⊆ closure (Set.Ioo 0 T) := by
      rw [closure_Ioo hT.ne]
    intro t ht
    exact hioo.closure hprim_cont continuous_const (hcl ht)
  have hu0_zero : h6Value u₀ = 0 := by
    have h0 := hprim_zero 0 ⟨le_rfl, hT.le⟩
    rw [hprim_eq_on 0 ⟨le_rfl, hT.le⟩] at h0
    simpa using h0
  have hint_T_zero : (∫ s in (0 : ℝ)..T, stripSliceLp T (W162.dt w) s) = 0 := by
    have hT0 := hprim_zero T ⟨hT.le, le_rfl⟩
    rw [hprim_eq_on T ⟨hT.le, le_rfl⟩, hu0_zero, zero_add] at hT0
    exact hT0
  let g₀ : Lp ℝ 2 (volume : Measure ℝ) :=
    nemytskiiSliceLp hF (MemLp.zero (p := 2) (μ := volume))
  let c₀ : Lp ℝ 2 (volume : Measure ℝ) := realConvLp hG.integrable g₀
  have hf0 : fourier1DRealLp (0 : Lp ℝ 2 (volume : Measure ℝ)) = 0 := by
    rw [fourier1DRealLp_def]
    have hcomp0 : Complex.ofRealCLM.compLp (0 : Lp ℝ 2 (volume : Measure ℝ)) = 0 := by
      apply Lp.ext
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (0 : Lp ℝ 2 (volume : Measure ℝ)),
        Lp.coeFn_zero ℝ 2 (volume : Measure ℝ), Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
        with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]; simp
    rw [hcomp0, map_zero]
  have hdt_const : ∀ᵐ t ∂μ_T, stripSliceLp T (W162.dt w) t = c₀ := by
    filter_upwards [hslice_zero, hstrip.1, ae_fourier1DRealLp_dx6_eq hT.le w]
      with t hval0 hpde hdx6_hat
    have hdx6_zero : stripSliceLp T (W162.dx6 w) t = 0 := by
      have hhat0 : fourier1DRealLp (stripSliceLp T (W162.dx6 w) t) = 0 := by
        apply Lp.ext
        filter_upwards [hdx6_hat, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp1 hp0
        have hv0 : fourier1DRealLp (stripSliceLp T (W162.val w) t) p = 0 := by
          rw [hval0, hf0]; simp
        rw [hp1, hv0, mul_zero]; simp
      have hcomp0 : Complex.ofRealCLM.compLp (stripSliceLp T (W162.dx6 w) t) = 0 :=
        fourier1DLp.injective (by rw [← fourier1DRealLp_def, hhat0, map_zero])
      apply Lp.ext
      filter_upwards [Lp.ext_iff.mp hcomp0, Complex.ofRealCLM.coeFn_compLp
        (stripSliceLp T (W162.dx6 w) t), Lp.coeFn_zero ℂ 2 volume,
        Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2 hx3 hx4
      have hc0 : ((stripSliceLp T (W162.dx6 w) t) x : ℂ) = 0 := by
        calc ((stripSliceLp T (W162.dx6 w) t) x : ℂ)
            = (Complex.ofRealCLM.compLp (stripSliceLp T (W162.dx6 w) t)) x := by
                rw [hx2, Complex.ofRealCLM_apply]
          _ = 0 := by rw [hx1, hx3, Pi.zero_apply]
      rw [Complex.ofReal_eq_zero.mp hc0, hx4, Pi.zero_apply]
    have hfreq0 : freqFirstOfPair
        (fourier1DRealLp (stripSliceLp T (W162.val w) t))
        (fourier1DRealLp (stripSliceLp T (W162.dx6 w) t)) = 0 := by
      rw [hval0, hdx6_zero, hf0]
      apply Lp.ext
      filter_upwards [coeFn_freqFirstOfPair (0 : Lp ℂ 2 volume) (0 : Lp ℂ 2 volume)
        (.of_forall fun p ↦ by simp), Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp1 hp0
      rw [hp1, hp0]; simp
    have hnem_eq : nemytskiiSliceLp hF (Lp.memLp (stripSliceLp T (W162.val w) t)) = g₀ := by
      apply Lp.ext
      dsimp only [g₀]
      rw [nemytskiiSliceLp_def, nemytskiiSliceLp_def]
      filter_upwards
        [(memLp_nemytskiiSlice hF (Lp.memLp (stripSliceLp T (W162.val w) t))).coeFn_toLp,
          (memLp_nemytskiiSlice hF (MemLp.zero (p := 2) (μ := volume))).coeFn_toLp,
          Lp.ext_iff.mp hval0, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2 hxv hxz
      rw [hx1, hx2, nemytskiiSlice_def, nemytskiiSlice_def, hxv, hxz]
    refine hpde.trans ?_
    have h1 : stripSliceLp T (W162.dx6 w) t = 0 := hdx6_zero
    have h2 : invFourierRealSlice
        (freqFirstOfPair
          (fourier1DRealLp (stripSliceLp T (W162.val w) t))
          (fourier1DRealLp (stripSliceLp T (W162.dx6 w) t))) = 0 := by
      rw [hfreq0, invFourierRealSlice_def, map_zero]
      apply Lp.ext
      filter_upwards [Complex.reCLM.coeFn_compLp (0 : Lp ℂ 2 volume),
        Lp.coeFn_zero ℂ 2 volume, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]; simp
    have h3 : a • stripSliceLp T (W162.val w) t = 0 := by rw [hval0, smul_zero]
    have h4 : realConvLp hG.integrable (nemytskiiSliceLp hF
        (Lp.memLp (stripSliceLp T (W162.val w) t))) = c₀ :=
      congrArg (realConvLp hG.integrable) hnem_eq
    change stripSliceLp T (W162.dx6 w) t +
        b • invFourierRealSlice (freqFirstOfPair
          (fourier1DRealLp (stripSliceLp T (W162.val w) t))
          (fourier1DRealLp (stripSliceLp T (W162.dx6 w) t))) +
        a • stripSliceLp T (W162.val w) t +
        realConvLp hG.integrable (nemytskiiSliceLp hF
          (Lp.memLp (stripSliceLp T (W162.val w) t))) = c₀
    rw [h2, h1, h3, h4, smul_zero, add_zero, add_zero, zero_add]
  have hc₀_zero : c₀ = 0 := by
    have h1 : (∫ s in (0 : ℝ)..T, stripSliceLp T (W162.dt w) s) =
        ∫ _ in (0 : ℝ)..T, c₀ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hT.le, ← ae_restrict_iff' measurableSet_Ioc]
      exact hdt_const
    rw [hint_T_zero, intervalIntegral.integral_const, sub_zero] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left hT.ne'
  have hprod_ae : ∀ᵐ p : ℝ,
      fourier1DReal G p * fourier1DRealLp g₀ p = 0 := by
    have hfour0 : fourier1DRealLp c₀ = 0 := by rw [hc₀_zero]; exact hf0
    filter_upwards [coeFn_fourier1DRealLp_realConv_ae hG.integrable g₀,
      Lp.ext_iff.mp hfour0, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp1 hp0 hpz
    rw [hp0, hpz, Pi.zero_apply] at hp1
    have hpi_ne : (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    have hmul : (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
        (fourier1DReal G p * fourier1DRealLp g₀ p) = 0 := by
      linear_combination -hp1
    exact (mul_eq_zero.mp hmul).resolve_left hpi_ne
  have hmeas_zero : MeasureTheory.volume
      { p : ℝ | fourier1DRealLp g₀ p ≠ 0 ∧ fourier1DReal G p ≠ 0 } = 0 := by
    rw [ae_iff] at hprod_ae
    refine measure_mono_null (fun p hp ↦ ?_) hprod_ae
    simp only [Set.mem_ofPred_eq, mul_eq_zero, not_or] at hp ⊢
    exact ⟨hp.2, hp.1⟩
  exact hsupp_pos.ne' hmeas_zero

end Papers.arxiv_2504_10628

end
