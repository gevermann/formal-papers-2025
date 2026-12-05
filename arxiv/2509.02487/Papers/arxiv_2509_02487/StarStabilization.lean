module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayur Sawant, Abdelhamid Tayebi,
   "Constrained Stabilization on the n-Sphere with Conic and Star-shaped Constraints",
   arXiv:2509.02487v1, https://arxiv.org/abs/2509.02487v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02487.ConicNavigation
public import Papers.arxiv_2509_02487.StarSingularReachability

/-!
# Almost Global Stabilization with Star-Shaped Constraints (Theorem 2, Remark 6, Section 7.3)

This module completes the star-shaped obstacle avoidance and stabilization analysis of
`arXiv:2509.02487` (`main.tex`, Section 5.3, Section 7.3, and
Appendix A.9):

1. **Main Stabilization Theorem (Theorem 2, `\label{main_theorem}`)**
   (`Papers.«arxiv-2509.02487».star_lyapunovStable_xd`,
   `Papers.«arxiv-2509.02487».star_stabilization_mainTheorem`): under Assumptions 1 and 2
   (`NonOverlappingConstraints` and `SufficientSeparation`), there exists `κ_bar > 0` such that
   for every `κ > κ_bar`, the closed-loop system renders `M₀` forward invariant, makes `x_d`
   Lyapunov stable over `M₀`, and renders `x_d` almost globally attractive over `M₀`.
2. **Conic-to-star specialization (Remark 6, `\label{remark:which_one_is_better_and_why}`)**
   (`Papers.«arxiv-2509.02487».conicObstacle_mem_starCenterSet_inter_interior`,
   `Papers.«arxiv-2509.02487».ConicNavigationParams.toStarControlParams`,
   `Papers.«arxiv-2509.02487».conicParams_star_stabilization_of_sufficientSeparation`).
3. **Non-vacuity witness on `S³` (Section 7.3, `\label{set_O_0_definition}`)**
   (`Papers.«arxiv-2509.02487».section73StarBaseSet`,
   `Papers.«arxiv-2509.02487».section73StarAmbientSet`,
   `Papers.«arxiv-2509.02487».section73StarObstacle`,
   `Papers.«arxiv-2509.02487».section73StarParams`,
   `Papers.«arxiv-2509.02487».section73_star_stabilization`): explicit `3`-dimensional `L^{0.4}`
   star-shaped obstacle projected onto `S³ ⊂ EuclideanSpace ℝ (Fin 4)` satisfying all hypotheses
   of Theorem 2.

## Main declarations

- `Papers.«arxiv-2509.02487».star_lyapunovStable_xd`
- `Papers.«arxiv-2509.02487».star_stabilization_mainTheorem`
- `Papers.«arxiv-2509.02487».conicObstacle_mem_starCenterSet_inter_interior`
- `Papers.«arxiv-2509.02487».ConicNavigationParams.toStarControlParams`
- `Papers.«arxiv-2509.02487».conicParams_star_stabilization_of_sufficientSeparation`
- `Papers.«arxiv-2509.02487».section73StarBaseSet`,
  `Papers.«arxiv-2509.02487».section73StarAmbientSet`,
  `Papers.«arxiv-2509.02487».section73StarObstacle`,
  `Papers.«arxiv-2509.02487».section73StarParams`,
  `Papers.«arxiv-2509.02487».section73_star_stabilization`

## Source correspondence

- `main.tex`: Theorem 2 (`\label{main_theorem}`, Section 5.3),
  Remark 6 (`\label{remark:which_one_is_better_and_why}`, Section 5.3), `L^{0.4}` star-shaped
  obstacle construction on `S³` (`\label{set_O_0_definition}`, Section 7.3), and Appendix A.9
  (`\label{proof:main_theorem}`).
-/

@[expose] public section

open Filter MeasureTheory Measure Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2509_02487

/-! ### Main Stabilization Theorem (Theorem 2, `\label{main_theorem}`) -/

section MainTheorem2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

private lemma inner_self_eq_one (x : sphere (0 : E) 1) : ⟪(x : E), (x : E)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

private lemma dist_sphere_sq_eq (a b : sphere (0 : E) 1) :
    dist a b ^ 2 = 2 * sphericalSep (a : E) (b : E) := by
  rw [Subtype.dist_eq, dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right, inner_sub_right, inner_self_eq_one a, inner_self_eq_one b,
    sphericalSep_apply, real_inner_comm (b : E) (a : E)]
  ring

private lemma starFunnelR_withKappa (P : StarControlParams E ι) (κ' : ℝ) (hκ' : 0 < κ') (k : ι) :
    starFunnelR (P.withKappa κ' hκ') k = starFunnelR P k := by
  have hact : k ∈ starActiveIndexSet (P.withKappa κ' hκ') ↔ k ∈ starActiveIndexSet P := by
    simp only [mem_starActiveIndexSet, StarControlParams.withKappa_xd,
      StarControlParams.withKappa_U, StarControlParams.withKappa_ε]
  have hgeo : ∀ y,
      starGeodesicUnion (P.withKappa κ' hκ') k y = starGeodesicUnion P k y := fun y ↦ by
    simp only [starGeodesicUnion_def, StarControlParams.withKappa_U, StarControlParams.withKappa_ε]
  by_cases hk : k ∈ starActiveIndexSet P
  · rw [starFunnelR_eq_of_mem_active (hact.2 hk), starFunnelR_eq_of_mem_active hk, hgeo]
    rfl
  · rw [starFunnelR_eq_of_notMem_active (mt hact.1 hk), starFunnelR_eq_of_notMem_active hk, hgeo]
    rfl

private lemma sufficientSeparation_withKappa (P : StarControlParams E ι)
    (hsep : SufficientSeparation P) (κ' : ℝ) (hκ' : 0 < κ') :
    SufficientSeparation (P.withKappa κ' hκ') := by
  rw [sufficientSeparation_def]
  intro i j hij
  rw [starFunnelR_withKappa, starFunnelR_withKappa]
  exact (sufficientSeparation_def P).1 hsep i j hij

private lemma dist_neg_self_sphere_eq_two (x : sphere (0 : E) 1) :
    dist (-x) x = 2 := by
  rw [Subtype.dist_eq, coe_neg_sphere, dist_eq_norm, neg_sub_left, norm_neg,
    ← two_smul ℝ (x : E), norm_smul, Real.norm_of_nonneg zero_le_two,
    norm_eq_of_mem_sphere x, mul_one]

/-- **Lyapunov stability of `P.xd` over `M₀` (`main.tex`, Appendix A.9, lines 1169–1175)**:
for every `ε' > 0`, trajectories initialized in `M₀` sufficiently close to `P.xd` remain within
`ε'` of `P.xd` for all `t ≥ 0`. -/
theorem star_lyapunovStable_xd [CompleteSpace E] (P : StarControlParams E ι) :
    ∀ ε' > 0, ∃ δ' > 0, ∀ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U),
      dist x₀ P.xd < δ' → ∀ t ≥ (0 : ℝ), dist (starFlow P t x₀) P.xd < ε' := by
  intro ε' hε'0
  by_cases hemp : IsEmpty ι
  · refine ⟨min ε' 1, lt_min hε'0 zero_lt_one, fun x₀ _ hx₀_d t ht ↦ ?_⟩
    by_cases hxd : x₀ = P.xd
    · subst hxd; rw [starFlow_xd, dist_self]; exact hε'0
    · have hxnxd : x₀ ≠ -P.xd := fun h ↦ by
        rw [h, dist_neg_self_sphere_eq_two] at hx₀_d
        linarith [min_le_right ε' 1]
      have hMε : ∀ s ∈ Icc 0 t,
          starFlow P s x₀ ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := fun s _ ↦ by
        simp [erodedFreeSpace_def, combinedUnsafeSet_def]
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp only [starFlow_zero]; exact lt_of_lt_of_le hx₀_d (min_le_left ε' 1)
      · have hanti := star_radialSep_strictAntiOn_erodedFreeSpace_eps P hxd hxnxd ht
          hMε ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht_pos
        simp only [starFlow_zero] at hanti
        have hsq1 := dist_sphere_sq_eq (starFlow P t x₀) P.xd
        have hsq0 := dist_sphere_sq_eq x₀ P.xd
        have hd_lt : dist (starFlow P t x₀) P.xd < dist x₀ P.xd :=
          (sq_lt_sq₀ dist_nonneg dist_nonneg).1 (by linarith)
        exact hd_lt.trans (lt_of_lt_of_le hx₀_d (min_le_left ε' 1))
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨i₀⟩ := hemp
    have hU_ne : (combinedUnsafeSet P.U).Nonempty :=
      ⟨P.g i₀, mem_combinedUnsafeSet.2 ⟨i₀, (P.hg_star i₀).1.1⟩⟩
    have hxd_sep_gt : P.ε < sphericalSetSep P.xd (combinedUnsafeSet P.U) := by
      have hnot := P.hxd_safe; rw [mem_dilation] at hnot; push Not at hnot; exact hnot hU_ne
    set ρ := min (min ε' 1) (sphericalSetSep P.xd (combinedUnsafeSet P.U) - P.ε)
    have hρ_pos : 0 < ρ := lt_min (lt_min hε'0 zero_lt_one) (sub_pos.2 hxd_sep_gt)
    refine ⟨ρ / 2, half_pos hρ_pos, fun x₀ hx₀ hx₀_d t ht ↦ ?_⟩
    by_cases hxd : x₀ = P.xd
    · subst hxd; rw [starFlow_xd, dist_self]; exact hε'0
    · suffices h_le_rho : ∀ s ∈ Icc 0 t, dist (starFlow P s x₀) P.xd < ρ / 2 from
        lt_of_lt_of_le (h_le_rho t ⟨ht, le_rfl⟩)
          (le_trans (half_lt_self hρ_pos).le
            ((min_le_left _ _).trans (min_le_left _ _)))
      by_contra! hex
      obtain ⟨s₁, hs₁, hs₁_ge⟩ := hex
      have hflow_cont : Continuous (fun s : ℝ ↦ starFlow P s x₀) :=
        (continuous_starFlow P).comp (continuous_id.prodMk continuous_const)
      let bad : Set ℝ := Icc 0 t ∩ (fun s ↦ dist (starFlow P s x₀) P.xd) ⁻¹' Ici (ρ / 2)
      have hbad_closed : IsClosed bad := isClosed_Icc.inter
        (isClosed_Ici.preimage (hflow_cont.dist continuous_const))
      have hbad_ne : bad.Nonempty := ⟨s₁, hs₁, hs₁_ge⟩
      have hbad_bdd : BddBelow bad := ⟨0, fun _ h ↦ h.1.1⟩
      set sStar := sInf bad
      have hsStar_mem : sStar ∈ bad := hbad_closed.csInf_mem hbad_ne hbad_bdd
      have hsStar_pos : 0 < sStar := lt_of_le_of_ne hsStar_mem.1.1 fun h0 ↦ by
        have h1 : ρ / 2 ≤ dist (starFlow P sStar x₀) P.xd := hsStar_mem.2
        rw [← h0, starFlow_zero] at h1
        exact not_lt_of_ge h1 hx₀_d
      have hdist_lt_Ico : ∀ s ∈ Ico 0 sStar, dist (starFlow P s x₀) P.xd ≤ ρ / 2 := fun s hs ↦ by
        by_contra! hgt
        exact not_lt_of_ge (csInf_le hbad_bdd ⟨⟨hs.1, hs.2.le.trans hsStar_mem.1.2⟩, hgt.le⟩)
          hs.2
      have hdist_le : ∀ s ∈ Icc 0 sStar, dist (starFlow P s x₀) P.xd ≤ ρ / 2 := by
        have hcl : closure (Ico 0 sStar) ⊆ {s | dist (starFlow P s x₀) P.xd ≤ ρ / 2} :=
          (isClosed_le (hflow_cont.dist continuous_const) continuous_const).closure_subset_iff.2
            hdist_lt_Ico
        rw [closure_Ico hsStar_pos.ne] at hcl
        exact hcl
      have hMε_Icc : ∀ s ∈ Icc 0 sStar,
          starFlow P s x₀ ∈ erodedFreeSpace P.ε (combinedUnsafeSet P.U) := by
        intro s hs
        have hsM₀ := star_forwardInvariant_erodedFreeSpace_flow P hx₀ hs.1
        refine ⟨hsM₀.1, fun a ha ↦ ?_⟩
        have hlip := (lipschitzWith_sInf_sphericalSep hU_ne).dist_le_mul
          (starFlow P s x₀ : E) (P.xd : E)
        simp only [NNReal.coe_one, one_mul] at hlip
        have hd_lt : dist (starFlow P s x₀ : E) (P.xd : E) <
            sphericalSetSep P.xd (combinedUnsafeSet P.U) - P.ε :=
          lt_of_le_of_lt (hdist_le s hs) (lt_of_lt_of_le (half_lt_self hρ_pos) (min_le_right _ _))
        have habs := abs_le.1 (Real.dist_eq
          (sphericalSetSep (starFlow P s x₀) (combinedUnsafeSet P.U))
          (sphericalSetSep P.xd (combinedUnsafeSet P.U)) ▸ hlip)
        exact le_trans (by linarith [habs.1]) (sphericalSetSep_le_of_mem ha)
      have hxnxd : x₀ ≠ -P.xd := fun h ↦ by
        rw [h, dist_neg_self_sphere_eq_two] at hx₀_d
        have hrho_le : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have hanti := star_radialSep_strictAntiOn_erodedFreeSpace_eps P hxd hxnxd hsStar_mem.1.1
        hMε_Icc ⟨le_rfl, hsStar_mem.1.1⟩ ⟨hsStar_mem.1.1, le_rfl⟩ hsStar_pos
      simp only [starFlow_zero] at hanti
      have hsq1 := dist_sphere_sq_eq (starFlow P sStar x₀) P.xd
      have hsq0 := dist_sphere_sq_eq x₀ P.xd
      have hd_lt_d : dist (starFlow P sStar x₀) P.xd < dist x₀ P.xd :=
        (sq_lt_sq₀ dist_nonneg dist_nonneg).1 (by linarith)
      have hsStar_ge : ρ / 2 ≤ dist (starFlow P sStar x₀) P.xd := hsStar_mem.2
      linarith

private lemma star_eventually_notMem_starFunnelUnion [FiniteDimensional ℝ E] [Finite ι]
    (P : StarControlParams E ι) (hsep : SufficientSeparation P)
    (κ_fn : ι → ℝ)
    (hκ_fn : ∀ i : ι, ∀ {κ' : ℝ} (hκ' : 0 < κ'), κ_fn i < κ' →
      let P' := P.withKappa κ' hκ'
      ∀ {x₀ : sphere (0 : E) 1}, x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) →
        ∀ {t₁ : ℝ}, 0 ≤ t₁ →
          starFlow P' t₁ x₀ ∈ starFunnelR P i \ starZSet P i →
          (i ∈ starActiveIndexSet P →
            ∃ t₂ ≥ t₁, ∃ γ > 0,
              starFlow P' t₂ x₀ ∈ projSet P.xd (starFunnelR P i) ∧
              (∀ t ∈ Icc t₁ t₂, starFlow P' t x₀ ∈ starFunnelR P i) ∧
              (∀ t ∈ Ioc t₂ (t₂ + γ), starFlow P' t x₀ ∈
                erodedFreeSpace 0 (combinedUnsafeSet P.U) \ starFunnelR P i)) ∧
          (i ∉ starActiveIndexSet P →
            ∃ t₂ > t₁,
              starFlow P' t₂ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U) \ starFunnelR P i ∧
              ∀ t ≥ t₂, starFlow P' t x₀ ∉ starFunnelR P i))
    {κ' : ℝ} (hκ' : 0 < κ') (hκ_all : ∀ i : ι, κ_fn i < κ')
    {x₀ : sphere (0 : E) 1} (hx₀ : x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U))
    (hnoZ : ∀ t ≥ (0 : ℝ), ∀ i : ι,
      starFlow (P.withKappa κ' hκ') t x₀ ∉
        starFunnelR (P.withKappa κ' hκ') i ∩ starZSet (P.withKappa κ' hκ') i) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T,
      starFlow (P.withKappa κ' hκ') t x₀ ∉ starFunnelUnion (P.withKappa κ' hκ') := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  set P' := P.withKappa κ' hκ'
  by_contra! hex_always
  have hflow_cont : Continuous (fun t : ℝ ↦ starFlow P' t x₀) :=
    (continuous_starFlow P').comp (continuous_id.prodMk continuous_const)
  have hR_union_closed : IsClosed (starFunnelUnion P') := by
    rw [starFunnelUnion_def]
    exact isClosed_iUnion_of_finite fun j ↦ isClosed_starFunnelR P' j
  have hstep : ∀ m : ℕ, ∃ T ≥ (0 : ℝ), ∃ S_inact S_act : Finset ι, ∃ last_sep : ℝ,
      m ≤ (Fintype.card ι + 1) * S_inact.card + S_act.card ∧
      (∀ j ∈ S_inact, ∀ t ≥ T, starFlow P' t x₀ ∉ starFunnelR P' j) ∧
      (∀ j ∈ S_act, j ∈ starActiveIndexSet P' ∧
        last_sep < sphericalSetSep P'.xd (starFunnelR P' j)) ∧
      sphericalSep (starFlow P' T x₀ : E) (P'.xd : E) ≤ last_sep := by
    intro m
    induction m with
    | zero =>
      exact ⟨0, le_rfl, ∅, ∅, sphericalSep (starFlow P' 0 x₀ : E) (P'.xd : E),
        by simp, by simp, by simp, le_rfl⟩
    | succ m ih =>
      obtain ⟨T, hT0, S_inact, S_act, last_sep, hm_le, hS_inact, hS_act, hle_T⟩ := ih
      let hitR : Set ℝ := Ici T ∩ (fun t ↦ starFlow P' t x₀) ⁻¹' starFunnelUnion P'
      obtain ⟨t_any, ht_any_ge, ht_any_R⟩ := hex_always T hT0
      have hhit_closed : IsClosed hitR := isClosed_Ici.inter (hR_union_closed.preimage hflow_cont)
      have hhit_ne : hitR.Nonempty := ⟨t_any, ht_any_ge, ht_any_R⟩
      have hhit_bdd : BddBelow hitR := ⟨T, fun _ h ↦ h.1⟩
      set t₁ := sInf hitR
      have ht₁_mem : t₁ ∈ hitR := hhit_closed.csInf_mem hhit_ne hhit_bdd
      have ht₁0 : 0 ≤ t₁ := hT0.trans ht₁_mem.1
      obtain ⟨i, hi_R'⟩ := mem_starFunnelUnion.1 ht₁_mem.2
      have hi_R : starFlow P' t₁ x₀ ∈ starFunnelR P i := hi_R'
      have hi_not_inact : i ∉ S_inact := fun hi_in ↦ hS_inact i hi_in t₁ ht₁_mem.1 hi_R'
      have hsep_t₁_le : sphericalSep (starFlow P' t₁ x₀ : E) (P'.xd : E) ≤ last_sep := by
        rcases eq_or_lt_of_le ht₁_mem.1 with heq | hlt_t₁
        · exact heq ▸ hle_T
        · have hT_notU : starFlow P' T x₀ ∉ starFunnelUnion P' := fun hTU ↦
            not_lt_of_ge (csInf_le hhit_bdd ⟨le_rfl, hTU⟩) hlt_t₁
          have hT_M₀ := star_forwardInvariant_erodedFreeSpace_flow P' hx₀ hT0
          have hbetween : ∀ u ∈ Ioo T t₁,
              starFlow P' u x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) \ starFunnelUnion P' :=
            fun u hu ↦ ⟨star_forwardInvariant_erodedFreeSpace_flow P' hx₀ (hT0.trans hu.1.le),
              fun huU ↦ not_lt_of_ge (csInf_le hhit_bdd ⟨hu.1.le, huU⟩) hu.2⟩
          have hdec := star_radialSep_strictly_decreases_between_funnels P' hT0 hlt_t₁
            ⟨hT_M₀, fun hTi ↦ hT_notU (mem_starFunnelUnion.2 ⟨i, hTi⟩)⟩ hi_R' hbetween
          exact hdec.le.trans hle_T
      have hi_notZ : starFlow P' t₁ x₀ ∉ starZSet P i := fun hiZ ↦
        hnoZ t₁ ht₁0 i ⟨hi_R', hiZ⟩
      obtain ⟨hact_case, hinact_case⟩ := hκ_fn i hκ' (hκ_all i) hx₀ ht₁0 ⟨hi_R, hi_notZ⟩
      by_cases hi_act : i ∈ starActiveIndexSet P
      · have hi_not_act : i ∉ S_act := fun hi_in ↦ by
          have hlt := (hS_act i hi_in).2
          have hle := sphericalSetSep_le_of_mem (x := P'.xd) hi_R'
          rw [sphericalSep_comm (starFlow P' t₁ x₀ : E)] at hsep_t₁_le
          linarith
        obtain ⟨t₂, ht₂_ge, γ, hγ_pos, ht₂_proj, _, hafter⟩ := hact_case hi_act
        let K_other : Set (sphere (0 : E) 1) :=
          ⋃ j ∈ (Finset.univ.erase i), starFunnelR P' j
        have hK_closed : IsClosed K_other :=
          isClosed_biUnion_finset fun j _ ↦ isClosed_starFunnelR P' j
        have ht₂_not_K : starFlow P' t₂ x₀ ∉ K_other := by
          simp only [K_other, mem_iUnion, Finset.mem_erase]
          rintro ⟨j, ⟨hji, _⟩, hj⟩
          exact Set.disjoint_left.1 ((sufficientSeparation_def P').1
            (sufficientSeparation_withKappa P hsep κ' hκ') j i hji) hj
            ((mem_projSet_xd_starFunnelR_iff P hi_act).1 ht₂_proj).1
        have hopen_K : ∀ᶠ u in 𝓝 t₂, starFlow P' u x₀ ∉ K_other :=
          (hflow_cont.continuousAt (x := t₂)).eventually
            (hK_closed.isOpen_compl.mem_nhds ht₂_not_K)
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1 hopen_K
        set δ' := min γ δ₁
        have hδ'_pos : 0 < δ' := lt_min hγ_pos hδ₁_pos
        set T' := t₂ + δ' / 2
        have hT'_gt_t₂ : t₂ < T' := by dsimp only [T']; linarith
        have hMε_Icc : ∀ s ∈ Icc 0 (T' - t₂),
            starFlow P' s (starFlow P' t₂ x₀) ∈
              erodedFreeSpace P'.ε (combinedUnsafeSet P'.U) := by
          intro s hs
          rw [← starFlow_add, add_comm]
          rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
          · rw [add_zero]
            exact mem_erodedFreeSpace_eps_of_mem_projSet_xd_starFunnelR P'
              (sufficientSeparation_withKappa P hsep κ' hκ') hi_act ht₂_proj
              (star_forwardInvariant_erodedFreeSpace_flow P' hx₀ (ht₁0.trans ht₂_ge))
          · have hs_le_half : s ≤ δ' / 2 := by
              have h1 : s ≤ T' - t₂ := hs.2
              dsimp only [T'] at h1
              linarith
            have hu_notU : starFlow P' (t₂ + s) x₀ ∉ starFunnelUnion P' := by
              rw [mem_starFunnelUnion]; rintro ⟨j, hj⟩
              by_cases hji : j = i
              · subst hji
                have hle_γ : δ' ≤ γ := min_le_left γ δ₁
                exact (hafter (t₂ + s) ⟨by linarith, by linarith⟩).2 hj
              · apply hδ₁ (y := t₂ + s) (by
                  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs_pos]
                  have hle_δ₁ : δ' ≤ δ₁ := min_le_right γ δ₁
                  linarith)
                simp only [K_other, mem_iUnion, Finset.mem_erase]
                exact ⟨j, ⟨hji, Finset.mem_univ j⟩, hj⟩
            have huM₀ := star_forwardInvariant_erodedFreeSpace_flow P' hx₀
              (ht₁0.trans (ht₂_ge.trans (le_add_of_nonneg_right hs.1)))
            by_contra hnotMε
            rw [mem_erodedFreeSpace, not_and_or] at hnotMε
            rcases hnotMε with hwi | hall
            · exact huM₀.1 (not_not.1 hwi)
            · push Not at hall; obtain ⟨a, haU, hlt_a⟩ := hall
              obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 haU
              have huNj : starFlow P' (t₂ + s) x₀ ∈ pNeighborhood P'.ε (P'.U j) :=
                ⟨⟨P'.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hlt_a.le⟩,
                  fun hti ↦ huM₀.1
                    (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨j, hw⟩) hti)⟩
              exact hu_notU (mem_starFunnelUnion.2
                ⟨j, pNeighborhood_subset_starFunnelR P' j huNj⟩)
        have ht₂_ne_xd : starFlow P' t₂ x₀ ≠ P'.xd :=
          xd_notMem_starFunnelR P' i ∘
            (· ▸ ((mem_projSet_xd_starFunnelR_iff P hi_act).1 ht₂_proj).1)
        have ht₂_ne_nxd : starFlow P' t₂ x₀ ≠ -P'.xd :=
          neg_xd_notMem_starFunnelR_of_mem_active P hi_act ∘
            (· ▸ ((mem_projSet_xd_starFunnelR_iff P hi_act).1 ht₂_proj).1)
        have hanti := star_radialSep_strictAntiOn_erodedFreeSpace_eps P' ht₂_ne_xd ht₂_ne_nxd
          (sub_nonneg.2 hT'_gt_t₂.le) hMε_Icc ⟨le_rfl, sub_nonneg.2 hT'_gt_t₂.le⟩
          ⟨sub_nonneg.2 hT'_gt_t₂.le, le_rfl⟩ (sub_pos.2 hT'_gt_t₂)
        rw [starFlow_zero, ← starFlow_add, add_comm, add_sub_cancel] at hanti
        have ht₂_sep_eq : sphericalSep (starFlow P' t₂ x₀ : E) (P'.xd : E) =
            sphericalSetSep P'.xd (starFunnelR P' i) :=
          (((mem_projSet_xd_starFunnelR_iff P hi_act).1 ht₂_proj).2).trans
            (sphericalSetSep_xd_starFunnelR_eq P hi_act).symm
        set last_sep' := sphericalSep (starFlow P' T' x₀ : E) (P'.xd : E)
        refine ⟨T', ht₁0.trans (ht₂_ge.trans hT'_gt_t₂.le), S_inact, insert i S_act, last_sep',
          ?_, fun j hj t ht ↦ hS_inact j hj t
            (ht₁_mem.1.trans (ht₂_ge.trans (hT'_gt_t₂.le.trans ht))),
          fun j hj ↦ ?_, le_rfl⟩
        · rw [Finset.card_insert_of_notMem hi_not_act]
          omega
        · rcases Finset.mem_insert.1 hj with rfl | hj_old
          · exact ⟨hi_act, ht₂_sep_eq ▸ hanti⟩
          · obtain ⟨hj_act, hj_lt⟩ := hS_act j hj_old
            refine ⟨hj_act, (hanti.trans_eq ht₂_sep_eq).trans ?_⟩
            have hle_sep := sphericalSetSep_le_of_mem (x := P'.xd) hi_R'
            rw [sphericalSep_comm (P'.xd : E)] at hle_sep
            exact hle_sep.trans_lt (hsep_t₁_le.trans_lt hj_lt)
      · obtain ⟨t₂, ht₂_gt, _, hnever_i⟩ := hinact_case hi_act
        set last_sep' := sphericalSep (starFlow P' t₂ x₀ : E) (P'.xd : E)
        refine ⟨t₂, ht₁0.trans ht₂_gt.le, insert i S_inact, ∅, last_sep', ?_,
          fun j hj t ht ↦ ?_, by simp, le_rfl⟩
        · rw [Finset.card_insert_of_notMem hi_not_inact, Finset.card_empty]
          have hcard_le : S_act.card ≤ Fintype.card ι := S_act.card_le_univ
          have hmul : (Fintype.card ι + 1) * (S_inact.card + 1) =
              (Fintype.card ι + 1) * S_inact.card + (Fintype.card ι + 1) := by ring
          omega
        · rcases Finset.mem_insert.1 hj with rfl | hj_old
          · exact hnever_i t ht
          · exact hS_inact j hj_old t (ht₁_mem.1.trans (ht₂_gt.le.trans ht))
  obtain ⟨T, _, S_inact, S_act, _, hbig, _, _, _⟩ := hstep ((Fintype.card ι + 1) ^ 2)
  have h1 : S_inact.card ≤ Fintype.card ι := S_inact.card_le_univ
  have h2 : S_act.card ≤ Fintype.card ι := S_act.card_le_univ
  nlinarith

/-- **Theorem 2 (`\label{main_theorem}`)**: for the closed-loop system on `Metric.sphere (0 : E) 1`
under Assumptions 1 and 2 (`P.hnonOverlap` and `SufficientSeparation P`):
1. The free space `M₀ = erodedFreeSpace 0 (combinedUnsafeSet P.U)` is forward invariant.
2. There exists `κ_bar > 0` such that for every `κ' > κ_bar`, the desired equilibrium `P.xd` is
   Lyapunov stable over `M₀` and almost globally attractive over `M₀`. -/
theorem star_stabilization_mainTheorem [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Finite ι]
    (P : StarControlParams E ι) (hsep : SufficientSeparation P) :
    (∀ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U), ∀ t ≥ (0 : ℝ),
        starFlow P t x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P.U)) ∧
      ∃ κ_bar > 0, ∀ {κ' : ℝ} (hκ' : 0 < κ'), κ_bar < κ' →
        let P' := P.withKappa κ' hκ'
        (∀ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U), ∀ t ≥ (0 : ℝ),
          starFlow P' t x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U)) ∧
        (∀ ε' > 0, ∃ δ' > 0, ∀ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U),
          dist x₀ P'.xd < δ' → ∀ t ≥ (0 : ℝ), dist (starFlow P' t x₀) P'.xd < ε') ∧
        (volume : Measure E).toSphere
          {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) |
            ¬ Tendsto (fun t ↦ starFlow P' t x₀) atTop (𝓝 P'.xd)} = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun _ hx₀ _ ht ↦ star_forwardInvariant_erodedFreeSpace_flow P hx₀ ht, ?_⟩
  choose κ_fn hκ_pos hκ_lem8 using fun i : ι ↦ star_behaviour_in_funnel P hsep i
  let κ_bar : ℝ := if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h κ_fn else 1
  have hκ_bar_pos : 0 < κ_bar := by
    dsimp only [κ_bar]; split_ifs with h
    · exact lt_of_lt_of_le (hκ_pos h.choose) (Finset.le_sup' κ_fn h.choose_spec)
    · exact zero_lt_one
  refine ⟨κ_bar, hκ_bar_pos, fun {κ'} hκ' hκ_gt ↦ ?_⟩
  dsimp only
  set P' := P.withKappa κ' hκ'
  have hκ_all : ∀ i : ι, κ_fn i < κ' := fun i ↦ by
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hle : κ_fn i ≤ κ_bar := by
      simp only [κ_bar, hne, ↓reduceDIte]
      exact Finset.le_sup' κ_fn (Finset.mem_univ i)
    exact lt_of_le_of_lt hle hκ_gt
  refine ⟨fun _ hx₀ _ ht ↦ star_forwardInvariant_erodedFreeSpace_flow P' hx₀ ht,
    star_lyapunovStable_xd P', ?_⟩
  let Bad : Set (sphere (0 : E) 1) :=
    {-P'.xd} ∪ {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) |
      ∃ t ≥ (0 : ℝ), ∃ i : ι, starFlow P' t x₀ ∈ starFunnelR P' i ∩ starZSet P' i}
  have hBad_null : (volume : Measure E).toSphere Bad = 0 :=
    measure_union_null (toSphere_singleton_eq_zero (by omega) (-P'.xd))
      (toSphere_reach_starFunnel_inter_Z_eq_zero hdim P'
        (sufficientSeparation_withKappa P hsep κ' hκ'))
  refine measure_mono_null (fun x₀ ⟨hx₀, hnot_lim⟩ ↦ ?_) hBad_null
  by_contra hnot_bad
  rw [mem_union, mem_singleton_iff, mem_ofPred_eq, not_or, not_and] at hnot_bad
  obtain ⟨hx₀_ne_nxd, hnoZ_raw⟩ := hnot_bad
  have hnoZ : ∀ t ≥ (0 : ℝ), ∀ i : ι,
      starFlow P' t x₀ ∉ starFunnelR P' i ∩ starZSet P' i := by
    intro t ht i hmem
    exact hnoZ_raw hx₀ ⟨t, ht, i, hmem⟩
  obtain ⟨T, hT0, hafter_T⟩ :=
    star_eventually_notMem_starFunnelUnion P hsep κ_fn hκ_lem8 hκ' hκ_all hx₀ hnoZ
  have hyT_ne_nxd : starFlow P' T x₀ ≠ -P'.xd := fun h ↦ by
    have hfix : starFlow P' (-T) (-P'.xd) = -P'.xd := by
      rcases eq_or_lt_of_le hT0 with rfl | hT_pos
      · simp
      · have hnxd_M₀ : -P'.xd ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) := by
          have hTM₀ := star_forwardInvariant_erodedFreeSpace_flow P' hx₀ hT0
          rwa [h] at hTM₀
        have hpos_fix : starFlow P' T (-P'.xd) = -P'.xd := by
          refine (starFlow_unique_on_Icc P' hT0 (y := fun _ ↦ -P'.xd) rfl
            (fun _ _ ↦ hnxd_M₀) (fun τ _ ↦ ?_) T ⟨hT0, le_rfl⟩).symm
          have hctrl : starControl P' (-P'.xd) = P'.k₁ • (P'.xd : E) := by
            classical simp only [starControl_def]; split_ifs with hex
            · set k := Classical.choose hex
              have hk_mem := Classical.choose_spec hex
              exfalso
              apply hafter_T T le_rfl
              rw [h]
              exact mem_starFunnelUnion.2 ⟨k, pNeighborhood_subset_starFunnelR P' k hk_mem⟩
            · rfl
          have hproj_neg : sphereProj (-(P'.xd : E)) = sphereProj (P'.xd : E) := by
            ext v; simp [sphereProj_apply]
          rw [hctrl, coe_neg_sphere, hproj_neg, map_smul, sphereProj_self_of_mem P'.xd.2, smul_zero]
          exact hasDerivAt_const τ (-P'.xd : E)
        have h1 := congrArg (starFlow P' (-T)) hpos_fix
        rw [← starFlow_add, neg_add_cancel, starFlow_zero] at h1
        exact h1.symm
    have hback : x₀ = -P'.xd := by
      calc x₀ = starFlow P' (-T) (starFlow P' T x₀) := by
            rw [← starFlow_add, neg_add_cancel, starFlow_zero]
        _ = starFlow P' (-T) (-P'.xd) := by rw [h]
        _ = -P'.xd := hfix
    exact hx₀_ne_nxd hback
  have hyT_Mε : ∀ s ≥ (0 : ℝ),
      starFlow P' s (starFlow P' T x₀) ∈ erodedFreeSpace P'.ε (combinedUnsafeSet P'.U) := by
    intro s hs
    have hTs_M₀ := star_forwardInvariant_erodedFreeSpace_flow P' hx₀ (add_nonneg hT0 hs)
    have hTs_notU := hafter_T (T + s) (by linarith)
    rw [← starFlow_add, add_comm]
    refine ⟨hTs_M₀.1, fun a ha ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_combinedUnsafeSet.1 ha
    by_contra! hlt
    have hj_N : starFlow P' (T + s) x₀ ∈ pNeighborhood P'.ε (P'.U j) :=
      ⟨⟨P'.unsafe_nonempty j, (sphericalSetSep_le_of_mem hj).trans hlt.le⟩,
        fun hti ↦ hTs_M₀.1 (interior_mono (fun w hw ↦ mem_combinedUnsafeSet.2 ⟨j, hw⟩) hti)⟩
    exact hTs_notU (mem_starFunnelUnion.2 ⟨j, pNeighborhood_subset_starFunnelR P' j hj_N⟩)
  have hlim_yT := star_tendsto_xd_of_mem_erodedFreeSpace_eps P' hyT_ne_nxd hyT_Mε
  have hlim_x₀ : Tendsto (fun t ↦ starFlow P' t x₀) atTop (𝓝 P'.xd) := by
    have hshift : Tendsto (fun t ↦ starFlow P' (t + (-T)) (starFlow P' T x₀)) atTop (𝓝 P'.xd) :=
      hlim_yT.comp (Filter.tendsto_atTop_add_const_right atTop (-T) tendsto_id)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop T] with t _
    rw [← starFlow_add, neg_add_cancel_right]
  exact hnot_lim hlim_x₀

end MainTheorem2

/-! ### Conic-to-Star Specialization (Remark 6, `\label{remark:which_one_is_better_and_why}`) -/

section Remark6ConicToStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- **Remark 6 (`\label{remark:which_one_is_better_and_why}`, first sentence)**: every conic
obstacle `conicObstacle g ξ` (`0 < ξ < π`) is star-shaped on `sphere (0 : E) 1` with center
`g ∈ σ(conicObstacle g ξ) ∩ (conicObstacle g ξ)°`. -/
theorem conicObstacle_mem_starCenterSet_inter_interior (g : sphere (0 : E) 1) {ξ : ℝ}
    (hξ : 0 < ξ ∧ ξ < Real.pi) :
    g ∈ starCenterSet (conicObstacle g ξ) ∩ interior (conicObstacle g ξ) :=
  ⟨self_mem_starCenterSet_conicObstacle g hξ, self_mem_interior_conicObstacle g hξ⟩

/-- **Remark 6 (`\label{remark:which_one_is_better_and_why}`)**: any conic navigation
configuration `P : ConicNavigationParams E ι` whose centers satisfy `∀ i, P.g i ≠ -P.xd`
induces a valid `StarControlParams E ι` configuration for any `κ > 0`. -/
noncomputable def ConicNavigationParams.toStarControlParams (P : ConicNavigationParams E ι)
    (hg_ne_neg_xd : ∀ i, P.g i ≠ -P.xd) (κ : ℝ) (hκ : 0 < κ) : StarControlParams E ι where
  xd := P.xd
  U := P.U
  hU_closed i := isClosed_conicObstacle (P.g i) (P.ξ i)
  g := P.g
  hg_star i := conicObstacle_mem_starCenterSet_inter_interior (P.g i) (P.hξ i)
  hg_ne_neg_xd := hg_ne_neg_xd
  δ := P.δ
  hnonOverlap := P.hnonOverlap
  ε := P.ε
  hε_pos := P.hε_pos
  hε_delta := P.hε_delta
  hxd_safe := P.hxd_safe
  k₁ := P.k₁
  hk₁ := P.hk₁
  κ := κ
  hκ := hκ

/-- **Remark 6 (`\label{remark:which_one_is_better_and_why}`)**: when a conic navigation
configuration `P` satisfies `∀ i, P.g i ≠ -P.xd` and `SufficientSeparation`, the star-shaped
control law `P.toStarControlParams` achieves forward invariance of `M₀` and almost global
asymptotic stability of `P.xd` for all sufficiently large `κ > 0`. -/
theorem conicParams_star_stabilization_of_sufficientSeparation [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Finite ι]
    (P : ConicNavigationParams E ι) (hg_ne_neg_xd : ∀ i, P.g i ≠ -P.xd)
    (hsep : SufficientSeparation (P.toStarControlParams hg_ne_neg_xd 1 zero_lt_one)) :
    ∃ κ_bar > 0, ∀ {κ' : ℝ} (hκ' : 0 < κ'), κ_bar < κ' →
      let P' := P.toStarControlParams hg_ne_neg_xd κ' hκ'
      (∀ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U), ∀ t ≥ (0 : ℝ),
        starFlow P' t x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U)) ∧
      (volume : Measure E).toSphere
        {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) |
          ¬ Tendsto (fun t ↦ starFlow P' t x₀) atTop (𝓝 P'.xd)} = 0 := by
  obtain ⟨_, κ_bar, hκ_bar, hmain⟩ :=
    star_stabilization_mainTheorem hdim (P.toStarControlParams hg_ne_neg_xd 1 zero_lt_one) hsep
  refine ⟨κ_bar, hκ_bar, fun {κ'} hκ' hκ_gt ↦ ?_⟩
  have h := hmain hκ' hκ_gt
  exact ⟨h.1, h.2.2⟩

end Remark6ConicToStar

/-! ### Section 7.3 Non-Vacuity Witness on `S³` (`\label{set_O_0_definition}`) -/

section Section73StarWitness

/-- Three-dimensional `L^{0.4}` star-shaped base set
`\mathcal{O}_0 = {p ∈ ℝ⁴ | |p₁|^{0.4} + |p₂|^{0.4} + |p₃|^{0.4} ≤ 1.5, p₄ = 0}` embedded in
`EuclideanSpace ℝ (Fin 4)` (Section 7.3, Eq. `\label{set_O_0_definition}`). -/
def section73StarBaseSet : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | |p 0| ^ ((2 : ℝ) / 5) + |p 1| ^ ((2 : ℝ) / 5) + |p 2| ^ ((2 : ℝ) / 5) ≤ (3 : ℝ) / 2 ∧
    p 3 = 0}

/-- Obstacle center `g₁ = [-0.5, -0.5, -0.5, -0.5]ᵀ ∈ S³` from Section 7.3 (line 773). -/
noncomputable def section73StarG : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨-(1 / 2 : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 +
      EuclideanSpace.single 2 1 + EuclideanSpace.single 3 1), by
    rw [mem_sphere_zero_iff_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [one_pow, ← real_inner_self_eq_norm_sq]
    simp only [real_inner_smul_right, inner_add_right, EuclideanSpace.inner_single_right]
    norm_num⟩

private lemma section73StarG_apply (k : Fin 4) :
    (section73StarG : EuclideanSpace ℝ (Fin 4)) k = -(1 / 2 : ℝ) := by
  fin_cases k <;> simp [section73StarG]

/-- Target equilibrium `x_d = [1, 0, 0, 0]ᵀ ∈ S³` from Section 7.3 (line 773). -/
noncomputable def section73StarXd : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Translated ambient star-shaped set `\mathcal{O}_1 = {g₁ + p | p ∈ \mathcal{O}_0} ⊂ ℝ⁴`
from Section 7.3 (line 765). -/
noncomputable def section73StarAmbientSet : Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | ∃ p ∈ section73StarBaseSet, y = (section73StarG : EuclideanSpace ℝ (Fin 4)) + p}

/-- Projected `S³` star-shaped obstacle `\mathcal{U}_1 = ψ(\mathcal{O}_1)` from Section 7.3
(Eq. (32) / line 763). -/
noncomputable def section73StarObstacle : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Subtype.val ⁻¹' (radialProj '' section73StarAmbientSet)

private lemma zero_mem_section73StarBaseSet :
    (0 : EuclideanSpace ℝ (Fin 4)) ∈ section73StarBaseSet := by
  simp only [section73StarBaseSet, mem_ofPred_eq, PiLp.zero_apply, abs_zero]
  rw [Real.zero_rpow (by norm_num)]
  norm_num

theorem zero_notMem_section73StarAmbientSet :
    (0 : EuclideanSpace ℝ (Fin 4)) ∉ section73StarAmbientSet := by
  rintro ⟨p, hp, h0⟩
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) h0
  simp only [PiLp.zero_apply, PiLp.add_apply, section73StarG_apply, hp.2] at h3
  norm_num at h3

theorem section73StarG_mem_euclideanStarCenterSet :
    (section73StarG : EuclideanSpace ℝ (Fin 4)) ∈
      euclideanStarCenterSet section73StarAmbientSet := by
  refine ⟨⟨0, zero_mem_section73StarBaseSet, by simp⟩, ?_⟩
  rintro y ⟨p, hp, rfl⟩ z hz
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_lineSegment.1 hz
  refine ⟨t • p, ⟨?_, ?_⟩, ?_⟩
  · have hterm : ∀ k : Fin 4, |(t • p) k| ^ ((2 : ℝ) / 5) ≤ |p k| ^ ((2 : ℝ) / 5) := fun k ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
      rw [Real.mul_rpow ht0 (abs_nonneg _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_le_one ht0 ht1 (by norm_num))
    linarith [hterm 0, hterm 1, hterm 2, hp.1]
  · simp [hp.2]
  · module

theorem section73StarG_mem_interior_obstacle :
    section73StarG ∈ interior section73StarObstacle := by
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {x | (x : EuclideanSpace ℝ (Fin 4)) 3 < -(1 / 4 : ℝ) ∧
      ‖(-(1 / 2 : ℝ) / ((x : EuclideanSpace ℝ (Fin 4)) 3)) • (x : EuclideanSpace ℝ (Fin 4)) -
        (section73StarG : EuclideanSpace ℝ (Fin 4))‖ < (1 / 8 : ℝ)}
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hx3, hx_norm⟩
    have hcoord3 : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
        (y : EuclideanSpace ℝ (Fin 4)) 3 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3).comp continuous_subtype_val
    have hnorm_at : ContinuousAt
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          ‖(-(1 / 2 : ℝ) / ((y : EuclideanSpace ℝ (Fin 4)) 3)) • (y : EuclideanSpace ℝ (Fin 4)) -
            (section73StarG : EuclideanSpace ℝ (Fin 4))‖) x :=
      ((continuousAt_const.div hcoord3.continuousAt (by linarith)).smul
        continuous_subtype_val.continuousAt |>.sub continuousAt_const).norm
    exact (hcoord3.continuousAt.eventually (Iio_mem_nhds hx3)).and
      (hnorm_at.eventually (Iio_mem_nhds hx_norm))
  refine interior_maximal (fun x hx ↦ ?_) hopen ⟨?_, ?_⟩
  · obtain ⟨hx3, hx_norm⟩ := hx
    have hx3_ne : (x : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := by linarith
    set t : ℝ := -(1 / 2 : ℝ) / (x : EuclideanSpace ℝ (Fin 4)) 3
    have ht_pos : 0 < t := div_pos_of_neg_of_neg (by norm_num) (by linarith)
    set p : EuclideanSpace ℝ (Fin 4) :=
      t • (x : EuclideanSpace ℝ (Fin 4)) - (section73StarG : EuclideanSpace ℝ (Fin 4))
    have hp3 : p 3 = 0 := by
      simp only [p, t, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, section73StarG_apply]
      rw [div_mul_cancel₀ _ hx3_ne]
      ring
    have hp_rpow : ∀ k : Fin 4, |p k| ^ ((2 : ℝ) / 5) < (1 / 2 : ℝ) := fun k ↦ by
      have hle_norm : |p k| ≤ ‖p‖ := PiLp.norm_apply_le p k
      have hlt_oct : |p k| < (1 / 8 : ℝ) := lt_of_le_of_lt hle_norm hx_norm
      have hp2 : |p k| ^ (2 : ℕ) < (1 / 2 : ℝ) ^ (5 : ℕ) := by
        have h1 : |p k| ^ (2 : ℕ) ≤ (1 / 8 : ℝ) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (abs_nonneg _) hlt_oct.le 2
        linarith [show (1 / 8 : ℝ) ^ (2 : ℕ) < (1 / 2 : ℝ) ^ (5 : ℕ) by norm_num]
      have h_eq : |p k| ^ ((2 : ℝ) / 5) = (|p k| ^ (2 : ℕ)) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast |p k| 2, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      rw [h_eq]
      have h_mono := Real.rpow_lt_rpow (pow_nonneg (abs_nonneg _) 2) hp2
        (by norm_num : (0 : ℝ) < 1 / 5)
      have h15 : ((1 / 2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (1 / 2 : ℝ) 5, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [h15] at h_mono
    have hp_mem : p ∈ section73StarBaseSet :=
      ⟨by linarith [hp_rpow 0, hp_rpow 1, hp_rpow 2], hp3⟩
    have hy_mem : t • (x : EuclideanSpace ℝ (Fin 4)) ∈ section73StarAmbientSet :=
      ⟨p, hp_mem, by simp [p]⟩
    refine ⟨t • (x : EuclideanSpace ℝ (Fin 4)), hy_mem, ?_⟩
    rw [radialProj_smul_of_pos ht_pos, radialProj_apply, norm_eq_of_mem_sphere x, inv_one, one_smul]
  · simp [section73StarG_apply]; norm_num
  · have ht1 : -(1 / 2 : ℝ) / ((section73StarG : EuclideanSpace ℝ (Fin 4)) 3) = 1 := by
      simp [section73StarG_apply]
    rw [ht1, one_smul, sub_self, norm_zero]
    norm_num

theorem isCompact_section73StarObstacle : IsCompact section73StarObstacle := by
  have hbase_closed : IsClosed section73StarBaseSet := by
    have hcont_sum : Continuous fun p : EuclideanSpace ℝ (Fin 4) ↦
        |p 0| ^ ((2 : ℝ) / 5) + |p 1| ^ ((2 : ℝ) / 5) + |p 2| ^ ((2 : ℝ) / 5) := by
      refine Continuous.add (Continuous.add ?_ ?_) ?_ <;>
        exact (continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) _))).rpow_const
          (fun _ ↦ Or.inr (by norm_num))
    exact (isClosed_le hcont_sum continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3) continuous_const)
  have hbase_bdd : Bornology.IsBounded section73StarBaseSet := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨12, fun p hp ↦ ?_⟩
    have hbound : ∀ x : ℝ, |x| ^ ((2 : ℝ) / 5) ≤ (3 : ℝ) / 2 → |x| ≤ 3 := fun x hx ↦ by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg x) _) hx
        (by norm_num : (0 : ℝ) ≤ 5 / 2)
      rw [← Real.rpow_mul (abs_nonneg x), show ((2 : ℝ) / 5) * (5 / 2) = 1 by norm_num,
        Real.rpow_one] at hpow
      have h35 : ((3 : ℝ) / 2) ^ ((5 : ℝ) / 2) ≤ 3 := by
        have h5 : ((3 : ℝ) / 2) ^ (5 : ℕ) ≤ (3 : ℝ) ^ (2 : ℕ) := by norm_num
        have h5' := Real.rpow_le_rpow (by norm_num) h5 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast ((3 : ℝ) / 2) 5, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (3 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at h5'
        norm_num at h5'; exact h5'
      exact hpow.trans h35
    have hp1 : |p 0| ^ ((2 : ℝ) / 5) + |p 1| ^ ((2 : ℝ) / 5) +
        |p 2| ^ ((2 : ℝ) / 5) ≤ (3 : ℝ) / 2 := hp.1
    have hr0 : 0 ≤ |p 0| ^ ((2 : ℝ) / 5) := Real.rpow_nonneg (abs_nonneg _) _
    have hr1 : 0 ≤ |p 1| ^ ((2 : ℝ) / 5) := Real.rpow_nonneg (abs_nonneg _) _
    have hr2 : 0 ≤ |p 2| ^ ((2 : ℝ) / 5) := Real.rpow_nonneg (abs_nonneg _) _
    have hcoord : ∀ k : Fin 4, |p k| ≤ 3 := fun k ↦ by
      fin_cases k
      · exact hbound (p 0) (by linarith)
      · exact hbound (p 1) (by linarith)
      · exact hbound (p 2) (by linarith)
      · simp [hp.2]
    have hp_sum : p = ∑ k : Fin 4, p k • EuclideanSpace.single k (1 : ℝ) := by
      ext j; fin_cases j <;> simp [Fin.sum_univ_four]
    calc ‖p‖ = ‖∑ k : Fin 4, p k • EuclideanSpace.single k (1 : ℝ)‖ := by rw [← hp_sum]
      _ ≤ ∑ k : Fin 4, ‖p k • EuclideanSpace.single k (1 : ℝ)‖ := norm_sum_le _ _
      _ = |p 0| + |p 1| + |p 2| + |p 3| := by
        simp [Fin.sum_univ_four, norm_smul, add_assoc]
      _ ≤ 12 := by linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  have hamb_comp : IsCompact section73StarAmbientSet := by
    have heq : section73StarAmbientSet =
        (fun p ↦ (section73StarG : EuclideanSpace ℝ (Fin 4)) + p) '' section73StarBaseSet := by
      ext y; simp only [section73StarAmbientSet, mem_ofPred_eq, mem_image]
      exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h.symm⟩⟩
    rw [heq]
    exact (Metric.isCompact_of_isClosed_isBounded hbase_closed hbase_bdd).image
      (continuous_const.add continuous_id)
  have hcont_proj : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 4) ↦ radialProj y)
      section73StarAmbientSet := fun y hy ↦ by
    have hy0 : y ≠ 0 := fun h ↦ zero_notMem_section73StarAmbientSet (h ▸ hy)
    exact ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy0)).smul
      continuousAt_id).continuousWithinAt
  have himg_comp : IsCompact (radialProj '' section73StarAmbientSet) :=
    hamb_comp.image_of_continuousOn hcont_proj
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact (isClosed_induced_iff.2 ⟨radialProj '' section73StarAmbientSet,
    himg_comp.isClosed, rfl⟩).isCompact

private lemma section73StarXd_sep_gt :
    (1 / 20 : ℝ) < sphericalSetSep section73StarXd section73StarObstacle := by
  have hne : section73StarObstacle.Nonempty :=
    ⟨section73StarG, interior_subset section73StarG_mem_interior_obstacle⟩
  let f_sep : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun a ↦
    sphericalSep (section73StarXd : EuclideanSpace ℝ (Fin 4)) (a : EuclideanSpace ℝ (Fin 4))
  have hf_cont : Continuous f_sep :=
    continuous_const.sub (continuous_const.inner continuous_subtype_val)
  obtain ⟨s, hs_mem, hx_eq⟩ := (isCompact_section73StarObstacle.image hf_cont).sInf_mem
    (hne.image f_sep)
  change (1 / 20 : ℝ) < sInf (f_sep '' section73StarObstacle)
  rw [← hx_eq]
  dsimp only [f_sep]
  rw [sphericalSep_apply]
  obtain ⟨y, ⟨p, hp, hy_eq⟩, hyx⟩ := hs_mem
  rw [hy_eq] at hyx
  have hy0 : (section73StarG : EuclideanSpace ℝ (Fin 4)) + p ≠ 0 := fun h ↦
    zero_notMem_section73StarAmbientSet ⟨p, hp, h.symm⟩
  have hnorm_pos : 0 < ‖(section73StarG : EuclideanSpace ℝ (Fin 4)) + p‖ :=
    norm_pos_iff.2 hy0
  have hinner_eq : ⟪(section73StarXd : EuclideanSpace ℝ (Fin 4)),
      (s : EuclideanSpace ℝ (Fin 4))⟫ =
      (-(1 / 2 : ℝ) + p 0) / ‖(section73StarG : EuclideanSpace ℝ (Fin 4)) + p‖ := by
    rw [← hyx, radialProj_apply, real_inner_smul_right, mul_comm, ← div_eq_mul_inv]
    congr 1
    simp [section73StarXd, section73StarG_apply, EuclideanSpace.inner_single_left]
  suffices hlt : (-(1 / 2 : ℝ) + p 0) /
      ‖(section73StarG : EuclideanSpace ℝ (Fin 4)) + p‖ < 19 / 20 by
    linarith
  rw [div_lt_iff₀ hnorm_pos]
  by_cases hy0_nonpos : -(1 / 2 : ℝ) + p 0 ≤ 0
  · linarith
  · push Not at hy0_nonpos
    have hnorm_eq : ‖(section73StarG : EuclideanSpace ℝ (Fin 4)) + p‖ ^ 2 =
        (-(1 / 2 : ℝ) + p 0) ^ 2 + (-(1 / 2 : ℝ) + p 1) ^ 2 +
          (-(1 / 2 : ℝ) + p 2) ^ 2 + 1 / 4 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
      simp [section73StarG_apply, hp.2, sq]
      ring
    refine (sq_lt_sq₀ (by linarith) (by positivity)).1 ?_
    by_cases hp0_le32 : p 0 ≤ (3 : ℝ) / 2
    · have ht_le1 : -(1 / 2 : ℝ) + p 0 ≤ 1 := by linarith
      have ht_sq : (-(1 / 2 : ℝ) + p 0) ^ 2 ≤ 1 := by nlinarith
      have hq1 : 0 ≤ (-(1 / 2 : ℝ) + p 1) ^ 2 := sq_nonneg _
      have hq2 : 0 ≤ (-(1 / 2 : ℝ) + p 2) ^ 2 := sq_nonneg _
      nlinarith
    · push Not at hp0_le32
      have h76 : (7 : ℝ) / 6 < (3 / 2 : ℝ) ^ ((2 : ℝ) / 5) := by
        have h5 : ((7 : ℝ) / 6) ^ (5 : ℕ) < ((3 : ℝ) / 2) ^ (2 : ℕ) := by norm_num
        have h5' := Real.rpow_lt_rpow (by norm_num) h5 (by norm_num : (0 : ℝ) < 1 / 5)
        rw [← Real.rpow_natCast ((7 : ℝ) / 6) 5, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((3 : ℝ) / 2) 2, ← Real.rpow_mul (by norm_num)] at h5'
        norm_num at h5'; exact h5'
      have hp0_rpow_gt : (7 : ℝ) / 6 < |p 0| ^ ((2 : ℝ) / 5) :=
        h76.trans (Real.rpow_lt_rpow (by norm_num)
          (hp0_le32.trans_le (le_abs_self (p 0))) (by norm_num))
      have h13 : (1 : ℝ) / 3 < (1 / 15 : ℝ) ^ ((2 : ℝ) / 5) := by
        have h5 : ((1 : ℝ) / 3) ^ (5 : ℕ) < ((1 : ℝ) / 15) ^ (2 : ℕ) := by norm_num
        have h5' := Real.rpow_lt_rpow (by norm_num) h5 (by norm_num : (0 : ℝ) < 1 / 5)
        rw [← Real.rpow_natCast ((1 : ℝ) / 3) 5, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((1 : ℝ) / 15) 2, ← Real.rpow_mul (by norm_num)] at h5'
        norm_num at h5'; exact h5'
      have hr1_nn : 0 ≤ |p 1| ^ ((2 : ℝ) / 5) := Real.rpow_nonneg (abs_nonneg _) _
      have hr2_nn : 0 ≤ |p 2| ^ ((2 : ℝ) / 5) := Real.rpow_nonneg (abs_nonneg _) _
      have hp1_lt : |p 1| < 1 / 15 :=
        (Real.rpow_lt_rpow_iff (abs_nonneg _) (by norm_num) (by norm_num : (0 : ℝ) < 2 / 5)).1
          (lt_of_le_of_lt (by linarith [hp.1]) h13)
      have hp2_lt : |p 2| < 1 / 15 :=
        (Real.rpow_lt_rpow_iff (abs_nonneg _) (by norm_num) (by norm_num : (0 : ℝ) < 2 / 5)).1
          (lt_of_le_of_lt (by linarith [hp.1]) h13)
      have hp1_ub : p 1 < 1 / 15 := (le_abs_self (p 1)).trans_lt hp1_lt
      have hp2_ub : p 2 < 1 / 15 := (le_abs_self (p 2)).trans_lt hp2_lt
      have hq1 : (13 / 30 : ℝ) ^ 2 < (-(1 / 2 : ℝ) + p 1) ^ 2 := by nlinarith
      have hq2 : (13 / 30 : ℝ) ^ 2 < (-(1 / 2 : ℝ) + p 2) ^ 2 := by nlinarith
      have hp0_rpow : |p 0| ^ ((2 : ℝ) / 5) ≤ (3 : ℝ) / 2 := by linarith [hp.1]
      have hp0_le : |p 0| ≤ ((3 : ℝ) / 2) ^ ((5 : ℝ) / 2) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hp0_rpow
          (by norm_num : (0 : ℝ) ≤ 5 / 2)
        rwa [← Real.rpow_mul (abs_nonneg _), show ((2 : ℝ) / 5) * (5 / 2) = 1 by norm_num,
          Real.rpow_one] at hpow
      have h35_lt : ((3 : ℝ) / 2) ^ ((5 : ℝ) / 2) < Real.sqrt 8 := by
        have h5 : ((3 : ℝ) / 2) ^ (5 : ℕ) < 8 := by norm_num
        have h5' := Real.rpow_lt_rpow (by norm_num) h5 (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← Real.rpow_natCast ((3 : ℝ) / 2) 5, ← Real.rpow_mul (by norm_num),
          ← Real.sqrt_eq_rpow] at h5'
        norm_num at h5'; exact h5'
      have ht_lt : -(1 / 2 : ℝ) + p 0 < Real.sqrt 8 - 1 / 2 := by linarith [le_abs_self (p 0)]
      have hsqrt8_gt : (5 : ℝ) / 2 < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hsqrt8_sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      have ht_sq_lt : (-(1 / 2 : ℝ) + p 0) ^ 2 < 23 / 4 := by nlinarith
      nlinarith

/-- Concrete `S³` star-shaped obstacle control parameter bundle from Section 7.3
(lines 763–774) with `O₀ = {|p₁|^{0.4} + |p₂|^{0.4} + |p₃|^{0.4} ≤ 1.5, p₄ = 0}`,
`g₁ = [-0.5, -0.5, -0.5, -0.5]ᵀ`, `x_d = [1, 0, 0, 0]ᵀ`, `k₁ = 1`, `κ = 1`, and erosion
parameter `ε = 1 / 20` (`< 1 - 19 / 20 < d_s(x_d, U₁)`). -/
noncomputable def section73StarParams :
    StarControlParams (EuclideanSpace ℝ (Fin 4)) Unit where
  xd := section73StarXd
  U _ := section73StarObstacle
  hU_closed _ := isCompact_section73StarObstacle.isClosed
  g _ := section73StarG
  hg_star _ :=
    ⟨radialProj_euclideanStarCenterSet_subset_starCenterSet zero_notMem_section73StarAmbientSet
      ⟨section73StarG, section73StarG_mem_euclideanStarCenterSet, by
        rw [radialProj_apply, norm_eq_of_mem_sphere section73StarG, inv_one, one_smul]⟩,
      section73StarG_mem_interior_obstacle⟩
  hg_ne_neg_xd _ h := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) (congrArg Subtype.val h)
    simp [section73StarG_apply, coe_neg_sphere, section73StarXd] at h0
  δ := Real.pi / 4
  hnonOverlap := ⟨by positivity, by linarith [Real.pi_pos], fun {_ _} hij ↦ absurd rfl hij⟩
  ε := 1 / 20
  hε_pos := by norm_num
  hε_delta := by
    rw [Real.cos_pi_div_four]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  hxd_safe := by
    rw [mem_dilation, not_and_or, not_le]; right
    have heq : combinedUnsafeSet (fun _ : Unit ↦ section73StarObstacle) =
        section73StarObstacle := by
      ext w; simp [combinedUnsafeSet_def]
    rw [heq]
    exact section73StarXd_sep_gt
  k₁ := 1
  hk₁ := zero_lt_one
  κ := 1
  hκ := zero_lt_one

/-- Assumption 2 (`SufficientSeparation`) holds on `section73StarParams`. -/
theorem section73_star_sufficientSeparation : SufficientSeparation section73StarParams :=
  (sufficientSeparation_def section73StarParams).2 fun _ _ hij ↦ absurd rfl hij

/-- Concrete instantiation of Theorem 2 (`\label{main_theorem}`) on the Section 7.3 `S³`
`L^{0.4}` star-shaped obstacle configuration `section73StarParams`. -/
theorem section73_star_stabilization :
    section73StarParams.xd ∈ erodedFreeSpace 0 (combinedUnsafeSet section73StarParams.U) ∧
      ∃ κ_bar > 0, ∀ {κ' : ℝ} (hκ' : 0 < κ'), κ_bar < κ' →
        let P' := section73StarParams.withKappa κ' hκ'
        (∀ x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U), ∀ t ≥ (0 : ℝ),
          starFlow P' t x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U)) ∧
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
          {x₀ ∈ erodedFreeSpace 0 (combinedUnsafeSet P'.U) |
            ¬ Tendsto (fun t ↦ starFlow P' t x₀) atTop (𝓝 P'.xd)} = 0 := by
  have hmain := star_stabilization_mainTheorem (by simp) section73StarParams
    section73_star_sufficientSeparation
  have hxd_M₀ : section73StarParams.xd ∈
      erodedFreeSpace 0 (combinedUnsafeSet section73StarParams.U) := by
    rw [erodedFreeSpace_zero_eq, Set.mem_compl_iff]
    exact fun hint ↦ section73StarParams.hxd_safe (mem_dilation.2
      ⟨⟨section73StarParams.xd, interior_subset hint⟩,
        (sphericalSetSep_le_of_mem (interior_subset hint)).trans_eq
          (sphericalSep_self section73StarParams.xd.2) |>.trans section73StarParams.hε_pos.le⟩)
  refine ⟨hxd_M₀, ?_⟩
  obtain ⟨κ_bar, hκ_bar, h_all⟩ := hmain.2
  refine ⟨κ_bar, hκ_bar, fun {κ'} hκ' hκ_gt ↦ ?_⟩
  have h := h_all hκ' hκ_gt
  exact ⟨h.1, h.2.2⟩

end Section73StarWitness

end Papers.arxiv_2509_02487
