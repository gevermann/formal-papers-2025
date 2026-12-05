module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.SlabBounds

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Uniform Ball-in-Tube Lemma, `lemma_x_ball`, and Compact Box Cover

Formalization in Lean with standard Lean axioms of uniform ball containment in `Φ(Ω_ℓ)`,
Lemma `lemma_x_ball`, and the compact tube-box covering assertion of Theorem `th_cv_scheme`.

## Main declarations

* `Papers.arxiv_2511_08774.exists_ball_subset_image_omegaTube`: uniform ball-in-tube lemma on a
  compact time slab `[t, T] ⊂ (-ℓ, +∞)`.
* `Papers.arxiv_2511_08774.lemma_x_ball`: Lemma `lemma_x_ball` of Section 3.4.
* `Papers.arxiv_2511_08774.exists_tube_box_cover_of_isCompact`: first assertion of Theorem
  `th_cv_scheme` (`⋃ x ∈ X, closedBall x δ ⊆ Φ((t_X, T_X) × Ξ_X)`).

## Source correspondence

Formalizes Lemma `lemma_x_ball` and the compact parameter-tube covering assertion of Theorem
`th_cv_scheme` (Section 3.4) of R. Bailo, J. Binard, P. Degond, P. Noble,
*A Particle method for stationary transport equations* (`arXiv:2511.08774v1`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Interval

namespace Papers.arxiv_2511_08774

open TauCeti

section BallInTubeAndCover

variable {d : ℕ}

/-- **Uniform ball-in-tube lemma**: for `-ℓ < t < 0 < T`, under `a ∈ C¹(U)`, `HasIncomingBound`,
`Ω_ℓ ⊆ charDomain`, and `‖fderiv ℝ a‖ ∈ L^∞(Φ(Ω_ℓ))`, there exists `r > 0` such that
`ball (Φ(s, ξ)) r ⊆ Φ(Ω_ℓ)` for all `s ∈ [t, T]` and `ξ ∈ ℝ^{d-1}`. -/
theorem exists_ball_subset_image_omegaTube {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {ℓ : ℝ} (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hda_mem : MemLp (fderiv ℝ a) ⊤ (volume.restrict (charFlow hd U a '' omegaTube d ℓ)))
    {t T : ℝ} (htℓ : -ℓ < t) (ht0 : t < 0) (h0T : 0 < T) :
    ∃ r > 0, ∀ s ∈ Icc t T, ∀ ξ : CoordinateSpace (d - 1),
      ball (charFlow hd U a (s, ξ)) r ⊆ charFlow hd U a '' omegaTube d ℓ := by
  let V : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ
  have hV_open : IsOpen V := isOpen_image_charFlow_of_isOpen hU ha hinc (isOpen_omegaTube ℓ) hΩ
  let Φ_eph := charPartialHomeomorph hU ha hinc (isOpen_omegaTube ℓ) hΩ
  have hℓ : 0 < ℓ := by linarith
  let t' : ℝ := (-ℓ + t) / 2
  let T' : ℝ := T + 1
  have ht'ℓ : -ℓ < t' := by dsimp only [t']; linarith
  have ht't : t' < t := by dsimp only [t']; linarith
  have hTT' : T < T' := by dsimp only [T']; linarith
  have ht'T' : t' ≤ T' := (ht't.trans ht0).le.trans (h0T.le.trans hTT'.le)
  obtain ⟨M_inv, hM_inv, hinv⟩ :=
    exists_inv_fderiv_charFlow_le hU ha hinc hℓ hΩ hda_mem ht'ℓ ht'T'
  let ρ : ℝ := min (t - t') (T' - T)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  let r : ℝ := ρ / (2 * M_inv)
  refine ⟨r, div_pos hρ (by positivity), fun s hs ξ y hy ↦ ?_⟩
  let x₀ : CoordinateSpace d := charFlow hd U a (s, ξ)
  change y ∈ ball x₀ r at hy
  rw [mem_ball, dist_eq_norm] at hy
  let B : Set (ℝ × CoordinateSpace (d - 1)) := closedBall (s, ξ) (ρ / 2)
  have hB_sub : B ⊆ Icc t' T' ×ˢ univ := by
    rintro ⟨s', ξ'⟩ hmem
    rw [mem_closedBall, dist_eq_norm, Prod.norm_def] at hmem
    have hs'_dist : |s' - s| ≤ ρ / 2 := (le_max_left _ _).trans hmem
    have hρ_le1 : ρ ≤ t - t' := min_le_left _ _
    have hρ_le2 : ρ ≤ T' - T := min_le_right _ _
    have hs'1 : t' ≤ s' := by linarith [(abs_le.mp hs'_dist).1, hs.1, hρ]
    have hs'2 : s' ≤ T' := by linarith [(abs_le.mp hs'_dist).2, hs.2, hρ]
    exact ⟨⟨hs'1, hs'2⟩, mem_univ _⟩
  have hB_tube : B ⊆ omegaTube d ℓ := fun p hp ↦ by
    rw [mem_omegaTube_iff]; exact ht'ℓ.trans_le (hB_sub hp).1.1
  let K : Set (CoordinateSpace d) := charFlow hd U a '' B
  have hK_V : K ⊆ V := image_mono hB_tube
  have hK_comp : IsCompact K := (isCompact_closedBall (s, ξ) (ρ / 2)).image_of_continuousOn
    (Φ_eph.continuousOn.mono hB_tube)
  have hK_closed : IsClosed K := hK_comp.isClosed
  let γ : ℝ → CoordinateSpace d := fun u ↦ x₀ + u • (y - x₀)
  let S_good : Set ℝ := {u ∈ Icc (0 : ℝ) 1 | ∀ v ∈ Icc 0 u, γ v ∈ K}
  have h0_good : (0 : ℝ) ∈ S_good := ⟨⟨le_rfl, zero_le_one⟩, fun v hv ↦ by
    have hv0 : v = 0 := le_antisymm hv.2 hv.1
    rw [hv0]
    exact ⟨(s, ξ), mem_closedBall_self (by positivity), by simp [γ, x₀]⟩⟩
  have hS_bdd : BddAbove S_good := ⟨1, fun _ hu ↦ hu.1.2⟩
  let u₀ : ℝ := sSup S_good
  have hu₀_Icc : u₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd h0_good, csSup_le ⟨0, h0_good⟩ fun _ hu ↦ hu.1.2⟩
  have hu₀_good : u₀ ∈ S_good := by
    refine ⟨hu₀_Icc, fun v hv ↦ ?_⟩
    rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
    · rcases eq_or_lt_of_le hu₀_Icc.1 with h0 | hu₀_pos
      · rw [← h0]; exact ⟨(s, ξ), mem_closedBall_self (by positivity), by simp [γ, x₀]⟩
      · have hmem : ∀ᶠ t in 𝓝[<] u₀, γ t ∈ K := by
          filter_upwards [Ioo_mem_nhdsLT hu₀_pos] with t ht
          obtain ⟨u, huS, htu⟩ := (lt_csSup_iff hS_bdd ⟨0, h0_good⟩).mp ht.2
          exact huS.2 t ⟨ht.1.le, htu.le⟩
        have hcont : ContinuousAt γ u₀ :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        exact hK_closed.mem_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hmem
    · obtain ⟨u, huS, hvu⟩ := (lt_csSup_iff hS_bdd ⟨0, h0_good⟩).mp hv_lt
      exact huS.2 v ⟨hv.1, hvu.le⟩
  have hseg_K : ∀ z ∈ segment ℝ x₀ (γ u₀), z ∈ K := by
    rintro z ⟨a₁, b₁, ha₁, hb₁, hab, rfl⟩
    have hcomb : a₁ • x₀ + b₁ • (x₀ + u₀ • (y - x₀)) = γ (b₁ * u₀) := by
      dsimp only [γ]
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, smul_smul]
    rw [hcomb]
    exact hu₀_good.2 (b₁ * u₀) ⟨mul_nonneg hb₁ hu₀_Icc.1,
      mul_le_of_le_one_left hu₀_Icc.1 (by linarith)⟩
  have hsymm_cd := contDiffOn_charPartialHomeomorph_symm hU
    (by simpa using ha : ContDiffOn ℝ ((0 : ℕ∞) + 1 : ℕ∞) a U) hinc (isOpen_omegaTube ℓ) hΩ
  have hdiff_seg : ∀ z ∈ segment ℝ x₀ (γ u₀), DifferentiableAt ℝ Φ_eph.symm z := fun z hz ↦
    (hsymm_cd.differentiableOn one_ne_zero).differentiableAt (hV_open.mem_nhds (hK_V (hseg_K z hz)))
  have hbd_seg : ∀ z ∈ segment ℝ x₀ (γ u₀), ‖fderiv ℝ Φ_eph.symm z‖ ≤ M_inv := fun z hz ↦ by
    obtain ⟨⟨s', ξ'⟩, hpB, rfl⟩ := hseg_K z hz
    exact (hinv s' (hB_sub hpB).1 ξ').2
  have hmvt := (convex_segment x₀ (γ u₀)).norm_image_sub_le_of_norm_fderiv_le
    hdiff_seg hbd_seg (left_mem_segment ℝ x₀ (γ u₀)) (right_mem_segment ℝ x₀ (γ u₀))
  have hΦ0 : Φ_eph.symm x₀ = (s, ξ) :=
    Φ_eph.left_inv
      (by change (s, ξ) ∈ omegaTube d ℓ; rw [mem_omegaTube_iff]; exact htℓ.trans_le hs.1)
  have hdist_lt : ‖Φ_eph.symm (γ u₀) - (s, ξ)‖ < ρ / 2 := by
    rw [← hΦ0]
    have hγu : γ u₀ - x₀ = u₀ • (y - x₀) := by dsimp only [γ]; abel
    calc ‖Φ_eph.symm (γ u₀) - Φ_eph.symm x₀‖
        ≤ M_inv * ‖γ u₀ - x₀‖ := hmvt
      _ = M_inv * (u₀ * ‖y - x₀‖) := by rw [hγu, norm_smul, Real.norm_of_nonneg hu₀_Icc.1]
      _ ≤ M_inv * ‖y - x₀‖ := by
          gcongr; exact mul_le_of_le_one_left (norm_nonneg _) hu₀_Icc.2
      _ < M_inv * r := mul_lt_mul_of_pos_left hy hM_inv
      _ = ρ / 2 := by dsimp only [r]; field_simp [hM_inv.ne']
  have hu₀_eq1 : u₀ = 1 := by
    by_contra hne
    have hu₀_lt1 : u₀ < 1 := lt_of_le_of_ne hu₀_Icc.2 hne
    have hγu_V : γ u₀ ∈ V := hK_V (hu₀_good.2 u₀ ⟨hu₀_Icc.1, le_rfl⟩)
    have hsymm_cont : ContinuousAt Φ_eph.symm (γ u₀) :=
      Φ_eph.continuousOn_symm.continuousAt (hV_open.mem_nhds hγu_V)
    have hnb : {z | z ∈ V ∧ Φ_eph.symm z ∈ ball (s, ξ) (ρ / 2)} ∈ 𝓝 (γ u₀) :=
      Filter.inter_mem (hV_open.mem_nhds hγu_V)
        (hsymm_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm])))
    obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.mem_nhds_iff.mp hnb
    have hγ_cont : ContinuousAt γ u₀ :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp
      (hγ_cont.preimage_mem_nhds (Metric.ball_mem_nhds (γ u₀) hδ'_pos))
    let u₁ : ℝ := min 1 (u₀ + η / 2)
    have hu₁_gt : u₀ < u₁ := lt_min hu₀_lt1 (by linarith)
    have hu₁_good : u₁ ∈ S_good := by
      refine ⟨⟨hu₀_Icc.1.trans hu₁_gt.le, min_le_left _ _⟩, fun v hv ↦ ?_⟩
      rcases le_or_gt v u₀ with hvu | huv
      · exact hu₀_good.2 v ⟨hv.1, hvu⟩
      · have hv_nb : v ∈ ball u₀ η := by
          rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr huv)]
          linarith [hv.2, min_le_right 1 (u₀ + η / 2)]
        obtain ⟨hzV, hzB⟩ := hδ'_ball (hη_ball hv_nb)
        refine ⟨Φ_eph.symm (γ v), ball_subset_closedBall hzB, ?_⟩
        rw [← charPartialHomeomorph_apply hU ha hinc (isOpen_omegaTube ℓ) hΩ]
        exact Φ_eph.right_inv hzV
    exact hu₁_gt.not_ge (le_csSup hS_bdd hu₁_good)
  have hy_eq : y = γ u₀ := by dsimp only [γ]; rw [hu₀_eq1, one_smul, add_sub_cancel]
  rw [hy_eq]
  exact hK_V (hu₀_good.2 u₀ ⟨hu₀_Icc.1, le_rfl⟩)

/-- **Lemma `lemma_x_ball`** (Section 3.4): if `x ∈ ℝ^d_+` and `halfSpaceStrip d δ ⊆ Φ(Ω_ℓ)` with
`0 < δ`, then there exist `-ℓ < t_x < T_x`, `ξ_x ∈ ℝ^{d-1}`, and `γ_x > 0` such that
`closedBall x δ ⊆ Φ([t_x, T_x] × closedBall ξ_x γ_x)`. -/
theorem lemma_x_ball {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {x : CoordinateSpace d} (hx : x ∈ upperHalfSpace d) :
    ∃ t_x T_x : ℝ, -ℓ < t_x ∧ t_x < T_x ∧
      ∃ (ξ_x : CoordinateSpace (d - 1)) (γ_x : ℝ), 0 < γ_x ∧
        closedBall x δ ⊆ charFlow hd U a '' (Icc t_x T_x ×ˢ closedBall ξ_x γ_x) := by
  let V : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ
  let Φ_eph := charPartialHomeomorph hU ha hinc (isOpen_omegaTube ℓ) hΩ
  have hℓ : 0 < ℓ := by
    have h0_strip : toCoord hd 0 (0 : CoordinateSpace (d - 1)) ∈ halfSpaceStrip d δ := by
      rw [mem_halfSpaceStrip_iff, firstCoord_toCoord hd]; linarith
    obtain ⟨⟨s₀, ξ₀⟩, hs₀_tube, hs₀_eq⟩ := hstrip h0_strip
    have hs₀_lt : -ℓ < s₀ := mem_omegaTube_iff.mp hs₀_tube
    have hs₀_le : s₀ ≤ 0 := by
      by_contra hpos; rw [not_le] at hpos
      have hfc := firstCoord_charFlow_pos_of_pos hU ha hinc (hΩ hs₀_tube) hpos
      rw [hs₀_eq, firstCoord_toCoord hd] at hfc
      exact lt_irrefl 0 hfc
    linarith
  have hball_V : closedBall x δ ⊆ V :=
    (closedBall_subset_halfSpaceStrip_of_le hd hx le_rfl).trans hstrip
  let K_pre : Set (ℝ × CoordinateSpace (d - 1)) := Φ_eph.symm '' closedBall x δ
  have hK_comp : IsCompact K_pre := (isCompact_closedBall x δ).image_of_continuousOn
    (Φ_eph.continuousOn_symm.mono hball_V)
  have hK_ne : K_pre.Nonempty := ⟨Φ_eph.symm x, x, mem_closedBall_self hδ.le, rfl⟩
  have hK_tube : K_pre ⊆ omegaTube d ℓ := by
    rintro _ ⟨y, hy, rfl⟩; exact Φ_eph.map_target (hball_V hy)
  let S_t : Set ℝ := Prod.fst '' K_pre
  have hS_t_comp : IsCompact S_t := hK_comp.image continuous_fst
  have hS_t_ne : S_t.Nonempty := hK_ne.image Prod.fst
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := hS_t_comp.exists_isMinOn hS_t_ne continuousOn_id
  obtain ⟨s_max, _, hs_max⟩ := hS_t_comp.exists_isMaxOn hS_t_ne continuousOn_id
  have hs_min_tube : -ℓ < s_min := by
    obtain ⟨p, hp, rfl⟩ := hs_min_mem
    exact mem_omegaTube_iff.mp (hK_tube hp)
  let t_x : ℝ := (-ℓ + s_min) / 2
  let T_x : ℝ := s_max + 1
  have ht_x_ℓ : -ℓ < t_x := by dsimp only [t_x]; linarith
  have ht_x_s : t_x < s_min := by dsimp only [t_x]; linarith
  have hs_le_max : s_min ≤ s_max := hs_max hs_min_mem
  have ht_x_T_x : t_x < T_x := by dsimp only [T_x]; linarith
  let S_xi : Set (CoordinateSpace (d - 1)) := Prod.snd '' K_pre
  have hS_xi_comp : IsCompact S_xi := hK_comp.image continuous_snd
  obtain ⟨R, hR⟩ := hS_xi_comp.isBounded.subset_closedBall (0 : CoordinateSpace (d - 1))
  let γ_x : ℝ := max R 1
  have hγ_x : 0 < γ_x := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨t_x, T_x, ht_x_ℓ, ht_x_T_x, 0, γ_x, hγ_x, fun y hy ↦ ?_⟩
  have hy_pre : Φ_eph.symm y ∈ K_pre := ⟨y, hy, rfl⟩
  refine ⟨Φ_eph.symm y, ⟨⟨ht_x_s.le.trans (hs_min ⟨_, hy_pre, rfl⟩),
    (show (Φ_eph.symm y).1 ≤ s_max from hs_max ⟨_, hy_pre, rfl⟩).trans
      (by dsimp only [T_x]; linarith)⟩,
    closedBall_subset_closedBall (le_max_left R 1) (hR ⟨_, hy_pre, rfl⟩)⟩, ?_⟩
  rw [← charPartialHomeomorph_apply hU ha hinc (isOpen_omegaTube ℓ) hΩ]
  exact Φ_eph.right_inv (hball_V hy)

/-- **Compact box cover** (Section 3.4, first assertion of Theorem `th_cv_scheme`): for every
compact `X ⊆ ℝ^d_+` under `halfSpaceStrip d δ ⊆ Φ(Ω_ℓ)` (`ℓ, δ > 0`), there exist
`-ℓ < t_X < 0 < T_X` and a compact `Ξ_X ⊆ ℝ^{d-1}` such that
`⋃ x ∈ X, closedBall x δ ⊆ Φ((t_X, T_X) × Ξ_X)`. -/
theorem exists_tube_box_cover_of_isCompact {hd : 2 ≤ d} {U : Set (CoordinateSpace d)}
    (hU : IsOpen U) {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 1 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hstrip : halfSpaceStrip d δ ⊆ charFlow hd U a '' omegaTube d ℓ)
    {X : Set (CoordinateSpace d)} (hX : IsCompact X) (hX_pos : X ⊆ upperHalfSpace d) :
    ∃ t_X T_X : ℝ, -ℓ < t_X ∧ t_X < 0 ∧ 0 < T_X ∧
      ∃ Ξ_X : Set (CoordinateSpace (d - 1)), IsCompact Ξ_X ∧
        (⋃ x ∈ X, closedBall x δ) ⊆ charFlow hd U a '' (Ioo t_X T_X ×ˢ Ξ_X) := by
  rcases eq_empty_or_nonempty X with rfl | ⟨x₀, hx₀⟩
  · exact ⟨-ℓ / 2, 1, by linarith, by linarith, one_pos, ∅, isCompact_empty, by simp⟩
  let V : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ
  let Φ_eph := charPartialHomeomorph hU ha hinc (isOpen_omegaTube ℓ) hΩ
  let K : Set (CoordinateSpace d) := Metric.cthickening δ X
  have hK_comp : IsCompact K := hX.cthickening
  have hK_V : K ⊆ V := fun y hy ↦ by
    rw [TauCeti.mem_cthickening_iff_infDist_le ⟨x₀, hx₀⟩ hδ.le] at hy
    obtain ⟨x, hxX, hxy⟩ := hX.exists_infDist_eq_dist ⟨x₀, hx₀⟩ y
    have hxy_le : dist y x ≤ δ := hxy ▸ hy
    rw [dist_eq_norm] at hxy_le
    exact hstrip ((closedBall_subset_halfSpaceStrip_of_le hd (hX_pos hxX) le_rfl)
      (mem_closedBall_iff_norm.mpr hxy_le))
  let K_pre : Set (ℝ × CoordinateSpace (d - 1)) := Φ_eph.symm '' K
  have hK_pre_comp : IsCompact K_pre := hK_comp.image_of_continuousOn
    (Φ_eph.continuousOn_symm.mono hK_V)
  have hK_pre_ne : K_pre.Nonempty := ⟨Φ_eph.symm x₀, x₀, Metric.self_subset_cthickening X hx₀, rfl⟩
  have hK_pre_tube : K_pre ⊆ omegaTube d ℓ := by
    rintro _ ⟨y, hy, rfl⟩; exact Φ_eph.map_target (hK_V hy)
  let S_t : Set ℝ := Prod.fst '' K_pre
  have hS_t_comp : IsCompact S_t := hK_pre_comp.image continuous_fst
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    hS_t_comp.exists_isMinOn (hK_pre_ne.image Prod.fst) continuousOn_id
  obtain ⟨s_max, _, hs_max⟩ :=
    hS_t_comp.exists_isMaxOn (hK_pre_ne.image Prod.fst) continuousOn_id
  have hs_min_tube : -ℓ < s_min := by
    obtain ⟨p, hp, rfl⟩ := hs_min_mem
    exact mem_omegaTube_iff.mp (hK_pre_tube hp)
  let t_X : ℝ := min ((-ℓ + s_min) / 2) (-ℓ / 2)
  let T_X : ℝ := max (s_max + 1) 1
  have ht_X_ℓ : -ℓ < t_X := lt_min (by linarith) (by linarith)
  have ht_X_0 : t_X < 0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h0_T_X : 0 < T_X := lt_of_lt_of_le one_pos (le_max_right _ _)
  have ht_X_lt_smin : t_X < s_min := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsmax_lt_TX : s_max < T_X := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let Ξ_X : Set (CoordinateSpace (d - 1)) := Prod.snd '' K_pre
  have hΞ_comp : IsCompact Ξ_X := hK_pre_comp.image continuous_snd
  refine ⟨t_X, T_X, ht_X_ℓ, ht_X_0, h0_T_X, Ξ_X, hΞ_comp, fun y hy ↦ ?_⟩
  simp only [mem_iUnion, exists_prop] at hy
  obtain ⟨x, hxX, hyx⟩ := hy
  have hyK : y ∈ K := Metric.closedBall_subset_cthickening hxX δ hyx
  have hy_pre : Φ_eph.symm y ∈ K_pre := ⟨y, hyK, rfl⟩
  refine ⟨Φ_eph.symm y, ⟨⟨ht_X_lt_smin.trans_le (hs_min ⟨_, hy_pre, rfl⟩),
    (show (Φ_eph.symm y).1 ≤ s_max from hs_max ⟨_, hy_pre, rfl⟩).trans_lt hsmax_lt_TX⟩,
    ⟨_, hy_pre, rfl⟩⟩, ?_⟩
  rw [← charPartialHomeomorph_apply hU ha hinc (isOpen_omegaTube ℓ) hΩ]
  exact Φ_eph.right_inv (hK_V hyK)

end BallInTubeAndCover

end Papers.arxiv_2511_08774
