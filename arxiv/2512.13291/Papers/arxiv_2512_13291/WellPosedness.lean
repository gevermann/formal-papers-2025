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

public import Papers.arxiv_2512_13291.WellPosednessNemytskii
public import Papers.arxiv_2512_13291.QuenchingCriteria

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Unconditional Well-Posedness for the Non-Local Quenching System

Unconditional proof of `AFJWellPosednessHypothesis` (`Papers.arxiv_2512_13291.afjWellPosedness`)
for the non-local quenching system (1.1) on $C(\overline{\Omega}, \mathbb{R}) \times
C(\overline{\Omega}, \mathbb{R})$ under standard Lean axioms:

1. Local existence and continuation to a maximal forward interval $[0, T)$ via Banach-space
   Picard--Lindelöf theory (`ODE.exists_globalForwardODESol_or_compact_exit`) on `posPairCone Ω`.
2. Finite-endpoint quenching limit: if $T < \top$, then
   $\lim_{t \nearrow T} \min\{\min_{\overline{\Omega}} u(\cdot, t),
   \min_{\overline{\Omega}} v(\cdot, t)\} = 0$.
3. Uniqueness of maximal solutions on $[0, T)$.
4. Continuous dependence on initial data on compact subintervals $[0, \hat{t}] \subset [0, T)$ via
   exit-time trapping and Grönwall's inequality.

## Main declarations

* `Papers.arxiv_2512_13291.afjWellPosedness`: unconditional proof of
  `AFJWellPosednessHypothesis`.

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 1 (well-posedness of system (1.1) and equation (1.3) / `eq-m`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_13291

/-! ### Auxiliary Box, Interval, and Exit-Time Helpers -/

section Helpers

private lemma posBox_mono {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {m₁ m₂ M₁ M₂ : ℝ}
    (hm : m₂ ≤ m₁) (hM : M₁ ≤ M₂) :
    posBox Ω m₁ M₁ ⊆ posBox Ω m₂ M₂ := fun _ hw x ↦
  ⟨hm.trans (hw x).1, (hw x).2.1.trans hM, hm.trans (hw x).2.2.1, (hw x).2.2.2.trans hM⟩

private lemma posBox_add_closedBall_subset {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace (closure Ω)] {m M r : ℝ} (hr1 : r ≤ m / 2) (hr2 : r ≤ 1)
    {w₀ w : C(closure Ω, ℝ) × C(closure Ω, ℝ)}
    (hw₀ : w₀ ∈ posBox Ω m M) (hw : ‖w - w₀‖ ≤ r) :
    w ∈ posBox Ω (m / 2) (M + 1) := by
  have habs : ∀ (f : C(closure Ω, ℝ)) (x : closure Ω), |f x| ≤ ‖f‖ := by
    intro f x
    rw [abs_le]
    refine ⟨?_, ContinuousMap.apply_le_norm f x⟩
    have h := ContinuousMap.apply_le_norm (-f) x
    rw [ContinuousMap.neg_apply, norm_neg] at h
    linarith
  rw [Prod.norm_def] at hw
  intro x
  have h1 := abs_le.mp ((habs (w.1 - w₀.1) x).trans ((le_max_left _ _).trans hw))
  have h2 := abs_le.mp ((habs (w.2 - w₀.2) x).trans ((le_max_right _ _).trans hw))
  rw [ContinuousMap.sub_apply] at h1 h2
  exact ⟨by linarith [(hw₀ x).1], by linarith [(hw₀ x).2.1],
    by linarith [(hw₀ x).2.2.1], by linarith [(hw₀ x).2.2.2]⟩

private lemma norm_sub_le_of_hasDerivAt_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {F : E → E} {U : Set E} {t₀ t₁ B : ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hU : ∀ t ∈ Set.Icc t₀ t₁, γ t ∈ U)
    (hγ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt γ (F (γ t)) (Set.Icc t₀ t₁) t)
    (hB : ∀ w ∈ U, ‖F w‖ ≤ B) :
    ‖γ t₁ - γ t₀‖ ≤ B * (t₁ - t₀) := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (f := γ) (f' := fun s ↦ F (γ s))
    hγ
    (fun s hs ↦ hB (γ s) (hU s hs))
    (convex_Icc t₀ t₁) (Set.left_mem_Icc.mpr ht₀₁) (Set.right_mem_Icc.mpr ht₀₁)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₀₁)] at hmvt

private lemma exit_time_stay_lt {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} {P : ℝ → Prop} {t₀ r : ℝ}
    (hP : ∀ {a b : ℝ}, t₀ ≤ a → a ≤ b → P b → P a)
    (hcont : ∀ t₁, t₀ ≤ t₁ → P t₁ → ContinuousOn (fun t ↦ ‖f t - g t‖) (Set.Icc t₀ t₁))
    (h0 : ‖f t₀ - g t₀‖ < r / 2)
    (hstep : ∀ t_star, t₀ < t_star → P t_star →
      (∀ s ∈ Set.Icc t₀ t_star, ‖f s - g s‖ ≤ r / 2) → ‖f t_star - g t_star‖ < r / 2) :
    ∀ t, t₀ ≤ t → P t → ‖f t - g t‖ < r / 2 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₀₁, ht₁_P, ht₁_ge⟩ := hnot
  let S : Set ℝ := {t ∈ Set.Icc t₀ t₁ | r / 2 ≤ ‖f t - g t‖}
  have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₀₁, le_rfl⟩, ht₁_ge⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S :=
    (hcont t₁ ht₀₁ ht₁_P).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t_star : ℝ := sInf S
  have ht_star_S : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_star_lt : t₀ < t_star := by
    refine lt_of_le_of_ne ht_star_S.1.1 ?_
    rintro h_eq
    rw [← h_eq] at ht_star_S
    exact h0.not_ge ht_star_S.2
  have hIco : ∀ s ∈ Set.Ico t₀ t_star, ‖f s - g s‖ < r / 2 := by
    intro s hs
    by_contra hge
    push Not at hge
    exact (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht_star_S.1.2⟩, hge⟩).not_gt hs.2
  have hle_star : ‖f t_star - g t_star‖ ≤ r / 2 := by
    have hsub : Set.Icc t₀ t_star ⊆ Set.Icc t₀ t₁ := fun s hs ↦ ⟨hs.1, hs.2.trans ht_star_S.1.2⟩
    have hca : ContinuousWithinAt (fun s ↦ ‖f s - g s‖) (Set.Iio t_star) t_star :=
      ((hcont t₁ ht₀₁ ht₁_P).continuousWithinAt ht_star_S.1).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Set.Iio t_star) (Ioi_mem_nhds ht_star_lt))
          fun s hs ↦ hsub ⟨hs.2.le, hs.1.le⟩)
    refine le_of_tendsto hca ?_
    filter_upwards [Ioo_mem_nhdsLT ht_star_lt] with s hs
    exact (hIco s ⟨hs.1.le, hs.2⟩).le
  have hIcc : ∀ s ∈ Set.Icc t₀ t_star, ‖f s - g s‖ ≤ r / 2 := fun s hs ↦
    (lt_or_eq_of_le hs.2).elim (fun h ↦ (hIco s ⟨hs.1, h⟩).le) (fun h ↦ h ▸ hle_star)
  exact ht_star_S.2.not_gt
    (hstep t_star ht_star_lt (hP ht_star_S.1.1 ht_star_S.1.2 ht₁_P) hIcc)

private lemma hasDerivWithinAt_Ici_of_timeInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {v : E} {T : WithTop ℝ} {b t : ℝ}
    (hb : Set.Icc 0 b ⊆ timeInterval T) (ht : t ∈ Set.Ico 0 b)
    (hd : HasDerivWithinAt γ v (timeInterval T) t) :
    HasDerivWithinAt γ v (Set.Ici t) t :=
  hd.mono_of_mem_nhdsWithin (mem_of_superset
    (inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds ht.2))
    fun _ hs ↦ hb ⟨ht.1.trans hs.1, hs.2.le⟩)

end Helpers

/-! ### Maximal Forward Existence, Finite-Time Quenching Limit, and Uniqueness -/

section MaximalSolution

private lemma finiteEndpoint_eventually_lt {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) [CompactSpace (closure Ω)]
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta
      u₀ v₀ (T_fin : WithTop ℝ) u v)
    (hT_pos : 0 < T_fin)
    (hγ_sol : ODE.IsForwardODESolIco
      (afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta)
      (posPairCone Ω) (u₀, v₀) T_fin (fun t ↦ (u t, v t)))
    (hescape : ∀ K : Set (C(closure Ω, ℝ) × C(closure Ω, ℝ)),
      IsCompact K → K ⊆ posPairCone Ω → ∀ᶠ t in 𝓝[<] T_fin, (u t, v t) ∉ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T_fin, min (spatialMin (u t)) (spatialMin (v t)) < ε := by
  let γ : ℝ → C(closure Ω, ℝ) × C(closure Ω, ℝ) := fun t ↦ (u t, v t)
  let F := afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  let M : ℝ := max (max 1 ‖u₀‖) (max 1 ‖v₀‖)
  have huv_le : ∀ t ∈ Set.Ico 0 T_fin, ∀ x : closure Ω, u t x ≤ M ∧ v t x ≤ M := by
    intro t ht x
    have ht' : t ∈ timeInterval (T_fin : WithTop ℝ) := by simpa using ht
    have hbd := solution_le_const_bound hΩ hJ hp hsol t ht' x
    exact ⟨hbd.1.trans (le_max_left _ _), hbd.2.trans (le_max_right _ _)⟩
  have hεM : ε ≤ M := by
    obtain ⟨t_ex, ht_ex_not, ht_ex_mem⟩ := (hnot.and_eventually (Ioo_mem_nhdsLT hT_pos)).exists
    obtain ⟨x_ex, hx_ex⟩ := hΩ.nonempty_closure
    exact ((le_of_not_gt ht_ex_not).trans (min_le_left _ _)).trans
      ((spatialMin_le hΩ.isBounded (u t_ex) ⟨x_ex, hx_ex⟩).trans
        (huv_le t_ex ⟨ht_ex_mem.1.le, ht_ex_mem.2⟩ ⟨x_ex, hx_ex⟩).1)
  let m' : ℝ := ε / 2
  let M' : ℝ := M + 1
  have hm' : 0 < m' := half_pos hε
  have hm'M' : m' ≤ M' := by dsimp [m', M']; linarith
  obtain ⟨B_raw, hB_raw⟩ : ∃ B_raw : ℝ, ∀ w ∈ posBox Ω m' M', ‖F w‖ ≤ B_raw :=
    ⟨_, norm_afjSystemField_le_on_posBox hΩ.isBounded J hJ.continuous
      lam mu p q alpha beta m' M' hm' hm'M'⟩
  let B : ℝ := max B_raw 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hB_bound : ∀ w ∈ posBox Ω m' M', ‖F w‖ ≤ B :=
    fun w hw ↦ (hB_raw w hw).trans (le_max_left _ _)
  let r : ℝ := min (ε / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hε) zero_lt_one
  let δ : ℝ := r / (B + 1)
  have ha_lt : max 0 (T_fin - δ / 2) < T_fin :=
    max_lt hT_pos (sub_lt_self T_fin (half_pos (div_pos hr_pos (by linarith))))
  obtain ⟨t₀, ht₀_not, ht₀_mem⟩ := (hnot.and_eventually (Ioo_mem_nhdsLT ha_lt)).exists
  have ht₀_min : ε ≤ min (spatialMin (u t₀)) (spatialMin (v t₀)) := le_of_not_gt ht₀_not
  have ht₀_nonneg : 0 ≤ t₀ := (le_max_left 0 _).trans ht₀_mem.1.le
  have ht₀_lt : t₀ < T_fin := ht₀_mem.2
  have hT_sub_t₀ : T_fin - t₀ < δ / 2 := by
    have h1 : T_fin - δ / 2 ≤ max 0 (T_fin - δ / 2) := le_max_right _ _
    linarith [ht₀_mem.1]
  have hγt₀_box : γ t₀ ∈ posBox Ω ε M := fun x ↦
    ⟨(ht₀_min.trans (min_le_left _ _)).trans (spatialMin_le hΩ.isBounded (u t₀) x),
     (huv_le t₀ ⟨ht₀_nonneg, ht₀_lt⟩ x).1,
     (ht₀_min.trans (min_le_right _ _)).trans (spatialMin_le hΩ.isBounded (v t₀) x),
     (huv_le t₀ ⟨ht₀_nonneg, ht₀_lt⟩ x).2⟩
  have hstay : ∀ t ∈ Set.Ico t₀ T_fin, ‖γ t - γ t₀‖ < r / 2 := by
    intro t ht
    refine exit_time_stay_lt (f := γ) (g := fun _ ↦ γ t₀) (P := (· < T_fin))
      (fun _ hab hb ↦ lt_of_le_of_lt hab hb) ?_ (by simpa using half_pos hr_pos) ?_ t ht.1 ht.2
    · intro t₁ _ ht₁
      have hsub1 : Set.Icc t₀ t₁ ⊆ Set.Ico 0 T_fin :=
        fun s hs ↦ ⟨ht₀_nonneg.trans hs.1, hs.2.trans_lt ht₁⟩
      exact ((hγ_sol.continuousOn.mono hsub1).sub continuousOn_const).norm
    · intro t_star ht₀_star ht_star_lt hIcc
      have hbox_star : ∀ s ∈ Set.Icc t₀ t_star, γ s ∈ posBox Ω m' M' := fun s hs ↦
        posBox_add_closedBall_subset (min_le_left _ _) (min_le_right _ _) hγt₀_box
          ((hIcc s hs).trans (half_le_self hr_pos.le))
      have hsub_star : Set.Icc t₀ t_star ⊆ Set.Ico 0 T_fin :=
        fun s hs ↦ ⟨ht₀_nonneg.trans hs.1, hs.2.trans_lt ht_star_lt⟩
      have hmvt := norm_sub_le_of_hasDerivAt_bound ht₀_star.le hbox_star
        (fun s hs ↦ (hγ_sol.hasDerivWithinAt (hsub_star hs)).mono hsub_star)
        hB_bound
      have hB_mul : B * (t_star - t₀) ≤ B * (δ / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hB_nonneg
      have hB_lt : B * (δ / 2) < r / 2 := by
        have heq : B * (δ / 2) = (B / (B + 1)) * (r / 2) := by dsimp [δ]; ring
        rw [heq]
        simpa using mul_lt_mul_of_pos_right
          ((div_lt_one (by linarith)).mpr (by linarith)) (half_pos hr_pos)
      linarith
  have hIco_box : ∀ t ∈ Set.Ico t₀ T_fin, γ t ∈ posBox Ω m' M' := fun t ht ↦
    posBox_add_closedBall_subset (min_le_left _ _) (min_le_right _ _) hγt₀_box
      ((hstay t ht).le.trans (half_le_self hr_pos.le))
  have hLip_γ : ∀ s₁ ∈ Set.Ico t₀ T_fin, ∀ s₂ ∈ Set.Ico t₀ T_fin,
      dist (γ s₁) (γ s₂) ≤ B * dist s₁ s₂ := by
    intro s₁ hs₁ s₂ hs₂
    wlog hs₁₂ : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm, dist_comm s₁ s₂]
      exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hs₁₂)
    have hsub₁₂ : Set.Icc s₁ s₂ ⊆ Set.Ico 0 T_fin :=
      fun s hs ↦ ⟨ht₀_nonneg.trans (hs₁.1.trans hs.1), hs.2.trans_lt hs₂.2⟩
    have hmvt := norm_sub_le_of_hasDerivAt_bound hs₁₂
      (fun s hs ↦ hIco_box s ⟨hs₁.1.trans hs.1, hs.2.trans_lt hs₂.2⟩)
      (fun s hs ↦ (hγ_sol.hasDerivWithinAt (hsub₁₂ hs)).mono hsub₁₂)
      hB_bound
    rw [dist_eq_norm, norm_sub_rev, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hs₁₂)]
    exact hmvt
  have hmem_Ico : Set.Ico t₀ T_fin ∈ 𝓝[<] T_fin :=
    mem_of_superset (Ioo_mem_nhdsLT ht₀_lt) fun s hs ↦ ⟨hs.1.le, hs.2⟩
  have hcauchy : Cauchy (Filter.map γ (𝓝[<] T_fin)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun η hη ↦ ?_⟩
    let δ' : ℝ := η / (B + 1)
    have hδ' : 0 < δ' := div_pos hη (by linarith)
    refine ⟨γ '' (Set.Ico t₀ T_fin ∩ Metric.ball T_fin (δ' / 2)),
      image_mem_map (inter_mem hmem_Ico
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds T_fin (half_pos hδ')))), ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have htri : dist s₁ s₂ ≤ δ' / 2 + δ' / 2 :=
      (dist_triangle s₁ T_fin s₂).trans (add_le_add hs₁.2.le (dist_comm T_fin s₂ ▸ hs₂.2.le))
    calc dist (γ s₁) (γ s₂)
        ≤ B * dist s₁ s₂ := hLip_γ s₁ hs₁.1 s₂ hs₂.1
      _ ≤ B * (δ' / 2 + δ' / 2) := mul_le_mul_of_nonneg_left htri hB_nonneg
      _ = (B / (B + 1)) * η := by dsimp [δ']; ring
      _ < 1 * η := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hη
      _ = η := one_mul η
  obtain ⟨w_lim, hw_lim⟩ := CompleteSpace.complete hcauchy
  have hw_lim_box : w_lim ∈ posBox Ω m' M' :=
    (isClosed_posBox Ω m' M').mem_of_tendsto hw_lim (mem_of_superset hmem_Ico hIco_box)
  let g : ℝ → C(closure Ω, ℝ) × C(closure Ω, ℝ) := fun t ↦ if t < T_fin then γ t else w_lim
  have hg_cont : ContinuousOn g (Set.Icc t₀ T_fin) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with ht_lt | ht_eq
    · have hmem : Set.Ico 0 T_fin ∈ 𝓝[Set.Icc t₀ T_fin] t :=
        mem_of_superset (inter_mem_nhdsWithin (Set.Icc t₀ T_fin) (Iio_mem_nhds ht_lt))
          fun s hs ↦ ⟨ht₀_nonneg.trans hs.1.1, hs.2⟩
      have hγ_cwa : ContinuousWithinAt γ (Set.Icc t₀ T_fin) t :=
        (hγ_sol.continuousOn t ⟨ht₀_nonneg.trans ht.1, ht_lt⟩).mono_of_mem_nhdsWithin hmem
      have hg_eq : ∀ᶠ s in 𝓝[Set.Icc t₀ T_fin] t, g s = γ s := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt)] with s hs
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)
      have hgt : g t = γ t := ite_eq_left_iff.mpr fun h ↦ False.elim (h ht_lt)
      exact hγ_cwa.congr_of_eventuallyEq hg_eq hgt
    · rw [ht_eq]
      have hgT : g T_fin = w_lim :=
        ite_eq_right_iff.mpr fun h ↦ False.elim ((lt_irrefl T_fin) h)
      have h1 : ContinuousWithinAt g (Set.Iio T_fin) T_fin := by
        rw [ContinuousWithinAt, hgT]
        refine Tendsto.congr' ?_ hw_lim
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)).symm
      refine (h1.union continuousWithinAt_singleton).mono fun s hs ↦ ?_
      exact (lt_or_eq_of_le hs.2).elim Or.inl Or.inr
  let K : Set (C(closure Ω, ℝ) × C(closure Ω, ℝ)) := g '' Set.Icc t₀ T_fin
  have hK_sub : K ⊆ posPairCone Ω := by
    rintro _ ⟨t, ht, rfl⟩
    change (if t < T_fin then γ t else w_lim) ∈ posPairCone Ω
    by_cases hlt : t < T_fin
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]
      exact posBox_subset_posPairCone hm' (hIco_box t ⟨ht.1, hlt⟩)
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h)]
      exact posBox_subset_posPairCone hm' hw_lim_box
  have hinK : ∀ᶠ t in 𝓝[<] T_fin, γ t ∈ K := by
    filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with t ht
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht.2)⟩
  obtain ⟨_, hnot_mem, hmem_K⟩ :=
    ((hescape K (isCompact_Icc.image_of_continuousOn hg_cont) hK_sub).and hinK).exists
  exact hnot_mem hmem_K

private lemma false_of_quenches_of_eqOn_Ico {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {T_fin' : ℝ} {u' v' u v : ℝ → C(closure Ω, ℝ)}
    (hquench' : Quenches T_fin' u' v')
    (heq_Ico : Set.EqOn (fun t ↦ (u' t, v' t)) (fun t ↦ (u t, v t)) (Set.Ico 0 T_fin'))
    (hpos_at : (u T_fin', v T_fin') ∈ posPairCone Ω)
    (hcont_at : ContinuousAt (fun t ↦ (u t, v t)) T_fin') : False := by
  have hquench_parts := (quenches_iff T_fin' u' v').mp hquench'
  have hT_fin'_pos : 0 < T_fin' := hquench_parts.1
  let m_at : ℝ := min (spatialMin (u T_fin')) (spatialMin (v T_fin'))
  have hm_at_pos : 0 < m_at := lt_min
    (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u T_fin') fun x ↦ (hpos_at x).1)
    (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (v T_fin') fun x ↦ (hpos_at x).2)
  have hm_cont : ContinuousAt (fun t ↦ min (spatialMin (u t)) (spatialMin (v t))) T_fin' :=
    continuous_min.continuousAt.comp
      (((continuous_spatialMin hΩ.nonempty hΩ.isBounded).continuousAt.comp
          (continuous_fst.continuousAt.comp hcont_at)).prodMk
        ((continuous_spatialMin hΩ.nonempty hΩ.isBounded).continuousAt.comp
          (continuous_snd.continuousAt.comp hcont_at)))
  have htend : Tendsto (fun t ↦ min (spatialMin (u t)) (spatialMin (v t)))
      (𝓝[<] T_fin') (𝓝 m_at) := hm_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev_gt : ∀ᶠ t in 𝓝[<] T_fin',
      m_at / 2 < min (spatialMin (u' t)) (spatialMin (v' t)) := by
    filter_upwards [htend (Ioi_mem_nhds (half_lt_self hm_at_pos)),
      Ioo_mem_nhdsLT hT_fin'_pos] with t ht_gt ht_Ioo
    have heq := heq_Ico ⟨ht_Ioo.1.le, ht_Ioo.2⟩
    have hu_eq : u' t = u t := congrArg Prod.fst heq
    have hv_eq : v' t = v t := congrArg Prod.snd heq
    simpa [hu_eq, hv_eq] using ht_gt
  obtain ⟨_, hgt, hlt'⟩ :=
    (hev_gt.and_frequently (hquench_parts.2.2 (m_at / 2) (half_pos hm_at_pos))).exists
  exact hgt.not_gt hlt'

private lemma exists_maximalForwardSolution {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) [CompactSpace (closure Ω)]
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    (u₀ v₀ : C(closure Ω, ℝ)) (hpos₀ : ∀ x : closure Ω, 0 < u₀ x ∧ 0 < v₀ x) :
    ∃ (T : WithTop ℝ) (u v : ℝ → C(closure Ω, ℝ)),
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v ∧
      (T = ⊤ ∨ ∃ T_fin : ℝ, T = (T_fin : WithTop ℝ) ∧ Quenches T_fin u v) ∧
      (∀ T_fin : ℝ, T = (T_fin : WithTop ℝ) →
        Tendsto (fun t ↦ min (spatialMin (u t)) (spatialMin (v t)))
          (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0)) ∧
      (∀ (u' v' : ℝ → C(closure Ω, ℝ)) (T' : WithTop ℝ),
        IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T' u' v' →
        (T' = ⊤ ∨ ∃ T_fin' : ℝ, T' = (T_fin' : WithTop ℝ) ∧ Quenches T_fin' u' v') →
        T' = T ∧ ∀ t ∈ timeInterval T, u' t = u t ∧ v' t = v t) := by
  classical
  let F := afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta
  have hF_lip : LocallyLipschitzOn (posPairCone Ω) F :=
    locallyLipschitzOn_afjSystemField hΩ J hJ.continuous lam mu p q alpha beta
  have hsol_of_ico : ∀ {T_fin : ℝ} {γ : ℝ → C(closure Ω, ℝ) × C(closure Ω, ℝ)},
      ODE.IsForwardODESolIco F (posPairCone Ω) (u₀, v₀) T_fin γ →
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta
        u₀ v₀ (T_fin : WithTop ℝ) (fun t ↦ (γ t).1) (fun t ↦ (γ t).2) := by
    intro T_fin γ hγ
    refine isClassicalSolution_of_hasDerivWithinAt_timeInterval hΩ hJ lam mu p q alpha beta
      (WithTop.coe_pos.mpr hγ.pos) hγ.apply_zero fun t ht ↦ ?_
    rw [timeInterval_coe] at ht ⊢
    exact ⟨hγ.mem_domain ht, hγ.hasDerivWithinAt ht⟩
  have hico_of_sol : ∀ {u' v' : ℝ → C(closure Ω, ℝ)} {T_fin' : ℝ},
      0 < T_fin' →
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta
        u₀ v₀ (T_fin' : WithTop ℝ) u' v' →
      ODE.IsForwardODESolIco F (posPairCone Ω) (u₀, v₀) T_fin' (fun t ↦ (u' t, v' t)) := by
    intro u' v' T_fin' hT_fin' hsol'
    have hderiv' := hasDerivWithinAt_of_isClassicalSolution hΩ hJ hsol'
    refine ⟨hT_fin', Prod.ext hsol'.u_init hsol'.v_init, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact (hderiv' t (timeInterval_coe T_fin' ▸ ht)).1
    · have hd := (hderiv' t (timeInterval_coe T_fin' ▸ ht)).2
      rwa [timeInterval_coe] at hd
  have hglob_of_sol : ∀ {u' v' : ℝ → C(closure Ω, ℝ)},
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u' v' →
      ODE.IsGlobalForwardODESol F (posPairCone Ω) (u₀, v₀) (fun t ↦ (u' t, v' t)) := by
    intro u' v' hsol'
    have hderiv' := hasDerivWithinAt_of_isClassicalSolution hΩ hJ hsol'
    refine ⟨Prod.ext hsol'.u_init hsol'.v_init, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact (hderiv' t (timeInterval_top.symm ▸ ht)).1
    · have hd := (hderiv' t (timeInterval_top.symm ▸ ht)).2
      rwa [timeInterval_top] at hd
  rcases ODE.exists_globalForwardODESol_or_compact_exit (isOpen_posPairCone hΩ) hF_lip
      (show (u₀, v₀) ∈ posPairCone Ω from hpos₀) with
    ⟨γ, hγ_glob, hγ_uniq⟩ | ⟨T_max, hT_max_pos, γ, hfwd_eq, hγ_ico, -, hexit⟩
  · let u : ℝ → C(closure Ω, ℝ) := fun t ↦ (γ t).1
    let v : ℝ → C(closure Ω, ℝ) := fun t ↦ (γ t).2
    have hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ ⊤ u v := by
      refine isClassicalSolution_of_hasDerivWithinAt_timeInterval hΩ hJ lam mu p q alpha beta
        (WithTop.coe_lt_top 0) hγ_glob.apply_zero fun t ht ↦ ?_
      rw [timeInterval_top] at ht ⊢
      exact ⟨hγ_glob.mem_domain ht, hγ_glob.hasDerivWithinAt ht⟩
    refine ⟨⊤, u, v, hsol, Or.inl rfl, fun _ h ↦ False.elim (WithTop.coe_ne_top h.symm),
      fun u' v' T' hsol' hmax' ↦ ?_⟩
    rcases hmax' with rfl | ⟨T_fin', rfl, hquench'⟩
    · have heq := hγ_uniq (fun t ↦ (u' t, v' t)) (hglob_of_sol hsol')
      refine ⟨rfl, fun t ht ↦ ?_⟩
      rw [timeInterval_top] at ht
      exact ⟨congrArg Prod.fst (heq ht), congrArg Prod.snd (heq ht)⟩
    · have hT_fin'_pos : 0 < T_fin' := ((quenches_iff T_fin' u' v').mp hquench').1
      have heq_Ico :
          Set.EqOn (fun t ↦ (u' t, v' t)) (fun t ↦ (u t, v t)) (Set.Ico 0 T_fin') :=
        ODE.eqOn_Ico_of_locallyLipschitzOn hF_lip
          (hico_of_sol hT_fin'_pos hsol') (hγ_glob.restrict_Ico hT_fin'_pos)
      exact False.elim (false_of_quenches_of_eqOn_Ico hΩ hquench' heq_Ico
        (hγ_glob.mem_domain hT_fin'_pos.le) (hγ_glob.hasDerivAt hT_fin'_pos).continuousAt)
  · let u : ℝ → C(closure Ω, ℝ) := fun t ↦ (γ t).1
    let v : ℝ → C(closure Ω, ℝ) := fun t ↦ (γ t).2
    have hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta
        u₀ v₀ (T_max : WithTop ℝ) u v := hsol_of_ico hγ_ico
    have hf_pos : ∀ t ∈ Set.Ico 0 T_max, 0 < min (spatialMin (u t)) (spatialMin (v t)) := by
      intro t ht
      have ht' : t ∈ timeInterval (T_max : WithTop ℝ) := by simpa using ht
      exact lt_min
        (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t) (hsol.u_pos ht'))
        (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (v t) (hsol.v_pos ht'))
    have hev_lt : ∀ ε > 0, ∀ᶠ t in 𝓝[<] T_max,
        min (spatialMin (u t)) (spatialMin (v t)) < ε := fun ε hε ↦
      finiteEndpoint_eventually_lt hΩ hJ hp hsol hT_max_pos hγ_ico
        (fun K hK hK_sub ↦ ODE.eventually_not_mem_of_compact_exit (hexit K hK hK_sub)) hε
    have hlim_max : Tendsto (fun t ↦ min (spatialMin (u t)) (spatialMin (v t)))
        (nhdsWithin T_max (Set.Iio T_max)) (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hev_lt ε hε, Ioo_mem_nhdsLT hT_max_pos] with t ht_lt ht_Ioo
      rw [Real.dist_eq, sub_zero, abs_of_pos (hf_pos t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)]
      exact ht_lt
    have hquench_max : Quenches T_max u v :=
      (quenches_iff T_max u v).mpr ⟨hT_max_pos,
        by filter_upwards [Ioo_mem_nhdsLT hT_max_pos] with t ht_Ioo
           exact (hf_pos t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).le,
        fun ε hε ↦ (hev_lt ε hε).frequently⟩
    refine ⟨(T_max : WithTop ℝ), u, v, hsol, Or.inr ⟨T_max, rfl, hquench_max⟩, ?_, ?_⟩
    · intro T_fin hT_eq
      obtain rfl := (WithTop.coe_injective hT_eq).symm
      exact hlim_max
    · intro u' v' T' hsol' hmax'
      rcases hmax' with rfl | ⟨T_fin', rfl, hquench'⟩
      · have hmem_top : T_max ∈ ODE.forwardExistenceSet F (posPairCone Ω) (u₀, v₀) :=
          ODE.mem_forwardExistenceSet_iff.mpr
            ⟨fun t ↦ (u' t, v' t), (hglob_of_sol hsol').restrict_Icc hT_max_pos.le⟩
        rw [hfwd_eq] at hmem_top
        exact False.elim (lt_irrefl T_max hmem_top.2)
      · have hT_fin'_pos : 0 < T_fin' := ((quenches_iff T_fin' u' v').mp hquench').1
        have hγ'_ico := hico_of_sol hT_fin'_pos hsol'
        have hT_le : T_fin' ≤ T_max := by
          by_contra hlt
          push Not at hlt
          have hmem_loc : T_max ∈ ODE.forwardExistenceSet F (posPairCone Ω) (u₀, v₀) :=
            ODE.mem_forwardExistenceSet_iff.mpr
              ⟨fun t ↦ (u' t, v' t), hγ'_ico.restrict_Icc hT_max_pos.le hlt⟩
          rw [hfwd_eq] at hmem_loc
          exact lt_irrefl T_max hmem_loc.2
        have hγ_ico_sub :
            ODE.IsForwardODESolIco F (posPairCone Ω) (u₀, v₀) T_fin' γ :=
          ⟨hT_fin'_pos, hγ_ico.apply_zero,
            fun t ht ↦ hγ_ico.mem_domain ⟨ht.1, ht.2.trans_le hT_le⟩,
            fun t ht ↦ (hγ_ico.hasDerivWithinAt ⟨ht.1, ht.2.trans_le hT_le⟩).mono
              (Set.Ico_subset_Ico_right hT_le)⟩
        have heq_Ico :
            Set.EqOn (fun t ↦ (u' t, v' t)) (fun t ↦ (u t, v t)) (Set.Ico 0 T_fin') :=
          ODE.eqOn_Ico_of_locallyLipschitzOn hF_lip hγ'_ico hγ_ico_sub
        have hnot_lt : ¬ (T_fin' < T_max) := fun hlt ↦
          false_of_quenches_of_eqOn_Ico hΩ hquench' heq_Ico
            (hγ_ico.mem_domain ⟨hT_fin'_pos.le, hlt⟩)
            (hγ_ico.hasDerivAt ⟨hT_fin'_pos, hlt⟩).continuousAt
        have hT_eq : (T_fin' : WithTop ℝ) = (T_max : WithTop ℝ) :=
          WithTop.coe_eq_coe.mpr (le_antisymm hT_le (not_lt.mp hnot_lt))
        refine ⟨hT_eq, fun t ht ↦ ?_⟩
        rw [← hT_eq, timeInterval_coe] at ht
        have heq := heq_Ico ht
        exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

end MaximalSolution

/-! ### Continuous Dependence on Initial Data and Main Theorem -/

section ContinuousDependence

private lemma continuousDependence_of_maximal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) [CompactSpace (closure Ω)]
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v)
    {t_hat : ℝ} (ht_hat : t_hat ∈ timeInterval T) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (u₀' v₀' : C(closure Ω, ℝ)),
      (∀ x : closure Ω, 0 < u₀' x ∧ 0 < v₀' x) →
      ‖u₀' - u₀‖ < δ → ‖v₀' - v₀‖ < δ →
      ∃ (T' : WithTop ℝ) (u' v' : ℝ → C(closure Ω, ℝ)),
        IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀' v₀' T' u' v' ∧
        (T' = ⊤ ∨ ∃ T_fin' : ℝ, T' = (T_fin' : WithTop ℝ) ∧ Quenches T_fin' u' v') ∧
        t_hat ∈ timeInterval T' ∧
        ‖u' t_hat - u t_hat‖ < η ∧ ‖v' t_hat - v t_hat‖ < η := by
  let γ : ℝ → C(closure Ω, ℝ) × C(closure Ω, ℝ) := fun t ↦ (u t, v t)
  let F := afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta
  have ht_hat_parts : 0 ≤ t_hat ∧ (t_hat : WithTop ℝ) < T :=
    (mem_timeInterval_iff.mp ht_hat)
  have hIcc_sub_T : Set.Icc 0 t_hat ⊆ timeInterval T :=
    fun t ht ↦ mem_timeInterval_iff.mpr
      ⟨ht.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) ht_hat_parts.2⟩
  have hm_cont : ContinuousOn (fun t ↦ min (spatialMin (u t)) (spatialMin (v t)))
      (Set.Icc 0 t_hat) :=
    continuous_min.comp_continuousOn
      (((continuous_spatialMin hΩ.nonempty hΩ.isBounded).comp_continuousOn
          (hsol.continuousOn_u.mono hIcc_sub_T)).prodMk
        ((continuous_spatialMin hΩ.nonempty hΩ.isBounded).comp_continuousOn
          (hsol.continuousOn_v.mono hIcc_sub_T)))
  obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr ht_hat_parts.1⟩ hm_cont
  let m₀ : ℝ := min (spatialMin (u t_min)) (spatialMin (v t_min))
  have hm₀_pos : 0 < m₀ := lt_min
    (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t_min)
      (hsol.u_pos (hIcc_sub_T ht_min_mem)))
    (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (v t_min)
      (hsol.v_pos (hIcc_sub_T ht_min_mem)))
  let M₀ : ℝ := max (max 1 ‖u₀‖) (max 1 ‖v₀‖)
  have hγ_box : ∀ t ∈ Set.Icc 0 t_hat, γ t ∈ posBox Ω m₀ M₀ := by
    intro t ht x
    have hm_t : m₀ ≤ min (spatialMin (u t)) (spatialMin (v t)) := ht_min ht
    have hbd := solution_le_const_bound hΩ hJ hp hsol t (hIcc_sub_T ht) x
    exact ⟨(hm_t.trans (min_le_left _ _)).trans (spatialMin_le hΩ.isBounded (u t) x),
      hbd.1.trans (le_max_left _ _),
      (hm_t.trans (min_le_right _ _)).trans (spatialMin_le hΩ.isBounded (v t) x),
      hbd.2.trans (le_max_right _ _)⟩
  have hm₀_le_M₀ : m₀ ≤ M₀ := by
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty_closure
    have hb0 := hγ_box 0 (Set.left_mem_Icc.mpr ht_hat_parts.1) ⟨x₀, hx₀⟩
    exact hb0.1.trans hb0.2.1
  have hm₀_half : 0 < m₀ / 2 := half_pos hm₀_pos
  obtain ⟨K, hLip⟩ := lipschitzOnWith_afjSystemField_posBox hΩ J hJ.continuous
    lam mu p q alpha beta (m₀ / 2) (M₀ + 1) hm₀_half (by linarith)
  let r : ℝ := min (m₀ / 2) 1
  have hr_pos : 0 < r := lt_min hm₀_half zero_lt_one
  let δ : ℝ := min (r / 2) η / (2 * (Real.exp ((K : ℝ) * t_hat) + 1))
  have hδ_pos : 0 < δ :=
    div_pos (lt_min (half_pos hr_pos) hη)
      (mul_pos zero_lt_two (add_pos (Real.exp_pos _) zero_lt_one))
  have hδ_exp_lt : δ * Real.exp ((K : ℝ) * t_hat) < min (r / 2) η := by
    let E_val : ℝ := Real.exp ((K : ℝ) * t_hat)
    have hE_pos : 0 < E_val := Real.exp_pos _
    have hfrac : E_val / (2 * (E_val + 1)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have heq : δ * Real.exp ((K : ℝ) * t_hat) =
        min (r / 2) η * (E_val / (2 * (E_val + 1))) := by
      dsimp [δ, E_val]
      ring
    rw [heq]
    simpa using mul_lt_mul_of_pos_left hfrac (lt_min (half_pos hr_pos) hη)
  have hδ_lt_min : δ < min (r / 2) η := by
    have hle : δ ≤ δ * Real.exp ((K : ℝ) * t_hat) := by
      simpa using mul_le_mul_of_nonneg_left
        (Real.one_le_exp (mul_nonneg K.2 ht_hat_parts.1)) hδ_pos.le
    exact hle.trans_lt hδ_exp_lt
  refine ⟨δ, hδ_pos, fun u₀' v₀' hpos₀' hu₀' hv₀' ↦ ?_⟩
  obtain ⟨T', u', v', hsol', hmax', hlim', -⟩ :=
    exists_maximalForwardSolution hΩ hJ hp u₀' v₀' hpos₀'
  let γ' : ℝ → C(closure Ω, ℝ) × C(closure Ω, ℝ) := fun t ↦ (u' t, v' t)
  have hγ'0 : ‖γ' 0 - γ 0‖ < δ := by
    rw [Prod.norm_def]
    change max ‖u' 0 - u 0‖ ‖v' 0 - v 0‖ < δ
    rw [hsol'.u_init, hsol'.v_init, hsol.u_init, hsol.v_init]
    exact max_lt hu₀' hv₀'
  have hgronwall_on : ∀ b : ℝ, 0 ≤ b → b ≤ t_hat → Set.Icc 0 b ⊆ timeInterval T' →
      (∀ s ∈ Set.Icc 0 b, γ' s ∈ posBox Ω (m₀ / 2) (M₀ + 1)) →
      ‖γ' b - γ b‖ ≤ δ * Real.exp ((K : ℝ) * b) := by
    intro b hb0 hbt hbT' hbox'
    have hbT : Set.Icc 0 b ⊆ timeInterval T := fun s hs ↦ hIcc_sub_T ⟨hs.1, hs.2.trans hbt⟩
    have hcont' : ContinuousOn γ' (Set.Icc 0 b) :=
      (hsol'.continuousOn_u.prodMk hsol'.continuousOn_v).mono hbT'
    have hcont : ContinuousOn γ (Set.Icc 0 b) :=
      (hsol.continuousOn_u.prodMk hsol.continuousOn_v).mono hbT
    have hd' : ∀ s ∈ Set.Ico 0 b, HasDerivWithinAt γ' (F (γ' s)) (Set.Ici s) s := fun s hs ↦
      hasDerivWithinAt_Ici_of_timeInterval hbT' hs
        (hasDerivWithinAt_of_isClassicalSolution hΩ hJ hsol' s (hbT' ⟨hs.1, hs.2.le⟩)).2
    have hd : ∀ s ∈ Set.Ico 0 b, HasDerivWithinAt γ (F (γ s)) (Set.Ici s) s := fun s hs ↦
      hasDerivWithinAt_Ici_of_timeInterval hbT hs
        (hasDerivWithinAt_of_isClassicalSolution hΩ hJ hsol s (hbT ⟨hs.1, hs.2.le⟩)).2
    have hbox : ∀ s ∈ Set.Ico 0 b, γ s ∈ posBox Ω (m₀ / 2) (M₀ + 1) := fun s hs ↦
      posBox_mono (by linarith) (by linarith) (hγ_box s ⟨hs.1, hs.2.le.trans hbt⟩)
    have hbound : ∀ s ∈ Set.Ico 0 b, ‖F (γ' s) - F (γ s)‖ ≤ (K : ℝ) * ‖γ' s - γ s‖ + 0 := by
      intro s hs
      rw [add_zero, ← dist_eq_norm, ← dist_eq_norm]
      exact hLip.dist_le_mul _ (hbox' s ⟨hs.1, hs.2.le⟩) _ (hbox s hs)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (hcont'.sub hcont) (fun s hs ↦ (hd' s hs).sub (hd s hs)) hγ'0.le hbound b ⟨hb0, le_rfl⟩
    rwa [sub_zero, gronwallBound_ε0] at hgr
  have hstay : ∀ t ∈ timeInterval T' ∩ Set.Icc 0 t_hat, ‖γ' t - γ t‖ < r / 2 := by
    intro t ⟨ht_T', ht_Icc⟩
    have ht_lt_T' : (t : WithTop ℝ) < T' := (mem_timeInterval_iff.mp ht_T').2
    refine exit_time_stay_lt (f := γ') (g := γ)
      (P := fun s ↦ (s : WithTop ℝ) < T' ∧ s ≤ t_hat)
      (fun _ hab hb ↦ ⟨lt_of_le_of_lt (WithTop.coe_le_coe.mpr hab) hb.1, hab.trans hb.2⟩)
      ?_ (hγ'0.trans (hδ_lt_min.trans_le (min_le_left _ _))) ?_
      t ht_Icc.1 ⟨ht_lt_T', ht_Icc.2⟩
    · intro t₁ ht₀₁ ht₁
      have hsub1 : Set.Icc 0 t₁ ⊆ timeInterval T' :=
        fun s hs ↦ mem_timeInterval_iff.mpr
          ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) ht₁.1⟩
      have hsub2 : Set.Icc 0 t₁ ⊆ timeInterval T :=
        fun s hs ↦ hIcc_sub_T ⟨hs.1, hs.2.trans ht₁.2⟩
      exact ((hsol'.continuousOn_u.prodMk hsol'.continuousOn_v).mono hsub1 |>.sub
        ((hsol.continuousOn_u.prodMk hsol.continuousOn_v).mono hsub2)).norm
    · intro t_star ht₀_star ht_star_P hIcc
      have hsub_star : Set.Icc 0 t_star ⊆ timeInterval T' :=
        fun s hs ↦ mem_timeInterval_iff.mpr
          ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) ht_star_P.1⟩
      have hbox_star : ∀ s ∈ Set.Icc 0 t_star, γ' s ∈ posBox Ω (m₀ / 2) (M₀ + 1) := fun s hs ↦
        posBox_add_closedBall_subset (min_le_left _ _) (min_le_right _ _)
          (hγ_box s ⟨hs.1, hs.2.trans ht_star_P.2⟩)
          ((hIcc s hs).trans (half_le_self hr_pos.le))
      have hgr := hgronwall_on t_star ht₀_star.le ht_star_P.2 hsub_star hbox_star
      have hexp_le : Real.exp ((K : ℝ) * t_star) ≤ Real.exp ((K : ℝ) * t_hat) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_star_P.2 K.2)
      have hlt_half_r : δ * Real.exp ((K : ℝ) * t_star) < r / 2 :=
        (mul_le_mul_of_nonneg_left hexp_le hδ_pos.le).trans_lt
          (hδ_exp_lt.trans_le (min_le_left _ _))
      linarith
  have ht_hat_T' : t_hat ∈ timeInterval T' := by
    by_contra hnot
    have hle_hat : T' ≤ (t_hat : WithTop ℝ) := by
      by_contra hlt
      push Not at hlt
      exact hnot (mem_timeInterval_iff.mpr ⟨ht_hat_parts.1, hlt⟩)
    rcases hmax' with rfl | ⟨T_fin', rfl, hquench'⟩
    · exact WithTop.coe_ne_top (top_le_iff.mp hle_hat)
    · have hT_fin'_le : T_fin' ≤ t_hat := WithTop.coe_le_coe.mp hle_hat
      have hT_fin'_pos : 0 < T_fin' := ((quenches_iff T_fin' u' v').mp hquench').1
      have hmin_ge : ∀ t ∈ Set.Ioo 0 T_fin',
          m₀ / 2 ≤ min (spatialMin (u' t)) (spatialMin (v' t)) := by
        intro t ht
        have ht_inter : t ∈ timeInterval (T_fin' : WithTop ℝ) ∩ Set.Icc 0 t_hat :=
          ⟨mem_timeInterval_iff.mpr ⟨ht.1.le, WithTop.coe_lt_coe.mpr ht.2⟩,
           ⟨ht.1.le, ht.2.le.trans hT_fin'_le⟩⟩
        have hbox' : γ' t ∈ posBox Ω (m₀ / 2) (M₀ + 1) :=
          posBox_add_closedBall_subset (min_le_left _ _) (min_le_right _ _)
            (hγ_box t ht_inter.2) ((hstay t ht_inter).le.trans (half_le_self hr_pos.le))
        exact le_min (le_spatialMin hΩ.nonempty (u' t) fun x ↦ (hbox' x).1)
          (le_spatialMin hΩ.nonempty (v' t) fun x ↦ (hbox' x).2.2.1)
      have hev_lt : ∀ᶠ t in 𝓝[<] T_fin', min (spatialMin (u' t)) (spatialMin (v' t)) < m₀ / 2 :=
        hlim' T_fin' rfl (Iio_mem_nhds hm₀_half)
      obtain ⟨t, ht_lt, ht_Ioo⟩ := (hev_lt.and (Ioo_mem_nhdsLT hT_fin'_pos)).exists
      linarith [hmin_ge t ht_Ioo]
  have ht_hat_lt_T' : (t_hat : WithTop ℝ) < T' := (mem_timeInterval_iff.mp ht_hat_T').2
  have hIcc_hat_T' : Set.Icc 0 t_hat ⊆ timeInterval T' :=
    fun s hs ↦ mem_timeInterval_iff.mpr
      ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) ht_hat_lt_T'⟩
  have hbox_hat : ∀ s ∈ Set.Icc 0 t_hat, γ' s ∈ posBox Ω (m₀ / 2) (M₀ + 1) := fun s hs ↦
    posBox_add_closedBall_subset (min_le_left _ _) (min_le_right _ _) (hγ_box s hs)
      ((hstay s ⟨hIcc_hat_T' hs, hs⟩).le.trans (half_le_self hr_pos.le))
  have hgr_hat : ‖γ' t_hat - γ t_hat‖ < η :=
    (hgronwall_on t_hat ht_hat_parts.1 le_rfl hIcc_hat_T' hbox_hat).trans_lt
      (hδ_exp_lt.trans_le (min_le_right _ _))
  rw [Prod.norm_def] at hgr_hat
  refine ⟨T', u', v', hsol', hmax', ht_hat_T', ?_, ?_⟩
  · exact (le_max_left _ _).trans_lt hgr_hat
  · exact (le_max_right _ _).trans_lt hgr_hat

/-- Unconditional well-posedness for system (1.1) on admissible domains, kernels, and
parameters (Section 1 of `arXiv:2512.13291`). -/
theorem afjWellPosedness {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (lam mu p q alpha beta : ℝ) :
    AFJWellPosednessHypothesis Ω J lam mu p q alpha beta := by
  rw [afjWellPosednessHypothesis_iff]
  intro hΩ hJ hp hcomp u₀ v₀ hpos₀
  obtain ⟨T, u, v, hsol, hmax, hlim, huniq⟩ :=
    exists_maximalForwardSolution hΩ hJ hp u₀ v₀ hpos₀
  refine ⟨T, u, v, hsol, hmax, hlim, huniq, fun t_hat ht_hat η hη ↦
    continuousDependence_of_maximal hΩ hJ hp hsol ht_hat hη⟩

end ContinuousDependence

end Papers.arxiv_2512_13291
