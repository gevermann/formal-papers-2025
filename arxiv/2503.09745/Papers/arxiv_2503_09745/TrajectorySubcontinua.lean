module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Katić, Darko Milinković,
   "Shadowing property on hyperspace of continua induced by Morse gradient system",
   arXiv:2503.09745v3, https://arxiv.org/abs/2503.09745v3, DOI:
   https://doi.org/10.1016/j.topol.2025.109693. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09745.SubcontinuumMetric

/-!
# Connecting Trajectory Subcontinua and Hausdorff Convergence

This module formalizes the connecting-trajectory subcontinua and their Hausdorff convergence
used in Steps 3–4 of Jelena Katić and Darko Milinković,
*"Shadowing property on hyperspace of continua induced by Morse gradient system"*
(`arXiv:2503.09745`, 2026):

- **Tail and closure subcontinua**: constructs the forward tail
  $\gamma([T, +\infty)) \cup \{q\}$, the backward tail $\gamma((-\infty, T]) \cup \{p\}$, and
  the full trajectory closure $\overline{\gamma(\mathbb{R})} = \gamma(\mathbb{R}) \cup \{p, q\}$ as
  elements of `TopologicalSpace.Subcontinuum X`.
- **Hausdorff limits**: proves convergence of the tails to `{p}`, `{q}`, and
  $\overline{\gamma(\mathbb{R})}$ as $T \to \pm\infty$ (Eq. (8)).

## Main declarations

- `Papers.arxiv_2503_09745.trajectoryForwardTailSubcontinuum`: forward tail subcontinuum.
- `Papers.arxiv_2503_09745.trajectoryBackwardTailSubcontinuum`: backward tail subcontinuum.
- `Papers.arxiv_2503_09745.trajectoryClosureSubcontinuum`: full connecting trajectory closure.
- `Papers.arxiv_2503_09745.tendsto_trajectoryBackwardTailSubcontinuum_nhds_singleton` and
  `Papers.arxiv_2503_09745.tendsto_trajectoryForwardTailSubcontinuum_nhds_singleton`: limits to
  endpoints `{p}` and `{q}`.
- `Papers.arxiv_2503_09745.tendsto_trajectoryBackwardTailSubcontinuum_nhds_full` and
  `Papers.arxiv_2503_09745.tendsto_trajectoryForwardTailSubcontinuum_nhds_full`: convergence to
  $\overline{\gamma(\mathbb{R})}$.

## Source correspondence

Corresponds to `katic-milinkovic-2nd-revision.tex`:
- Section 3, Step 3 (Eq. (8)): trajectory tail subcontinua and Hausdorff limits.
-/

public section

namespace Papers.arxiv_2503_09745

open Filter Metric Set Topology
open scoped Topology

section TrajectorySubcontinua

variable {X : Type*} [TopologicalSpace X]

/-- Forward trajectory tail $\gamma([T, +\infty)) \cup \{q\}$ as a subcontinuum of $X$. -/
def trajectoryForwardTailSubcontinuum {γ : ℝ → X} (hγ : Continuous γ) {q : X}
    (hq : Tendsto γ atTop (𝓝 q)) (T : ℝ) : TopologicalSpace.Subcontinuum X :=
  let _ : Inhabited (Ici (0 : ℝ)) := ⟨0, le_rfl⟩
  let g : Ici (0 : ℝ) → X := fun s ↦ γ (T + s)
  have hg : Continuous g := hγ.comp (continuous_const.add continuous_subtype_val)
  have hlim : Tendsto g (cocompact (Ici (0 : ℝ))) (𝓝 q) := by
    rw [cocompact_eq_atTop]
    exact hq.comp
      (tendsto_atTop_add_const_left atTop T (tendsto_comp_val_Ici_atTop.mpr tendsto_id))
  have hcomp : IsCompact (insert q (γ '' Ici T)) := by
    have h1 := hlim.isCompact_insert_range_of_cocompact hg
    have h2 : Set.range g = γ '' Ici T := by
      ext x
      simp only [Set.mem_range, Subtype.exists, mem_Ici, g, mem_image]
      exact ⟨fun ⟨s, hs, hsx⟩ ↦ ⟨T + s, by linarith, hsx⟩,
        fun ⟨t, ht, htx⟩ ↦ ⟨t - T, sub_nonneg.mpr ht, by simpa using htx⟩⟩
    rwa [h2] at h1
  have hconn : IsConnected (insert q (γ '' Ici T)) := by
    have h0 : IsConnected (γ '' Ici T) :=
      (isConnected_Ici (a := T)).image γ hγ.continuousOn
    refine ⟨⟨q, mem_insert q _⟩, ?_⟩
    have hsub : γ '' Ici T ⊆ insert q (γ '' Ici T) := subset_insert _ _
    have hcl : insert q (γ '' Ici T) ⊆ closure (γ '' Ici T) := by
      rintro x (rfl | hx)
      · exact mem_closure_of_tendsto hq
          (eventually_ge_atTop T |>.mono fun t ht ↦ mem_image_of_mem γ ht)
      · exact subset_closure hx
    exact h0.isPreconnected.subset_closure hsub hcl
  TopologicalSpace.Subcontinuum.ofIsContinuum ⟨⟨q, mem_insert q _⟩, hcomp, hconn⟩

/-- The underlying set of `trajectoryForwardTailSubcontinuum` is `insert q (γ '' Ici T)`. -/
@[simp]
theorem coe_trajectoryForwardTailSubcontinuum {γ : ℝ → X} (hγ : Continuous γ) {q : X}
    (hq : Tendsto γ atTop (𝓝 q)) (T : ℝ) :
    ((trajectoryForwardTailSubcontinuum hγ hq T : TopologicalSpace.Subcontinuum X) : Set X) =
      insert q (γ '' Ici T) := by
  unfold trajectoryForwardTailSubcontinuum
  exact TopologicalSpace.Subcontinuum.coe_ofIsContinuum _

/-- Backward trajectory tail $\gamma((-\infty, T]) \cup \{p\}$ as a subcontinuum of $X$. -/
def trajectoryBackwardTailSubcontinuum {γ : ℝ → X} (hγ : Continuous γ) {p : X}
    (hp : Tendsto γ atBot (𝓝 p)) (T : ℝ) : TopologicalSpace.Subcontinuum X :=
  let _ : Inhabited (Ici (0 : ℝ)) := ⟨0, le_rfl⟩
  let g : Ici (0 : ℝ) → X := fun s ↦ γ (T - s)
  have hg : Continuous g := hγ.comp (continuous_const.sub continuous_subtype_val)
  have hlim : Tendsto g (cocompact (Ici (0 : ℝ))) (𝓝 p) := by
    rw [cocompact_eq_atTop]
    have hsub : Tendsto (fun s : Ici (0 : ℝ) ↦ T - (s : ℝ)) atTop atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      filter_upwards
        [tendsto_comp_val_Ici_atTop.mpr tendsto_id (Ici_mem_atTop (T - b))] with s hs
      change T - b ≤ (s : ℝ) at hs
      linarith
    exact hp.comp hsub
  have hcomp : IsCompact (insert p (γ '' Iic T)) := by
    have h1 := hlim.isCompact_insert_range_of_cocompact hg
    have h2 : Set.range g = γ '' Iic T := by
      ext x
      simp only [Set.mem_range, Subtype.exists, mem_Ici, g, mem_image, mem_Iic]
      exact ⟨fun ⟨s, hs, hsx⟩ ↦ ⟨T - s, by linarith, hsx⟩,
        fun ⟨t, ht, htx⟩ ↦ ⟨T - t, sub_nonneg.mpr ht, by simpa using htx⟩⟩
    rwa [h2] at h1
  have hconn : IsConnected (insert p (γ '' Iic T)) := by
    have h0 : IsConnected (γ '' Iic T) :=
      (isConnected_Iic (a := T)).image γ hγ.continuousOn
    refine ⟨⟨p, mem_insert p _⟩, ?_⟩
    have hsub : γ '' Iic T ⊆ insert p (γ '' Iic T) := subset_insert _ _
    have hcl : insert p (γ '' Iic T) ⊆ closure (γ '' Iic T) := by
      rintro x (rfl | hx)
      · exact mem_closure_of_tendsto hp
          (eventually_le_atBot T |>.mono fun t ht ↦ mem_image_of_mem γ ht)
      · exact subset_closure hx
    exact h0.isPreconnected.subset_closure hsub hcl
  TopologicalSpace.Subcontinuum.ofIsContinuum ⟨⟨p, mem_insert p _⟩, hcomp, hconn⟩

/-- The underlying set of `trajectoryBackwardTailSubcontinuum` is `insert p (γ '' Iic T)`. -/
@[simp]
theorem coe_trajectoryBackwardTailSubcontinuum {γ : ℝ → X} (hγ : Continuous γ) {p : X}
    (hp : Tendsto γ atBot (𝓝 p)) (T : ℝ) :
    ((trajectoryBackwardTailSubcontinuum hγ hp T : TopologicalSpace.Subcontinuum X) : Set X) =
      insert p (γ '' Iic T) := by
  unfold trajectoryBackwardTailSubcontinuum
  exact TopologicalSpace.Subcontinuum.coe_ofIsContinuum _

private lemma trajectoryTails_inter_nonempty {γ : ℝ → X} (hγ : Continuous γ) {p q : X}
    (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    (((trajectoryBackwardTailSubcontinuum hγ hp 0 : TopologicalSpace.Subcontinuum X) : Set X) ∩
      ((trajectoryForwardTailSubcontinuum hγ hq 0 : TopologicalSpace.Subcontinuum X) :
        Set X)).Nonempty :=
  ⟨γ 0,
    by rw [coe_trajectoryBackwardTailSubcontinuum]; exact Or.inr ⟨0, mem_Iic.mpr le_rfl, rfl⟩,
    by rw [coe_trajectoryForwardTailSubcontinuum]; exact Or.inr ⟨0, mem_Ici.mpr le_rfl, rfl⟩⟩

/-- Full connecting trajectory closure
$\overline{\gamma(\mathbb{R})} = \gamma(\mathbb{R}) \cup \{p, q\}$ as a subcontinuum of $X$. -/
def trajectoryClosureSubcontinuum {γ : ℝ → X} (hγ : Continuous γ) {p q : X}
    (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    TopologicalSpace.Subcontinuum X :=
  subcontinuumUnion (trajectoryBackwardTailSubcontinuum hγ hp 0)
    (trajectoryForwardTailSubcontinuum hγ hq 0)
    (trajectoryTails_inter_nonempty hγ hp hq)

/-- The underlying set of `trajectoryClosureSubcontinuum` is `Set.range γ ∪ {p, q}`. -/
@[simp]
theorem coe_trajectoryClosureSubcontinuum {γ : ℝ → X} (hγ : Continuous γ) {p q : X}
    (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    ((trajectoryClosureSubcontinuum hγ hp hq : TopologicalSpace.Subcontinuum X) : Set X) =
      Set.range γ ∪ {p, q} := by
  ext x
  rw [trajectoryClosureSubcontinuum, coe_subcontinuumUnion,
    coe_trajectoryBackwardTailSubcontinuum, coe_trajectoryForwardTailSubcontinuum]
  simp only [mem_union, mem_insert_iff, mem_image, mem_Iic, mem_Ici, mem_range, mem_singleton_iff]
  constructor
  · rintro ((rfl | ⟨t, _, rfl⟩) | (rfl | ⟨t, _, rfl⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨t, rfl⟩
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · rcases le_total t 0 with ht | ht
      · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)

end TrajectorySubcontinua

section TrajectoryLimits

variable {X : Type*} [MetricSpace X]

/-- As $T \to -\infty$, the backward tail $\gamma((-\infty, T]) \cup \{p\}$ converges in
`Subcontinuum X` to `{p}`. -/
theorem tendsto_trajectoryBackwardTailSubcontinuum_nhds_singleton {γ : ℝ → X} (hγ : Continuous γ)
    {p : X} (hp : Tendsto γ atBot (𝓝 p)) :
    Tendsto (trajectoryBackwardTailSubcontinuum hγ hp) atBot
      (𝓝 (TopologicalSpace.Subcontinuum.singleton p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp hp) ε hε)
  refine Filter.eventually_atBot.mpr ⟨T₀, fun T hT ↦ ?_⟩
  rw [dist_subcontinuum_lt_iff, coe_trajectoryBackwardTailSubcontinuum]
  refine ⟨?_, ?_⟩
  · rintro x (rfl | ⟨t, ht, rfl⟩)
    · exact Metric.self_subset_thickening hε _ (mem_singleton x)
    · rw [TopologicalSpace.Subcontinuum.coe_singleton, Metric.thickening_singleton, Metric.mem_ball]
      exact hT₀ t (ht.trans hT)
  · rintro x rfl
    exact Metric.self_subset_thickening hε _ (mem_insert x _)

/-- As $T \to +\infty$, the forward tail $\gamma([T, +\infty)) \cup \{q\}$ converges in
`Subcontinuum X` to `{q}`. -/
theorem tendsto_trajectoryForwardTailSubcontinuum_nhds_singleton {γ : ℝ → X} (hγ : Continuous γ)
    {q : X} (hq : Tendsto γ atTop (𝓝 q)) :
    Tendsto (trajectoryForwardTailSubcontinuum hγ hq) atTop
      (𝓝 (TopologicalSpace.Subcontinuum.singleton q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hq) ε hε)
  refine Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩
  rw [dist_subcontinuum_lt_iff, coe_trajectoryForwardTailSubcontinuum]
  refine ⟨?_, ?_⟩
  · rintro x (rfl | ⟨t, ht, rfl⟩)
    · exact Metric.self_subset_thickening hε _ (mem_singleton x)
    · rw [TopologicalSpace.Subcontinuum.coe_singleton, Metric.thickening_singleton, Metric.mem_ball]
      exact hT₀ t (hT.trans ht)
  · rintro x rfl
    exact Metric.self_subset_thickening hε _ (mem_insert x _)

/-- As $T \to +\infty$, the backward tail $\gamma((-\infty, T]) \cup \{p\}$ converges in
`Subcontinuum X` to $\overline{\gamma(\mathbb{R})}$. -/
theorem tendsto_trajectoryBackwardTailSubcontinuum_nhds_full {γ : ℝ → X} (hγ : Continuous γ)
    {p q : X} (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    Tendsto (trajectoryBackwardTailSubcontinuum hγ hp) atTop
      (𝓝 (trajectoryClosureSubcontinuum hγ hp hq)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hq) (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩
  rw [dist_subcontinuum_lt_iff, coe_trajectoryBackwardTailSubcontinuum,
    coe_trajectoryClosureSubcontinuum]
  refine ⟨?_, ?_⟩
  · rintro x (rfl | ⟨t, _, rfl⟩)
    · exact Metric.self_subset_thickening hε _ (Or.inr (Or.inl rfl))
    · exact Metric.self_subset_thickening hε _ (Or.inl ⟨t, rfl⟩)
  · rintro x (⟨t, rfl⟩ | rfl | rfl)
    · rcases le_total t T with ht | ht
      · exact Metric.self_subset_thickening hε _ (Or.inr ⟨t, ht, rfl⟩)
      · have hmem : γ T ∈ insert p (γ '' Iic T) := Or.inr ⟨T, mem_Iic.mpr le_rfl, rfl⟩
        have hdist : dist (γ t) (γ T) < ε := by
          calc dist (γ t) (γ T) ≤ dist (γ t) q + dist q (γ T) := dist_triangle _ _ _
            _ = dist (γ t) q + dist (γ T) q := by rw [dist_comm q (γ T)]
            _ < ε / 2 + ε / 2 := add_lt_add (hT₀ t (hT.trans ht)) (hT₀ T hT)
            _ = ε := add_halves ε
        exact Metric.mem_thickening_iff.mpr ⟨_, hmem, hdist⟩
    · exact Metric.self_subset_thickening hε _ (mem_insert x _)
    · have hmem : γ T ∈ insert p (γ '' Iic T) := Or.inr ⟨T, mem_Iic.mpr le_rfl, rfl⟩
      have hdist : dist x (γ T) < ε := by
        rw [dist_comm]
        exact (hT₀ T hT).trans (half_lt_self hε)
      exact Metric.mem_thickening_iff.mpr ⟨_, hmem, hdist⟩

/-- As $T \to +\infty$, the forward tail $\gamma([-T, +\infty)) \cup \{q\}$ converges in
`Subcontinuum X` to $\overline{\gamma(\mathbb{R})}$. -/
theorem tendsto_trajectoryForwardTailSubcontinuum_nhds_full {γ : ℝ → X} (hγ : Continuous γ)
    {p q : X} (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    Tendsto (fun T ↦ trajectoryForwardTailSubcontinuum hγ hq (-T)) atTop
      (𝓝 (trajectoryClosureSubcontinuum hγ hp hq)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp hp) (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.mpr ⟨-T₀, fun T hT ↦ ?_⟩
  have hnegT : -T ≤ T₀ := by linarith
  rw [dist_subcontinuum_lt_iff, coe_trajectoryForwardTailSubcontinuum,
    coe_trajectoryClosureSubcontinuum]
  refine ⟨?_, ?_⟩
  · rintro x (rfl | ⟨t, _, rfl⟩)
    · exact Metric.self_subset_thickening hε _ (Or.inr (Or.inr rfl))
    · exact Metric.self_subset_thickening hε _ (Or.inl ⟨t, rfl⟩)
  · rintro x (⟨t, rfl⟩ | rfl | rfl)
    · rcases le_total (-T) t with ht | ht
      · exact Metric.self_subset_thickening hε _ (Or.inr ⟨t, ht, rfl⟩)
      · have hmem : γ (-T) ∈ insert q (γ '' Ici (-T)) := Or.inr ⟨-T, mem_Ici.mpr le_rfl, rfl⟩
        have hdist : dist (γ t) (γ (-T)) < ε := by
          calc dist (γ t) (γ (-T)) ≤ dist (γ t) p + dist p (γ (-T)) := dist_triangle _ _ _
            _ = dist (γ t) p + dist (γ (-T)) p := by rw [dist_comm p (γ (-T))]
            _ < ε / 2 + ε / 2 := add_lt_add (hT₀ t (ht.trans hnegT)) (hT₀ (-T) hnegT)
            _ = ε := add_halves ε
        exact Metric.mem_thickening_iff.mpr ⟨_, hmem, hdist⟩
    · have hmem : γ (-T) ∈ insert q (γ '' Ici (-T)) := Or.inr ⟨-T, mem_Ici.mpr le_rfl, rfl⟩
      have hdist : dist x (γ (-T)) < ε := by
        rw [dist_comm]
        exact (hT₀ (-T) hnegT).trans (half_lt_self hε)
      exact Metric.mem_thickening_iff.mpr ⟨_, hmem, hdist⟩
    · exact Metric.self_subset_thickening hε _ (mem_insert x _)

end TrajectoryLimits

end Papers.arxiv_2503_09745
