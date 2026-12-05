module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Expansiveness for
   flows on noncompact spaces", arXiv:2510.13224, https://arxiv.org/abs/2510.13224. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13224.Defs

import Papers.arxiv_2510_13224.DowkerAndLemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Main Theorems on Topological Expansiveness of Flows

Formalization of Theorems 1, 2, and 4 (`\label{thA}`, and `\label{thB}`) from
*Expansiveness for flows on noncompact spaces* (`arXiv:2510.13224`):
- Theorem 1 (`theorem_thA`): topological expansivity is invariant under topological conjugacy
  (`isTopologicalExpansiveFlow_of_isConjugateFlows`) and reduces to Bowen-Walters expansivity on
  compact metric spaces (`isTopologicalExpansiveFlow_iff_isExpansiveFlow_of_compactSpace`).
- Theorem 2 (`isTopologicalExpansiveFlow_iff_rescaling_and_isolated`): a flow on a metric space is
  topological expansive if and only if it is rescaling expansive and all its singularities are
  isolated points.
- Theorem 4 (`periodicOrbitGrowthRate_le_starEntropy`): for a topological expansive flow that is
  dynamically isolated at infinity, the exponential growth rate of periodic orbits is bounded above
  by `e*(ϕ)`.

## Main declarations

- `Papers.arxiv_2510_13224.exists_posCont_uniform_modulus_of_continuous`: positive continuous
  modulus of continuity for continuous maps between metric spaces.
- `Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_of_isConjugateFlows`: conjugacy invariance
  of topological expansivity.
- `Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_iff_isExpansiveFlow_of_compactSpace`:
  equivalence of topological expansivity and expansivity on compact metric spaces.
- `Papers.arxiv_2510_13224.theorem_thA`: combined statement of Theorem 1.
- `Papers.arxiv_2510_13224.isTopologicalExpansiveFlow_iff_rescaling_and_isolated`: Theorem 2.
- `Papers.arxiv_2510_13224.periodicOrbitGrowthRate_le_starEntropy`: Theorem 4.

## Source correspondence

Corresponds to Theorems 1, 2, and 4 in Sections 1 and 3 of
`expansiveness_flows_noncompact_spaces_arXiv1.tex` (`arXiv:2510.13224`):
- `\label{thA}`: `isTopologicalExpansiveFlow_of_isConjugateFlows`,
  `isTopologicalExpansiveFlow_iff_isExpansiveFlow_of_compactSpace`, `theorem_thA`.
- `\label{don}`: `isTopologicalExpansiveFlow_iff_rescaling_and_isolated`.
- `\label{thB}`: `periodicOrbitGrowthRate_le_starEntropy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13224

open Set Filter Topology ENNReal EReal

/-! ### Positive continuous modulus of continuity and Theorem 1 -/

section Theorem1

/-- Given a continuous map `f : Y → X` between metric spaces and `δ ∈ C^+(X)`, there exists
`δ̂ ∈ C^+(Y)` such that `dist y y' < δ̂ y → dist (f y) (f y') < δ (f y)`. -/
theorem exists_posCont_uniform_modulus_of_continuous
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : Y → X} (hf : Continuous f) (δ : PosContMap X) :
    ∃ δhat : PosContMap Y,
      ∀ y y' : Y, dist y y' < δhat.1 y → dist (f y) (f y') < δ.1 (f y) := by
  let S : Y → Set ℝ := fun y ↦
    {r : ℝ | 0 < r ∧ r ≤ 1 ∧ ∃ m : ℝ, 0 < m ∧
      ∀ y' : Y, dist y y' < r → dist (f y) (f y') + m < δ.1 (f y)}
  have hS_ne : ∀ y : Y, (S y).Nonempty := fun y ↦ by
    have hcont : ContinuousAt (fun y' : Y ↦ dist (f y) (f y')) y := by fun_prop
    obtain ⟨r₀, hr₀, hball⟩ := Metric.continuousAt_iff.mp hcont (δ.1 (f y) / 2)
      (half_pos (δ.2 (f y)))
    refine ⟨min 1 (r₀ / 2), lt_min zero_lt_one (half_pos hr₀), min_le_left _ _,
      δ.1 (f y) / 3, div_pos (δ.2 (f y)) (by norm_num), fun y' hy' ↦ ?_⟩
    have hy0 : dist y' y < r₀ := by
      rw [dist_comm]
      exact lt_of_lt_of_le hy' ((min_le_right _ _).trans (half_lt_self hr₀).le)
    have hd := hball hy0
    rw [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hd
    linarith [δ.2 (f y)]
  have hS_bdd : ∀ y : Y, BddAbove (S y) := fun _ ↦ ⟨1, fun _ hr ↦ hr.2.1⟩
  let β : Y → ℝ := fun y ↦ sSup (S y)
  have hβ_pos : ∀ y : Y, 0 < β y := fun y ↦ by
    obtain ⟨r, hr⟩ := hS_ne y
    exact lt_of_lt_of_le hr.1 (le_csSup (hS_bdd y) hr)
  have hβ_lsc : LowerSemicontinuous β := by
    intro y c hc
    obtain ⟨r, hrS, hcr⟩ := exists_lt_of_lt_csSup (hS_ne y) hc
    obtain ⟨m, hm_pos, hm_bound⟩ := hrS.2.2
    let ε := min r ((r - c) / 2)
    have hε : 0 < ε := lt_min hrS.1 (half_pos (sub_pos.mpr hcr))
    have hf_nhds : ∀ᶠ y₁ in 𝓝 y, dist (f y₁) (f y) < m / 6 :=
      Metric.tendsto_nhds.mp (hf.continuousAt.tendsto) (m / 6) (by positivity)
    have hδ_nhds : ∀ᶠ y₁ in 𝓝 y, δ.1 (f y) - m / 2 < δ.1 (f y₁) :=
      (δ.1.continuous.comp hf).continuousAt.eventually
        (lt_mem_nhds (sub_lt_self _ (half_pos hm_pos)))
    filter_upwards [Metric.ball_mem_nhds y hε, hf_nhds, hδ_nhds] with y₁ hy₁ hfy₁ hδy₁
    rw [Metric.mem_ball] at hy₁
    let r' := r - dist y₁ y
    have hcr' : c < r' := by
      have hy1 : dist y₁ y < (r - c) / 2 := lt_of_lt_of_le hy₁ (min_le_right _ _)
      change c < r - dist y₁ y
      linarith
    have hr'_pos : 0 < r' := by
      have hyr : dist y₁ y < r := lt_of_lt_of_le hy₁ (min_le_left _ _)
      change 0 < r - dist y₁ y
      linarith
    have hr'_S : r' ∈ S y₁ := by
      refine ⟨hr'_pos, ?_, m / 3, by positivity, fun y₂ hy₂ ↦ ?_⟩
      · change r - dist y₁ y ≤ 1
        linarith [hrS.2.1, dist_nonneg (x := y₁) (y := y)]
      · have hyy₂ : dist y y₂ < r := by
          calc dist y y₂ ≤ dist y y₁ + dist y₁ y₂ := dist_triangle _ _ _
            _ = dist y₁ y + dist y₁ y₂ := by rw [dist_comm y y₁]
            _ < dist y₁ y + r' := add_lt_add_right hy₂ _
            _ = r := by dsimp [r']; ring
        have h1 := hm_bound y₂ hyy₂
        have htri : dist (f y₁) (f y₂) ≤ dist (f y₁) (f y) + dist (f y) (f y₂) :=
          dist_triangle _ _ _
        linarith
    exact lt_of_lt_of_le hcr' (le_csSup (hS_bdd y₁) hr'_S)
  obtain ⟨α, hα⟩ := dowker_insertion continuous_const.upperSemicontinuous hβ_lsc hβ_pos
  refine ⟨⟨α, fun y ↦ (hα y).1⟩, fun y y' hy' ↦ ?_⟩
  obtain ⟨r, hrS, hαr⟩ := exists_lt_of_lt_csSup (hS_ne y) (hα y).2
  obtain ⟨m, hm_pos, hm_bound⟩ := hrS.2.2
  have h1 := hm_bound y' (lt_trans hy' hαr)
  linarith

/-- Theorem 1 (conjugacy invariance): topological expansivity is invariant under topological
conjugacy of flows. -/
theorem isTopologicalExpansiveFlow_of_isConjugateFlows
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {ϕ : Flow ℝ X} {φ : Flow ℝ Y}
    (hϕ : IsTopologicalExpansiveFlow ϕ) (hconj : IsConjugateFlows ϕ φ) :
    IsTopologicalExpansiveFlow φ := by
  obtain ⟨h, hcomm⟩ := hconj
  intro ε hε
  obtain ⟨δ, hδ⟩ := hϕ ε hε
  obtain ⟨δhat, hδhat⟩ := exists_posCont_uniform_modulus_of_continuous h.continuous δ
  refine ⟨δhat, fun y y' s hs h0 hdist ↦ ?_⟩
  have hdistX : ∀ t : ℝ, dist (ϕ t (h y)) (ϕ (s t) (h y')) < δ.1 (ϕ t (h y)) := fun t ↦ by
    rw [hcomm t y, hcomm (s t) y']
    exact hδhat (φ t y) (φ (s t) y') (hdist t)
  obtain ⟨t, ht, htx⟩ := hδ (h y) (h y') s hs h0 hdistX
  rw [hcomm t y] at htx
  exact ⟨t, ht, h.injective htx⟩

/-- Theorem 1 (compact reduction): on a compact metric space, a flow is topological expansive if
and only if it is expansive in the sense of Bowen-Walters. -/
theorem isTopologicalExpansiveFlow_iff_isExpansiveFlow_of_compactSpace
    {X : Type*} [MetricSpace X] [CompactSpace X] (ϕ : Flow ℝ X) :
    IsTopologicalExpansiveFlow ϕ ↔ IsExpansiveFlow ϕ := by
  refine ⟨fun hϕ ε hε ↦ ?_, IsExpansiveFlow.isTopologicalExpansiveFlow⟩
  rcases isEmpty_or_nonempty X with hemp | hne
  · exact ⟨1, zero_lt_one, fun x ↦ IsEmpty.elim hemp x⟩
  obtain ⟨δ, hδ⟩ := hϕ ε hε
  obtain ⟨z₀, _, hz₀_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty δ.1.continuous.continuousOn
  refine ⟨δ.1 z₀, δ.2 z₀, fun x y s hs h0 hdist ↦ ?_⟩
  refine hδ x y s hs h0 fun t ↦ ?_
  exact lt_of_lt_of_le (hdist t) (hz₀_min (Set.mem_univ (ϕ t x)))

/-- Theorem 1: topological expansivity is invariant under topological conjugacy
and coincides with Bowen-Walters expansivity on compact metric spaces. -/
theorem theorem_thA {X : Type*} [MetricSpace X] (ϕ : Flow ℝ X) :
    (IsTopologicalExpansiveFlow ϕ →
      ∀ {Y : Type*} [MetricSpace Y] {φ : Flow ℝ Y},
        IsConjugateFlows ϕ φ → IsTopologicalExpansiveFlow φ) ∧
    (CompactSpace X → (IsTopologicalExpansiveFlow ϕ ↔ IsExpansiveFlow ϕ)) :=
  ⟨fun hϕ _ _ _ hconj ↦ isTopologicalExpansiveFlow_of_isConjugateFlows hϕ hconj,
   fun _ ↦ isTopologicalExpansiveFlow_iff_isExpansiveFlow_of_compactSpace ϕ⟩

end Theorem1

/-! ### Theorem 2: characterization via rescaling expansivity and isolated singularities -/

section Theorem2

/-- Theorem 2: a flow `ϕ` on a metric space `X` is topological expansive if and
only if `ϕ` is rescaling expansive and every singularity of `ϕ` is an isolated point of `X`. -/
theorem isTopologicalExpansiveFlow_iff_rescaling_and_isolated
    {X : Type*} [MetricSpace X] (ϕ : Flow ℝ X) :
    IsTopologicalExpansiveFlow ϕ ↔
      IsRescalingExpansiveFlow ϕ ∧
      ∀ σ ∈ singSet ϕ, ∃ r : ℝ, 0 < r ∧ Metric.ball σ r = {σ} := by
  classical
  refine ⟨fun hϕ ↦ ⟨fun ε hε ↦ ?_, fun σ hσ ↦
      isTopologicalExpansiveFlow_singSet_isolated hϕ hσ⟩, fun ⟨hres, hiso⟩ ↦ ?_⟩
  · have hiso := fun (σ : X) (hσ : σ ∈ singSet ϕ) ↦
      isTopologicalExpansiveFlow_singSet_isolated hϕ hσ
    obtain ⟨δ, hδ⟩ := hϕ ε hε
    let f : X → ℝ := fun x ↦ if x ∈ singSet ϕ then 0 else δ.1 x / 2
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ singSet ϕ
      · obtain ⟨r, hr_pos, hr_ball⟩ := hiso x hx
        have hopen : {x} ∈ 𝓝 x := by
          rw [← hr_ball]
          exact Metric.ball_mem_nhds x hr_pos
        have hconst : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hopen] with z hz
          rw [Set.mem_singleton_iff.mp hz]
          dsimp [f]
          exact dite_eq_left hx
        exact (continuousAt_const (y := (0 : ℝ))).congr hconst.symm
      · have hopen_reg : (singSet ϕ)ᶜ ∈ 𝓝 x := (isClosed_singSet ϕ).isOpen_compl.mem_nhds hx
        have hcongr : f =ᶠ[𝓝 x] fun z ↦ δ.1 z / 2 := by
          filter_upwards [hopen_reg] with z hz
          dsimp [f]
          exact dite_eq_right hz
        exact ((δ.1.continuous.div_const 2).continuousAt).congr hcongr.symm
    have hf_nonneg : ∀ x : X, 0 ≤ f x := fun x ↦ by
      dsimp [f]
      split_ifs
      · exact le_rfl
      · exact (half_pos (δ.2 x)).le
    have hf_zero : ∀ x : X, f x = 0 ↔ x ∈ singSet ϕ := fun x ↦ by
      dsimp [f]
      split_ifs with hx
      · simp [hx]
      · simp [hx, (half_pos (δ.2 x)).ne']
    refine ⟨⟨⟨f, hf_cont⟩, hf_nonneg, hf_zero⟩, fun x y s hs h0 hdist ↦ ?_⟩
    by_cases hx : x ∈ singSet ϕ
    · have hd0 : dist (ϕ 0 x) (ϕ (s 0) y) ≤ f (ϕ 0 x) := hdist 0
      rw [ϕ.map_zero_apply, h0, ϕ.map_zero_apply] at hd0
      have hfx0 : f x = 0 := (hf_zero x).mpr hx
      rw [hfx0] at hd0
      have hxy : x = y := dist_le_zero.mp hd0
      exact ⟨0, ⟨neg_nonpos.mpr hε.le, hε.le⟩, by rw [ϕ.map_zero_apply, hxy]⟩
    · refine hδ x y s hs h0 fun t ↦ ?_
      have hxt_reg : ϕ t x ∈ (singSet ϕ)ᶜ := isInvariant_compl_singSet ϕ t hx
      have hle : dist (ϕ t x) (ϕ (s t) y) ≤ f (ϕ t x) := hdist t
      have hft : f (ϕ t x) = δ.1 (ϕ t x) / 2 := by
        dsimp [f]
        exact dite_eq_right hxt_reg
      rw [hft] at hle
      linarith [δ.2 (ϕ t x)]
  · have hsing_open : IsOpen (singSet ϕ) := by
      rw [isOpen_iff_mem_nhds]
      intro σ hσ
      obtain ⟨r, hr_pos, hr_ball⟩ := hiso σ hσ
      refine Filter.mem_of_superset (Metric.ball_mem_nhds σ hr_pos) ?_
      rw [hr_ball]
      exact Set.singleton_subset_iff.mpr hσ
    have hcompl_closed : IsClosed (singSet ϕ)ᶜ := hsing_open.isClosed_compl
    have hsing_closed : IsClosed (singSet ϕ) := isClosed_singSet ϕ
    rw [isTopologicalExpansiveFlow_iff_union hcompl_closed hsing_closed
      (isInvariant_compl_singSet ϕ) (isInvariant_singSet ϕ)
      disjoint_compl_left (compl_union_self (singSet ϕ))]
    refine ⟨isTopologicalExpansiveFlow_restrict_compl_singSet hres, fun ε hε ↦ ?_⟩
    choose ρ hρ_pos hρ_ball using hiso
    have hsing_disc : DiscreteTopology (singSet ϕ) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro ⟨σ, hσ⟩
      rw [isOpen_induced_iff]
      refine ⟨Metric.ball σ (ρ σ hσ), Metric.isOpen_ball, ?_⟩
      ext ⟨z, hz⟩
      simp [hρ_ball σ hσ]
    let δsing : PosContMap (singSet ϕ) :=
      ⟨⟨fun σ ↦ ρ σ.1 σ.2, continuous_of_discreteTopology⟩, fun σ ↦ hρ_pos σ.1 σ.2⟩
    refine ⟨δsing, fun x y s _ h0 hdist ↦ ?_⟩
    have hd0 := hdist 0
    rw [h0, (ϕ.restrict (isInvariant_singSet ϕ)).map_zero_apply,
      (ϕ.restrict (isInvariant_singSet ϕ)).map_zero_apply] at hd0
    have hball0 : y.1 ∈ Metric.ball x.1 (ρ x.1 x.2) := by
      rw [Metric.mem_ball, dist_comm]
      exact hd0
    rw [hρ_ball x.1 x.2, Set.mem_singleton_iff] at hball0
    refine ⟨0, ⟨neg_nonpos.mpr hε.le, hε.le⟩, Subtype.ext ?_⟩
    rw [(ϕ.restrict (isInvariant_singSet ϕ)).map_zero_apply]
    exact hball0.symm

end Theorem2

/-! ### Theorem 4: periodic orbit growth rate bound -/

section Theorem4

private lemma flow_orbit_eq_of_mem {X : Type*} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {x y : X} (hy : y ∈ ϕ.orbit x) :
    ϕ.orbit y = ϕ.orbit x := by
  obtain ⟨r, rfl⟩ := ϕ.mem_orbit_iff.mp hy
  ext z
  simp only [ϕ.mem_orbit_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨s + r, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨s - r, ?_⟩⟩
  · rw [ϕ.map_add, hs]
  · rw [← ϕ.map_add, _root_.sub_add_cancel s r, hs]

private lemma flow_zsmul_period {X : Type*} [TopologicalSpace X] (ϕ : Flow ℝ X)
    {x : X} {a : ℝ} (ha : ϕ a x = x) (p : ℤ) :
    ϕ ((p : ℝ) * a) x = x := by
  induction p with
  | zero => simp [ϕ.map_zero_apply]
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm, ϕ.map_add, ih, ha]
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, add_mul, neg_one_mul, add_comm,
      ϕ.map_add, ih]
    have h1 := congrArg (ϕ (-a)) ha
    rw [← ϕ.map_add, neg_add_cancel, ϕ.map_zero_apply] at h1
    exact h1.symm

private lemma periodicOrbitWindowCount_le_varSepMaxcard
    {X : Type*} [MetricSpace X] {ϕ : Flow ℝ X}
    {α : PosContMap X}
    (hα : ∀ (t u : ℤ → ℝ), t 0 = 0 → u 0 = 0 →
      Tendsto t atTop atTop → Tendsto t atBot atBot →
      ∀ x y : X,
        (∀ i : ℤ, 0 < t (i + 1) - t i ∧ t (i + 1) - t i ≤ α.1 (ϕ (t i) x)) →
        (∀ i : ℤ, |u (i + 1) - u i| ≤ α.1 (ϕ (u i) y)) →
        (∀ i : ℤ, dist (ϕ (t i) x) (ϕ (u i) y) ≤ α.1 (ϕ (t i) x)) →
        y ∈ orbitSegment ϕ x 1)
    {K : Set X} (hK_comp : IsCompact K)
    (hK_hit : ∀ x : X, x ∉ singSet ϕ → (ϕ.orbit x ∩ K).Nonempty)
    {t : ℝ} (ht : 0 < t) {n : ℕ}
    (hn : n ≤ ⌊t / (varMinScale ϕ t α K / 2)⌋₊ + 1) :
    let β := varMinScale ϕ t α K
    periodicOrbitWindowCount ϕ ((n : ℝ) * (β / 2)) (β / 4) ≤ varSepMaxcard ϕ t α K := by
  classical
  intro β
  rw [periodicOrbitWindowCount_def, periodicOrbitCardIn_def]
  refine iSup₂_le fun S hS ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  obtain ⟨O₀, hO₀S⟩ := hSne
  obtain ⟨x₀, hx₀_per, _, _⟩ := hS O₀ hO₀S
  obtain ⟨k₀, _, hk₀K⟩ := hK_hit x₀ hx₀_per.not_mem_singSet
  have hKne : K.Nonempty := ⟨k₀, hk₀K⟩
  have hβ_pos : 0 < β := varMinScale_pos ht.le α hK_comp hKne
  let tstar : ℝ := (n : ℝ) * (β / 2)
  have hpick : ∀ O : Set X, O ∈ S →
      ∃ x : X, x ∈ K ∧ ϕ.orbit x = O ∧ IsPeriodicPoint ϕ x ∧
        minimalPeriod ϕ x ∈ Set.Icc (tstar - β / 4) (tstar + β / 4) := fun O hO ↦ by
    obtain ⟨z, hz_per, rfl, hz_mem⟩ := hS O hO
    obtain ⟨x, hx_orb, hxK⟩ := hK_hit z hz_per.not_mem_singSet
    obtain ⟨r, rfl⟩ := ϕ.mem_orbit_iff.mp hx_orb
    obtain ⟨hper_r, hmin_r⟩ := hz_per.orbit_periodic r
    exact ⟨ϕ r z, hxK, flow_orbit_eq_of_mem ϕ (ϕ.mem_orbit z r), hper_r, hmin_r ▸ hz_mem⟩
  choose x_of hxK hxOrb hxPer hxMin using hpick
  let E : Finset X := S.attach.image fun O ↦ x_of O.1 O.2
  have hinj : Set.InjOn (fun O : {O // O ∈ S} ↦ x_of O.1 O.2)
      (S.attach : Set {O // O ∈ S}) := by
    intro O₁ _ O₂ _ heq
    dsimp at heq
    exact Subtype.ext (by rw [← hxOrb O₁.1 O₁.2, ← hxOrb O₂.1 O₂.2, heq])
  have hcardE : E.card = S.card := by
    dsimp [E]
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
  have hE_sep : IsVarSeparated ϕ t α K E := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨O, _, rfl⟩ := hx
      exact hxK O.1 O.2
    · intro x hx y hy hxy
      by_contra! hclose
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨O₁, _, rfl⟩ := hx
      obtain ⟨O₂, _, rfl⟩ := hy
      have hO_ne : O₁ ≠ O₂ := fun heq ↦ hxy (by rw [heq])
      set x := x_of O₁.1 O₁.2
      set y := x_of O₂.1 O₂.2
      have hx_per := hxPer O₁.1 O₁.2
      have hy_per := hxPer O₂.1 O₂.2
      have ha_mem := hxMin O₁.1 O₁.2
      have hb_mem := hxMin O₂.1 O₂.2
      set a := minimalPeriod ϕ x
      set b := minimalPeriod ϕ y
      have ha_pos : 0 < a := hx_per.minimalPeriod_pos
      have hb_pos : 0 < b := hy_per.minimalPeriod_pos
      let m : ℕ := max 1 ⌈(tstar - β / 4) / (β / 2)⌉₊
      have hm_ge1 : 1 ≤ m := le_max_left 1 _
      have hm_pos_Z : (0 : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr hm_ge1
      let tseq : ℤ → ℝ :=
        fun i ↦ ((i / (m : ℤ) : ℤ) : ℝ) * a + ((i % (m : ℤ) : ℤ) : ℝ) * (β / 2)
      let useq : ℤ → ℝ :=
        fun i ↦ ((i / (m : ℤ) : ℤ) : ℝ) * b + ((i % (m : ℤ) : ℤ) : ℝ) * (β / 2)
      have hq_bounds : ∀ i : ℤ, (0 : ℝ) ≤ ((i % (m : ℤ) : ℤ) : ℝ) * (β / 2) ∧
          ((i % (m : ℤ) : ℤ) : ℝ) * (β / 2) ≤ t := fun i ↦ by
        have hq0 : (0 : ℤ) ≤ i % (m : ℤ) := Int.emod_nonneg i hm_pos_Z.ne'
        have hqm : i % (m : ℤ) ≤ (m : ℤ) - 1 :=
          Int.le_sub_one_of_lt (Int.emod_lt_of_pos i hm_pos_Z)
        have hq0_R : (0 : ℝ) ≤ ((i % (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hq0
        have hqm_R : ((i % (m : ℤ) : ℤ) : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hqm
        refine ⟨mul_nonneg hq0_R (half_pos hβ_pos).le, ?_⟩
        by_cases hn0 : n = 0
        · have hlow : tstar - β / 4 ≤ 0 := by
            dsimp [tstar]
            rw [hn0]
            simp
            linarith
          have hceil0 : ⌈(tstar - β / 4) / (β / 2)⌉₊ = 0 :=
            Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hlow (half_pos hβ_pos).le)
          have hm1 : (m : ℝ) = 1 := by simp [m, hceil0]
          have hq_zero : ((i % (m : ℤ) : ℤ) : ℝ) = 0 := by linarith
          rw [hq_zero, zero_mul]
          exact ht.le
        · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
          have hdiv_eq : (tstar - β / 4) / (β / 2) = (n : ℝ) - 1 / 2 := by
            dsimp [tstar]
            field_simp [hβ_pos.ne']
            ring
          have hceil_le_n : ⌈(tstar - β / 4) / (β / 2)⌉₊ ≤ n := by
            rw [hdiv_eq]
            exact Nat.ceil_le.mpr (by linarith)
          have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast max_le hn1 hceil_le_n
          have hn_le_fl : (n : ℝ) - 1 ≤ (⌊t / (β / 2)⌋₊ : ℝ) := by
            have : (n : ℝ) ≤ (⌊t / (β / 2)⌋₊ : ℝ) + 1 := by exact_mod_cast hn
            linarith
          have hfl_le : (⌊t / (β / 2)⌋₊ : ℝ) ≤ t / (β / 2) :=
            Nat.floor_le (div_nonneg ht.le (half_pos hβ_pos).le)
          have h1 : ((i % (m : ℤ) : ℤ) : ℝ) * (β / 2) ≤ ((m : ℝ) - 1) * (β / 2) :=
            mul_le_mul_of_nonneg_right hqm_R (half_pos hβ_pos).le
          have h2 : ((m : ℝ) - 1) * (β / 2) ≤ (⌊t / (β / 2)⌋₊ : ℝ) * (β / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (half_pos hβ_pos).le
          have h3 : (⌊t / (β / 2)⌋₊ : ℝ) * (β / 2) ≤ (t / (β / 2)) * (β / 2) :=
            mul_le_mul_of_nonneg_right hfl_le (half_pos hβ_pos).le
          have h4 : (t / (β / 2)) * (β / 2) = t := div_mul_cancel₀ t (half_pos hβ_pos).ne'
          linarith
      have hstep_bound : ∀ (c : ℝ) (hc_pos : 0 < c)
          (hc_mem : c ∈ Set.Icc (tstar - β / 4) (tstar + β / 4)) (i : ℤ),
          0 < (((i + 1) / (m : ℤ) : ℤ) : ℝ) * c + (((i + 1) % (m : ℤ) : ℤ) : ℝ) * (β / 2) -
            (((i / (m : ℤ) : ℤ) : ℝ) * c + ((i % (m : ℤ) : ℤ) : ℝ) * (β / 2)) ∧
          (((i + 1) / (m : ℤ) : ℤ) : ℝ) * c + (((i + 1) % (m : ℤ) : ℤ) : ℝ) * (β / 2) -
            (((i / (m : ℤ) : ℤ) : ℝ) * c + ((i % (m : ℤ) : ℤ) : ℝ) * (β / 2)) ≤ β :=
        fun c hc_pos hc_mem i ↦ by
          have hid : i = (m : ℤ) * (i / (m : ℤ)) + i % (m : ℤ) :=
            (Int.mul_ediv_add_emod i (m : ℤ)).symm
          by_cases hwrap : i % (m : ℤ) + 1 = (m : ℤ)
          · have hi1 : i + 1 = (m : ℤ) * (i / (m : ℤ) + 1) + 0 := by linarith
            have hdiv_next : (i + 1) / (m : ℤ) = i / (m : ℤ) + 1 := by
              rw [hi1, Int.mul_add_ediv_left _ _ hm_pos_Z.ne']
              simp
            have hmod_next : (i + 1) % (m : ℤ) = 0 := by
              rw [hi1, Int.mul_add_emod_self_left]
              simp
            have hmod_cur : ((i % (m : ℤ) : ℤ) : ℝ) = (m : ℝ) - 1 := by
              exact_mod_cast (show i % (m : ℤ) = (m : ℤ) - 1 by omega)
            rw [hdiv_next, hmod_next, hmod_cur]
            push_cast
            have hdiff : ((i / (m : ℤ) : ℤ) + 1) * c + 0 * (β / 2) -
                (((i / (m : ℤ) : ℤ) : ℝ) * c + ((m : ℝ) - 1) * (β / 2)) =
                c - ((m : ℝ) - 1) * (β / 2) := by ring
            rw [hdiff]
            by_cases hlow : tstar - β / 4 ≤ 0
            · have hceil0 : ⌈(tstar - β / 4) / (β / 2)⌉₊ = 0 :=
                Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hlow (half_pos hβ_pos).le)
              have hm1 : (m : ℝ) = 1 := by simp [m, hceil0]
              rw [hm1]
              have hzero_term : ((1 : ℝ) - 1) * (β / 2) = 0 := by ring
              rw [hzero_term, sub_zero]
              exact ⟨hc_pos, by linarith [hc_mem.2]⟩
            · push Not at hlow
              have hceil_ge1 : 1 ≤ ⌈(tstar - β / 4) / (β / 2)⌉₊ :=
                Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hlow (half_pos hβ_pos))).ne'
              have hm_eq : m = ⌈(tstar - β / 4) / (β / 2)⌉₊ := max_eq_right hceil_ge1
              have hlt_ceil : ((m : ℝ) - 1) < (tstar - β / 4) / (β / 2) := by
                rw [hm_eq]
                linarith [Nat.ceil_lt_add_one (div_pos hlow (half_pos hβ_pos)).le]
              have hge_ceil : (tstar - β / 4) / (β / 2) ≤ (m : ℝ) := by
                rw [hm_eq]
                exact Nat.le_ceil _
              have hprod_lt : ((m : ℝ) - 1) * (β / 2) < tstar - β / 4 :=
                (lt_div_iff₀ (half_pos hβ_pos)).mp hlt_ceil
              have hprod_ge : tstar - β / 4 ≤ (m : ℝ) * (β / 2) :=
                (div_le_iff₀ (half_pos hβ_pos)).mp hge_ceil
              refine ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
          · have hq0 : (0 : ℤ) ≤ i % (m : ℤ) + 1 := by
              have := Int.emod_nonneg i hm_pos_Z.ne'
              omega
            have hqm : i % (m : ℤ) + 1 < (m : ℤ) := by
              have := Int.emod_lt_of_pos i hm_pos_Z
              omega
            have hi1 : i + 1 = (m : ℤ) * (i / (m : ℤ)) + (i % (m : ℤ) + 1) := by linarith
            have hdiv_next : (i + 1) / (m : ℤ) = i / (m : ℤ) := by
              rw [hi1, Int.mul_add_ediv_left _ _ hm_pos_Z.ne', Int.ediv_eq_zero_of_lt hq0 hqm,
                add_zero]
            have hmod_next : (i + 1) % (m : ℤ) = i % (m : ℤ) + 1 := by
              rw [hi1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hq0 hqm]
            rw [hdiv_next, hmod_next]
            push_cast
            have hdiff : ((i / (m : ℤ) : ℤ) : ℝ) * c + (((i % (m : ℤ) : ℤ) : ℝ) + 1) * (β / 2) -
                (((i / (m : ℤ) : ℤ) : ℝ) * c + ((i % (m : ℤ) : ℤ) : ℝ) * (β / 2)) = β / 2 := by ring
            rw [hdiff]
            exact ⟨half_pos hβ_pos, by linarith⟩
      have hphi_t : ∀ i : ℤ, ϕ (tseq i) x = ϕ (((i % (m : ℤ) : ℤ) : ℝ) * (β / 2)) x := fun i ↦ by
        dsimp [tseq]
        rw [add_comm, ϕ.map_add, flow_zsmul_period ϕ hx_per.apply_minimalPeriod]
      have hphi_u : ∀ i : ℤ, ϕ (useq i) y = ϕ (((i % (m : ℤ) : ℤ) : ℝ) * (β / 2)) y := fun i ↦ by
        dsimp [useq]
        rw [add_comm, ϕ.map_add, flow_zsmul_period ϕ hy_per.apply_minimalPeriod]
      have ht_pos : Tendsto tseq atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt (B / a)
        refine ⟨(m : ℤ) * ((K₀ + 1 : ℕ) : ℤ), fun i hi ↦ ?_⟩
        have hdiv_ge : ((K₀ + 1 : ℕ) : ℤ) ≤ i / (m : ℤ) :=
          (Int.le_ediv_iff_mul_le hm_pos_Z).mpr (by linarith [mul_comm (m : ℤ) ((K₀ + 1 : ℕ) : ℤ)])
        have hdiv_R : (K₀ : ℝ) + 1 ≤ ((i / (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hdiv_ge
        have hq0 := (hq_bounds i).1
        have h1 : B < ((K₀ : ℝ) + 1) * a := by
          rw [← div_lt_iff₀ ha_pos]
          linarith
        dsimp [tseq]
        nlinarith
      have ht_neg : Tendsto tseq atBot atBot := by
        rw [tendsto_atBot_atBot]
        intro B
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((-B + (m : ℝ) * (β / 2)) / a)
        refine ⟨(m : ℤ) * (-((K₀ + 1 : ℕ) : ℤ)), fun i hi ↦ ?_⟩
        have hdiv_le : i / (m : ℤ) ≤ -((K₀ + 1 : ℕ) : ℤ) := by
          by_contra! hgt
          have hge : -((K₀ + 1 : ℕ) : ℤ) + 1 ≤ i / (m : ℤ) := hgt
          have hmul : (m : ℤ) * (-((K₀ + 1 : ℕ) : ℤ) + 1) ≤ (m : ℤ) * (i / (m : ℤ)) :=
            Int.mul_le_mul_of_nonneg_left hge hm_pos_Z.le
          have hid := Int.mul_ediv_add_emod i (m : ℤ)
          have hmod0 := Int.emod_nonneg i hm_pos_Z.ne'
          nlinarith
        have hdiv_R : ((i / (m : ℤ) : ℤ) : ℝ) ≤ -((K₀ : ℝ) + 1) := by exact_mod_cast hdiv_le
        have hq_hi : ((i % (m : ℤ) : ℤ) : ℝ) * (β / 2) ≤ (m : ℝ) * (β / 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Int.emod_lt_of_pos i hm_pos_Z).le)
            (half_pos hβ_pos).le
        have h1 : -B + (m : ℝ) * (β / 2) < ((K₀ : ℝ) + 1) * a := by
          rw [← div_lt_iff₀ ha_pos]
          linarith
        dsimp [tseq]
        nlinarith
      have hy_seg := hα tseq useq (by simp [tseq]) (by simp [useq]) ht_pos ht_neg x y
        (fun i ↦ by
          obtain ⟨hpos, hle⟩ := hstep_bound a ha_pos ha_mem i
          refine ⟨hpos, le_trans hle ?_⟩
          rw [hphi_t]
          exact varMinScale_le α (hxK O₁.1 O₁.2) (hq_bounds i))
        (fun i ↦ by
          obtain ⟨hpos, hle⟩ := hstep_bound b hb_pos hb_mem i
          rw [abs_of_pos hpos]
          refine le_trans hle ?_
          rw [hphi_u]
          exact varMinScale_le α (hxK O₂.1 O₂.2) (hq_bounds i))
        (fun i ↦ by
          rw [hphi_t, hphi_u]
          exact (hclose (((i % (m : ℤ) : ℤ) : ℝ) * (β / 2)) (hq_bounds i)).le)
      obtain ⟨r, _, hr_eq⟩ := hy_seg
      have horb_eq : O₁.1 = O₂.1 := by
        rw [← hxOrb O₁.1 O₁.2, ← hxOrb O₂.1 O₂.2]
        have heq_y : ϕ.orbit y = ϕ.orbit x := by
          rw [← hr_eq]
          exact flow_orbit_eq_of_mem ϕ (ϕ.mem_orbit x r)
        exact heq_y.symm
      exact hO_ne (Subtype.ext horb_eq)
  rw [← hcardE]
  exact le_iSup₂ (f := fun (F : Finset X) (_ : IsVarSeparated ϕ t α K F) ↦ (F.card : ℕ∞)) E hE_sep

private lemma periodicOrbitCount_le_sum_windows
    {X : Type*} [TopologicalSpace X] (ϕ : Flow ℝ X) {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    (periodicOrbitCount ϕ t : ℝ≥0∞) ≤
      ∑ n ∈ Finset.range (⌊t / h⌋₊ + 2),
        (periodicOrbitWindowCount ϕ ((n : ℝ) * h) (h / 2) : ℝ≥0∞) := by
  classical
  have hENat : periodicOrbitCount ϕ t ≤
      ∑ n ∈ Finset.range (⌊t / h⌋₊ + 2),
        periodicOrbitWindowCount ϕ ((n : ℝ) * h) (h / 2) := by
    rw [periodicOrbitCount_def, periodicOrbitCardIn_def]
    refine iSup₂_le fun S hS ↦ ?_
    let f : Set X → ℕ := fun O ↦
      if hO : O ∈ S then ⌊minimalPeriod ϕ (hS O hO).choose / h + 1 / 2⌋₊ else 0
    have hf_mem : ∀ O ∈ S, f O ∈ Finset.range (⌊t / h⌋₊ + 2) := fun O hO ↦ by
      dsimp [f]
      rw [dite_eq_left hO, Finset.mem_range]
      have hper := (hS O hO).choose_spec.2.2
      have h1 : minimalPeriod ϕ (hS O hO).choose / h + 1 / 2 ≤ t / h + 1 := by
        have := div_le_div_of_nonneg_right hper.2 hh.le
        linarith
      have h2 : ⌊minimalPeriod ϕ (hS O hO).choose / h + 1 / 2⌋₊ ≤ ⌊t / h⌋₊ + 1 := by
        have hfl_le : ⌊minimalPeriod ϕ (hS O hO).choose / h + 1 / 2⌋₊ ≤ ⌊t / h + 1⌋₊ :=
          Nat.floor_mono h1
        rw [Nat.floor_add_one (div_nonneg ht.le hh.le)] at hfl_le
        exact hfl_le
      omega
    have hpart : S.card = ∑ n ∈ Finset.range (⌊t / h⌋₊ + 2), (S.filter fun O ↦ f O = n).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext O
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hO ↦ ⟨f O, hf_mem O hO, hO, rfl⟩, fun ⟨_, _, hO, _⟩ ↦ hO⟩
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro O hOi hOj
        rw [Finset.mem_filter] at hOi hOj
        exact hij (hOi.2.symm.trans hOj.2)
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [periodicOrbitWindowCount_def, periodicOrbitCardIn_def]
    refine le_iSup₂ (f := fun (F : Finset (Set X))
        (_ : ∀ O ∈ F, IsPeriodicOrbitWithPeriodIn ϕ
          (Set.Icc ((n : ℝ) * h - h / 2) ((n : ℝ) * h + h / 2)) O) ↦ (F.card : ℕ∞))
      (S.filter fun O ↦ f O = n) fun O hO ↦ ?_
    rw [Finset.mem_filter] at hO
    obtain ⟨hOS, hfn⟩ := hO
    obtain ⟨hper, horb, _⟩ := (hS O hOS).choose_spec
    refine ⟨(hS O hOS).choose, hper, horb, ?_⟩
    dsimp [f] at hfn
    rw [dite_eq_left hOS] at hfn
    set p := minimalPeriod ϕ (hS O hOS).choose
    have hp_nonneg : 0 ≤ p / h + 1 / 2 :=
      add_nonneg (div_nonneg hper.minimalPeriod_pos.le hh.le) (by norm_num)
    have hfl_le : (n : ℝ) ≤ p / h + 1 / 2 := by
      rw [← hfn]
      exact Nat.floor_le hp_nonneg
    have hlt_fl : p / h + 1 / 2 < (n : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (p / h + 1 / 2)
      rw [hfn] at this
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · have hmul := (le_div_iff₀ hh).mp (by linarith : (n : ℝ) - 1 / 2 ≤ p / h)
      linarith
    · have hmul := (div_lt_iff₀ hh).mp (by linarith : p / h < (n : ℝ) + 1 / 2)
      linarith
  have hsum_cast : ∀ (s : Finset ℕ) (g : ℕ → ℕ∞),
      ((∑ n ∈ s, g n : ℕ∞) : ℝ≥0∞) = ∑ n ∈ s, (g n : ℝ≥0∞) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ENat.toENNReal_add, ih]
  exact (ENat.toENNReal_mono hENat).trans_eq (hsum_cast _ _)

private lemma tendsto_log_four_mul_div_atTop :
    Tendsto (fun t : ℝ ↦ ENNReal.log (ENNReal.ofReal (4 * t)) / (t : EReal)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun t : ℝ ↦ Real.log (4 * t) / t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun t : ℝ ↦ 4 * (Real.log (4 * t) / (4 * t))) atTop (𝓝 (4 * 0)) :=
      tendsto_const_nhds.mul (h1.comp (Tendsto.const_mul_atTop (by norm_num) tendsto_id))
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ht.ne']
  have hcast : Tendsto (fun t : ℝ ↦ ((Real.log (4 * t) / t : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
  refine hcast.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht4 : 0 < 4 * t := by linarith
  rw [ENNReal.log_ofReal_of_pos ht4]
  rfl

/-- Theorem 4: for a topological expansive flow `ϕ` on a metric space `X` that is
dynamically isolated at infinity, the exponential growth rate of periodic orbits satisfies
`limsup_{t → ∞} (1/t) log v(t) ≤ e*(ϕ)`. -/
theorem periodicOrbitGrowthRate_le_starEntropy
    {X : Type*} [MetricSpace X] {ϕ : Flow ℝ X}
    (hϕ : IsTopologicalExpansiveFlow ϕ)
    (hiso : IsDynamicallyIsolatedAtInfinity ϕ) :
    periodicOrbitGrowthRate ϕ ≤ starEntropy ϕ := by
  obtain ⟨K, hK_comp, hK_hit⟩ := isDynamicallyIsolatedAtInfinity_iff_intersects_regular.mp hiso
  obtain ⟨α, hα⟩ := exists_posCont_piecewise_orbit_close hϕ zero_lt_one
  refine le_trans ?_ (le_iSup₂ (f := fun (L : Set X) (_ : IsCompact L) ↦ starEntropyCompact ϕ L)
    K hK_comp)
  rw [starEntropyCompact_def]
  refine le_trans ?_ (le_iSup (fun δ : PosContMap X ↦ Filter.limsup
    (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t δ K : ℝ≥0∞) /
      ENNReal.ofReal (varMinScale ϕ t δ K)) / (t : EReal)) Filter.atTop) α)
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hv0 : ∀ t : ℝ, periodicOrbitCount ϕ t = 0 := fun t ↦ by
      rw [periodicOrbitCount_def, periodicOrbitCardIn_def]
      refine le_antisymm (iSup₂_le fun S hS ↦ ?_) bot_le
      rcases S.eq_empty_or_nonempty with rfl | ⟨O, hO⟩
      · simp
      · obtain ⟨x, hx_per, _, _⟩ := hS O hO
        obtain ⟨y, _, hyK⟩ := hK_hit x hx_per.not_mem_singSet
        exact False.elim hyK
    have hbot : periodicOrbitGrowthRate ϕ = ⊥ := by
      rw [periodicOrbitGrowthRate_def]
      have hev : (fun t : ℝ ↦ (ENNReal.log (periodicOrbitCount ϕ t : ℝ≥0∞)) / (t : EReal)) =ᶠ[atTop]
          fun _ ↦ (⊥ : EReal) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hv0 t, ENat.toENNReal_zero, ENNReal.log_zero, div_eq_mul_inv, ← EReal.coe_inv,
          EReal.bot_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ht))]
      rw [limsup_congr hev, limsup_const]
    rw [hbot]
    exact bot_le
  have ⟨z₀, hz₀⟩ := hKne
  have hev_le : ∀ᶠ t : ℝ in atTop,
      (ENNReal.log (periodicOrbitCount ϕ t : ℝ≥0∞)) / (t : EReal) ≤
        ENNReal.log (ENNReal.ofReal (4 * t)) / (t : EReal) +
        ENNReal.log ((varSepMaxcard ϕ t α K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t α K)) /
          (t : EReal) := by
    filter_upwards [eventually_gt_atTop (max 1 (α.1 (ϕ 0 z₀)))] with t ht_max
    have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht_max
    have ht : 0 < t := lt_trans zero_lt_one ht1
    set β := varMinScale ϕ t α K
    have hβ_pos : 0 < β := varMinScale_pos ht.le α hK_comp hKne
    have hβ_le_t : β ≤ t := by
      have hle0 : β ≤ α.1 (ϕ 0 z₀) := varMinScale_le α hz₀ (left_mem_Icc.mpr ht.le)
      exact le_trans hle0 (le_trans (le_max_right _ _) ht_max.le)
    let h := β / 2
    have hh_pos : 0 < h := half_pos hβ_pos
    have hsum := periodicOrbitCount_le_sum_windows ϕ ht hh_pos
    have hwin : ∀ n ∈ Finset.range (⌊t / h⌋₊ + 2),
        (periodicOrbitWindowCount ϕ ((n : ℝ) * h) (h / 2) : ℝ≥0∞) ≤
          (varSepMaxcard ϕ t α K : ℝ≥0∞) := fun n hn ↦ by
      rw [Finset.mem_range] at hn
      have hq4 : h / 2 = β / 4 := by dsimp [h]; ring
      rw [hq4]
      exact ENat.toENNReal_mono (periodicOrbitWindowCount_le_varSepMaxcard hα hK_comp hK_hit
        ht (Nat.lt_succ_iff.mp hn))
    have hcount_le : (periodicOrbitCount ϕ t : ℝ≥0∞) ≤
        ENNReal.ofReal (4 * t) *
          ((varSepMaxcard ϕ t α K : ℝ≥0∞) / ENNReal.ofReal β) := by
      have h1 : (periodicOrbitCount ϕ t : ℝ≥0∞) ≤
          ((⌊t / h⌋₊ + 2 : ℕ) : ℝ≥0∞) * (varSepMaxcard ϕ t α K : ℝ≥0∞) := by
        refine le_trans hsum ?_
        calc ∑ n ∈ Finset.range (⌊t / h⌋₊ + 2),
                (periodicOrbitWindowCount ϕ ((n : ℝ) * h) (h / 2) : ℝ≥0∞)
            ≤ ∑ _ ∈ Finset.range (⌊t / h⌋₊ + 2), (varSepMaxcard ϕ t α K : ℝ≥0∞) :=
              Finset.sum_le_sum hwin
          _ = ((⌊t / h⌋₊ + 2 : ℕ) : ℝ≥0∞) * (varSepMaxcard ϕ t α K : ℝ≥0∞) := by
              simp
      have h2 : ((⌊t / h⌋₊ + 2 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (4 * t) / ENNReal.ofReal β := by
        have hfl_t : (⌊t / h⌋₊ : ℝ) ≤ t / h := Nat.floor_le (div_nonneg ht.le hh_pos.le)
        have hnat_R : ((⌊t / h⌋₊ + 2 : ℕ) : ℝ) ≤ (2 * t + 2 * β) / β := by
          push_cast
          have hth : t / h = (2 * t) / β := by dsimp [h]; ring
          calc (⌊t / h⌋₊ : ℝ) + 2 ≤ t / h + 2 := by linarith
            _ = (2 * t) / β + 2 := by rw [hth]
            _ = (2 * t + 2 * β) / β := by field_simp [hβ_pos.ne']
        have hle_4t : ((⌊t / h⌋₊ + 2 : ℕ) : ℝ) ≤ (4 * t) / β :=
          le_trans hnat_R (div_le_div_of_nonneg_right (by linarith) hβ_pos.le)
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hβ_pos]
        exact ENNReal.ofReal_le_ofReal hle_4t
      calc (periodicOrbitCount ϕ t : ℝ≥0∞)
          ≤ ((⌊t / h⌋₊ + 2 : ℕ) : ℝ≥0∞) * (varSepMaxcard ϕ t α K : ℝ≥0∞) := h1
        _ ≤ (ENNReal.ofReal (4 * t) / ENNReal.ofReal β) * (varSepMaxcard ϕ t α K : ℝ≥0∞) := by
            gcongr
        _ = ENNReal.ofReal (4 * t) * ((varSepMaxcard ϕ t α K : ℝ≥0∞) / ENNReal.ofReal β) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (ENNReal.ofReal β)⁻¹]
    have hlog := ENNReal.log_monotone hcount_le
    rw [ENNReal.log_mul_add] at hlog
    have hdiv := EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr ht.le) hlog
    dsimp only at hdiv
    have hadd_div : ∀ (x y : EReal),
        (x + y) / (t : EReal) = x / (t : EReal) + y / (t : EReal) := by
      intro x y
      induction x <;> induction y <;>
        simp [div_eq_mul_inv, ← EReal.coe_inv, ← EReal.coe_mul, ← EReal.coe_add,
          EReal.bot_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ht)),
          EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr ht)),
          add_mul]
    rw [hadd_div] at hdiv
    exact hdiv
  calc periodicOrbitGrowthRate ϕ
      ≤ Filter.limsup
          (fun t : ℝ ↦ ENNReal.log (ENNReal.ofReal (4 * t)) / (t : EReal) +
            ENNReal.log ((varSepMaxcard ϕ t α K : ℝ≥0∞) / ENNReal.ofReal (varMinScale ϕ t α K)) /
              (t : EReal)) atTop := limsup_le_limsup hev_le
    _ ≤ Filter.limsup (fun t : ℝ ↦ ENNReal.log (ENNReal.ofReal (4 * t)) / (t : EReal)) atTop +
          Filter.limsup
            (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t α K : ℝ≥0∞) /
              ENNReal.ofReal (varMinScale ϕ t α K)) / (t : EReal)) atTop :=
        limsup_add_le
          (Or.inl (by rw [tendsto_log_four_mul_div_atTop.limsup_eq]; exact EReal.zero_ne_bot))
          (Or.inl (by rw [tendsto_log_four_mul_div_atTop.limsup_eq]; exact EReal.zero_ne_top))
    _ = 0 + Filter.limsup
          (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t α K : ℝ≥0∞) /
            ENNReal.ofReal (varMinScale ϕ t α K)) / (t : EReal)) atTop := by
        rw [tendsto_log_four_mul_div_atTop.limsup_eq]
    _ = Filter.limsup
          (fun t : ℝ ↦ ENNReal.log ((varSepMaxcard ϕ t α K : ℝ≥0∞) /
            ENNReal.ofReal (varMinScale ϕ t α K)) / (t : EReal)) atTop := zero_add _

end Theorem4

end Papers.arxiv_2510_13224
