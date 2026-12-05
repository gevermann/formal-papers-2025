module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keonhee Lee, Seunghee Lee, C. A. Morales,
   "Topological stability from a measurable viewpoint", arXiv:2510.22246,
   https://arxiv.org/abs/2510.22246v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22246.MeasureProperties
public import PaperLib.Dynamics.Circle.HomeomorphLift

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Weak $\mu$-Shadowing Stability and Circle Homeomorphism Obstructions

This module formalizes Walters's finite-horizon expansivity separation lemma, the measurable
stability theorem for positively expansive maps with weak $\mu$-shadowing (and its classical
Walters corollary instantiated on `Dynamics.circleMulMap 2`), rotation-number and transitivity
results for general circle homeomorphisms, and the empty $\mu$-topological stability loci for
irrational-rotation-number, transitive, and rigid-rotation circle homeomorphisms from Keonhee Lee,
Seunghee Lee, and C. A. Morales, *Topological stability from a measurable viewpoint*
(`arXiv:2510.22246`), inside `namespace Papers.arxiv_2510_22246`.

## Main declarations

- `exists_nat_forall_dist_iterate_le_imp_dist_lt`: Walters's finite-horizon separation lemma for
  positively expansive maps on compact metric spaces.
- `IsMuTopologicallyStable.of_isPositivelyExpansive_of_hasWeakMuShadowing`,
  `weakShadowingMeasures_subset_topologicallyStableMeasures`,
  `IsTopologicallyStable.of_isPositivelyExpansive_of_hasClosedShadowing`,
  `isTopologicallyStable_circleMulMap_two`,
  `unitAddCircleHaarProba_mem_setValuedStableMeasures_circleMulMap_two`: stability from positive
  expansivity and weak $\mu$-shadowing, classical Walters stability, and instantiation on the
  expanding doubling map.
- `exists_fixedPt_of_hasDegNegOneLift`, `tendsto_rotationLimit_zero_of_strictAnti_sub_one`,
  `tendsto_rotationLimit_zero_of_hasDegNegOneLift`,
  `circleRotationNumber_eq_zero_of_hasDegNegOneLift`, `tendsto_rotationLimit_of_hasDegPosOneLift`,
  `not_isTopologicallyTransitive_of_hasDegNegOneLift`,
  `isOrientationPreservingCircleHomeo_of_isTopologicallyTransitive`,
  `periodicPts_eq_empty_of_isTopologicallyTransitive_circle`,
  `irrational_circleRotationNumber_of_isTopologicallyTransitive_circle`,
  `topologicallyStableMeasures_eq_empty_of_irrational_circleRotationNumber`,
  `topologicallyStableMeasures_eq_empty_of_isTopologicallyTransitive_circle`: rotation limits,
  fixed-point and transitivity properties for circle homeomorphisms, and empty stability loci for
  irrational-rotation-number and transitive circle homeomorphisms.
- `circleRotationMap`, `circleRotationHomeomorph`,
  `topologicallyStableMeasures_circleRotationMap_eq_empty`: bundled circle rotations and empty
  $\mu$-topological stability locus for every rotation angle.

## Source correspondence

- `topological_stability_from_a_measurable_viewpoint_arxiv1.tex`:
  - §2, Lemma 9 (`\label{wally}`, lines 823–939) & Main Theorem Item (7) (lines 396–401):
    `exists_nat_forall_dist_iterate_le_imp_dist_lt`,
    `IsMuTopologicallyStable.of_isPositivelyExpansive_of_hasWeakMuShadowing`,
    `weakShadowingMeasures_subset_topologicallyStableMeasures`,
    `IsTopologicallyStable.of_isPositivelyExpansive_of_hasClosedShadowing`,
    `isTopologicallyStable_circleMulMap_two`,
    `unitAddCircleHaarProba_mem_setValuedStableMeasures_circleMulMap_two`.
  - §1.3, circle homeomorphism background & Example 3 (`\label{parceria}`, lines 429–473):
    `exists_fixedPt_of_hasDegNegOneLift`, `tendsto_rotationLimit_zero_of_strictAnti_sub_one`,
    `tendsto_rotationLimit_zero_of_hasDegNegOneLift`,
    `circleRotationNumber_eq_zero_of_hasDegNegOneLift`,
    `tendsto_rotationLimit_of_hasDegPosOneLift`,
    `not_isTopologicallyTransitive_of_hasDegNegOneLift`,
    `isOrientationPreservingCircleHomeo_of_isTopologicallyTransitive`,
    `periodicPts_eq_empty_of_isTopologicallyTransitive_circle`,
    `irrational_circleRotationNumber_of_isTopologicallyTransitive_circle`,
    `topologicallyStableMeasures_eq_empty_of_irrational_circleRotationNumber`,
    `topologicallyStableMeasures_eq_empty_of_isTopologicallyTransitive_circle`
    (proven directly via the one-parameter perturbation $c + F$ to a rational translation number,
    producing a periodic point $w \in Y$ and hence $h(w)$ periodic for $f$).
  - §1.3, Example 4 (lines 477–506): `circleRotationMap`, `circleRotationHomeomorph`,
    `topologicallyStableMeasures_circleRotationMap_eq_empty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_22246

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Walters's finite-horizon expansivity separation and weak $\mu$-shadowing stability -/

section WeakShadowingStability

/-- Walters's finite-horizon expansivity separation lemma: for a positively expansive continuous
self-map `f : C(X, X)` with expansivity constant `e` on a compact metric space `X`, every
separation threshold `Δ > 0` admits a finite horizon `N : ℕ` forcing `dist a b < Δ` whenever
the orbits of `a` and `b` stay within distance `e` up to time `N`. -/
theorem exists_nat_forall_dist_iterate_le_imp_dist_lt
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : C(X, X)} {e : ℝ}
    (hf : Dynamics.IsPositivelyExpansiveWith e (⇑f)) :
    ∀ Δ > 0, ∃ N : ℕ, ∀ a b : X,
      (∀ n ≤ N, dist ((⇑f)^[n] a) ((⇑f)^[n] b) ≤ e) → dist a b < Δ := by
  obtain ⟨_, hexp⟩ := hf
  intro Δ hΔ
  by_contra! hnot
  choose a b hpair using hnot
  let p : ℕ → X × X := fun k ↦ (a k, b k)
  obtain ⟨p₀, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (p k))
  have ha_lim : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 p₀.1) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hb_lim : Tendsto (fun k ↦ b (φ k)) atTop (𝓝 p₀.2) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hdist_lim : Tendsto (fun k ↦ dist (a (φ k)) (b (φ k))) atTop (𝓝 (dist p₀.1 p₀.2)) :=
    ha_lim.dist hb_lim
  have hΔ_le : Δ ≤ dist p₀.1 p₀.2 :=
    ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ (hpair (φ k)).2)
  have horb : ∀ n : ℕ, dist ((⇑f)^[n] p₀.1) ((⇑f)^[n] p₀.2) ≤ e := by
    intro n
    have hcont_n : Continuous (⇑f)^[n] := f.continuous.iterate n
    have hn_lim : Tendsto (fun k ↦ dist ((⇑f)^[n] (a (φ k))) ((⇑f)^[n] (b (φ k))))
        atTop (𝓝 (dist ((⇑f)^[n] p₀.1) ((⇑f)^[n] p₀.2))) :=
      (hcont_n.continuousAt.tendsto.comp ha_lim).dist
        (hcont_n.continuousAt.tendsto.comp hb_lim)
    refine le_of_tendsto hn_lim (eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩)
    exact (hpair (φ k)).1 n (hk.trans (hφ_mono.id_le k))
  have heq : p₀.1 = p₀.2 := hexp horb
  rw [heq, dist_self] at hΔ_le
  linarith

private lemma exists_pos_forall_dist_iterate_le_of_compact
    {X : Type*} [MetricSpace X] [CompactSpace X] (g : C(X, X)) {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ ρ > 0, ∀ a b : X, dist a b < ρ → ∀ n ≤ N, dist ((⇑g)^[n] a) ((⇑g)^[n] b) ≤ η := by
  induction N with
  | zero =>
    refine ⟨η, hη, fun a b hab n hn ↦ ?_⟩
    rw [Nat.le_zero.mp hn, Function.iterate_zero_apply, Function.iterate_zero_apply]
    exact hab.le
  | succ N ih =>
    obtain ⟨ρ₁, hρ₁, hprev⟩ := ih
    obtain ⟨ρ₂, hρ₂, hstep⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (g.continuous.iterate (N + 1))) η hη
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun a b hab n hn ↦ ?_⟩
    rcases Nat.le_succ_iff.mp hn with hle | rfl
    · exact hprev a b (hab.trans_le (min_le_left _ _)) n hle
    · exact (hstep (hab.trans_le (min_le_right _ _))).le

private lemma exists_continuous_semiconj_on_closure_orbit
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : C(X, X)} {e : ℝ}
    (hf : Dynamics.IsPositivelyExpansiveWith e (⇑f)) {ε' δ : ℝ}
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ e / 8)
    {B : Set X} (hB_shadow : ∀ x : ℕ → X, x 0 ∈ B →
      (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ δ) →
      ∃ z : X, ∀ n : ℕ, dist ((⇑f)^[n] z) (x n) ≤ ε')
    {g : C(X, X)} (hg_dist : c0Dist f g ≤ δ) :
    let S : Set X := {x : X | ∃ (b : X) (n : ℕ), b ∈ B ∧ (⇑g)^[n] b = x}
    let Y : Set X := closure S
    ∃ (_ : IsCompact Y) (hgY : MapsTo (⇑g) Y Y),
      B ⊆ Y ∧ ∃ h : C(↥Y, X),
        (∀ y : ↥Y, dist (h y) (y : X) ≤ ε') ∧
        (∀ y : ↥Y, f (h y) = h ⟨g y, hgY y.2⟩) := by
  classical
  intro S Y
  have hB_sub_S : B ⊆ S := fun b hb ↦ ⟨b, 0, hb, rfl⟩
  have hB_sub_Y : B ⊆ Y := hB_sub_S.trans subset_closure
  have hY : IsCompact Y := isClosed_closure.isCompact
  have hgS : MapsTo (⇑g) S S := by
    rintro x ⟨b, n, hb, rfl⟩
    exact ⟨b, n + 1, hb, Function.iterate_succ_apply' (⇑g) n b⟩
  have hgY : MapsTo (⇑g) Y Y := by
    intro y hy
    have himg : (⇑g) '' Y ⊆ Y :=
      (image_closure_subset_closure_image g.continuous).trans
        (closure_minimal (hgS.image_subset.trans subset_closure) isClosed_closure)
    exact himg ⟨y, hy, rfl⟩
  have hS_trace : ∀ (b : X), b ∈ B → ∃ z : X, ∀ n : ℕ, dist ((⇑f)^[n] z) ((⇑g)^[n] b) ≤ ε' := by
    intro b hb
    refine hB_shadow (fun n ↦ (⇑g)^[n] b) hb fun n ↦ ?_
    rw [Function.iterate_succ_apply']
    exact (dist_apply_le_c0Dist f g ((⇑g)^[n] b)).trans hg_dist
  choose bx nx hbx_mem hnx_eq using fun u : ↥S ↦ u.2
  choose zx hzx using fun u : ↥S ↦ hS_trace (bx u) (hbx_mem u)
  let h₀ : ↥S → X := fun u ↦ (⇑f)^[nx u] (zx u)
  have he_pos : 0 < e := hf.1
  have hexp := hf.2
  have h₀_eq_of_trace : ∀ (u : ↥S) {b : X} {n : ℕ} {z : X},
      b ∈ B → (⇑g)^[n] b = u.1 → (∀ m : ℕ, dist ((⇑f)^[m] z) ((⇑g)^[m] b) ≤ ε') →
      (⇑f)^[n] z = h₀ u := by
    intro u b n z _ hgb hz
    refine hexp fun r ↦ ?_
    have h1 : dist ((⇑f)^[r] ((⇑f)^[n] z)) ((⇑g)^[r] u.1) ≤ ε' := by
      rw [← Function.iterate_add_apply, ← hgb, ← Function.iterate_add_apply]
      exact hz (r + n)
    have h2 : dist ((⇑g)^[r] u.1) ((⇑f)^[r] (h₀ u)) ≤ ε' := by
      rw [dist_comm]
      dsimp only [h₀]
      rw [← Function.iterate_add_apply, ← hnx_eq u, ← Function.iterate_add_apply]
      exact hzx u (r + nx u)
    calc dist ((⇑f)^[r] ((⇑f)^[n] z)) ((⇑f)^[r] (h₀ u))
        ≤ dist ((⇑f)^[r] ((⇑f)^[n] z)) ((⇑g)^[r] u.1) +
            dist ((⇑g)^[r] u.1) ((⇑f)^[r] (h₀ u)) := dist_triangle _ _ _
      _ ≤ ε' + ε' := add_le_add h1 h2
      _ ≤ e := by linarith
  have h₀_dist : ∀ u : ↥S, dist (h₀ u) u.1 ≤ ε' := by
    intro u
    calc dist (h₀ u) u.1
        = dist ((⇑f)^[nx u] (zx u)) ((⇑g)^[nx u] (bx u)) :=
          congrArg (dist ((⇑f)^[nx u] (zx u))) (hnx_eq u).symm
      _ ≤ ε' := hzx u (nx u)
  have h₀_conj : ∀ u : ↥S, f (h₀ u) = h₀ ⟨g u.1, hgS u.2⟩ := by
    intro u
    have hstep : (⇑g)^[nx u + 1] (bx u) = g u.1 := by
      rw [Function.iterate_succ_apply', hnx_eq u]
    have heq := h₀_eq_of_trace ⟨g u.1, hgS u.2⟩ (hbx_mem u) hstep (hzx u)
    simpa only [h₀, Function.iterate_succ_apply'] using heq
  have h₀_iter : ∀ (n : ℕ) (u : ↥S),
      (⇑f)^[n] (h₀ u) = h₀ ⟨(⇑g)^[n] u.1, hgS.iterate n u.2⟩ := by
    intro n
    induction n with
    | zero => intro u; rfl
    | succ n ih =>
      intro u
      rw [Function.iterate_succ_apply', ih u, h₀_conj]
      congr 1
      ext1
      exact (Function.iterate_succ_apply' (⇑g) n u.1).symm
  have h₀_uc : UniformContinuous h₀ := by
    rw [Metric.uniformContinuous_iff]
    intro Δ hΔ
    obtain ⟨N, hN⟩ := exists_nat_forall_dist_iterate_le_imp_dist_lt hf Δ hΔ
    obtain ⟨ρ, hρ, hgρ⟩ := exists_pos_forall_dist_iterate_le_of_compact g (half_pos he_pos) N
    refine ⟨ρ, hρ, fun {u v} huv ↦ hN _ _ fun n hn ↦ ?_⟩
    rw [h₀_iter n u, h₀_iter n v]
    have du := h₀_dist ⟨(⇑g)^[n] u.1, hgS.iterate n u.2⟩
    have dv := h₀_dist ⟨(⇑g)^[n] v.1, hgS.iterate n v.2⟩
    have dg : dist ((⇑g)^[n] u.1) ((⇑g)^[n] v.1) ≤ e / 2 := hgρ u.1 v.1 huv n hn
    calc dist (h₀ ⟨(⇑g)^[n] u.1, hgS.iterate n u.2⟩) (h₀ ⟨(⇑g)^[n] v.1, hgS.iterate n v.2⟩)
        ≤ dist (h₀ ⟨(⇑g)^[n] u.1, hgS.iterate n u.2⟩) ((⇑g)^[n] u.1) +
            dist ((⇑g)^[n] u.1) ((⇑g)^[n] v.1) +
            dist ((⇑g)^[n] v.1) (h₀ ⟨(⇑g)^[n] v.1, hgS.iterate n v.2⟩) := by
          have t1 := dist_triangle (h₀ ⟨(⇑g)^[n] u.1, hgS.iterate n u.2⟩) ((⇑g)^[n] u.1)
            (h₀ ⟨(⇑g)^[n] v.1, hgS.iterate n v.2⟩)
          have t2 := dist_triangle ((⇑g)^[n] u.1) ((⇑g)^[n] v.1)
            (h₀ ⟨(⇑g)^[n] v.1, hgS.iterate n v.2⟩)
          linarith
      _ ≤ ε' + e / 2 + ε' := by rw [dist_comm ((⇑g)^[n] v.1)]; linarith
      _ ≤ e := by linarith
  let ι : ↥S → ↥Y := Set.inclusion subset_closure
  have hι_unif : IsUniformInducing ι :=
    (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hι_dense : DenseRange ι := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  have hι_di : IsDenseInducing ι := hι_unif.isDenseInducing hι_dense
  let hfun : ↥Y → X := hι_di.extend h₀
  have hfun_cont : Continuous hfun :=
    (uniformContinuous_uniformly_extend hι_unif hι_dense h₀_uc).continuous
  let h : C(↥Y, X) := ⟨hfun, hfun_cont⟩
  have h_eq : ∀ u : ↥S, h (ι u) = h₀ u := fun u ↦ uniformly_extend_of_ind hι_unif hι_dense h₀_uc u
  refine ⟨hY, hgY, hB_sub_Y, h, fun y ↦ ?_, fun y ↦ ?_⟩
  · have hclosed : IsClosed {y : ↥Y | dist (h y) (y : X) ≤ ε'} :=
      isClosed_le (h.continuous.dist continuous_subtype_val) continuous_const
    have hmem : ∀ u : ↥S, ι u ∈ {y : ↥Y | dist (h y) (y : X) ≤ ε'} := fun u ↦ by
      change dist (h (ι u)) (ι u : X) ≤ ε'
      rw [h_eq u]
      exact h₀_dist u
    exact hι_dense.closure_range ▸ closure_minimal (Set.range_subset_iff.mpr hmem) hclosed <|
      Set.mem_univ y
  · let lhs : ↥Y → X := fun y ↦ f (h y)
    let rhs : ↥Y → X := fun y ↦ h ⟨g y, hgY y.2⟩
    have hlhs_cont : Continuous lhs := f.continuous.comp h.continuous
    have hrhs_cont : Continuous rhs :=
      h.continuous.comp ((g.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ hgY y.2)
    have heq_on : ∀ u : ↥S, lhs (ι u) = rhs (ι u) := fun u ↦ by
      dsimp only [lhs, rhs]
      rw [h_eq u, h₀_conj u]
      have hsub : (⟨g (ι u).1, hgY (ι u).2⟩ : ↥Y) = ι ⟨g u.1, hgS u.2⟩ := rfl
      rw [hsub, h_eq]
    exact congrFun (hι_dense.equalizer hlhs_cont hrhs_cont (funext heq_on)) y

/-- Every positively expansive continuous self-map of a compact metric space with the weak
$\mu$-shadowing property is $\mu$-topologically stable. -/
theorem IsMuTopologicallyStable.of_isPositivelyExpansive_of_hasWeakMuShadowing
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {f : C(X, X)} {μ : ProbabilityMeasure X}
    (hf : Dynamics.IsPositivelyExpansive (⇑f)) (hsh : HasWeakMuShadowing f μ) :
    IsMuTopologicallyStable f μ := by
  obtain ⟨e, he⟩ := hf
  rw [isMuTopologicallyStable_iff_forall_dist]
  intro ε hε
  let ε' : ℝ := min e ε / 8
  have hε'_pos : 0 < ε' := div_pos (lt_min he.1 hε) (by norm_num)
  have hε'_e : ε' ≤ e / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hε'_ε : ε' ≤ ε := by
    have h1 : min e ε / 8 ≤ ε / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp only [ε']
    linarith [hε.le]
  obtain ⟨δ, hδ, B, _, hB_compl, hB_shadow⟩ := hsh ε' hε'_pos
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨hY, hgY, hB_sub_Y, h, hh_dist, hh_conj⟩ :=
    exists_continuous_semiconj_on_closure_orbit he hε'_pos hε'_e hB_shadow hg
  have hY_compl : (closure {x : X | ∃ (b : X) (n : ℕ), b ∈ B ∧ (⇑g)^[n] b = x})ᶜ ⊆ Bᶜ :=
    compl_subset_compl.mpr hB_sub_Y
  have hmeas :
      (μ : Measure X).real (closure {x : X | ∃ (b : X) (n : ℕ), b ∈ B ∧ (⇑g)^[n] b = x})ᶜ ≤ ε :=
    ((measureReal_mono hY_compl).trans hB_compl).trans hε'_ε
  exact ⟨_, hY, hgY, hmeas, h, fun y ↦ (hh_dist y).trans hε'_ε, hh_conj⟩

/-- If `f : C(X, X)` is positively expansive, then $\mathcal{M}_{wsh}(f) \subseteq
\mathcal{M}_{top}(f)$. -/
theorem weakShadowingMeasures_subset_topologicallyStableMeasures
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] {f : C(X, X)}
    (hf : Dynamics.IsPositivelyExpansive (⇑f)) :
    weakShadowingMeasures f ⊆ topologicallyStableMeasures f :=
  fun _ hμ ↦ IsMuTopologicallyStable.of_isPositivelyExpansive_of_hasWeakMuShadowing hf hμ

/-- Walters's classical topological stability theorem: every positively expansive continuous
self-map of a compact metric space with the shadowing property is topologically stable. -/
theorem IsTopologicallyStable.of_isPositivelyExpansive_of_hasClosedShadowing
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : C(X, X)}
    (hf : Dynamics.IsPositivelyExpansive (⇑f)) (hsh : HasClosedShadowing (⇑f)) :
    IsTopologicallyStable f := by
  obtain ⟨e, he⟩ := hf
  rw [isTopologicallyStable_iff]
  intro ε hε
  let ε' : ℝ := min e ε / 8
  have hε'_pos : 0 < ε' := div_pos (lt_min he.1 hε) (by norm_num)
  have hε'_e : ε' ≤ e / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hε'_ε : ε' ≤ ε := by
    have h1 : min e ε / 8 ≤ ε / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp only [ε']
    linarith [hε.le]
  obtain ⟨δ, hδ, hshadow⟩ := hsh ε' hε'_pos
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨_, hgY, h_univ_Y, h, hh_dist, hh_conj⟩ :=
    exists_continuous_semiconj_on_closure_orbit he hε'_pos hε'_e
      (fun x _ hx ↦ hshadow x hx) hg
  let h' : C(X, X) :=
    ⟨fun x ↦ h ⟨x, h_univ_Y (Set.mem_univ x)⟩,
      h.continuous.comp (continuous_id.subtype_mk fun x ↦ h_univ_Y (Set.mem_univ x))⟩
  refine ⟨h', (c0Dist_le_iff hε.le).mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hh_dist ⟨x, h_univ_Y (Set.mem_univ x)⟩).trans hε'_ε
  · exact hh_conj ⟨x, h_univ_Y (Set.mem_univ x)⟩

/-- The expanding doubling map `Dynamics.circleMulMap 2` on `UnitAddCircle` is topologically
stable. -/
theorem isTopologicallyStable_circleMulMap_two :
    IsTopologicallyStable ⟨Dynamics.circleMulMap 2, Dynamics.continuous_circleMulMap 2⟩ := by
  have hexp : Dynamics.IsPositivelyExpansive (Dynamics.circleMulMap 2) :=
    Dynamics.isPositivelyExpansive_circleMulMap (m := 2) (by norm_num)
  have hsh_prop := Dynamics.hasShadowingProperty_circleMulMap (m := 2) (by norm_num)
  have hsh : PaperLib.Dynamics.HasShadowing (Dynamics.circleMulMap 2) := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hsh_prop ε hε
    exact ⟨δ, hδ, fun x hx ↦ h x hx⟩
  exact IsTopologicallyStable.of_isPositivelyExpansive_of_hasClosedShadowing hexp
    (hasClosedShadowing_iff_hasShadowing.mpr hsh)

/-- The Haar probability measure `unitAddCircleHaarProba` belongs to
$\mathcal{M}_{top*}(E_2)$ for the expanding doubling map `Dynamics.circleMulMap 2`. -/
theorem unitAddCircleHaarProba_mem_setValuedStableMeasures_circleMulMap_two :
    unitAddCircleHaarProba ∈
      setValuedStableMeasures ⟨Dynamics.circleMulMap 2, Dynamics.continuous_circleMulMap 2⟩ :=
  nonatomicMeasures_inter_topologicallyStableMeasures_subset _
    ⟨isNonatomicProbMeasure_unitAddCircleHaarProba,
      isTopologicallyStable_circleMulMap_two.isMuTopologicallyStable unitAddCircleHaarProba⟩

end WeakShadowingStability

/-! ### Circle homeomorphisms: rotation limits, orientation, transitivity, and Example 3 -/

section CircleHomeomorphisms

private lemma lift_add_int_of_neg_one {F : ℝ → ℝ} (hper : ∀ x : ℝ, F (x + 1) = F x - 1)
    (x : ℝ) (k : ℤ) : F (x + k) = F x - k := by
  have h := AddCircle.lift_add_int_mul_of_degree (T := (1 : ℝ)) (a := (-1 : ℝ))
    (fun y ↦ by simpa [sub_eq_add_neg] using hper y) x k
  simpa [sub_eq_add_neg] using h

private lemma exists_lift_fixed_int_of_neg_one {F : ℝ ≃ₜ ℝ}
    (hper : ∀ x : ℝ, F (x + 1) = F x - 1) :
    ∃ (x₀ : ℝ) (m : ℤ), x₀ ∈ Icc (0 : ℝ) 1 ∧ F x₀ = x₀ + m := by
  let φ : ℝ → ℝ := fun x ↦ F x - x
  have hφ_cont : Continuous φ := F.continuous.sub continuous_id
  let m : ℤ := ⌊F 0⌋
  have hm_le : (m : ℝ) ≤ φ 0 := by simpa [φ] using Int.floor_le (F 0)
  have hlt_m1 : F 0 < (m : ℝ) + 1 := Int.lt_floor_add_one (F 0)
  have hφ1_lt : φ 1 < (m : ℝ) := by
    have hF1 : F 1 = F 0 - 1 := by simpa using hper 0
    change F 1 - 1 < (m : ℝ)
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀⟩ :=
    intermediate_value_Icc' (zero_le_one' ℝ) hφ_cont.continuousOn ⟨hφ1_lt.le, hm_le⟩
  refine ⟨x₀, m, hx₀_mem, ?_⟩
  change F x₀ - x₀ = m at hx₀
  linarith

/-- Every orientation-reversing circle homeomorphism (`Dynamics.HasDegNegOneLift f`) has at least
one fixed point on `UnitAddCircle`. -/
theorem exists_fixedPt_of_hasDegNegOneLift {f : UnitAddCircle ≃ₜ UnitAddCircle}
    (hf : Dynamics.HasDegNegOneLift f) : ∃ z : UnitAddCircle, f z = z := by
  obtain ⟨F, hL, _, hper⟩ := hf
  obtain ⟨x₀, m, _, hx₀⟩ := exists_lift_fixed_int_of_neg_one hper
  refine ⟨(x₀ : UnitAddCircle), ?_⟩
  rw [← hL.semiconj x₀, hx₀, UnitAddCircle.coe_add_int]

private def sqDeg1LiftOfDegNegOne {F : ℝ ≃ₜ ℝ} (hsa : StrictAnti F)
    (hper : ∀ x : ℝ, F (x + 1) = F x - 1) : CircleDeg1Lift where
  toFun := F^[2]
  monotone' := fun _ _ hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · rfl
    · exact (hsa (hsa hlt)).le
  map_add_one' := fun x ↦ by
    change F (F (x + 1)) = F (F x) + 1
    rw [hper x]
    have hsub := hper (F x - 1)
    rw [sub_add_cancel] at hsub
    linarith

/-- For any strictly antitone homeomorphism `F : ℝ ≃ₜ ℝ` satisfying `F (x + 1) = F x - 1`,
the translation limit `(1 / n) * (F^[n] t - t)` converges to `0` for every `t : ℝ`. -/
theorem tendsto_rotationLimit_zero_of_strictAnti_sub_one {F : ℝ ≃ₜ ℝ} (hsa : StrictAnti F)
    (hper : ∀ x : ℝ, F (x + 1) = F x - 1) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (F^[n] t - t)) atTop (𝓝 0) := by
  obtain ⟨x₀, m, _, hx₀⟩ := exists_lift_fixed_int_of_neg_one hper
  let F₂ : CircleDeg1Lift := sqDeg1LiftOfDegNegOne hsa hper
  have hF₂_iter : ∀ (j : ℕ) (x : ℝ), F^[2 * j] x = F₂^[j] x := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [show 2 * (j + 1) = 2 + 2 * j by ring, Function.iterate_add_apply, ih]
      exact (Function.iterate_succ_apply' F₂ j x).symm
  have hF₂_fix : F₂ x₀ = x₀ := by
    change F (F x₀) = x₀
    rw [hx₀, lift_add_int_of_neg_one hper x₀ m, hx₀]
    ring
  have hF₂_fix_int : ∀ k : ℤ, F₂ (x₀ + k) = x₀ + k := fun k ↦ by
    rw [F₂.map_add_int, hF₂_fix]
  have hF₂_iter_fix_int : ∀ (j : ℕ) (k : ℤ), F^[2 * j] (x₀ + k) = x₀ + k := fun j k ↦ by
    rw [hF₂_iter]
    exact Function.IsFixedPt.iterate (hF₂_fix_int k) j
  let k : ℤ := ⌊t - x₀⌋
  have hk_le : x₀ + k ≤ t := by
    have := Int.floor_le (t - x₀)
    linarith
  have hk_lt : t ≤ x₀ + (k + 1 : ℤ) := by
    have := Int.lt_floor_add_one (t - x₀)
    push_cast
    linarith
  have heven_mono : ∀ j : ℕ, Monotone (F^[2 * j]) := fun j x y hxy ↦ by
    rw [hF₂_iter, hF₂_iter]
    exact F₂.monotone.iterate j hxy
  have hodd_anti : ∀ j : ℕ, Antitone (F^[2 * j + 1]) := fun j x y hxy ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hsa.antitone (heven_mono j hxy)
  let C : ℝ := 1 + |F (x₀ + k) - t| + |F (x₀ + (k + 1 : ℤ)) - t|
  have hC_bound : ∀ n : ℕ, |F^[n] t - t| ≤ C := by
    intro n
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · have hlow : x₀ + k ≤ F^[2 * j] t :=
        (hF₂_iter_fix_int j k).symm.trans_le (heven_mono j hk_le)
      have hhigh : F^[2 * j] t ≤ x₀ + (k + 1 : ℤ) :=
        (heven_mono j hk_lt).trans_eq (hF₂_iter_fix_int j (k + 1))
      have habs : |F^[2 * j] t - t| ≤ 1 := by
        rw [abs_le]
        push_cast at hk_lt hhigh ⊢
        constructor <;> linarith
      dsimp only [C]
      linarith [abs_nonneg (F (x₀ + k) - t), abs_nonneg (F (x₀ + (k + 1 : ℤ)) - t)]
    · have hlow : F (x₀ + (k + 1 : ℤ)) ≤ F^[2 * j + 1] t := by
        have hstep := hodd_anti j hk_lt
        rw [Function.iterate_succ_apply', hF₂_iter_fix_int j (k + 1)] at hstep
        exact hstep
      have hhigh : F^[2 * j + 1] t ≤ F (x₀ + k) := by
        have hstep := hodd_anti j hk_le
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hF₂_iter_fix_int j k]
          at hstep
        rwa [← Function.iterate_succ_apply' (⇑F) (2 * j) t] at hstep
      have h1 : -(C) ≤ F^[2 * j + 1] t - t := by
        have hneg := neg_abs_le (F (x₀ + (k + 1 : ℤ)) - t)
        dsimp only [C]
        linarith [abs_nonneg (F (x₀ + k) - t)]
      have h2 : F^[2 * j + 1] t - t ≤ C := by
        have hpos := le_abs_self (F (x₀ + k) - t)
        dsimp only [C]
        linarith [abs_nonneg (F (x₀ + (k + 1 : ℤ)) - t)]
      exact abs_le.mpr ⟨h1, h2⟩
  have hbound_norm : ∀ n : ℕ, ‖(1 / (n : ℝ)) * (F^[n] t - t) - 0‖ ≤ (n : ℝ)⁻¹ * C := by
    intro n
    rw [sub_zero, Real.norm_eq_abs, abs_mul, one_div, abs_inv,
      abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (hC_bound n) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * C) atTop (𝓝 0) := by
    simpa only [div_eq_inv_mul, mul_comm C] using tendsto_const_div_atTop_nhds_zero_nat C
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbound_norm hlim)

/-- Every orientation-reversing circle homeomorphism (`Dynamics.HasDegNegOneLift f`) admits a
degree-`-1` homeomorphic lift `F : ℝ ≃ₜ ℝ` whose translation limit `(1 / n) * (F^[n] t - t)`
converges to `0` for every `t : ℝ`. -/
theorem tendsto_rotationLimit_zero_of_hasDegNegOneLift {f : UnitAddCircle ≃ₜ UnitAddCircle}
    (hf : Dynamics.HasDegNegOneLift f) :
    ∃ F : ℝ ≃ₜ ℝ, Dynamics.IsCircleMapLift F f ∧ StrictAnti F ∧
      (∀ x : ℝ, F (x + 1) = F x - 1) ∧
      ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (F^[n] t - t)) atTop (𝓝 0) := by
  obtain ⟨F, hL, hsa, hper⟩ := hf
  exact ⟨F, hL, hsa, hper, tendsto_rotationLimit_zero_of_strictAnti_sub_one hsa hper⟩

/-- Every orientation-reversing circle homeomorphism (`Dynamics.HasDegNegOneLift f`) has
`Dynamics.circleRotationNumber ⇑f = 0`. -/
theorem circleRotationNumber_eq_zero_of_hasDegNegOneLift {f : UnitAddCircle ≃ₜ UnitAddCircle}
    (hf : Dynamics.HasDegNegOneLift f) : Dynamics.circleRotationNumber (⇑f) = 0 := by
  classical
  have hnot : ¬ Dynamics.IsOrientationPreservingCircleHomeo (⇑f) := fun horient ↦ by
    have hpos := (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo f).mpr horient
    exact Dynamics.not_hasDegPosOneLift_and_hasDegNegOneLift f ⟨hpos, hf⟩
  rw [Dynamics.circleRotationNumber_def, dite_eq_right hnot]

/-- For an orientation-preserving circle homeomorphism `f` and any degree-`+1` homeomorphic lift
`F : ℝ ≃ₜ ℝ`, the translation limit `(1 / n) * (F^[n] t - t)` converges to a real number `τ`
whose projection modulo `1` equals `(Dynamics.circleRotationNumber ⇑f : UnitAddCircle)`. -/
theorem tendsto_rotationLimit_of_hasDegPosOneLift {f : UnitAddCircle ≃ₜ UnitAddCircle}
    {F : ℝ ≃ₜ ℝ} (hL : Dynamics.IsCircleMapLift F f) (hsm : StrictMono F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) :
    ∃ τ : ℝ, (τ : UnitAddCircle) = (Dynamics.circleRotationNumber (⇑f) : UnitAddCircle) ∧
      ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (F^[n] t - t)) atTop (𝓝 τ) := by
  let G : CircleDeg1Lift := ⟨⟨F, hsm.monotone⟩, hper⟩
  have hG_bij : Function.Bijective G := F.bijective
  have hG_toCircle : G.toCircle = ⇑f := by
    ext z
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [G.toCircle_coe]
    exact hL.semiconj x
  refine ⟨G.translationNumber, ?_, fun t ↦ ?_⟩
  · have hrot := G.circleRotationNumber_toCircle hG_bij
    rw [hG_toCircle] at hrot
    rw [hrot, Int.fract, UnitAddCircle.coe_sub_int]
  · have heq : (fun n : ℕ ↦ (1 / (n : ℝ)) * (F^[n] t - t)) =
        fun n : ℕ ↦ ((G ^ n) t - t) / n := funext fun n ↦ by
      rw [G.coe_pow]
      change (1 / (n : ℝ)) * (F^[n] t - t) = (F^[n] t - t) / n
      ring
    rw [heq]
    exact G.tendsto_translationNumber t

private lemma denseRange_nsmul_coe_of_irrational {α : ℝ} (hirr : Irrational α) :
    DenseRange (fun n : ℕ ↦ n • (α : UnitAddCircle)) := by
  let w : UnitAddCircle := (α : UnitAddCircle)
  let S : Set UnitAddCircle := closure (Set.range fun n : ℕ ↦ n • w)
  have hneg_w : -w ∈ S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, -, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.isSeqCompact (fun n : ℕ ↦ Set.mem_univ (n • w))
    have hcauchy := hφ_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨K, hK⟩ := hcauchy ε hε
    have hd : dist (φ (K + 1) • w) (φ K • w) < ε :=
      hK (K + 1) (Nat.le_succ K) K le_rfl
    have hlt : φ K < φ (K + 1) := hφ_mono (Nat.lt_succ_self K)
    let m : ℕ := φ (K + 1) - φ K - 1
    have hm_add : m + 1 + φ K = φ (K + 1) := by omega
    refine ⟨m • w, ⟨m, rfl⟩, ?_⟩
    have hdiff : -w - m • w = -(φ (K + 1) • w - φ K • w) := by
      have h1 : φ (K + 1) • w = (m + 1) • w + φ K • w := by
        rw [← add_nsmul, hm_add]
      rw [h1, add_sub_cancel_right, add_nsmul, one_nsmul]
      abel
    rw [dist_eq_norm, hdiff, norm_neg, ← dist_eq_norm]
    exact hd
  have hadd_mem : ∀ {x y : UnitAddCircle}, x ∈ S → y ∈ S → x + y ∈ S := by
    intro x y hx hy
    have himg : (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 + p.2) '' (S ×ˢ S) ⊆ S := by
      rintro z ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      have ha_mem : a ∈ closure (Set.range fun n : ℕ ↦ n • w) := ha
      have hb_mem : b ∈ closure (Set.range fun n : ℕ ↦ n • w) := hb
      rw [Metric.mem_closure_iff] at ha_mem hb_mem ⊢
      intro ε hε
      obtain ⟨u, ⟨n₁, rfl⟩, hu⟩ := ha_mem (ε / 2) (half_pos hε)
      obtain ⟨v, ⟨n₂, rfl⟩, hv⟩ := hb_mem (ε / 2) (half_pos hε)
      refine ⟨(n₁ + n₂) • w, ⟨n₁ + n₂, rfl⟩, ?_⟩
      rw [add_nsmul]
      calc dist (a + b) (n₁ • w + n₂ • w)
          = ‖(a - n₁ • w) + (b - n₂ • w)‖ := by rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖a - n₁ • w‖ + ‖b - n₂ • w‖ := norm_add_le _ _
        _ = dist a (n₁ • w) + dist b (n₂ • w) := by rw [dist_eq_norm, dist_eq_norm]
        _ < ε / 2 + ε / 2 := add_lt_add hu hv
        _ = ε := add_halves ε
    exact himg ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hzero : (0 : UnitAddCircle) ∈ S := subset_closure ⟨0, zero_nsmul w⟩
  have hzsmul : ∀ k : ℤ, k • w ∈ S := by
    intro k
    cases k with
    | ofNat n =>
      exact subset_closure ⟨n, rfl⟩
    | negSucc n =>
      have hneg : (Int.negSucc n) • w = (n + 1) • (-w) := by
        rw [Int.negSucc_eq, ← Nat.cast_succ, neg_zsmul, natCast_zsmul, smul_neg]
      rw [hneg]
      clear hneg
      induction (n + 1) with
      | zero => simpa using hzero
      | succ m ihm =>
        rw [succ_nsmul]
        exact hadd_mem ihm hneg_w
  have hz_dense : DenseRange (fun k : ℤ ↦ k • w) := by
    rw [AddCircle.denseRange_zsmul_coe_iff]
    simpa only [div_one] using hirr
  rw [denseRange_iff_closure_range]
  exact Set.eq_univ_of_subset
    (closure_minimal (Set.range_subset_iff.mpr hzsmul) isClosed_closure)
    hz_dense.closure_range

private lemma denseRange_add_nsmul_coe_of_irrational {α : ℝ} (hirr : Irrational α)
    (z₀ : UnitAddCircle) :
    DenseRange (fun n : ℕ ↦ z₀ + n • (α : UnitAddCircle)) :=
  (Homeomorph.addLeft z₀).surjective.denseRange.comp (denseRange_nsmul_coe_of_irrational hirr)
    (Homeomorph.addLeft z₀).continuous

private lemma tendsto_iterate_of_monotone_add_int_fixed {H : ℝ → ℝ} (hH_mono : Monotone H)
    {a₀ : ℝ} (hH_fix : ∀ k : ℤ, H (a₀ + k) = a₀ + k) (y : ℝ) :
    ∃ L : ℝ, Tendsto (fun k : ℕ ↦ H^[k] y) atTop (𝓝 L) := by
  let m : ℤ := ⌊y - a₀⌋
  have hm_le : a₀ + m ≤ y := by
    have := Int.floor_le (y - a₀)
    linarith
  have hm_gt : y ≤ a₀ + (m + 1 : ℤ) := by
    have := Int.lt_floor_add_one (y - a₀)
    push_cast
    linarith
  have hbound : ∀ k : ℕ, a₀ + m ≤ H^[k] y ∧ H^[k] y ≤ a₀ + (m + 1 : ℤ) := by
    intro k
    induction k with
    | zero => exact ⟨hm_le, hm_gt⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hH_fix m ▸ hH_mono ih.1, hH_fix (m + 1) ▸ hH_mono ih.2⟩
  rcases le_total y (H y) with hy | hy
  · have hmono : Monotone (fun k : ℕ ↦ H^[k] y) := monotone_nat_of_le_succ fun k ↦ by
      induction k with
      | zero => exact hy
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hH_mono ih
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ H^[k] y) :=
      ⟨a₀ + (m + 1 : ℤ), by rintro _ ⟨k, rfl⟩; exact (hbound k).2⟩
    exact ⟨⨆ k : ℕ, H^[k] y, tendsto_atTop_ciSup hmono hbdd⟩
  · have hanti : Antitone (fun k : ℕ ↦ H^[k] y) := antitone_nat_of_succ_le fun k ↦ by
      induction k with
      | zero => exact hy
      | succ k ih =>
        simpa only [Function.iterate_succ_apply'] using hH_mono ih
    have hbdd : BddBelow (Set.range fun k : ℕ ↦ H^[k] y) :=
      ⟨a₀ + m, by rintro _ ⟨k, rfl⟩; exact (hbound k).1⟩
    exact ⟨⨅ k : ℕ, H^[k] y, tendsto_atTop_ciInf hanti hbdd⟩

private lemma not_exists_iterate_monotone_lift_fixed_of_isTopologicallyTransitive
    {f : UnitAddCircle ≃ₜ UnitAddCircle} (hf : Dynamics.IsTopologicallyTransitive (⇑f))
    {q : ℕ} (hq : 0 < q) (G : CircleDeg1Lift)
    (hG_eq : G.toCircle = (⇑f)^[q]) (a₀ : ℝ) (ha₀ : G a₀ = a₀) : False := by
  have hpt : Dynamics.IsPointTransitive (⇑f) := hf.isPointTransitive f.continuous
  obtain ⟨z₀, hz₀⟩ := Dynamics.isPointTransitive_iff.mp hpt
  rw [Dynamics.isTransitivePoint_iff] at hz₀
  have hG_fix_int : ∀ m : ℤ, G (a₀ + m) = a₀ + m := fun m ↦ by
    rw [G.map_add_int, ha₀]
  choose x_r hx_r using fun r : Fin q ↦ QuotientAddGroup.mk_surjective ((⇑f)^[r.1] z₀)
  choose L_r hL_r using fun r : Fin q ↦
    tendsto_iterate_of_monotone_add_int_fixed G.monotone hG_fix_int (x_r r)
  let u_r : Fin q → ℕ → UnitAddCircle := fun r k ↦ (⇑f)^[k * q + r.1] z₀
  have hu_lim : ∀ r : Fin q, Tendsto (u_r r) atTop (𝓝 (L_r r : UnitAddCircle)) := by
    intro r
    have hcont_coe : Continuous ((↑) : ℝ → UnitAddCircle) := AddCircle.continuous_mk' 1
    have heq_seq : u_r r = fun k : ℕ ↦ ((G^[k] (x_r r) : ℝ) : UnitAddCircle) := by
      funext k
      dsimp only [u_r]
      rw [mul_comm k q, Function.iterate_add_apply, Function.iterate_mul, ← hG_eq, ← hx_r r,
        G.toCircle_iterate_coe]
    rw [heq_seq]
    exact (hcont_coe.tendsto (L_r r)).comp (hL_r r)
  let K : Set UnitAddCircle := ⋃ r : Fin q, insert (L_r r : UnitAddCircle) (Set.range (u_r r))
  have hK_closed : IsClosed K := by
    refine isClosed_iUnion_of_finite fun r ↦ ?_
    exact (hu_lim r).isCompact_insert_range.isClosed
  have hO_sub : Set.range (fun n : ℕ ↦ (⇑f)^[n] z₀) ⊆ K := by
    rintro _ ⟨n, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨n % q, Nat.mod_lt n hq⟩, Or.inr ⟨n / q, ?_⟩⟩
    dsimp only [u_r]
    rw [mul_comm, Nat.div_add_mod]
  have hK_univ : K = Set.univ :=
    Set.eq_univ_of_subset (closure_minimal hO_sub hK_closed) hz₀.closure_eq
  have hvol_singleton : ∀ z : UnitAddCircle, (volume : Measure UnitAddCircle) {z} = 0 := by
    intro z
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp
  have hvol_K : (volume : Measure UnitAddCircle) K = 0 := by
    refine measure_iUnion_null fun r ↦ ?_
    refine le_antisymm ?_ bot_le
    calc (volume : Measure UnitAddCircle) (insert (L_r r : UnitAddCircle) (Set.range (u_r r)))
        ≤ volume {(L_r r : UnitAddCircle)} + volume (Set.range (u_r r)) :=
          measure_union_le {(L_r r : UnitAddCircle)} _
      _ = volume (⋃ k : ℕ, {u_r r k}) := by
          rw [hvol_singleton, zero_add, Set.iUnion_singleton_eq_range]
      _ = 0 := measure_iUnion_null fun k ↦ hvol_singleton (u_r r k)
  rw [hK_univ, AddCircle.measure_univ, ENNReal.ofReal_one] at hvol_K
  exact one_ne_zero hvol_K

/-- No orientation-reversing circle homeomorphism (`Dynamics.HasDegNegOneLift f`) is
topologically transitive. -/
theorem not_isTopologicallyTransitive_of_hasDegNegOneLift {f : UnitAddCircle ≃ₜ UnitAddCircle}
    (hf : Dynamics.HasDegNegOneLift f) : ¬ Dynamics.IsTopologicallyTransitive (⇑f) := by
  intro htrans
  obtain ⟨F, hL, hsa, hper⟩ := hf
  obtain ⟨x₀, m, _, hx₀⟩ := exists_lift_fixed_int_of_neg_one hper
  let F₂ : CircleDeg1Lift := sqDeg1LiftOfDegNegOne hsa hper
  have hF₂_toCircle : F₂.toCircle = (⇑f)^[2] := by
    ext z
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [F₂.toCircle_coe]
    exact (hL.iterate 2).semiconj x
  have hF₂_fix : F₂ x₀ = x₀ := by
    change F (F x₀) = x₀
    rw [hx₀, lift_add_int_of_neg_one hper x₀ m, hx₀]
    ring
  exact not_exists_iterate_monotone_lift_fixed_of_isTopologicallyTransitive htrans (by norm_num)
    F₂ hF₂_toCircle x₀ hF₂_fix

/-- Every topologically transitive circle homeomorphism is orientation-preserving. -/
theorem isOrientationPreservingCircleHomeo_of_isTopologicallyTransitive
    {f : UnitAddCircle ≃ₜ UnitAddCircle} (hf : Dynamics.IsTopologicallyTransitive (⇑f)) :
    Dynamics.IsOrientationPreservingCircleHomeo (⇑f) := by
  rcases Dynamics.hasDegPosOneLift_or_hasDegNegOneLift f with hpos | hneg
  · exact (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo f).mp hpos
  · exact absurd hf (not_isTopologicallyTransitive_of_hasDegNegOneLift hneg)

/-- Every topologically transitive circle homeomorphism has no periodic points. -/
theorem periodicPts_eq_empty_of_isTopologicallyTransitive_circle
    {f : UnitAddCircle ≃ₜ UnitAddCircle} (hf : Dynamics.IsTopologicallyTransitive (⇑f)) :
    Function.periodicPts (⇑f) = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have horient := isOrientationPreservingCircleHomeo_of_isTopologicallyTransitive hf
  have hF_cont : Continuous horient.lift :=
    horient.lift.continuous_iff_surjective.mpr horient.bijective_lift.2
  have hne_lift : (Function.periodicPts horient.lift.toCircle).Nonempty := by
    rw [horient.toCircle_lift]
    exact ⟨z, hz⟩
  obtain ⟨m, q, hq, hrat⟩ :=
    (CircleDeg1Lift.periodicPts_toCircle_nonempty_iff_exists_rat_translationNumber hF_cont).mp
      hne_lift
  obtain ⟨a₀, ha₀⟩ := (horient.lift.translationNumber_eq_rat_iff hF_cont hq).mp hrat
  let G : CircleDeg1Lift :=
    (CircleDeg1Lift.translate (Multiplicative.ofAdd (-m : ℝ)) : CircleDeg1Lift) *
      horient.lift ^ q
  have hG_toCircle : G.toCircle = (⇑f)^[q] := by
    ext w
    induction w using QuotientAddGroup.induction_on with | H x =>
    rw [G.toCircle_coe]
    change (((-m : ℝ) + (horient.lift ^ q) x : ℝ) : UnitAddCircle) = (⇑f)^[q] (x : UnitAddCircle)
    rw [add_comm, ← Int.cast_neg, UnitAddCircle.coe_add_int, horient.lift.coe_pow,
      ← horient.lift.toCircle_iterate_coe, horient.toCircle_lift]
  have hG_fix : G a₀ = a₀ := by
    change (-m : ℝ) + (horient.lift ^ q) a₀ = a₀
    rw [ha₀]
    ring
  exact not_exists_iterate_monotone_lift_fixed_of_isTopologicallyTransitive hf hq
    G hG_toCircle a₀ hG_fix

/-- Every topologically transitive circle homeomorphism has irrational rotation number. -/
theorem irrational_circleRotationNumber_of_isTopologicallyTransitive_circle
    {f : UnitAddCircle ≃ₜ UnitAddCircle} (hf : Dynamics.IsTopologicallyTransitive (⇑f)) :
    Irrational (Dynamics.circleRotationNumber (⇑f)) :=
  Dynamics.irrational_circleRotationNumber_of_periodicPts_eq_empty
    (isOrientationPreservingCircleHomeo_of_isTopologicallyTransitive hf)
    (periodicPts_eq_empty_of_isTopologicallyTransitive_circle hf)

private lemma exists_periodicPt_of_isClosed_mapsTo_of_translationNumber_eq_rat
    {G : CircleDeg1Lift} (hG : Continuous G) {m : ℤ} {n : ℕ} (hn : 0 < n)
    (hτ : G.translationNumber = (m : ℝ) / (n : ℝ)) {Y : Set UnitAddCircle}
    (hY_closed : IsClosed Y) (hY_ne : Y.Nonempty) (hgY : MapsTo G.toCircle Y Y) :
    ∃ w ∈ Y, (G.toCircle)^[n] w = w := by
  obtain ⟨a₀, ha₀⟩ := (G.translationNumber_eq_rat_iff hG hn).mp hτ
  let H : ℝ → ℝ := fun x ↦ (G ^ n) x - m
  have hH_cont : Continuous H := (G.continuous_pow hG n).sub continuous_const
  have hH_mono : Monotone H := fun x y hxy ↦ sub_le_sub_right ((G ^ n).monotone' hxy) _
  have hH_fix_int : ∀ k : ℤ, H (a₀ + k) = a₀ + k := fun k ↦ by
    dsimp only [H]
    rw [(G ^ n).map_add_int, ha₀]
    ring
  have hH_iter_coe : ∀ (k : ℕ) (x : ℝ),
      ((H^[k] x : ℝ) : UnitAddCircle) = (G.toCircle)^[k * n] (x : UnitAddCircle) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      calc ((H^[k + 1] x : ℝ) : UnitAddCircle)
          = (((G ^ n) (H^[k] x) - (m : ℤ) : ℝ) : UnitAddCircle) := by
            rw [Function.iterate_succ_apply']
        _ = (((G ^ n) (H^[k] x) : ℝ) : UnitAddCircle) := UnitAddCircle.coe_sub_int _ m
        _ = (G.toCircle)^[n] ((H^[k] x : ℝ) : UnitAddCircle) := by
            rw [G.coe_pow, ← G.toCircle_iterate_coe]
        _ = (G.toCircle)^[(k + 1) * n] (x : UnitAddCircle) := by
            rw [ih, ← Function.iterate_add_apply]
            congr 1
            ring
  obtain ⟨z₀, hz₀⟩ := hY_ne
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z₀
  obtain ⟨L, hL⟩ := tendsto_iterate_of_monotone_add_int_fixed hH_mono hH_fix_int x₀
  have hHL : H L = L := by
    have h1 : Tendsto (fun k : ℕ ↦ H (H^[k] x₀)) atTop (𝓝 (H L)) :=
      (hH_cont.tendsto L).comp hL
    have h2 : Tendsto (fun k : ℕ ↦ H (H^[k] x₀)) atTop (𝓝 L) := by
      simpa only [Function.comp_def, Function.iterate_succ_apply'] using
        hL.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  have hL_per : (G.toCircle)^[n] (L : UnitAddCircle) = (L : UnitAddCircle) := by
    have hGn : (G ^ n) L = L + m := by
      dsimp only [H] at hHL
      linarith
    rw [G.toCircle_iterate_coe, ← G.coe_pow, hGn, UnitAddCircle.coe_add_int]
  have hL_mem : (L : UnitAddCircle) ∈ Y := by
    have hcoe_lim : Tendsto (fun k : ℕ ↦ ((H^[k] x₀ : ℝ) : UnitAddCircle)) atTop
        (𝓝 (L : UnitAddCircle)) :=
      ((AddCircle.continuous_mk' 1).tendsto L).comp hL
    refine hY_closed.mem_of_tendsto hcoe_lim (Eventually.of_forall fun k ↦ ?_)
    rw [hH_iter_coe]
    exact hgY.iterate (k * n) hz₀
  exact ⟨(L : UnitAddCircle), hL_mem, hL_per⟩

private lemma continuous_translationNumber_translate_mul (F : CircleDeg1Lift)
    (hF : Continuous F) :
    Continuous (fun c : ℝ ↦
      (CircleDeg1Lift.translate (Multiplicative.ofAdd c) * F).translationNumber) := by
  let G : ℝ → CircleDeg1Lift := fun c ↦ CircleDeg1Lift.translate (Multiplicative.ofAdd c) * F
  let ψ : ℝ → ℝ := fun c ↦ (G c).translationNumber
  have hpow_cont : ∀ n : ℕ, Continuous (fun p : ℝ × ℝ ↦ (G p.1 ^ n) p.2) := by
    intro n
    induction n with
    | zero => simpa using continuous_snd
    | succ n ih =>
      have heq : (fun p : ℝ × ℝ ↦ (G p.1 ^ (n + 1)) p.2) =
          fun p : ℝ × ℝ ↦ p.1 + F ((G p.1 ^ n) p.2) := by
        funext p
        rw [pow_succ', CircleDeg1Lift.mul_apply]
        rfl
      rw [heq]
      exact continuous_fst.add (hF.comp ih)
  rw [Metric.continuous_iff]
  intro c₀ ε hε
  obtain ⟨q_hi, hq_hi_gt, hq_hi_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (ψ c₀) hε)
  obtain ⟨q_lo, hq_lo_gt, hq_lo_lt⟩ := exists_rat_btwn (sub_lt_self (ψ c₀) hε)
  have hhi_tau : (G c₀ ^ q_hi.den).translationNumber < (q_hi.num : ℝ) := by
    rw [CircleDeg1Lift.translationNumber_pow]
    have hden : (0 : ℝ) < q_hi.den := Nat.cast_pos.mpr q_hi.pos
    rw [Rat.cast_def] at hq_hi_gt
    exact (lt_div_iff₀' hden).mp hq_hi_gt
  have hlo_tau : (q_lo.num : ℝ) < (G c₀ ^ q_lo.den).translationNumber := by
    rw [CircleDeg1Lift.translationNumber_pow]
    have hden : (0 : ℝ) < q_lo.den := Nat.cast_pos.mpr q_lo.pos
    rw [Rat.cast_def] at hq_lo_lt
    exact (div_lt_iff₀' hden).mp hq_lo_lt
  let diff_hi : ℝ → ℝ := fun x ↦ (G c₀ ^ q_hi.den) x - (x + q_hi.num)
  have hdiff_hi_cont : Continuous diff_hi :=
    ((G c₀).continuous_pow ((continuous_const.add hF)) q_hi.den).sub
      (continuous_id.add continuous_const)
  obtain ⟨x₁, -, hx₁_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hdiff_hi_cont.continuousOn
  have hη₁_pos : 0 < -diff_hi x₁ := by
    have hlt := (G c₀ ^ q_hi.den).map_lt_of_translationNumber_lt_int hhi_tau x₁
    change 0 < -( (G c₀ ^ q_hi.den) x₁ - (x₁ + q_hi.num) )
    linarith
  let diff_lo : ℝ → ℝ := fun x ↦ (G c₀ ^ q_lo.den) x - (x + q_lo.num)
  have hdiff_lo_cont : Continuous diff_lo :=
    ((G c₀).continuous_pow ((continuous_const.add hF)) q_lo.den).sub
      (continuous_id.add continuous_const)
  obtain ⟨x₂, -, hx₂_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hdiff_lo_cont.continuousOn
  have hη₂_pos : 0 < diff_lo x₂ := by
    have hlt := (G c₀ ^ q_lo.den).lt_map_of_int_lt_translationNumber hlo_tau x₂
    change 0 < (G c₀ ^ q_lo.den) x₂ - (x₂ + q_lo.num)
    linarith
  let K : Set (ℝ × ℝ) := Icc (c₀ - 1) (c₀ + 1) ×ˢ Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc_hi : UniformContinuousOn (fun p : ℝ × ℝ ↦ (G p.1 ^ q_hi.den) p.2) K :=
    hK_compact.uniformContinuousOn_of_continuous (hpow_cont q_hi.den).continuousOn
  have huc_lo : UniformContinuousOn (fun p : ℝ × ℝ ↦ (G p.1 ^ q_lo.den) p.2) K :=
    hK_compact.uniformContinuousOn_of_continuous (hpow_cont q_lo.den).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_hi huc_lo
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc_hi ((-diff_hi x₁) / 2) (half_pos hη₁_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := huc_lo (diff_lo x₂ / 2) (half_pos hη₂_pos)
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos), fun {c} hc ↦ ?_⟩
  have hc_K : ∀ x ∈ Icc (0 : ℝ) 1, (c, x) ∈ K := fun x hx ↦
    ⟨⟨by linarith [(abs_lt.mp (hc.trans_le (min_le_left _ _))).1],
      by linarith [(abs_lt.mp (hc.trans_le (min_le_left _ _))).2]⟩, hx⟩
  have hc₀_K : ∀ x ∈ Icc (0 : ℝ) 1, (c₀, x) ∈ K := fun x hx ↦
    ⟨⟨by linarith, by linarith⟩, hx⟩
  have hhi_all : ∀ x : ℝ, (G c ^ q_hi.den) x < x + q_hi.num := by
    have hhi_Icc : ∀ x ∈ Icc (0 : ℝ) 1, (G c ^ q_hi.den) x - x < q_hi.num := fun x hx ↦ by
      have hdist_p : dist (c, x) (c₀, x) < δ₁ := by
        simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
          hc.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hdiff_c := hδ₁ (c, x) (hc_K x hx) (c₀, x) (hc₀_K x hx) hdist_p
      have hle_max : diff_hi x ≤ diff_hi x₁ := hx₁_max hx
      rw [Real.dist_eq, abs_lt] at hdiff_c
      dsimp only [diff_hi] at hle_max
      linarith
    intro x
    have := (G c ^ q_hi.den).forall_map_sub_of_Icc (fun t ↦ t < (q_hi.num : ℝ)) hhi_Icc x
    linarith
  have hlo_all : ∀ x : ℝ, x + q_lo.num < (G c ^ q_lo.den) x := by
    have hlo_Icc : ∀ x ∈ Icc (0 : ℝ) 1, (q_lo.num : ℝ) < (G c ^ q_lo.den) x - x := fun x hx ↦ by
      have hdist_p : dist (c, x) (c₀, x) < δ₂ := by
        simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
          hc.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hdiff_c := hδ₂ (c, x) (hc_K x hx) (c₀, x) (hc₀_K x hx) hdist_p
      have hmin_le : diff_lo x₂ ≤ diff_lo x := hx₂_min hx
      rw [Real.dist_eq, abs_lt] at hdiff_c
      dsimp only [diff_lo] at hmin_le
      linarith
    intro x
    have := (G c ^ q_lo.den).forall_map_sub_of_Icc (fun t ↦ (q_lo.num : ℝ) < t) hlo_Icc x
    linarith
  have hG_cont : Continuous (G c) := continuous_const.add hF
  have hψ_hi : ψ c < ψ c₀ + ε := by
    have ht := (G c ^ q_hi.den).translationNumber_lt_of_forall_lt_add
      ((G c).continuous_pow hG_cont q_hi.den) hhi_all
    rw [CircleDeg1Lift.translationNumber_pow] at ht
    have hden : (0 : ℝ) < q_hi.den := Nat.cast_pos.mpr q_hi.pos
    have hdiv : ψ c < (q_hi.num : ℝ) / q_hi.den := (lt_div_iff₀' hden).mpr ht
    rw [← Rat.cast_def] at hdiv
    exact hdiv.trans hq_hi_lt
  have hψ_lo : ψ c₀ - ε < ψ c := by
    have ht := (G c ^ q_lo.den).lt_translationNumber_of_forall_add_lt
      ((G c).continuous_pow hG_cont q_lo.den) hlo_all
    rw [CircleDeg1Lift.translationNumber_pow] at ht
    have hden : (0 : ℝ) < q_lo.den := Nat.cast_pos.mpr q_lo.pos
    have hdiv : (q_lo.num : ℝ) / q_lo.den < ψ c := (div_lt_iff₀' hden).mpr ht
    rw [← Rat.cast_def] at hdiv
    exact hq_lo_gt.trans hdiv
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma translationNumber_lt_translate_mul_of_irrational {F : CircleDeg1Lift}
    (hF_bij : Function.Bijective F) (hτ_irr : Irrational F.translationNumber)
    {δ : ℝ} (hδ : 0 < δ) :
    F.translationNumber <
      (CircleDeg1Lift.translate (Multiplicative.ofAdd δ) * F).translationNumber := by
  let τ : ℝ := F.translationNumber
  let T : CircleDeg1Lift := ↑(CircleDeg1Lift.translate (Multiplicative.ofAdd τ))
  have hT_bij : Function.Bijective T :=
    ⟨fun x y h ↦ by
      have h' : τ + x = τ + y := h
      linarith, fun y ↦ ⟨y - τ, by simp [T]⟩⟩
  have htau_eq : F.translationNumber = T.translationNumber := by
    dsimp only [T, τ]
    exact (CircleDeg1Lift.translationNumber_translate F.translationNumber).symm
  obtain ⟨K, hK_semiconj⟩ :=
    CircleDeg1Lift.semiconj_of_bijective_of_translationNumber_eq hF_bij hT_bij htau_eq
  have hK_step : ∀ x : ℝ, K (F x) = τ + K x := fun x ↦ hK_semiconj x
  have hK_iter : ∀ (k : ℕ) (x : ℝ), K (F^[k] x) = K x + (k : ℝ) * τ := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hK_step, ih]
      push_cast
      ring
  have hex_jump : ∃ y₀ : ℝ, K y₀ < K (y₀ + δ) := by
    by_contra! hle
    have heq : ∀ y : ℝ, K (y + δ) = K y := fun y ↦
      le_antisymm (hle y) (K.monotone (by linarith))
    have heq_mul : ∀ k : ℕ, K ((k : ℝ) * δ) = K 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := heq ((k : ℝ) * δ)
        rw [show (k : ℝ) * δ + δ = ((k + 1 : ℕ) : ℝ) * δ by push_cast; ring] at hstep
        exact hstep.trans ih
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hk_ge : 1 ≤ (k : ℝ) * δ := ((div_lt_iff₀ hδ).mp hk).le
    have hcontra : K 0 + 1 ≤ K 0 := by
      have h1 : K (0 + (1 : ℤ)) = K 0 + (1 : ℤ) := K.map_add_int 0 1
      push_cast at h1
      rw [zero_add] at h1
      have hmono : K 1 ≤ K ((k : ℝ) * δ) := K.monotone hk_ge
      rw [heq_mul k, h1] at hmono
      exact hmono
    linarith
  obtain ⟨y₀, hy₀⟩ := hex_jump
  obtain ⟨x₀, hx₀⟩ := hF_bij.2 y₀
  let G : CircleDeg1Lift := CircleDeg1Lift.translate (Multiplicative.ofAdd δ) * F
  have hG_apply : ∀ x : ℝ, G x = δ + F x := fun _ ↦ rfl
  have hFG : F ≤ G := fun x ↦ by rw [hG_apply]; linarith
  let a : ℝ := K x₀
  let b : ℝ := K (G x₀)
  have hab : a + τ < b := by
    have hGx₀ : G x₀ = y₀ + δ := by
      rw [hG_apply, hx₀, add_comm]
    dsimp only [a, b]
    rw [← add_comm τ (K x₀), ← hK_step x₀, hx₀, hGx₀]
    exact hy₀
  let η : ℝ := (b - (a + τ)) / 2
  have hη_pos : 0 < η := half_pos (sub_pos.mpr hab)
  let I_arc : Set UnitAddCircle := Dynamics.circleIoo a (a + η)
  have hI_open : IsOpen I_arc := Dynamics.isOpen_circleIoo a (a + η)
  let U : ℕ → Set UnitAddCircle :=
    fun k ↦ (fun z : UnitAddCircle ↦ z + k • (τ : UnitAddCircle)) ⁻¹' I_arc
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦
    hI_open.preimage (continuous_id.add continuous_const)
  have hU_cover : Set.univ ⊆ ⋃ k : ℕ, U k := by
    intro z _
    have hdense := denseRange_add_nsmul_coe_of_irrational hτ_irr z
    obtain ⟨w, hw_arc, ⟨k, hwk⟩⟩ := hdense.inter_open_nonempty I_arc hI_open
      (Dynamics.circleIoo_nonempty (by linarith))
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change z + k • (τ : UnitAddCircle) ∈ I_arc
    dsimp only at hwk
    rwa [hwk]
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let N : ℕ := s.sup id + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hcover : ∀ z : UnitAddCircle, ∃ k < N, z + k • (τ : UnitAddCircle) ∈ I_arc := by
    intro z
    obtain ⟨k, hk_s, hk_U⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
    exact ⟨k, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk_s), hk_U⟩
  have hK_G_step : ∀ v : ℝ, K v + τ ≤ K (G v) := fun v ↦ by
    rw [add_comm (K v) τ, ← hK_step v]
    exact K.monotone (hFG v)
  have hK_G_iter : ∀ (j : ℕ) (v : ℝ), K v + (j : ℝ) * τ ≤ K (G^[j] v) := by
    intro j v
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hK_G_step (G^[j] v)
      push_cast
      linarith
  have hN_gain : ∀ u : ℝ, K u + (N : ℝ) * τ + η ≤ K (G^[N] u) := by
    intro u
    obtain ⟨k, hkN, hk_arc⟩ := hcover (K u : UnitAddCircle)
    obtain ⟨w, ⟨hwa, hwη⟩, hw_coe⟩ := (Dynamics.mem_circleIoo_iff a (a + η) _).mp hk_arc
    have hcoe_eq : (w : UnitAddCircle) = ((K u + (k : ℝ) * τ : ℝ) : UnitAddCircle) := by
      rw [hw_coe, AddCircle.coe_add, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    obtain ⟨m, hm⟩ :=
      (UnitAddCircle.coe_eq_coe_iff_exists_int_sub w (K u + (k : ℝ) * τ)).mp hcoe_eq
    have hK_lt : K (x₀ + (-m : ℤ)) < K (G^[k] u) := by
      have hleft : K (x₀ + (-m : ℤ)) = a - (m : ℝ) := by
        rw [K.map_add_int x₀ (-m)]
        push_cast
        ring
      have hright : K u + (k : ℝ) * τ ≤ K (G^[k] u) := by
        rw [← hK_iter k u]
        exact K.monotone (CircleDeg1Lift.iterate_mono hFG k u)
      linarith
    have hx_lt : x₀ + (-m : ℤ) < G^[k] u := by
      by_contra! hle
      exact hK_lt.not_ge (K.monotone hle)
    have hGk1 : G (x₀ + (-m : ℤ)) ≤ G^[k + 1] u := by
      rw [Function.iterate_succ_apply']
      exact G.monotone hx_lt.le
    have hb_le : b - m ≤ K (G^[k + 1] u) := by
      have hGm : G (x₀ + (-m : ℤ)) = G x₀ + ((-m : ℤ) : ℝ) := G.map_add_int x₀ (-m)
      have hKGm : K (G (x₀ + (-m : ℤ))) = b - m := by
        rw [hGm]
        have h1 := K.map_add_int (G x₀) (-m)
        push_cast at h1 ⊢
        linarith
      rw [← hKGm]
      exact K.monotone hGk1
    let r : ℕ := N - (k + 1)
    have hr_add : r + (k + 1) = N := Nat.sub_add_cancel hkN
    have hGN : b - m + (r : ℝ) * τ ≤ K (G^[N] u) := by
      have h1 := hK_G_iter r (G^[k + 1] u)
      rw [← Function.iterate_add_apply, hr_add] at h1
      linarith
    have hN_cast : (N : ℝ) = (k : ℝ) + 1 + (r : ℝ) := by
      exact_mod_cast (by omega : N = k + 1 + r)
    have hNτ : (N : ℝ) * τ = (k : ℝ) * τ + τ + (r : ℝ) * τ := by
      rw [hN_cast]
      ring
    have hη2 : 2 * η = b - (a + τ) := by
      dsimp only [η]
      ring
    linarith
  have hMN_gain : ∀ M : ℕ, K 0 + (M : ℝ) * ((N : ℝ) * τ + η) ≤ K (G^[M * N] 0) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have heq : (M + 1) * N = N + M * N := by ring
      rw [heq, Function.iterate_add_apply]
      have hstep := hN_gain (G^[M * N] 0)
      push_cast
      linarith
  have hG_lb : ∀ M : ℕ, 0 < M →
      τ + η / (N : ℝ) - 1 / ((M * N : ℕ) : ℝ) ≤ (G ^ (M * N)) 0 / ((M * N : ℕ) : ℝ) := by
    intro M hM
    have hK_ub : K (G^[M * N] 0) < K 0 + G^[M * N] 0 + 1 := by
      have h1 := K.map_le_of_map_zero (G^[M * N] 0)
      have h2 := Int.ceil_lt_add_one (G^[M * N] 0)
      linarith
    have hnum : (M : ℝ) * ((N : ℝ) * τ + η) - 1 ≤ (G ^ (M * N)) 0 := by
      rw [G.coe_pow]
      linarith [hMN_gain M]
    have hMN_pos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hN_pos)
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [← div_le_div_iff_of_pos_right hMN_pos] at hnum
    have hlhs : ((M : ℝ) * ((N : ℝ) * τ + η) - 1) / ((M * N : ℕ) : ℝ) =
        τ + η / (N : ℝ) - 1 / ((M * N : ℕ) : ℝ) := by
      push_cast
      field_simp [hN_posR.ne', (Nat.cast_pos.mpr hM).ne']
    linarith
  have hsub : Tendsto (fun M : ℕ ↦ M * N) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right N hab)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hN_pos⟩
  have hlim_G : Tendsto (fun M : ℕ ↦ (G ^ (M * N)) 0 / ((M * N : ℕ) : ℝ))
      atTop (𝓝 G.translationNumber) := by
    have hG_lim := (G.tendsto_translationNumber 0).comp hsub
    simpa only [Function.comp_def, sub_zero] using hG_lim
  have hlim_lhs : Tendsto (fun M : ℕ ↦ τ + η / (N : ℝ) - 1 / ((M * N : ℕ) : ℝ))
      atTop (𝓝 (τ + η / (N : ℝ))) := by
    have hinv : Tendsto (fun M : ℕ ↦ 1 / ((M * N : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).comp hsub
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hle_lim : τ + η / (N : ℝ) ≤ G.translationNumber :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_G (eventually_atTop.mpr ⟨1, fun M hM ↦ hG_lb M hM⟩)
  exact lt_of_lt_of_le (lt_add_of_pos_right τ (div_pos hη_pos (Nat.cast_pos.mpr hN_pos))) hle_lim

/-- No circle homeomorphism with irrational rotation number admits a $\mu$-topologically stable
Borel probability measure: $\mathcal{M}_{top}(f) = \emptyset$. -/
theorem topologicallyStableMeasures_eq_empty_of_irrational_circleRotationNumber
    (f : UnitAddCircle ≃ₜ UnitAddCircle)
    (hirr : Irrational (Dynamics.circleRotationNumber (⇑f))) :
    topologicallyStableMeasures ⟨⇑f, f.continuous⟩ = ∅ := by
  ext μ
  simp only [mem_topologicallyStableMeasures_iff, Set.mem_empty_iff_false, iff_false]
  intro hμ
  have horient : Dynamics.IsOrientationPreservingCircleHomeo (⇑f) := by
    by_contra hnot
    classical
    have hzero : Dynamics.circleRotationNumber (⇑f) = 0 := by
      rw [Dynamics.circleRotationNumber_def, dite_eq_right hnot]
    rw [hzero] at hirr
    exact not_irrational_zero hirr
  let F : CircleDeg1Lift := horient.lift
  have hF_bij : Function.Bijective F := horient.bijective_lift
  have hF_cont : Continuous F := F.continuous_iff_surjective.mpr hF_bij.2
  have hF_toCircle : F.toCircle = ⇑f := horient.toCircle_lift
  have hrot_eq : Dynamics.circleRotationNumber (⇑f) = Int.fract F.translationNumber := by
    nth_rw 1 [← hF_toCircle]
    exact F.circleRotationNumber_toCircle hF_bij
  have hτ_irr : Irrational F.translationNumber := by
    rw [hrot_eq, Int.fract] at hirr
    exact hirr.of_sub_intCast _
  rw [isMuTopologicallyStable_iff_forall_dist] at hμ
  obtain ⟨δ, hδ, hstab⟩ := hμ (1 / 2) (by norm_num)
  let G_family : ℝ → CircleDeg1Lift :=
    fun c ↦ CircleDeg1Lift.translate (Multiplicative.ofAdd c) * F
  let ψ : ℝ → ℝ := fun c ↦ (G_family c).translationNumber
  have hψ_cont : Continuous ψ := continuous_translationNumber_translate_mul F hF_cont
  have hψ0 : ψ 0 = F.translationNumber := by
    have heq : G_family 0 = F := by
      ext x
      change 0 + F x = F x
      ring
    simp [ψ, heq]
  have hψ_lt : ψ 0 < ψ δ := by
    rw [hψ0]
    exact translationNumber_lt_translate_mul_of_irrational hF_bij hτ_irr hδ
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hψ_lt
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc hδ.le hψ_cont.continuousOn ⟨hq_gt.le, hq_lt.le⟩
  let G : CircleDeg1Lift := G_family c
  have hG_cont : Continuous G := continuous_const.add hF_cont
  let g : C(UnitAddCircle, UnitAddCircle) := ⟨G.toCircle, G.continuous_toCircle hG_cont⟩
  have hg_dist : c0Dist ⟨⇑f, f.continuous⟩ g ≤ δ := by
    rw [c0Dist_le_iff hδ.le]
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hfx : f (x : UnitAddCircle) = (F x : UnitAddCircle) := by
      rw [← hF_toCircle, F.toCircle_coe]
    have hgx : g (x : UnitAddCircle) = ((c + F x : ℝ) : UnitAddCircle) := rfl
    change dist (f (x : UnitAddCircle)) (g (x : UnitAddCircle)) ≤ δ
    rw [hfx, hgx, dist_eq_norm, ← AddCircle.coe_sub,
      show F x - (c + F x) = -c by ring, AddCircle.coe_neg, norm_neg]
    have hnorm : ‖(c : UnitAddCircle)‖ ≤ |c + (0 : ℤ)| := UnitAddCircle.norm_coe_le_abs_add_int c 0
    rw [Int.cast_zero, add_zero, abs_of_nonneg hc_mem.1] at hnorm
    exact hnorm.trans hc_mem.2
  obtain ⟨Y, hYc, hgY, hmeas, h, _, hh_conj⟩ := hstab g hg_dist
  have hY_ne : Y.Nonempty := by
    by_contra hnot_ne
    rw [Set.not_nonempty_iff_eq_empty] at hnot_ne
    have hcompl : Yᶜ = Set.univ := by rw [hnot_ne, Set.compl_empty]
    have h1 : (μ : Measure UnitAddCircle).real Yᶜ = 1 := by
      rw [hcompl, Measure.real, measure_univ, ENNReal.toReal_one]
    linarith
  have hG_tau : G.translationNumber = (q.num : ℝ) / (q.den : ℝ) := by
    change ψ c = (q.num : ℝ) / (q.den : ℝ)
    rw [hc_eq, Rat.cast_def]
  obtain ⟨w, hwY, hw_per⟩ :=
    exists_periodicPt_of_isClosed_mapsTo_of_translationNumber_eq_rat hG_cont q.pos hG_tau
      hYc.isClosed hY_ne hgY
  have hfw_iter : ∀ n : ℕ, ∀ y : ↥Y,
      (⇑f)^[n] (h y) = h ⟨(⇑g)^[n] y.1, hgY.iterate n y.2⟩ := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', ih y]
      have hconj := hh_conj ⟨(⇑g)^[n] y.1, hgY.iterate n y.2⟩
      change f (h ⟨(⇑g)^[n] y.1, hgY.iterate n y.2⟩) = h ⟨g ((⇑g)^[n] y.1), _⟩ at hconj
      rw [hconj]
      congr 1
      ext1
      exact (Function.iterate_succ_apply' (⇑g) n y.1).symm
  have hper_f : (⇑f)^[q.den] (h ⟨w, hwY⟩) = h ⟨w, hwY⟩ := by
    rw [hfw_iter q.den ⟨w, hwY⟩]
    congr 1
    exact Subtype.ext hw_per
  have hne_per : (Function.periodicPts F.toCircle).Nonempty := by
    rw [hF_toCircle]
    exact ⟨h ⟨w, hwY⟩, q.den, q.pos, hper_f⟩
  obtain ⟨m, n, hn, hrat⟩ :=
    (CircleDeg1Lift.periodicPts_toCircle_nonempty_iff_exists_rat_translationNumber hF_cont).mp
      hne_per
  exact hτ_irr.ne_rational m n hrat

/-- No topologically transitive circle homeomorphism admits a $\mu$-topologically stable Borel
probability measure: $\mathcal{M}_{top}(f) = \emptyset$. -/
theorem topologicallyStableMeasures_eq_empty_of_isTopologicallyTransitive_circle
    (f : UnitAddCircle ≃ₜ UnitAddCircle)
    (hf : Dynamics.IsTopologicallyTransitive (⇑f)) :
    topologicallyStableMeasures ⟨⇑f, f.continuous⟩ = ∅ :=
  topologicallyStableMeasures_eq_empty_of_irrational_circleRotationNumber f
    (irrational_circleRotationNumber_of_isTopologicallyTransitive_circle hf)

end CircleHomeomorphisms

/-! ### Rigid circle rotations and empty stability loci (Example 4) -/

section CircleRotations

/-- Bundled continuous circle rotation `R_α : C(UnitAddCircle, UnitAddCircle)` sending
`z ↦ z + (α : UnitAddCircle)`. -/
noncomputable def circleRotationMap (α : ℝ) : C(UnitAddCircle, UnitAddCircle) :=
  ⟨Dynamics.circleRotation α,
    CircleDeg1Lift.continuous_toCircle (continuous_const.add continuous_id)⟩

/-- Definitional formula for `circleRotationMap`. -/
lemma circleRotationMap_def (α : ℝ) :
    circleRotationMap α =
      ⟨Dynamics.circleRotation α,
        CircleDeg1Lift.continuous_toCircle (continuous_const.add continuous_id)⟩ := rfl

/-- Evaluation of `circleRotationMap α` at a point of `UnitAddCircle`. -/
@[simp, grind =]
lemma circleRotationMap_apply (α : ℝ) (z : UnitAddCircle) :
    circleRotationMap α z = Dynamics.circleRotation α z := rfl

/-- Evaluation of `circleRotationMap α` on a lifted real point. -/
@[simp, grind =]
lemma circleRotationMap_coe (α x : ℝ) :
    circleRotationMap α (x : UnitAddCircle) = ((α + x : ℝ) : UnitAddCircle) := rfl

/-- Bundled circle rotation homeomorphism `R_α : UnitAddCircle ≃ₜ UnitAddCircle`. -/
noncomputable def circleRotationHomeomorph (α : ℝ) : UnitAddCircle ≃ₜ UnitAddCircle :=
  (Dynamics.isOrientationPreservingCircleHomeo_circleRotation α).toHomeomorph

/-- Definitional formula for `circleRotationHomeomorph`. -/
lemma circleRotationHomeomorph_def (α : ℝ) :
    circleRotationHomeomorph α =
      (Dynamics.isOrientationPreservingCircleHomeo_circleRotation α).toHomeomorph := rfl

/-- Evaluation of `circleRotationHomeomorph α` at a point of `UnitAddCircle`. -/
@[simp, grind =]
lemma circleRotationHomeomorph_apply (α : ℝ) (z : UnitAddCircle) :
    circleRotationHomeomorph α z = Dynamics.circleRotation α z := by
  rw [circleRotationHomeomorph_def,
    (Dynamics.isOrientationPreservingCircleHomeo_circleRotation α).coe_toHomeomorph]

/-- Every rigid circle rotation `circleRotationMap α` has empty $\mu$-topological stability locus:
$\mathcal{M}_{top}(R_\alpha) = \emptyset$. -/
theorem topologicallyStableMeasures_circleRotationMap_eq_empty (α : ℝ) :
    topologicallyStableMeasures (circleRotationMap α) = ∅ := by
  by_cases hirr : Irrational α
  · have hrot_irr : Irrational (Dynamics.circleRotationNumber (⇑(circleRotationHomeomorph α))) := by
      have hcoe : (⇑(circleRotationHomeomorph α) : UnitAddCircle → UnitAddCircle) =
          Dynamics.circleRotation α := by
        ext z
        exact circleRotationHomeomorph_apply α z
      rw [hcoe, Dynamics.circleRotationNumber_circleRotation, Int.fract]
      exact hirr.sub_intCast _
    have hmap : (⟨⇑(circleRotationHomeomorph α), (circleRotationHomeomorph α).continuous⟩ :
        C(UnitAddCircle, UnitAddCircle)) = circleRotationMap α := by
      ext z
      exact circleRotationHomeomorph_apply α z
    rw [← hmap]
    exact topologicallyStableMeasures_eq_empty_of_irrational_circleRotationNumber
      (circleRotationHomeomorph α) hrot_irr
  · obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational hirr
    ext μ
    simp only [mem_topologicallyStableMeasures_iff, Set.mem_empty_iff_false, iff_false]
    rw [isMuTopologicallyStable_iff_forall_dist]
    intro hμ
    obtain ⟨δ, hδ, hstab⟩ := hμ (1 / 8) (by norm_num)
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.sqrt 2 / δ)
    let β : ℝ := (q : ℝ) + Real.sqrt 2 / ((m : ℝ) + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsqrt2_irr : Irrational (Real.sqrt 2) := irrational_sqrt_two
    have hdiv_irr : Irrational (Real.sqrt 2 / ((m : ℝ) + 1)) := by
      have heq : Real.sqrt 2 / ((m : ℝ) + 1) = Real.sqrt 2 / ((m + 1 : ℕ) : ℚ) := by
        push_cast
        rfl
      rw [heq]
      exact hsqrt2_irr.div_ratCast (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    have hβ_irr : Irrational β := hdiv_irr.ratCast_add q
    have hdiff_le : Real.sqrt 2 / ((m : ℝ) + 1) ≤ δ := by
      have h1 : Real.sqrt 2 / δ < (m : ℝ) + 1 := hm.trans (lt_add_one (m : ℝ))
      have hlt : Real.sqrt 2 < δ * ((m : ℝ) + 1) := by
        linarith [(div_lt_iff₀ hδ).mp h1]
      exact (div_le_iff₀ hm_pos).mpr hlt.le
    have hg_dist : c0Dist (circleRotationMap (q : ℝ)) (circleRotationMap β) ≤ δ := by
      rw [c0Dist_le_iff hδ.le]
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [circleRotationMap_coe, circleRotationMap_coe, dist_eq_norm, ← AddCircle.coe_sub,
        show (q : ℝ) + x - (β + x) = -(Real.sqrt 2 / ((m : ℝ) + 1)) by dsimp only [β]; ring,
        AddCircle.coe_neg, norm_neg]
      have hnorm := UnitAddCircle.norm_coe_le_abs_add_int (Real.sqrt 2 / ((m : ℝ) + 1)) 0
      rw [Int.cast_zero, add_zero, abs_of_nonneg (by positivity)] at hnorm
      exact hnorm.trans hdiff_le
    obtain ⟨Y, hYc, hgY, hmeas, h, hh_dist, hh_conj⟩ := hstab (circleRotationMap β) hg_dist
    have hY_ne : Y.Nonempty := by
      by_contra hnot_ne
      rw [Set.not_nonempty_iff_eq_empty] at hnot_ne
      have hcompl : Yᶜ = Set.univ := by rw [hnot_ne, Set.compl_empty]
      have h1 : (μ : Measure UnitAddCircle).real Yᶜ = 1 := by
        rw [hcompl, Measure.real, measure_univ, ENNReal.toReal_one]
      linarith
    obtain ⟨z₀, hz₀⟩ := hY_ne
    have hY_univ : ∀ z : UnitAddCircle, z ∈ Y := by
      have hdense : DenseRange (fun n : ℕ ↦ (Dynamics.circleRotation β)^[n] z₀) := by
        obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z₀
        have heq : (fun n : ℕ ↦ (Dynamics.circleRotation β)^[n] (x₀ : UnitAddCircle)) =
            fun n : ℕ ↦ (x₀ : UnitAddCircle) + n • (β : UnitAddCircle) := by
          funext n
          rw [Dynamics.circleRotation_iterate_coe, AddCircle.coe_add, ← AddCircle.coe_nsmul,
            nsmul_eq_mul, add_comm]
        rw [heq]
        exact denseRange_add_nsmul_coe_of_irrational hβ_irr (x₀ : UnitAddCircle)
      have hsub : Set.range (fun n : ℕ ↦ (Dynamics.circleRotation β)^[n] z₀) ⊆ Y := by
        rintro _ ⟨n, rfl⟩
        exact hgY.iterate n hz₀
      have huniv : Set.univ ⊆ Y :=
        hdense.closure_range ▸ closure_minimal hsub hYc.isClosed
      exact fun z ↦ huniv (Set.mem_univ z)
    let h' : C(UnitAddCircle, UnitAddCircle) :=
      ⟨fun z ↦ h ⟨z, hY_univ z⟩,
        h.continuous.comp (continuous_id.subtype_mk fun z ↦ hY_univ z)⟩
    have hh'_dist : ∀ z : UnitAddCircle, dist (h' z) z ≤ 1 / 8 := fun z ↦
      hh_dist ⟨z, hY_univ z⟩
    have hh'_conj : ∀ z : UnitAddCircle,
        Dynamics.circleRotation (q : ℝ) (h' z) = h' (Dynamics.circleRotation β z) :=
      fun z ↦ hh_conj ⟨z, hY_univ z⟩
    have hh'_iter : ∀ (n : ℕ) (z : UnitAddCircle),
        (Dynamics.circleRotation (q : ℝ))^[n] (h' z) =
          h' ((Dynamics.circleRotation β)^[n] z) := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply', ih z, hh'_conj,
          ← Function.iterate_succ_apply' (Dynamics.circleRotation β) n z]
    let k : ℕ := q.den
    have hk_pos : 0 < k := q.pos
    have hα_k : ∀ z : UnitAddCircle, (Dynamics.circleRotation (q : ℝ))^[k] z = z := by
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [Dynamics.circleRotation_iterate_coe]
      have hmul : ((k : ℝ) * (q : ℝ)) = (q.num : ℝ) := by
        dsimp only [k]
        rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.pos.ne')]
      rw [hmul, add_comm, UnitAddCircle.coe_add_int]
    have hkβ_irr : Irrational ((k : ℝ) * β) := hβ_irr.natCast_mul hk_pos.ne'
    have hh'_const : ∀ z₁ z₂ : UnitAddCircle, h' z₂ = h' z₁ := by
      intro z₁ z₂
      have hdense : DenseRange (fun n : ℕ ↦ (Dynamics.circleRotation β)^[n * k] z₁) := by
        obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective z₁
        have heq : (fun n : ℕ ↦ (Dynamics.circleRotation β)^[n * k] (x₁ : UnitAddCircle)) =
            fun n : ℕ ↦ (x₁ : UnitAddCircle) + n • (((k : ℝ) * β : ℝ) : UnitAddCircle) := by
          funext n
          rw [Dynamics.circleRotation_iterate_coe, AddCircle.coe_add, ← AddCircle.coe_nsmul,
            nsmul_eq_mul, ← AddCircle.coe_add, ← AddCircle.coe_add]
          congr 1
          push_cast
          ring
        rw [heq]
        exact denseRange_add_nsmul_coe_of_irrational hkβ_irr (x₁ : UnitAddCircle)
      have hclosed : IsClosed {w : UnitAddCircle | h' w = h' z₁} :=
        isClosed_eq h'.continuous continuous_const
      have hmem : ∀ n : ℕ, h' ((Dynamics.circleRotation β)^[n * k] z₁) = h' z₁ := by
        intro n
        rw [← hh'_iter (n * k) z₁, mul_comm n k, Function.iterate_mul]
        exact Function.IsFixedPt.iterate (hα_k (h' z₁)) n
      have hsub : Set.range (fun n : ℕ ↦ (Dynamics.circleRotation β)^[n * k] z₁) ⊆
          {w : UnitAddCircle | h' w = h' z₁} := by
        rintro _ ⟨n, rfl⟩
        exact hmem n
      exact (hdense.closure_range ▸ closure_minimal hsub hclosed) (Set.mem_univ z₂)
    have hdist_half : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
      rw [← AddCircle.coe_zero, UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)]
      norm_num
    have htri : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) ≤
        dist (0 : UnitAddCircle) (h' 0) + dist (h' ((1 / 2 : ℝ) : UnitAddCircle))
          ((1 / 2 : ℝ) : UnitAddCircle) := by
      rw [hh'_const 0 ((1 / 2 : ℝ) : UnitAddCircle)]
      exact dist_triangle _ _ _
    have d1 : dist (0 : UnitAddCircle) (h' 0) ≤ 1 / 8 := by
      rw [dist_comm]
      exact hh'_dist 0
    have d2 : dist (h' ((1 / 2 : ℝ) : UnitAddCircle)) ((1 / 2 : ℝ) : UnitAddCircle) ≤ 1 / 8 :=
      hh'_dist _
    linarith

end CircleRotations

end Papers.arxiv_2510_22246
