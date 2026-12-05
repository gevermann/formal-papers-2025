module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayara Antunes, Bernardo Carvalho,
   Welington Cordeiro, "L-shadowing for the induced hyperspace homeomorphism", arXiv:2512.08677
   (v1), https://arxiv.org/abs/2512.08677. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08677.Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Characterization of L-Shadowing and Hyperspace Two-Sided Shadowing

This module establishes the foundational characterization theorems used in Antunes, Carvalho, and
Cordeiro, *L-shadowing for the induced hyperspace homeomorphism* (`arXiv:2512.08677v1`), proved
unconditionally under standard Lean axioms:

1. Hyperspace integer-iterate and Hausdorff-distance bridge lemmas on
   `TopologicalSpace.NonemptyCompacts` and `Homeomorph.nonemptyCompactsMap`.
2. The Artigue–Carvalho–Cordeiro–Vieitez equivalence between the L-shadowing property and the
   conjunction of two-sided shadowing and the asymptotic local-product-structure on compact metric
   spaces.
3. The Good–Fernandez equivalence between two-sided shadowing for a homeomorphism $f : X \simeq_t X$
   of a compact metric space and two-sided shadowing for its induced hyperspace homeomorphism
   $2^f : \mathcal{K}(X) \simeq_t \mathcal{K}(X)$.

## Main declarations

- `nonemptyCompactsMap_zpow_apply`, `coe_nonemptyCompactsMap_zpow`: integer-iterate
  commutation and image representation for `Homeomorph.nonemptyCompactsMap`.
- `dist_nonemptyCompacts_le_of_mem_dist`, `exists_dist_lt_of_dist_lt_nonemptyCompacts`:
  Hausdorff metric upper and lower point-to-set witness bounds on
  `TopologicalSpace.NonemptyCompacts`.
- `hasLShadowing_iff_hasTwoSidedShadowing_and_hasAsympLocalProductStructure`:
  Artigue–Carvalho–Cordeiro–Vieitez characterization of L-shadowing.
- `hasTwoSidedShadowing_nonemptyCompactsMap_iff`:
  Good–Fernandez equivalence of two-sided shadowing on the hyperspace of nonempty compact sets.

## Source correspondence

Corresponds to `PetropolisII__1_.tex` (`arXiv:2512.08677v1`):
- `\label{caracterizacaolshadowing}`:
  `hasLShadowing_iff_hasTwoSidedShadowing_and_hasAsympLocalProductStructure`.
- Section 2 citation of Good–Fernandez: `hasTwoSidedShadowing_nonemptyCompactsMap_iff`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2512_08677

open Filter Topology TopologicalSpace Dynamics

/-! ### 1. Hyperspace integer-iterate and Hausdorff metric bridge lemmas -/

section HyperspaceBridges

private lemma nonemptyCompactsMap_pow_apply {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (n : ℕ) (K : NonemptyCompacts X) :
    (f.nonemptyCompactsMap ^ n) K = (f ^ n).nonemptyCompactsMap K := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    ext x
    simp [Homeomorph.coe_nonemptyCompactsMap_apply]
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, pow_succ']
    ext x
    simp [Homeomorph.coe_nonemptyCompactsMap_apply, Set.image_image]

/-- Integer powers commute with `Homeomorph.nonemptyCompactsMap`. -/
theorem nonemptyCompactsMap_zpow_apply {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (k : ℤ)
    (K : TopologicalSpace.NonemptyCompacts X) :
    (f.nonemptyCompactsMap ^ k) K = (f ^ k).nonemptyCompactsMap K := by
  cases k with
  | ofNat n =>
    change (f.nonemptyCompactsMap ^ (n : ℤ)) K = (f ^ (n : ℤ)).nonemptyCompactsMap K
    rw [zpow_natCast, zpow_natCast]
    exact nonemptyCompactsMap_pow_apply f n K
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    have hpow : f.nonemptyCompactsMap ^ (n + 1) = (f ^ (n + 1)).nonemptyCompactsMap :=
      Homeomorph.ext fun L ↦ nonemptyCompactsMap_pow_apply f (n + 1) L
    have hinv1 : (f.nonemptyCompactsMap ^ (n + 1))⁻¹ = (f.nonemptyCompactsMap ^ (n + 1)).symm :=
      rfl
    have hinv2 : (f ^ (n + 1))⁻¹ = (f ^ (n + 1)).symm := rfl
    rw [hinv1, hinv2, hpow, ← Homeomorph.nonemptyCompactsMap_symm]

/-- Underlying set of the `k`-th integer iterate `(f.nonemptyCompactsMap ^ k) K` equals the direct
image `⇑(f ^ k) '' (K : Set X)`. -/
theorem coe_nonemptyCompactsMap_zpow {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (k : ℤ)
    (K : TopologicalSpace.NonemptyCompacts X) :
    (((f.nonemptyCompactsMap ^ k) K : TopologicalSpace.NonemptyCompacts X) : Set X) =
      ⇑(f ^ k) '' (K : Set X) := by
  rw [nonemptyCompactsMap_zpow_apply, Homeomorph.coe_nonemptyCompactsMap_apply]

/-- Upper bound on the Hausdorff distance in `TopologicalSpace.NonemptyCompacts X` from bilateral
point-to-set distance bounds. -/
theorem dist_nonemptyCompacts_le_of_mem_dist {X : Type*} [MetricSpace X]
    {A B : TopologicalSpace.NonemptyCompacts X} {r : ℝ} (hr : 0 ≤ r)
    (H1 : ∀ x ∈ (A : Set X), ∃ y ∈ (B : Set X), dist x y ≤ r)
    (H2 : ∀ y ∈ (B : Set X), ∃ x ∈ (A : Set X), dist x y ≤ r) : dist A B ≤ r := by
  rw [NonemptyCompacts.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist hr H1 fun y hy ↦ ?_
  obtain ⟨x, hx, hxy⟩ := H2 y hy
  exact ⟨x, hx, by rwa [dist_comm]⟩

/-- Point-to-set witness extracted from a strict upper bound `dist A B < r` on
`TopologicalSpace.NonemptyCompacts X`. -/
theorem exists_dist_lt_of_dist_lt_nonemptyCompacts {X : Type*} [MetricSpace X]
    {A B : TopologicalSpace.NonemptyCompacts X} {r : ℝ} {x : X} (hx : x ∈ (A : Set X))
    (hAB : dist A B < r) : ∃ y ∈ (B : Set X), dist x y < r := by
  rw [NonemptyCompacts.dist_eq] at hAB
  exact Metric.exists_dist_lt_of_hausdorffDist_lt hx hAB
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      A.isCompact.isBounded B.isCompact.isBounded)

end HyperspaceBridges

/-! ### 2. Artigue–Carvalho–Cordeiro–Vieitez characterization of L-shadowing -/

section LShadowingCharacterization

private lemma hasAsympLocalProductStructure_of_hasLShadowing {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} (hL : HasLShadowing f) : HasAsympLocalProductStructure f := by
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hshad⟩ := hL (ε / 2) (half_pos hε)
  refine ⟨min δ₀ (ε / 2), lt_min hδ₀_pos (half_pos hε), fun x y hxy ↦ ?_⟩
  let ξ : ℤ → X := fun k ↦ if 0 ≤ k then (f ^ k) x else (f ^ k) y
  have hstep_zero : ∀ k : ℤ, k ≠ -1 → dist (f (ξ k)) (ξ (k + 1)) = 0 := by
    intro k hk
    dsimp only [ξ]
    by_cases hk0 : 0 ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 ≤ k + 1) h),
        add_comm k 1, homeomorph_zpow_add_apply, zpow_one, dist_self]
    · have hk1 : ¬(0 ≤ k + 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
        add_comm k 1, homeomorph_zpow_add_apply, zpow_one, dist_self]
  have hξ_lim : Tendsto (fun k : ℤ ↦ dist (f (ξ k)) (ξ (k + 1))) cofinite (nhds 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    rw [eventually_cofinite]
    exact (Set.finite_singleton (-1)).subset fun k hk ↦ by
      by_contra hne
      exact hk (hstep_zero k hne)
  have hξ : IsTwoSidedLimitPseudoOrbit f δ₀ ξ := by
    refine ⟨hδ₀_pos, fun k ↦ ?_, hξ_lim⟩
    by_cases hk : k = -1
    · subst hk
      dsimp only [ξ]
      rw [ite_eq_right_iff.mpr (fun h : (0 : ℤ) ≤ -1 ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ -1 + 1) h)]
      simp only [neg_add_cancel, zpow_zero, Homeomorph.one_apply]
      have hf1 : f ((f ^ (-1 : ℤ)) y) = y := by
        rw [← homeomorph_symm_zpow_apply, zpow_one, f.apply_symm_apply]
      rw [hf1, dist_comm]
      exact hxy.trans (min_le_left δ₀ (ε / 2))
    · rw [hstep_zero k hk]
      exact hδ₀_pos.le
  obtain ⟨z, -, hz_le, hz_lim⟩ := hshad ξ hξ
  obtain ⟨hz_pos_lim, hz_neg_lim⟩ := tendsto_int_cofinite_iff_nat.mp hz_lim
  have hz_stable : z ∈ asympLocalStableSet f ε x := by
    refine ⟨?_, fun n ↦ ?_⟩
    · rw [mem_stableSet_iff]
      have heq : (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) z)) =
          fun n : ℕ ↦ dist ((f ^ (n : ℤ)) z) (ξ (n : ℤ)) := by
        funext n
        dsimp only [ξ]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.cast_nonneg n) h), dist_comm]
      rw [heq]
      exact hz_pos_lim
    · have hn := hz_le (n : ℤ)
      dsimp only [ξ] at hn
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.cast_nonneg n) h), dist_comm] at hn
      linarith
  have hz_unstable : z ∈ asympLocalUnstableSet f ε y := by
    refine ⟨?_, fun n ↦ ?_⟩
    · rw [mem_unstableSet_iff, ← Filter.tendsto_add_atTop_iff_nat 1]
      have heq :
          (fun n : ℕ ↦ dist ((f ^ (-((n + 1 : ℕ) : ℤ))) y) ((f ^ (-((n + 1 : ℕ) : ℤ))) z)) =
            fun n : ℕ ↦ dist ((f ^ (-((n + 1 : ℕ) : ℤ))) z) (ξ (-((n + 1 : ℕ) : ℤ))) := by
        funext n
        dsimp only [ξ]
        rw [ite_eq_right_iff.mpr (fun h : (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) ↦ by omega), dist_comm]
      rw [heq]
      exact (Filter.tendsto_add_atTop_iff_nat 1).mpr hz_neg_lim
    · cases n with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
        have hz0 := hz_le 0
        dsimp only [ξ] at hz0
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl (0 : ℤ)) h), zpow_zero,
          Homeomorph.one_apply, Homeomorph.one_apply] at hz0
        linarith [dist_triangle y x z, dist_comm x y, dist_comm z x,
          hxy.trans (min_le_right δ₀ (ε / 2))]
      | succ n =>
        have hn := hz_le (-((n + 1 : ℕ) : ℤ))
        dsimp only [ξ] at hn
        rw [ite_eq_right_iff.mpr (fun h : (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) ↦ by omega),
          dist_comm] at hn
        linarith
  exact ⟨z, hz_stable, hz_unstable⟩

private def truncatePseudoOrbit {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (N : ℕ)
    (ξ : ℤ → X) (k : ℤ) : X :=
  if k < -(N : ℤ) then (f ^ (k + (N : ℤ))) (ξ (-(N : ℤ)))
  else if k ≤ (N : ℤ) then ξ k
  else (f ^ (k - (N : ℤ))) (ξ (N : ℤ))

private lemma truncatePseudoOrbit_eq_of_abs_le {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (N : ℕ) (ξ : ℤ → X) {k : ℤ} (hk : |k| ≤ (N : ℤ)) :
    truncatePseudoOrbit f N ξ k = ξ k := by
  have hk_bounds := abs_le.mp hk
  dsimp only [truncatePseudoOrbit]
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hk_bounds.2 h)]

private lemma truncatePseudoOrbit_step_eq_zero {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X)
    (N : ℕ) (ξ : ℤ → X) {k : ℤ} (hk : k < -(N : ℤ) ∨ (N : ℤ) ≤ k) :
    dist (f (truncatePseudoOrbit f N ξ k)) (truncatePseudoOrbit f N ξ (k + 1)) = 0 := by
  dsimp only [truncatePseudoOrbit]
  rcases hk with hlt | hge
  · have hk_lt : k < -(N : ℤ) := hlt
    by_cases hk1_lt : k + 1 < -(N : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk1_lt h)]
      have hstep : f ((f ^ (k + (N : ℤ))) (ξ (-(N : ℤ)))) =
          (f ^ (k + 1 + (N : ℤ))) (ξ (-(N : ℤ))) := by
        change (f ^ (1 : ℤ)) ((f ^ (k + (N : ℤ))) (ξ (-(N : ℤ)))) =
          (f ^ (k + 1 + (N : ℤ))) (ξ (-(N : ℤ)))
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun m : ℤ ↦ (f ^ m) (ξ (-(N : ℤ)))) (by omega)
      rw [hstep, dist_self]
    · have hk1_eq : k + 1 = -(N : ℤ) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk1_lt),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : k + 1 ≤ (N : ℤ)) h),
        hk1_eq, show k + (N : ℤ) = -1 by omega]
      have hf1 : f ((f ^ (-1 : ℤ)) (ξ (-(N : ℤ)))) = ξ (-(N : ℤ)) := by
        rw [← homeomorph_symm_zpow_apply, zpow_one, f.apply_symm_apply]
      rw [hf1, dist_self]
  · have hk_nlt : ¬(k < -(N : ℤ)) := by omega
    have hk1_nlt : ¬(k + 1 < -(N : ℤ)) := by omega
    have hk1_nle : ¬(k + 1 ≤ (N : ℤ)) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_nlt),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk1_nlt),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk1_nle)]
    by_cases hk_eq : k = (N : ℤ)
    · rw [hk_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl (N : ℤ)) h),
        add_sub_cancel_left, zpow_one, dist_self]
    · rw [ite_eq_right_iff.mpr (fun h : k ≤ (N : ℤ) ↦ absurd (le_antisymm h hge) hk_eq),
        show k + 1 - (N : ℤ) = 1 + (k - (N : ℤ)) by omega,
        homeomorph_zpow_add_apply, zpow_one, dist_self]

private lemma truncatePseudoOrbit_isTwoSidedPseudoOrbit {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} {δ : ℝ} (N : ℕ) {ξ : ℤ → X} (hξ : IsTwoSidedPseudoOrbit f δ ξ) :
    IsTwoSidedPseudoOrbit f δ (truncatePseudoOrbit f N ξ) := by
  refine ⟨hξ.1, fun k ↦ ?_⟩
  by_cases hout : k < -(N : ℤ) ∨ (N : ℤ) ≤ k
  · rw [truncatePseudoOrbit_step_eq_zero f N ξ hout]
    exact hξ.1
  · push Not at hout
    rw [truncatePseudoOrbit_eq_of_abs_le f N ξ (abs_le.mpr ⟨hout.1, hout.2.le⟩),
      truncatePseudoOrbit_eq_of_abs_le f N ξ (abs_le.mpr ⟨by omega, by omega⟩)]
    exact hξ.2 k

private lemma truncatePseudoOrbit_isTwoSidedLimitPseudoOrbit {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} {δ : ℝ} (hδ : 0 < δ) (N : ℕ) {ξ : ℤ → X}
    (hξ : ∀ k : ℤ, |k| ≤ (N : ℤ) → dist (f (ξ k)) (ξ (k + 1)) ≤ δ) :
    IsTwoSidedLimitPseudoOrbit f δ (truncatePseudoOrbit f N ξ) := by
  refine ⟨hδ, fun k ↦ ?_, ?_⟩
  · by_cases hout : k < -(N : ℤ) ∨ (N : ℤ) ≤ k
    · rw [truncatePseudoOrbit_step_eq_zero f N ξ hout]
      exact hδ.le
    · push Not at hout
      have hk_abs : |k| ≤ (N : ℤ) := abs_le.mpr ⟨hout.1, hout.2.le⟩
      rw [truncatePseudoOrbit_eq_of_abs_le f N ξ hk_abs,
        truncatePseudoOrbit_eq_of_abs_le f N ξ (abs_le.mpr ⟨by omega, by omega⟩)]
      exact hξ k hk_abs
  · refine tendsto_nhds_of_eventually_eq ?_
    rw [eventually_cofinite]
    refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq] at hk
    simp only [Set.mem_Icc]
    by_contra hnot
    apply hk
    apply truncatePseudoOrbit_step_eq_zero
    omega

private lemma hasTwoSidedShadowing_of_hasLShadowing {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} (hL : HasLShadowing f) : Dynamics.HasTwoSidedShadowing f := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hshad⟩ := hL (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  have hex : ∀ N : ℕ, ∃ z : X, ∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((f ^ k) z) (ξ k) ≤ ε / 2 := by
    intro N
    have hη := truncatePseudoOrbit_isTwoSidedLimitPseudoOrbit hδ_pos N
      (fun k _ ↦ (hξ.2 k).le)
    obtain ⟨z, -, hz_le, _⟩ := hshad (truncatePseudoOrbit f N ξ) hη
    refine ⟨z, fun k hk ↦ ?_⟩
    simpa only [truncatePseudoOrbit_eq_of_abs_le f N ξ hk] using hz_le k
  choose z hz using hex
  obtain ⟨z_lim, -, φ, hφ_mono, hz_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (fun n : ℕ ↦ Set.mem_univ (z n))
  refine ⟨z_lim, hε, fun k ↦ ?_⟩
  have hle_half : dist ((f ^ k) z_lim) (ξ k) ≤ ε / 2 := by
    have hcont : Continuous (fun x : X ↦ dist ((f ^ k) x) (ξ k)) :=
      (f ^ k).continuous.dist continuous_const
    have hlim : Tendsto (fun m : ℕ ↦ dist ((f ^ k) (z (φ m))) (ξ k)) atTop
        (nhds (dist ((f ^ k) z_lim) (ξ k))) :=
      (hcont.tendsto z_lim).comp hz_tendsto
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨k.natAbs, fun m hm ↦ ?_⟩)
    apply hz (φ m)
    have hle : (k.natAbs : ℤ) ≤ (φ m : ℤ) := Nat.cast_le.mpr (hm.trans (hφ_mono.id_le m))
    have hk_abs : |k| = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
    omega
  linarith

private lemma exists_forward_tail_shadow {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (hShad : Dynamics.HasTwoSidedShadowing f) {μ : ℝ} (hμ : 0 < μ) :
    ∃ δ > 0, ∀ (x : ℤ → X) (M : ℕ),
      (∀ k : ℤ, (M : ℤ) ≤ k → dist (f (x k)) (x (k + 1)) < δ) →
      ∃ p : X, ∀ k : ℤ, (M : ℤ) ≤ k → dist ((f ^ k) p) (x k) < μ := by
  obtain ⟨δ, hδ_pos, hshad⟩ := hShad μ hμ
  refine ⟨δ, hδ_pos, fun x M hx ↦ ?_⟩
  let ξ : ℤ → X := fun k ↦ if (M : ℤ) ≤ k then x k else (f ^ (k - (M : ℤ))) (x (M : ℤ))
  have hξ : IsTwoSidedPseudoOrbit f δ ξ := by
    refine ⟨hδ_pos, fun k ↦ ?_⟩
    dsimp only [ξ]
    by_cases hk : (M : ℤ) ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (M : ℤ) ≤ k + 1) h)]
      exact hx k hk
    · by_cases hk1 : (M : ℤ) ≤ k + 1
      · obtain rfl : k = (M : ℤ) - 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
          ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h),
          show (M : ℤ) - 1 - (M : ℤ) = -1 by omega, show (M : ℤ) - 1 + 1 = (M : ℤ) by omega]
        have hf1 : f ((f ^ (-1 : ℤ)) (x (M : ℤ))) = x (M : ℤ) := by
          rw [← homeomorph_symm_zpow_apply, zpow_one, f.apply_symm_apply]
        rw [hf1, dist_self]
        exact hδ_pos
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
          show k + 1 - (M : ℤ) = 1 + (k - (M : ℤ)) by omega,
          homeomorph_zpow_add_apply, zpow_one, dist_self]
        exact hδ_pos
  obtain ⟨p, -, hp⟩ := hshad ξ hξ
  refine ⟨p, fun k hk ↦ ?_⟩
  have hpk := hp k
  dsimp only [ξ] at hpk
  rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] at hpk

private lemma exists_backward_tail_shadow {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (hShad : Dynamics.HasTwoSidedShadowing f) {μ : ℝ} (hμ : 0 < μ) :
    ∃ δ > 0, ∀ (x : ℤ → X) (M : ℕ),
      (∀ k : ℤ, k < -(M : ℤ) → dist (f (x k)) (x (k + 1)) < δ) →
      ∃ q : X, ∀ k : ℤ, k ≤ -(M : ℤ) → dist ((f ^ k) q) (x k) < μ := by
  obtain ⟨δ, hδ_pos, hshad⟩ := hShad μ hμ
  refine ⟨δ, hδ_pos, fun x M hx ↦ ?_⟩
  let ξ : ℤ → X := fun k ↦ if k ≤ -(M : ℤ) then x k else (f ^ (k + (M : ℤ))) (x (-(M : ℤ)))
  have hξ : IsTwoSidedPseudoOrbit f δ ξ := by
    refine ⟨hδ_pos, fun k ↦ ?_⟩
    dsimp only [ξ]
    by_cases hk : k ≤ -(M : ℤ)
    · by_cases hk1 : k + 1 ≤ -(M : ℤ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h)]
        exact hx k (by omega)
      · obtain rfl : k = -(M : ℤ) := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
          show -(M : ℤ) + 1 + (M : ℤ) = 1 by omega, zpow_one, dist_self]
        exact hδ_pos
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        ite_eq_right_iff.mpr (fun h : k + 1 ≤ -(M : ℤ) ↦ absurd (by omega : k ≤ -(M : ℤ)) hk)]
      have hstep : f ((f ^ (k + (M : ℤ))) (x (-(M : ℤ)))) =
          (f ^ (k + 1 + (M : ℤ))) (x (-(M : ℤ))) := by
        change (f ^ (1 : ℤ)) ((f ^ (k + (M : ℤ))) (x (-(M : ℤ)))) =
          (f ^ (k + 1 + (M : ℤ))) (x (-(M : ℤ)))
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun m : ℤ ↦ (f ^ m) (x (-(M : ℤ)))) (by omega)
      rw [hstep, dist_self]
      exact hδ_pos
  obtain ⟨q, -, hq⟩ := hshad ξ hξ
  refine ⟨q, fun k hk ↦ ?_⟩
  have hqk := hq k
  dsimp only [ξ] at hqk
  rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] at hqk

private lemma exists_two_sided_glue {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (hALPS : HasAsympLocalProductStructure f) {η : ℝ} (hη : 0 < η) :
    ∃ γ > 0, ∃ β > 0, γ ≤ η ∧ β ≤ η ∧ ∀ (N : ℕ) (p w q : X),
      dist ((f ^ (N : ℤ)) p) ((f ^ (N : ℤ)) w) ≤ γ →
      dist ((f ^ (-(N : ℤ))) w) ((f ^ (-(N : ℤ))) q) ≤ β / 2 →
      ∃ w' : X,
        (∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((f ^ k) w') ((f ^ k) w) ≤ η) ∧
        (∀ k : ℤ, (N : ℤ) ≤ k → dist ((f ^ k) w') ((f ^ k) p) ≤ η) ∧
        (∀ k : ℤ, k ≤ -(N : ℤ) → dist ((f ^ k) w') ((f ^ k) q) ≤ η / 2) ∧
        Tendsto (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) w') ((f ^ (n : ℤ)) p)) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ dist ((f ^ (-(n : ℤ))) w') ((f ^ (-(n : ℤ))) q)) atTop (nhds 0) := by
  obtain ⟨β₀, hβ₀_pos, hβ₀⟩ := hALPS (η / 2) (half_pos hη)
  let β : ℝ := min β₀ η
  have hβ_pos : 0 < β := lt_min hβ₀_pos hη
  let s : ℝ := min (η / 2) (β / 2)
  have hs_pos : 0 < s := lt_min (half_pos hη) (half_pos hβ_pos)
  obtain ⟨α₀, hα₀_pos, hα₀⟩ := hALPS s hs_pos
  let γ : ℝ := min α₀ (min (β / 2) η)
  have hγ_pos : 0 < γ := lt_min hα₀_pos (lt_min (half_pos hβ_pos) hη)
  refine ⟨γ, hγ_pos, β, hβ_pos, (min_le_right _ _).trans (min_le_right _ _), min_le_right _ _, ?_⟩
  intro N p w q hpw hwq
  obtain ⟨u, hus, huw⟩ := hα₀ ((f ^ (N : ℤ)) p) ((f ^ (N : ℤ)) w) (hpw.trans (min_le_left _ _))
  let u₀ : X := (f ^ (-(N : ℤ))) u
  have hu₀_pos : ∀ k : ℤ, (N : ℤ) ≤ k → dist ((f ^ k) u₀) ((f ^ k) p) ≤ η / 2 := by
    intro k hk
    let j : ℕ := (k - (N : ℤ)).toNat
    have hkj : k = (j : ℤ) + (N : ℤ) := by omega
    have hu₀k : (f ^ k) u₀ = (f ^ (j : ℤ)) u := by
      dsimp only [u₀]
      rw [← homeomorph_zpow_add_apply]
      exact congrArg (fun m : ℤ ↦ (f ^ m) u) (by omega)
    have hpk : (f ^ k) p = (f ^ (j : ℤ)) ((f ^ (N : ℤ)) p) := by
      rw [hkj, homeomorph_zpow_add_apply]
    rw [hu₀k, hpk, dist_comm]
    exact (hus.2 j).trans (min_le_left _ _)
  have hu₀_pos_lim :
      Tendsto (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) u₀) ((f ^ (n : ℤ)) p)) atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N]
    have heq :
        (fun n : ℕ ↦ dist ((f ^ (((n + N : ℕ) : ℤ))) u₀) ((f ^ (((n + N : ℕ) : ℤ))) p)) =
          fun n : ℕ ↦ dist ((f ^ (n : ℤ)) ((f ^ (N : ℤ)) p)) ((f ^ (n : ℤ)) u) := by
      funext n
      dsimp only [u₀]
      have h1 : (f ^ (((n + N : ℕ) : ℤ))) ((f ^ (-(N : ℤ))) u) = (f ^ (n : ℤ)) u := by
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun m : ℤ ↦ (f ^ m) u) (by push_cast; omega)
      have h2 : (f ^ (((n + N : ℕ) : ℤ))) p = (f ^ (n : ℤ)) ((f ^ (N : ℤ)) p) := by
        rw [Nat.cast_add, homeomorph_zpow_add_apply]
      rw [h1, h2, dist_comm]
    rw [heq]
    exact hus.1
  have hu₀_neg : ∀ k : ℤ, k ≤ (N : ℤ) → dist ((f ^ k) u₀) ((f ^ k) w) ≤ s := by
    intro k hk
    let j : ℕ := ((N : ℤ) - k).toNat
    have hkj : k = -(j : ℤ) + (N : ℤ) := by omega
    have hu₀k : (f ^ k) u₀ = (f ^ (-(j : ℤ))) u := by
      dsimp only [u₀]
      rw [← homeomorph_zpow_add_apply]
      exact congrArg (fun m : ℤ ↦ (f ^ m) u) (by omega)
    have hwk : (f ^ k) w = (f ^ (-(j : ℤ))) ((f ^ (N : ℤ)) w) := by
      rw [hkj, homeomorph_zpow_add_apply]
    rw [hu₀k, hwk, dist_comm]
    exact huw.2 j
  have hu₀_at_negN : dist ((f ^ (-(N : ℤ))) u₀) ((f ^ (-(N : ℤ))) q) ≤ β₀ := by
    have h1 : dist ((f ^ (-(N : ℤ))) u₀) ((f ^ (-(N : ℤ))) w) ≤ β / 2 :=
      (hu₀_neg (-(N : ℤ)) (by omega)).trans (min_le_right _ _)
    have htri := dist_triangle ((f ^ (-(N : ℤ))) u₀) ((f ^ (-(N : ℤ))) w) ((f ^ (-(N : ℤ))) q)
    have hβ_le : β ≤ β₀ := min_le_left _ _
    linarith
  obtain ⟨v, hvs, hvu⟩ := hβ₀ ((f ^ (-(N : ℤ))) u₀) ((f ^ (-(N : ℤ))) q) hu₀_at_negN
  let w' : X := (f ^ (N : ℤ)) v
  have hw'_pos : ∀ k : ℤ, -(N : ℤ) ≤ k → dist ((f ^ k) w') ((f ^ k) u₀) ≤ η / 2 := by
    intro k hk
    let j : ℕ := (k + (N : ℤ)).toNat
    have hkj : k = (j : ℤ) + -(N : ℤ) := by omega
    have hw'k : (f ^ k) w' = (f ^ (j : ℤ)) v := by
      dsimp only [w']
      rw [← homeomorph_zpow_add_apply]
      exact congrArg (fun m : ℤ ↦ (f ^ m) v) (by omega)
    have hu₀k : (f ^ k) u₀ = (f ^ (j : ℤ)) ((f ^ (-(N : ℤ))) u₀) := by
      rw [hkj, homeomorph_zpow_add_apply]
    rw [hw'k, hu₀k, dist_comm]
    exact hvs.2 j
  have hw'_neg_bound : ∀ k : ℤ, k ≤ -(N : ℤ) → dist ((f ^ k) w') ((f ^ k) q) ≤ η / 2 := by
    intro k hk
    let j : ℕ := (-(N : ℤ) - k).toNat
    have hkj : k = -(j : ℤ) + -(N : ℤ) := by omega
    have hw'k : (f ^ k) w' = (f ^ (-(j : ℤ))) v := by
      dsimp only [w']
      rw [← homeomorph_zpow_add_apply]
      exact congrArg (fun m : ℤ ↦ (f ^ m) v) (by omega)
    have hqk : (f ^ k) q = (f ^ (-(j : ℤ))) ((f ^ (-(N : ℤ))) q) := by
      rw [hkj, homeomorph_zpow_add_apply]
    rw [hw'k, hqk, dist_comm]
    exact hvu.2 j
  have hw'_pos_lim :
      Tendsto (fun n : ℕ ↦ dist ((f ^ (n : ℤ)) w') ((f ^ (n : ℤ)) u₀)) atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N]
    have heq :
        (fun n : ℕ ↦ dist ((f ^ (((n + N : ℕ) : ℤ))) w') ((f ^ (((n + N : ℕ) : ℤ))) u₀)) =
          fun n : ℕ ↦ dist ((f ^ (((n + 2 * N : ℕ) : ℤ))) ((f ^ (-(N : ℤ))) u₀))
            ((f ^ (((n + 2 * N : ℕ) : ℤ))) v) := by
      funext n
      dsimp only [w']
      have h1 : (f ^ (((n + N : ℕ) : ℤ))) ((f ^ (N : ℤ)) v) =
          (f ^ (((n + 2 * N : ℕ) : ℤ))) v := by
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun m : ℤ ↦ (f ^ m) v) (by push_cast; ring)
      have h2 : (f ^ (((n + N : ℕ) : ℤ))) u₀ =
          (f ^ (((n + 2 * N : ℕ) : ℤ))) ((f ^ (-(N : ℤ))) u₀) := by
        conv_rhs => rw [← homeomorph_zpow_add_apply]
        have hexp : (((n + N : ℕ) : ℤ)) = (((n + 2 * N : ℕ) : ℤ)) + -(N : ℤ) := by
          push_cast; ring
        rw [hexp]
      rw [h1, h2, dist_comm]
    rw [heq]
    exact (Filter.tendsto_add_atTop_iff_nat (2 * N)).mpr hvs.1
  have hw'_neg_lim :
      Tendsto (fun n : ℕ ↦ dist ((f ^ (-(n : ℤ))) w') ((f ^ (-(n : ℤ))) q)) atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N]
    have heq :
        (fun n : ℕ ↦ dist ((f ^ (-((n + N : ℕ) : ℤ))) w') ((f ^ (-((n + N : ℕ) : ℤ))) q)) =
          fun n : ℕ ↦ dist ((f ^ (-(n : ℤ))) ((f ^ (-(N : ℤ))) q)) ((f ^ (-(n : ℤ))) v) := by
      funext n
      dsimp only [w']
      have h1 : (f ^ (-((n + N : ℕ) : ℤ))) ((f ^ (N : ℤ)) v) = (f ^ (-(n : ℤ))) v := by
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun m : ℤ ↦ (f ^ m) v) (by simp only [Nat.cast_add]; omega)
      have h2 : (f ^ (-((n + N : ℕ) : ℤ))) q = (f ^ (-(n : ℤ))) ((f ^ (-(N : ℤ))) q) := by
        rw [← homeomorph_zpow_add_apply]
        exact congrArg (fun m : ℤ ↦ (f ^ m) q) (by simp only [Nat.cast_add]; omega)
      rw [h1, h2, dist_comm]
    rw [heq]
    exact hvu.1
  refine ⟨w', fun k hk ↦ ?_, fun k hk ↦ ?_, hw'_neg_bound, ?_, hw'_neg_lim⟩
  · have hkb := abs_le.mp hk
    have h1 := hw'_pos k hkb.1
    have h2 := (hu₀_neg k hkb.2).trans (min_le_left _ _)
    linarith [dist_triangle ((f ^ k) w') ((f ^ k) u₀) ((f ^ k) w)]
  · have h1 := hw'_pos k (by omega)
    have h2 := hu₀_pos k hk
    linarith [dist_triangle ((f ^ k) w') ((f ^ k) u₀) ((f ^ k) p)]
  · refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_triangle ((f ^ (n : ℤ)) w') ((f ^ (n : ℤ)) u₀) ((f ^ (n : ℤ)) p)) ?_
    simpa only [add_zero] using hw'_pos_lim.add hu₀_pos_lim

private lemma exists_nat_abs_ge_of_tendsto_cofinite {g : ℤ → ℝ}
    (hg : Tendsto g cofinite (nhds 0)) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ k : ℤ, (K : ℤ) ≤ |k| → g k < r := by
  have hev : ∀ᶠ k : ℤ in cofinite, g k < r :=
    (Metric.tendsto_nhds.mp hg r hr).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero] at hk
      exact (le_abs_self (g k)).trans_lt hk
  rw [eventually_cofinite] at hev
  obtain ⟨K, hK⟩ := (hev.image Int.natAbs).bddAbove
  refine ⟨K + 1, fun k hk ↦ ?_⟩
  by_contra hnot
  have hle := hK ⟨k, hnot, rfl⟩
  have hk_abs : |k| = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
  omega

private lemma hasLShadowing_of_hasTwoSidedShadowing_and_hasAsympLocalProductStructure
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hShad : Dynamics.HasTwoSidedShadowing f) (hALPS : HasAsympLocalProductStructure f) :
    HasLShadowing f := by
  intro ε hε
  let η : ℕ → ℝ := fun m ↦ ε / (8 * (2 : ℝ) ^ m)
  have hη_pos : ∀ m : ℕ, 0 < η m := fun m ↦ by dsimp only [η]; positivity
  choose γ hγ_pos β hβ_pos _ hβ_le hglue using
    fun m : ℕ ↦ exists_two_sided_glue hALPS (hη_pos m)
  let μ : ℕ → ℝ := fun m ↦ min (γ m / 2) (β m / 4)
  have hμ_pos : ∀ m : ℕ, 0 < μ m := fun m ↦
    lt_min (half_pos (hγ_pos m)) (div_pos (hβ_pos m) (by norm_num))
  have hμ_le_η : ∀ m : ℕ, μ m ≤ η m / 4 := fun m ↦
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (hβ_le m) (by norm_num))
  let μ' : ℕ → ℝ := fun m ↦ min (μ m) (μ (m + 1) / 2)
  have hμ'_pos : ∀ m : ℕ, 0 < μ' m := fun m ↦ lt_min (hμ_pos m) (half_pos (hμ_pos (m + 1)))
  choose δ_fwd hδ_fwd_pos hfwd using fun m : ℕ ↦ exists_forward_tail_shadow hShad (hμ'_pos m)
  choose δ_bwd hδ_bwd_pos hbwd using fun m : ℕ ↦ exists_backward_tail_shadow hShad (hμ'_pos m)
  let δ' : ℕ → ℝ := fun m ↦ min (δ_fwd m) (δ_bwd m)
  have hδ'_pos : ∀ m : ℕ, 0 < δ' m := fun m ↦ lt_min (hδ_fwd_pos m) (hδ_bwd_pos m)
  obtain ⟨δ_glob, hδ_glob_pos, hglob⟩ := hShad (μ 0) (hμ_pos 0)
  let δ : ℝ := min (δ' 0 / 2) (δ_glob / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos (hδ'_pos 0)) (half_pos hδ_glob_pos)
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hx_glob : IsTwoSidedPseudoOrbit f δ_glob x := ⟨hδ_glob_pos, fun k ↦
    (hx.2.1 k).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_glob_pos))⟩
  obtain ⟨w₀, -, hw₀⟩ := hglob x hx_glob
  obtain ⟨M₀, hM₀⟩ := exists_nat_abs_ge_of_tendsto_cofinite hx.2.2 (hδ'_pos 0)
  let P : ℕ → ℕ × X → Prop := fun m st ↦
    m ≤ st.1 ∧
    (∀ k : ℤ, (st.1 : ℤ) ≤ |k| → dist (f (x k)) (x (k + 1)) < δ' m) ∧
    (∀ k : ℤ, (st.1 : ℤ) ≤ |k| → dist ((f ^ k) st.2) (x k) ≤ μ m)
  have hP0 : P 0 (M₀, w₀) :=
    ⟨Nat.zero_le M₀, hM₀, fun k _ ↦ (hw₀ k).le⟩
  have hstep : ∀ (m : ℕ) (st : ℕ × X), P m st →
      ∃ st' : ℕ × X, P (m + 1) st' ∧ st.1 ≤ st'.1 ∧
        (∀ k : ℤ, |k| ≤ (st.1 : ℤ) → dist ((f ^ k) st'.2) ((f ^ k) st.2) ≤ η m) ∧
        (∀ k : ℤ, (st.1 : ℤ) ≤ |k| → dist ((f ^ k) st'.2) (x k) ≤ 2 * η m) := by
    intro m ⟨M, w⟩ ⟨hmM, hM_jump, hM_dist⟩
    obtain ⟨p, hp⟩ := hfwd m x M fun k hk ↦
      (hM_jump k (le_abs.mpr (Or.inl hk))).trans_le (min_le_left _ _)
    obtain ⟨q, hq⟩ := hbwd m x M fun k hk ↦
      (hM_jump k (le_abs.mpr (Or.inr (by omega)))).trans_le (min_le_right _ _)
    have hpw : dist ((f ^ (M : ℤ)) p) ((f ^ (M : ℤ)) w) ≤ γ m := by
      have h1 : dist ((f ^ (M : ℤ)) p) (x (M : ℤ)) ≤ μ m :=
        (hp (M : ℤ) le_rfl).le.trans (min_le_left _ _)
      have h2 : dist ((f ^ (M : ℤ)) w) (x (M : ℤ)) ≤ μ m :=
        hM_dist (M : ℤ) (le_abs.mpr (Or.inl le_rfl))
      have htri := dist_triangle ((f ^ (M : ℤ)) p) (x (M : ℤ)) ((f ^ (M : ℤ)) w)
      have hμ_le : μ m ≤ γ m / 2 := min_le_left _ _
      linarith [dist_comm ((f ^ (M : ℤ)) w) (x (M : ℤ))]
    have hwq : dist ((f ^ (-(M : ℤ))) w) ((f ^ (-(M : ℤ))) q) ≤ β m / 2 := by
      have hnegM_abs : (M : ℤ) ≤ |(-(M : ℤ))| := by
        rw [abs_neg]
        exact le_abs_self (M : ℤ)
      have h1 : dist ((f ^ (-(M : ℤ))) w) (x (-(M : ℤ))) ≤ μ m := hM_dist (-(M : ℤ)) hnegM_abs
      have h2 : dist ((f ^ (-(M : ℤ))) q) (x (-(M : ℤ))) ≤ μ m :=
        (hq (-(M : ℤ)) le_rfl).le.trans (min_le_left _ _)
      have htri := dist_triangle ((f ^ (-(M : ℤ))) w) (x (-(M : ℤ))) ((f ^ (-(M : ℤ))) q)
      have hμ_le : μ m ≤ β m / 4 := min_le_right _ _
      linarith [dist_comm ((f ^ (-(M : ℤ))) q) (x (-(M : ℤ)))]
    obtain ⟨w', hw'_mid, hw'_pos_bound, hw'_neg_bound, hw'_pos_lim, hw'_neg_lim⟩ :=
      hglue m M p w q hpw hwq
    have hμ_next_half : 0 < μ (m + 1) / 2 := half_pos (hμ_pos (m + 1))
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hw'_pos_lim _ hμ_next_half)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hw'_neg_lim _ hμ_next_half)
    obtain ⟨K₃, hK₃⟩ := exists_nat_abs_ge_of_tendsto_cofinite hx.2.2 (hδ'_pos (m + 1))
    let M' : ℕ := max (M + 1) (max K₁ (max K₂ K₃))
    have hM'_ge : M + 1 ≤ M' := le_max_left _ _
    have hK₁_le : K₁ ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
    have hK₂_le : K₂ ≤ M' := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hK₃_le : K₃ ≤ M' := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hw'_next_outer : ∀ k : ℤ, (M' : ℤ) ≤ |k| → dist ((f ^ k) w') (x k) ≤ μ (m + 1) := by
      intro k hk
      have hk_abs : |k| = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
      rcases le_or_gt 0 k with hk0 | hk0
      · have hn_ge_K₁ : K₁ ≤ k.natAbs := hK₁_le.trans (Nat.cast_le.mp (hk_abs ▸ hk))
        have hn_ge_M : (M : ℤ) ≤ k := by omega
        have h1 : dist ((f ^ k) w') ((f ^ k) p) < μ (m + 1) / 2 := by
          have hkn : (k.natAbs : ℤ) = k := Int.ofNat_natAbs_of_nonneg hk0
          rw [← hkn]
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
            hK₁ k.natAbs hn_ge_K₁
        have h2 : dist ((f ^ k) p) (x k) < μ (m + 1) / 2 :=
          (hp k hn_ge_M).trans_le (min_le_right _ _)
        linarith [dist_triangle ((f ^ k) w') ((f ^ k) p) (x k)]
      · have hn_ge_K₂ : K₂ ≤ k.natAbs := hK₂_le.trans (Nat.cast_le.mp (hk_abs ▸ hk))
        have hn_le_negM : k ≤ -(M : ℤ) := by omega
        have h1 : dist ((f ^ k) w') ((f ^ k) q) < μ (m + 1) / 2 := by
          have hkn : -(k.natAbs : ℤ) = k := by omega
          rw [← hkn]
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
            hK₂ k.natAbs hn_ge_K₂
        have h2 : dist ((f ^ k) q) (x k) < μ (m + 1) / 2 :=
          (hq k hn_le_negM).trans_le (min_le_right _ _)
        linarith [dist_triangle ((f ^ k) w') ((f ^ k) q) (x k)]
    have hw'_tail_outer : ∀ k : ℤ, (M : ℤ) ≤ |k| → dist ((f ^ k) w') (x k) ≤ 2 * η m := by
      intro k hk
      have hk_abs : |k| = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
      rcases le_or_gt 0 k with hk0 | hk0
      · have hn_ge_M : (M : ℤ) ≤ k := by omega
        have h1 : dist ((f ^ k) w') ((f ^ k) p) ≤ η m := hw'_pos_bound k hn_ge_M
        have h2 : dist ((f ^ k) p) (x k) ≤ η m / 4 :=
          (hp k hn_ge_M).le.trans ((min_le_left _ _).trans (hμ_le_η m))
        linarith [dist_triangle ((f ^ k) w') ((f ^ k) p) (x k), hη_pos m]
      · have hn_le_negM : k ≤ -(M : ℤ) := by omega
        have h1 : dist ((f ^ k) w') ((f ^ k) q) ≤ η m / 2 := hw'_neg_bound k hn_le_negM
        have h2 : dist ((f ^ k) q) (x k) ≤ η m / 4 :=
          (hq k hn_le_negM).le.trans ((min_le_left _ _).trans (hμ_le_η m))
        linarith [dist_triangle ((f ^ k) w') ((f ^ k) q) (x k), hη_pos m]
    refine ⟨(M', w'), ⟨by omega, fun k hk ↦ hK₃ k (le_trans (Nat.cast_le.mpr hK₃_le) hk),
      hw'_next_outer⟩, by omega, hw'_mid, hw'_tail_outer⟩
  choose next hnext_P hnext_M hnext_dist hnext_outer using
    fun m (st : {st : ℕ × X // P m st}) ↦ hstep m st.1 st.2
  let seq : ∀ m : ℕ, {st : ℕ × X // P m st} :=
    Nat.rec ⟨(M₀, w₀), hP0⟩ fun m st ↦ ⟨next m st, hnext_P m st⟩
  let M : ℕ → ℕ := fun m ↦ (seq m).1.1
  let w : ℕ → X := fun m ↦ (seq m).1.2
  have hM_ge : ∀ m : ℕ, m ≤ M m := fun m ↦ (seq m).2.1
  have hM_mono : Monotone M := monotone_nat_of_le_succ fun m ↦ hnext_M m (seq m)
  have hw_step : ∀ m : ℕ, ∀ k : ℤ, |k| ≤ (M m : ℤ) →
      dist ((f ^ k) (w (m + 1))) ((f ^ k) (w m)) ≤ η m :=
    fun m ↦ hnext_dist m (seq m)
  have hw_outer : ∀ m : ℕ, ∀ k : ℤ, (M m : ℤ) ≤ |k| →
      dist ((f ^ k) (w (m + 1))) (x k) ≤ 2 * η m :=
    fun m ↦ hnext_outer m (seq m)
  have hη_sum : ∀ (m d : ℕ), (∑ i ∈ Finset.range d, η (m + i)) ≤ ε / (4 * (2 : ℝ) ^ m) := by
    intro m d
    have hexact : ∀ r : ℕ, (∑ i ∈ Finset.range r, η (m + i)) + ε / (4 * (2 : ℝ) ^ (m + r)) =
        ε / (4 * (2 : ℝ) ^ m) := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, add_assoc]
        have hstep_alg : η (m + r) + ε / (4 * (2 : ℝ) ^ (m + (r + 1))) =
            ε / (4 * (2 : ℝ) ^ (m + r)) := by
          dsimp only [η]
          rw [show m + (r + 1) = (m + r) + 1 by omega, pow_succ]
          ring
        rw [hstep_alg, ihr]
    have hrem : 0 ≤ ε / (4 * (2 : ℝ) ^ (m + d)) := by positivity
    linarith [hexact d]
  have hw_tele : ∀ (m j : ℕ), m ≤ j → ∀ k : ℤ, |k| ≤ (M m : ℤ) →
      dist ((f ^ k) (w j)) ((f ^ k) (w m)) ≤ ε / (4 * (2 : ℝ) ^ m) := by
    intro m j hmj k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
    have hsum_le : dist ((f ^ k) (w (m + d))) ((f ^ k) (w m)) ≤
        ∑ i ∈ Finset.range d, η (m + i) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        have hle_M : (M m : ℤ) ≤ (M (m + d) : ℤ) :=
          Nat.cast_le.mpr (hM_mono (Nat.le_add_right m d))
        have hstep_d : dist ((f ^ k) (w (m + d + 1))) ((f ^ k) (w (m + d))) ≤ η (m + d) :=
          hw_step (m + d) k (hk.trans hle_M)
        have htri := dist_triangle ((f ^ k) (w (m + d + 1))) ((f ^ k) (w (m + d))) ((f ^ k) (w m))
        linarith [ih (Nat.le_add_right m d)]
    exact hsum_le.trans (hη_sum m d)
  obtain ⟨z_lim, -, φ, hφ_mono, hw_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (fun n : ℕ ↦ Set.mem_univ (w n))
  have hz_tele : ∀ (m : ℕ) (k : ℤ), |k| ≤ (M m : ℤ) →
      dist ((f ^ k) z_lim) ((f ^ k) (w m)) ≤ ε / (4 * (2 : ℝ) ^ m) := by
    intro m k hk
    have hcont : Continuous (fun y : X ↦ dist ((f ^ k) y) ((f ^ k) (w m))) :=
      (f ^ k).continuous.dist continuous_const
    have hlim : Tendsto (fun l : ℕ ↦ dist ((f ^ k) (w (φ l))) ((f ^ k) (w m))) atTop
        (nhds (dist ((f ^ k) z_lim) ((f ^ k) (w m)))) :=
      (hcont.tendsto z_lim).comp hw_tendsto
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨m, fun l hl ↦ ?_⟩)
    exact hw_tele m (φ l) (hl.trans (hφ_mono.id_le l)) k hk
  have hex_bracket : ∀ (m₀ : ℕ) (k : ℤ), (M m₀ : ℤ) ≤ |k| →
      ∃ m : ℕ, m₀ ≤ m ∧ (M m : ℤ) ≤ |k| ∧ |k| ≤ (M (m + 1) : ℤ) := by
    intro m₀ k hk_ge
    have hk_abs : |k| = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
    have hex_gt : ∃ d : ℕ, |k| < (M (m₀ + d + 1) : ℤ) := by
      refine ⟨k.natAbs, ?_⟩
      have hge : (m₀ + k.natAbs + 1 : ℤ) ≤ (M (m₀ + k.natAbs + 1) : ℤ) :=
        Nat.cast_le.mpr (hM_ge (m₀ + k.natAbs + 1))
      omega
    refine ⟨m₀ + Nat.find hex_gt, Nat.le_add_right m₀ _, ?_, (Nat.find_spec hex_gt).le⟩
    cases h : Nat.find hex_gt with
    | zero => simpa only [add_zero] using hk_ge
    | succ d =>
      have hlt_find : d < Nat.find hex_gt := by omega
      have hnot : ¬(|k| < (M (m₀ + d + 1) : ℤ)) := Nat.find_min hex_gt hlt_find
      have hle_M : (M (m₀ + d + 1) : ℤ) ≤ |k| := le_of_not_gt hnot
      have heq_idx : m₀ + d + 1 = m₀ + (d + 1) := Nat.add_assoc m₀ d 1
      rwa [heq_idx] at hle_M
  have htail_bound : ∀ (m : ℕ) (k : ℤ), (M m : ℤ) ≤ |k| → |k| ≤ (M (m + 1) : ℤ) →
      dist ((f ^ k) z_lim) (x k) ≤ ε / (2 : ℝ) ^ m := by
    intro m k hlo hhi
    have h1 : dist ((f ^ k) z_lim) ((f ^ k) (w (m + 1))) ≤ ε / (8 * (2 : ℝ) ^ m) := by
      have h := hz_tele (m + 1) k hhi
      have heq : ε / (4 * (2 : ℝ) ^ (m + 1)) = ε / (8 * (2 : ℝ) ^ m) := by rw [pow_succ]; ring
      rwa [heq] at h
    have h2 : dist ((f ^ k) (w (m + 1))) (x k) ≤ ε / (4 * (2 : ℝ) ^ m) := by
      have h := hw_outer m k hlo
      have heq : 2 * η m = ε / (4 * (2 : ℝ) ^ m) := by dsimp only [η]; ring
      rwa [heq] at h
    calc dist ((f ^ k) z_lim) (x k)
        ≤ dist ((f ^ k) z_lim) ((f ^ k) (w (m + 1))) + dist ((f ^ k) (w (m + 1))) (x k) :=
          dist_triangle _ _ _
      _ ≤ ε / (8 * (2 : ℝ) ^ m) + ε / (4 * (2 : ℝ) ^ m) := add_le_add h1 h2
      _ ≤ ε / (2 : ℝ) ^ m := by
          have hpos : 0 ≤ ε / (2 : ℝ) ^ m := by positivity
          have hrew : ε / (8 * (2 : ℝ) ^ m) + ε / (4 * (2 : ℝ) ^ m) =
              (3 / 8) * (ε / (2 : ℝ) ^ m) := by ring
          rw [hrew]
          linarith
  refine ⟨z_lim, hε, fun k ↦ ?_, ?_⟩
  · by_cases hk0 : |k| ≤ (M 0 : ℤ)
    · have h1 : dist ((f ^ k) z_lim) ((f ^ k) (w 0)) ≤ ε / 4 := by
        simpa only [pow_zero, mul_one] using hz_tele 0 k hk0
      have h2 : dist ((f ^ k) (w 0)) (x k) ≤ ε / 32 := by
        have h : dist ((f ^ k) (w 0)) (x k) ≤ μ 0 := (hw₀ k).le
        have hμ : μ 0 ≤ ε / (8 * (2 : ℝ) ^ 0) / 4 := hμ_le_η 0
        norm_num at hμ
        linarith
      have htri := dist_triangle ((f ^ k) z_lim) ((f ^ k) (w 0)) (x k)
      linarith
    · obtain ⟨m, -, hlo, hhi⟩ := hex_bracket 0 k (le_of_not_ge hk0)
      have hb := htail_bound m k hlo hhi
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hle_eps : ε / (2 : ℝ) ^ m ≤ ε := div_le_self hε.le hpow
      linarith
  · rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨m₀, hm₀⟩ :=
      exists_pow_lt_of_lt_one (div_pos hr hε) (by norm_num : (1 / (2 : ℝ)) < 1)
    rw [eventually_cofinite]
    refine (Set.finite_Icc (-(M m₀ : ℤ)) (M m₀ : ℤ)).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg, not_lt] at hk
    simp only [Set.mem_Icc]
    by_contra hnot
    have hk_ge : (M m₀ : ℤ) ≤ |k| := by
      have hnot_abs : ¬(|k| ≤ (M m₀ : ℤ)) := fun h ↦ hnot (abs_le.mp h)
      exact le_of_not_ge hnot_abs
    obtain ⟨m, hm_ge, hlo, hhi⟩ := hex_bracket m₀ k hk_ge
    have hb := htail_bound m k hlo hhi
    have hpow_mono : (2 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge
    have hq : ε / (2 : ℝ) ^ m ≤ ε / (2 : ℝ) ^ m₀ :=
      div_le_div_of_nonneg_left hε.le (by positivity) hpow_mono
    have hlt_r : ε / (2 : ℝ) ^ m₀ < r := by
      rw [one_div_pow] at hm₀
      calc ε / (2 : ℝ) ^ m₀ = ε * (1 / (2 : ℝ) ^ m₀) := by ring
        _ < ε * (r / ε) := mul_lt_mul_of_pos_left hm₀ hε
        _ = r := mul_div_cancel₀ r hε.ne'
    linarith

/-- Characterization of the L-shadowing property on compact metric spaces (Artigue, Carvalho,
Cordeiro, and Vieitez): a homeomorphism $f : X \simeq_t X$ has the L-shadowing property if and only
if it has the two-sided shadowing property and satisfies the asymptotic local-product-structure. -/
theorem hasLShadowing_iff_hasTwoSidedShadowing_and_hasAsympLocalProductStructure
    {X : Type*} [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X) :
    HasLShadowing f ↔ Dynamics.HasTwoSidedShadowing f ∧ HasAsympLocalProductStructure f :=
  ⟨fun hL ↦ ⟨hasTwoSidedShadowing_of_hasLShadowing hL,
      hasAsympLocalProductStructure_of_hasLShadowing hL⟩,
   fun ⟨hShad, hALPS⟩ ↦
      hasLShadowing_of_hasTwoSidedShadowing_and_hasAsympLocalProductStructure hShad hALPS⟩

end LShadowingCharacterization

/-! ### 3. Good–Fernandez hyperspace shadowing equivalence -/

section HyperspaceShadowing

private lemma hasTwoSidedShadowing_of_nonemptyCompactsMap {X : Type*} [MetricSpace X]
    {f : X ≃ₜ X} (h2f : Dynamics.HasTwoSidedShadowing f.nonemptyCompactsMap) :
    Dynamics.HasTwoSidedShadowing f := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hshad⟩ := h2f ε hε
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  let Ξ : ℤ → NonemptyCompacts X := fun k ↦ {ξ k}
  have hΞ : IsTwoSidedPseudoOrbit f.nonemptyCompactsMap δ Ξ := by
    refine ⟨hδ_pos, fun k ↦ ?_⟩
    dsimp only [Ξ]
    rw [Homeomorph.nonemptyCompactsMap_singleton, NonemptyCompacts.dist_eq,
      NonemptyCompacts.coe_singleton, NonemptyCompacts.coe_singleton,
      Metric.hausdorffDist_singleton]
    exact hξ.2 k
  obtain ⟨A, -, hA⟩ := hshad Ξ hΞ
  obtain ⟨z, hzA⟩ := A.nonempty
  refine ⟨z, hε, fun k ↦ ?_⟩
  have hzk_mem : (f ^ k) z ∈ (((f.nonemptyCompactsMap ^ k) A : NonemptyCompacts X) : Set X) := by
    rw [coe_nonemptyCompactsMap_zpow]
    exact Set.mem_image_of_mem _ hzA
  obtain ⟨y, hy, hdist⟩ := exists_dist_lt_of_dist_lt_nonemptyCompacts hzk_mem (hA k)
  have hy_eq : y = ξ k := by simpa [Ξ] using hy
  rwa [hy_eq] at hdist

private lemma exists_window_chain_shadow {X : Type*} [MetricSpace X] {f : X ≃ₜ X}
    {ε δ : ℝ} (hshad : ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
      ∃ z : X, TwoSidedShadows f (ε / 2) z ξ)
    {Ξ : ℤ → NonemptyCompacts X} (hΞ : IsTwoSidedPseudoOrbit f.nonemptyCompactsMap δ Ξ)
    (N : ℕ) (k₀ : ℤ) (hk₀ : |k₀| ≤ (N : ℤ)) (y₀ : X) (hy₀ : y₀ ∈ (Ξ k₀ : Set X)) :
    ∃ z : X,
      (∀ k : ℤ, |k| ≤ (N : ℤ) → ∃ x ∈ (Ξ k : Set X), dist ((f ^ k) z) x < ε / 2) ∧
      dist ((f ^ k₀) z) y₀ < ε / 2 := by
  let idx : ℕ → ℤ := fun i ↦ -(N : ℤ) + (i : ℤ)
  let i₀ : ℕ := (k₀ + (N : ℤ)).toNat
  have hi₀_le : i₀ ≤ 2 * N := by
    have hk₀b := abs_le.mp hk₀
    omega
  have hidx_i₀ : idx i₀ = k₀ := by
    have hk₀b := abs_le.mp hk₀
    dsimp only [idx, i₀]
    omega
  have hhy₀_i₀ : y₀ ∈ (Ξ (idx i₀) : Set X) := hidx_i₀ ▸ hy₀
  have hfwd_step : ∀ (d : ℕ) (p : {x : X // x ∈ (Ξ (idx (i₀ + d)) : Set X)}),
      ∃ q : {x : X // x ∈ (Ξ (idx (i₀ + (d + 1))) : Set X)}, dist (f p.1) q.1 < δ := by
    intro d ⟨x, hx⟩
    have hfx : f x ∈ (f.nonemptyCompactsMap (Ξ (idx (i₀ + d))) : Set X) :=
      Set.mem_image_of_mem _ hx
    have hstep_idx : idx (i₀ + (d + 1)) = idx (i₀ + d) + 1 := by
      dsimp only [idx]; push_cast; omega
    rw [hstep_idx]
    obtain ⟨y, hy, hdist⟩ := exists_dist_lt_of_dist_lt_nonemptyCompacts hfx (hΞ.2 (idx (i₀ + d)))
    exact ⟨⟨y, hy⟩, hdist⟩
  choose fwd_next hfwd_dist using hfwd_step
  let fwd : ∀ d : ℕ, {x : X // x ∈ (Ξ (idx (i₀ + d)) : Set X)} :=
    Nat.rec ⟨y₀, hhy₀_i₀⟩ fun d p ↦ fwd_next d p
  have hbwd_step : ∀ (d : ℕ) (p : {x : X // x ∈ (Ξ (idx (i₀ - d)) : Set X)}),
      ∃ q : {x : X // x ∈ (Ξ (idx (i₀ - (d + 1))) : Set X)},
        d < i₀ → dist (f q.1) p.1 < δ := by
    intro d ⟨x, hx⟩
    by_cases hd : d < i₀
    · have hstep_idx : idx (i₀ - d) = idx (i₀ - (d + 1)) + 1 := by
        dsimp only [idx]; omega
      have hcomm :
          dist (Ξ (idx (i₀ - d))) (f.nonemptyCompactsMap (Ξ (idx (i₀ - (d + 1))))) < δ := by
        rw [dist_comm]
        exact hstep_idx ▸ hΞ.2 (idx (i₀ - (d + 1)))
      obtain ⟨w, hw, hdist⟩ := exists_dist_lt_of_dist_lt_nonemptyCompacts hx hcomm
      rw [Homeomorph.coe_nonemptyCompactsMap_apply] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      exact ⟨⟨y, hy⟩, fun _ ↦ by rwa [dist_comm]⟩
    · obtain ⟨z₀, hz₀⟩ := (Ξ (idx (i₀ - (d + 1)))).nonempty
      exact ⟨⟨z₀, hz₀⟩, fun h ↦ absurd h hd⟩
  choose bwd_next hbwd_dist using hbwd_step
  let bwd : ∀ d : ℕ, {x : X // x ∈ (Ξ (idx (i₀ - d)) : Set X)} :=
    Nat.rec ⟨y₀, hhy₀_i₀⟩ fun d p ↦ bwd_next d p
  let chain : ∀ i : ℕ, {x : X // x ∈ (Ξ (idx i) : Set X)} := fun i ↦
    if h : i₀ ≤ i then
      have hidx_eq : idx (i₀ + (i - i₀)) = idx i := by dsimp only [idx]; omega
      ⟨(fwd (i - i₀)).1, hidx_eq ▸ (fwd (i - i₀)).2⟩
    else
      have hidx_eq : idx (i₀ - (i₀ - i)) = idx i := by dsimp only [idx]; omega
      ⟨(bwd (i₀ - i)).1, hidx_eq ▸ (bwd (i₀ - i)).2⟩
  have hchain_val : ∀ i : ℕ, (chain i).1 =
      if i₀ ≤ i then (fwd (i - i₀)).1 else (bwd (i₀ - i)).1 := by
    intro i
    dsimp only [chain]
    split_ifs <;> rfl
  have hchain_i₀ : (chain i₀).1 = y₀ := by
    rw [hchain_val, ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl i₀) h), Nat.sub_self]
    rfl
  have hchain_step : ∀ i : ℕ, i < 2 * N → dist (f (chain i).1) (chain (i + 1)).1 < δ := by
    intro i hi
    rw [hchain_val i, hchain_val (i + 1)]
    by_cases hle : i₀ ≤ i
    · have hle1 : i₀ ≤ i + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hle1 h),
        show i + 1 - i₀ = (i - i₀) + 1 by omega]
      exact hfwd_dist (i - i₀) (fwd (i - i₀))
    · have hlt : i < i₀ := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle), show i₀ - i = (i₀ - (i + 1)) + 1 by omega]
      by_cases hle1 : i₀ ≤ i + 1
      · have hi1_eq : i + 1 = i₀ := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle1 h), hi1_eq, Nat.sub_self]
        exact hbwd_dist 0 (bwd 0) (by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle1)]
        exact hbwd_dist (i₀ - (i + 1)) (bwd (i₀ - (i + 1))) (by omega)
  let raw : ℤ → X := fun k ↦ (chain (k + (N : ℤ)).toNat).1
  let ξ : ℤ → X := truncatePseudoOrbit f N raw
  have hξ_po : IsTwoSidedPseudoOrbit f δ ξ := by
    refine ⟨hΞ.1, fun k ↦ ?_⟩
    by_cases hout : k < -(N : ℤ) ∨ (N : ℤ) ≤ k
    · dsimp only [ξ]
      rw [truncatePseudoOrbit_step_eq_zero f N raw hout]
      exact hΞ.1
    · push Not at hout
      have hk_abs : |k| ≤ (N : ℤ) := abs_le.mpr ⟨hout.1, hout.2.le⟩
      have hk1_abs : |k + 1| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      dsimp only [ξ]
      rw [truncatePseudoOrbit_eq_of_abs_le f N raw hk_abs,
        truncatePseudoOrbit_eq_of_abs_le f N raw hk1_abs]
      dsimp only [raw]
      let i : ℕ := (k + (N : ℤ)).toNat
      have hi_lt : i < 2 * N := by omega
      have hi1_eq : (k + 1 + (N : ℤ)).toNat = i + 1 := by omega
      rw [hi1_eq]
      exact hchain_step i hi_lt
  obtain ⟨z, -, hz⟩ := hshad ξ hξ_po
  refine ⟨z, fun k hk ↦ ?_, ?_⟩
  · have hzk := hz k
    dsimp only [ξ] at hzk
    rw [truncatePseudoOrbit_eq_of_abs_le f N raw hk] at hzk
    dsimp only [raw] at hzk
    let i : ℕ := (k + (N : ℤ)).toNat
    have hidx_i : idx i = k := by
      have hkb := abs_le.mp hk
      dsimp only [idx, i]
      omega
    exact ⟨(chain i).1, hidx_i ▸ (chain i).2, hzk⟩
  · have hzk₀ := hz k₀
    dsimp only [ξ] at hzk₀
    rw [truncatePseudoOrbit_eq_of_abs_le f N raw hk₀] at hzk₀
    dsimp only [raw] at hzk₀
    change dist ((f ^ k₀) z) (chain i₀).1 < ε / 2 at hzk₀
    rwa [hchain_i₀] at hzk₀

private lemma hasTwoSidedShadowing_nonemptyCompactsMap_of_hasTwoSidedShadowing
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hf : Dynamics.HasTwoSidedShadowing f) :
    Dynamics.HasTwoSidedShadowing f.nonemptyCompactsMap := by
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hshad₀⟩ := hf (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₀ (ε / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hε)
  have hshad : ∀ ξ : ℤ → X, IsTwoSidedPseudoOrbit f δ ξ →
      ∃ z : X, TwoSidedShadows f (ε / 2) z ξ := fun ξ hξ ↦
    hshad₀ ξ ⟨hδ₀_pos, fun k ↦ (hξ.2 k).trans_le (min_le_left _ _)⟩
  refine ⟨δ, hδ_pos, fun Ξ hΞ ↦ ?_⟩
  classical
  have hex_win : ∀ N : ℕ, ∃ A : NonemptyCompacts X,
      ∀ k : ℤ, |k| ≤ (N : ℤ) → dist ((f.nonemptyCompactsMap ^ k) A) (Ξ k) ≤ ε / 2 := by
    intro N
    obtain ⟨y_base, hy_base⟩ := (Ξ 0).nonempty
    obtain ⟨z_base, hz_base, _⟩ :=
      exists_window_chain_shadow hshad hΞ N 0 (by simp) y_base hy_base
    have hpt : ∀ (k₀ : ℤ) (y₀ : X), ∃ z : X,
        (∀ k : ℤ, |k| ≤ (N : ℤ) → ∃ x ∈ (Ξ k : Set X), dist ((f ^ k) z) x < ε / 2) ∧
        (|k₀| ≤ (N : ℤ) → y₀ ∈ (Ξ k₀ : Set X) → dist ((f ^ k₀) z) y₀ < ε / 2) := by
      intro k₀ y₀
      by_cases hcond : |k₀| ≤ (N : ℤ) ∧ y₀ ∈ (Ξ k₀ : Set X)
      · obtain ⟨z, hz1, hz2⟩ := exists_window_chain_shadow hshad hΞ N k₀ hcond.1 y₀ hcond.2
        exact ⟨z, hz1, fun _ _ ↦ hz2⟩
      · exact ⟨z_base, hz_base, fun hk₀ hy₀ ↦ False.elim (hcond ⟨hk₀, hy₀⟩)⟩
    choose z hz_win hz_self using hpt
    have hcov : ∀ k₀ : ℤ, ∃ S : Finset X,
        |k₀| ≤ (N : ℤ) → (Ξ k₀ : Set X) ⊆ ⋃ y₀ ∈ S, Metric.ball ((f ^ k₀) (z k₀ y₀)) (ε / 2) := by
      intro k₀
      by_cases hk₀ : |k₀| ≤ (N : ℤ)
      · obtain ⟨S, hS⟩ := (Ξ k₀).isCompact.elim_finite_subcover
          (fun y₀ : X ↦ Metric.ball ((f ^ k₀) (z k₀ y₀)) (ε / 2))
          (fun _ ↦ Metric.isOpen_ball) (fun y₀ hy₀ ↦ by
            rw [Set.mem_iUnion]
            refine ⟨y₀, ?_⟩
            rw [Metric.mem_ball, dist_comm]
            exact hz_self k₀ y₀ hk₀ hy₀)
        exact ⟨S, fun _ ↦ hS⟩
      · exact ⟨∅, fun h ↦ absurd h hk₀⟩
    choose S hS using hcov
    let F : Finset X := (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion
      fun k₀ ↦ (S k₀).image (fun y₀ ↦ z k₀ y₀)
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hF_ne : F.Nonempty := by
      have hsub := hS 0 (by simp) hy_base
      simp only [Set.mem_iUnion, exists_prop] at hsub
      obtain ⟨y₀, hy₀S, _⟩ := hsub
      exact ⟨z 0 y₀, Finset.mem_biUnion.mpr ⟨0, h0_mem,
        Finset.mem_image.mpr ⟨y₀, hy₀S, rfl⟩⟩⟩
    let A : NonemptyCompacts X :=
      ⟨⟨(F : Set X), (Finset.finite_toSet F).isCompact⟩, Finset.coe_nonempty.mpr hF_ne⟩
    refine ⟨A, fun k hk ↦ ?_⟩
    apply dist_nonemptyCompacts_le_of_mem_dist (half_pos hε).le
    · intro u hu
      rw [coe_nonemptyCompactsMap_zpow] at hu
      obtain ⟨w, hwA, rfl⟩ := hu
      have hwF : w ∈ F := Finset.mem_coe.mp hwA
      rw [Finset.mem_biUnion] at hwF
      obtain ⟨k₀, -, hw_img⟩ := hwF
      rw [Finset.mem_image] at hw_img
      obtain ⟨y₀, -, rfl⟩ := hw_img
      obtain ⟨x, hxΞ, hdist⟩ := hz_win k₀ y₀ k hk
      exact ⟨x, hxΞ, hdist.le⟩
    · intro y hy
      have hk_mem : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hk)
      have hsub := hS k hk hy
      simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hsub
      obtain ⟨y₀, hy₀S, hdist⟩ := hsub
      have hz_mem : z k y₀ ∈ (A : Set X) :=
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, hk_mem,
          Finset.mem_image.mpr ⟨y₀, hy₀S, rfl⟩⟩)
      refine ⟨(f ^ k) (z k y₀), ?_, ?_⟩
      · rw [coe_nonemptyCompactsMap_zpow]
        exact Set.mem_image_of_mem _ hz_mem
      · rw [dist_comm]
        exact hdist.le
  choose A hA using hex_win
  obtain ⟨A_lim, -, φ, hφ_mono, hA_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (fun n : ℕ ↦ Set.mem_univ (A n))
  refine ⟨A_lim, hε, fun k ↦ ?_⟩
  have hle_half : dist ((f.nonemptyCompactsMap ^ k) A_lim) (Ξ k) ≤ ε / 2 := by
    have hcont : Continuous (fun K : NonemptyCompacts X ↦
        dist ((f.nonemptyCompactsMap ^ k) K) (Ξ k)) :=
      (f.nonemptyCompactsMap ^ k).continuous.dist continuous_const
    have hlim : Tendsto (fun m : ℕ ↦ dist ((f.nonemptyCompactsMap ^ k) (A (φ m))) (Ξ k)) atTop
        (nhds (dist ((f.nonemptyCompactsMap ^ k) A_lim) (Ξ k))) :=
      (hcont.tendsto A_lim).comp hA_tendsto
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨k.natAbs, fun m hm ↦ ?_⟩)
    apply hA (φ m)
    have hle : (k.natAbs : ℤ) ≤ (φ m : ℤ) := Nat.cast_le.mpr (hm.trans (hφ_mono.id_le m))
    have hk_abs : |k| = (k.natAbs : ℤ) := (Int.natCast_natAbs k).symm
    omega
  linarith

/-- Equivalence of two-sided shadowing for a homeomorphism of a compact metric space and its
induced hyperspace homeomorphism on nonempty compact subsets (Good and Fernandez). -/
theorem hasTwoSidedShadowing_nonemptyCompactsMap_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X) :
    Dynamics.HasTwoSidedShadowing f.nonemptyCompactsMap ↔ Dynamics.HasTwoSidedShadowing f :=
  ⟨hasTwoSidedShadowing_of_nonemptyCompactsMap,
   hasTwoSidedShadowing_nonemptyCompactsMap_of_hasTwoSidedShadowing⟩

end HyperspaceShadowing

end Papers.arxiv_2512_08677
