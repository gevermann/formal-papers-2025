module

/- Source paper attribution (adapted work):
   Adapted from: Jonathan Meddaugh and Elyssa Stephens,
   "Shadowing with small diameter sets of bounded cardinality",
   arXiv:2509.04312 (v1), https://arxiv.org/abs/2509.04312v1.
   Copyright (c) 2025 Jonathan Meddaugh and Elyssa Stephens. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2509_04312.Preliminaries

/-!
# General Dynamical Systems: Piecewise Square-Root Witness, Specification, and Weak Mixing

This module formalizes the general dynamical-system results of Meddaugh and Stephens
(`arXiv:2509.04312v1`):

1. **Example 2.2**: the continuous piecewise square-root self-map
   `Papers.arxiv_2509_04312.Dynamics.splitSqrtFun` on `[0, 1]` (`Set.Icc (0 : ℝ) 1`), proving
   that it has $2$-shadowing while failing standard shadowing and neighborhood $N$-shadowing for
   every $N \in \mathbb{N}$.
2. **Lemma 4.1**: on any compact pseudometric space, a continuous map
   satisfying orbit-aligned specification admits a single shadowing point for countably infinitely
   many orbit segments separated by gaps of length at least $M$.
3. **Theorem 4.2**: every continuous surjective map with orbit-aligned specification (in
   particular, every continuous surjective map with specification) on a compact pseudometric space
   has neighborhood $2$-shadowing.
4. **Proposition 4.3**: on any Hausdorff pseudometric space, every
   continuous topologically weakly mixing map with dense small periodic sets and neighborhood
   $N$-shadowing (for any $N \in \mathbb{N}$) is topologically mixing.

## Main declarations

- `Papers.arxiv_2509_04312.Dynamics.splitSqrtFun`,
  `Papers.arxiv_2509_04312.Dynamics.splitSqrtFun_coe_def`,
  `Papers.arxiv_2509_04312.Dynamics.splitSqrtFun_apply_lt`,
  `Papers.arxiv_2509_04312.Dynamics.splitSqrtFun_apply_ge`,
  `Papers.arxiv_2509_04312.Dynamics.continuous_splitSqrtFun`,
  `Papers.arxiv_2509_04312.Dynamics.splitSqrtFun_hasNShadowing_two`,
  `Papers.arxiv_2509_04312.Dynamics.not_hasNeighborhoodNShadowing_splitSqrtFun`,
  `Papers.arxiv_2509_04312.Dynamics.not_hasShadowing_splitSqrtFun`: piecewise square-root map on
  `[0, 1]` and its $2$-shadowing vs. non-neighborhood-$N$-shadowing witness.
- `Papers.arxiv_2509_04312.Dynamics.HasOrbitSpecification.infinite_of_compactSpace`,
  `Papers.arxiv_2509_04312.Dynamics.HasSpecification.infinite_of_compactSpace`:
  infinite-segment specification lemma on compact pseudometric spaces.
- `HasOrbitSpecification.hasNeighborhoodNShadowing_two_of_compactSpace`,
  `HasSpecification.hasNeighborhoodNShadowing_two_of_compactSpace`:
  neighborhood $2$-shadowing for continuous surjective maps with specification on compact
  pseudometric spaces.
- `HasNeighborhoodNShadowing.isTopologicallyMixing_of_weaklyMixing_denseSmallPeriodicSets`:
  topological mixing from weak mixing, dense small periodic sets, and neighborhood $N$-shadowing.

## Source correspondence

Corresponds to `ShadowingBySmallSetsOfBoundedCardinality.tex`
(`arXiv:2509.04312v1`) inside namespace `Papers.arxiv_2509_04312.Dynamics`:
- Section 2, Example 2.2: `splitSqrtFun`, `continuous_splitSqrtFun`,
  `splitSqrtFun_hasNShadowing_two`, `not_hasNeighborhoodNShadowing_splitSqrtFun`,
  `not_hasShadowing_splitSqrtFun`.
- Section 4:
  - Lemma 4.1: `HasOrbitSpecification.infinite_of_compactSpace`,
    `HasSpecification.infinite_of_compactSpace`.
  - Theorem 4.2: `HasOrbitSpecification.hasNeighborhoodNShadowing_two_of_compactSpace`,
    `HasSpecification.hasNeighborhoodNShadowing_two_of_compactSpace`.
  - Proposition 4.3:
    `HasNeighborhoodNShadowing.isTopologicallyMixing_of_weaklyMixing_denseSmallPeriodicSets`.

## Formalization notes

- In the proof of Lemma 4.1, the source text writes the gap condition
  $j_{m+1} - k_m \ge M$ for $1 \le m$, whereas the lemma statement requires it for all
  $s \in \omega$ ($0 \le s$), matching the hypothesis of `HasOrbitSpecification`.
- In the final line of the proof of Theorem 4.2, the source text prints `>` in place of `<` in the
  diameter bound $d(z, w) \le d(z, x_0) + d(w, x_0) < \varepsilon/2 + \varepsilon/2 = \varepsilon$;
  because $j_0 = p_0 = 0$ and $f^0(x_0) = x_0$, Lemma 4.1 applied with $\eta = \varepsilon/2$
  directly yields $d(z, x_0) < \varepsilon/2$ and $d(w, x_0) < \varepsilon/2$.
- In the proof of Proposition 4.3, the source text chooses a
  modulus of continuity $\delta$ for $f$ and later writes $y_l = f^{m+j}(z_{j_0})$ instead of
  $f^{m+j_0}(z_{j_0})$; the continuity modulus of $f$ is unnecessary (taking
  $\delta = \varepsilon/2$ suffices), and the result holds on any Hausdorff pseudometric space
  without compactness.
-/

@[expose] public section

namespace Papers.arxiv_2509_04312.Dynamics

open _root_.Dynamics Set Function Filter
open scoped Topology

private lemma exists_delta_iterate_lt_of_compact {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {T : X → X} (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ δ > 0, ∀ (x : ℕ → X) (s : ℕ),
      (∀ r < L, dist (T (x (s + r))) (x (s + r + 1)) < δ) →
      ∀ r ≤ L, dist (T^[r] (x s)) (x (s + r)) < ε := by
  induction L generalizing ε with
  | zero =>
    refine ⟨1, one_pos, fun x s _ r hr ↦ ?_⟩
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
    simpa only [Function.iterate_zero_apply, add_zero, dist_self] using hε
  | succ L ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hT) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := @ih (min δ₁ (ε / 2)) (lt_min hδ₁_pos (half_pos hε))
    refine ⟨min δ₂ (ε / 2), lt_min hδ₂_pos (half_pos hε), fun x s hx r hr ↦ ?_⟩
    have hL : ∀ t ≤ L, dist (T^[t] (x s)) (x (s + t)) < min δ₁ (ε / 2) :=
      hδ₂ x s (fun t ht ↦ (hx t (Nat.lt_succ_of_lt ht)).trans_le (min_le_left _ _))
    rcases Nat.eq_or_lt_of_le hr with rfl | hr_lt
    · have hprev := hL L le_rfl
      have hT_dist : dist (T (T^[L] (x s))) (T (x (s + L))) < ε / 2 :=
        hδ₁ (hprev.trans_le (min_le_left _ _))
      have hstep : dist (T (x (s + L))) (x (s + L + 1)) < ε / 2 :=
        (hx L (Nat.lt_succ_self L)).trans_le (min_le_right _ _)
      rw [Function.iterate_succ_apply', ← add_assoc]
      exact (dist_triangle _ (T (x (s + L))) _).trans_lt (by linarith)
    · exact (hL r (Nat.lt_succ_iff.mp hr_lt)).trans_le ((min_le_right _ _).trans (by linarith))

/-! ### Example 2.2: Piecewise square-root map on `[0, 1]` -/

section SplitSqrtExample

private lemma splitSqrt_left_mem_Icc {t : ℝ} (ht1 : t < 1 / 2) :
    (1 / 2 : ℝ) * Real.sqrt (2 * t) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  have hsq : Real.sqrt (2 * t) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  linarith

private lemma splitSqrt_right_mem_Icc {t : ℝ} (ht1 : t ≤ 1) :
    1 / 2 + (1 / 2 : ℝ) * Real.sqrt (2 * t - 1) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  have hsq : Real.sqrt (2 * t - 1) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  linarith

/-- Piecewise square-root self-map on `[0, 1]` defined by $x \mapsto \frac{1}{2}\sqrt{2x}$ on
$[0, 1/2)$ and $x \mapsto \frac{1}{2} + \frac{1}{2}\sqrt{2x - 1}$ on $[1/2, 1]$. -/
noncomputable def splitSqrtFun (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨if x.1 < 1 / 2 then (1 / 2 : ℝ) * Real.sqrt (2 * x.1)
    else 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (2 * x.1 - 1), by
    split_ifs with hx
    · exact splitSqrt_left_mem_Icc hx
    · exact splitSqrt_right_mem_Icc x.2.2⟩

/-- Definitional subtype-coordinate unfolding of `Dynamics.splitSqrtFun`. -/
lemma splitSqrtFun_coe_def (x : Set.Icc (0 : ℝ) 1) :
    (splitSqrtFun x).1 = if x.1 < 1 / 2 then (1 / 2 : ℝ) * Real.sqrt (2 * x.1)
      else 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (2 * x.1 - 1) := rfl

@[grind =]
lemma splitSqrtFun_apply_lt {x : Set.Icc (0 : ℝ) 1} (hx : x.1 < 1 / 2) :
    (splitSqrtFun x).1 = (1 / 2 : ℝ) * Real.sqrt (2 * x.1) := by
  rw [splitSqrtFun_coe_def, ite_eq_left hx]

@[grind =]
lemma splitSqrtFun_apply_ge {x : Set.Icc (0 : ℝ) 1} (hx : 1 / 2 ≤ x.1) :
    (splitSqrtFun x).1 = 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (2 * x.1 - 1) := by
  rw [splitSqrtFun_coe_def, ite_eq_right (not_lt_of_ge hx)]

private lemma splitSqrtFun_coe_eq_if_le (x : Set.Icc (0 : ℝ) 1) :
    (splitSqrtFun x).1 = if x.1 ≤ 1 / 2 then (1 / 2 : ℝ) * Real.sqrt (2 * x.1)
      else 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (2 * x.1 - 1) := by
  rcases lt_trichotomy x.1 (1 / 2) with hx | hx | hx
  · rw [splitSqrtFun_apply_lt hx, ite_eq_left hx.le]
  · rw [splitSqrtFun_apply_ge hx.ge, ite_eq_left hx.le, hx]
    norm_num
  · rw [splitSqrtFun_apply_ge hx.le, ite_eq_right (not_le_of_gt hx)]

/-- Continuity of `Dynamics.splitSqrtFun` on `[0, 1]`. -/
theorem continuous_splitSqrtFun : Continuous splitSqrtFun := by
  rw [continuous_induced_rng]
  let g₁ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.sqrt (2 * t)
  let g₂ : ℝ → ℝ := fun t ↦ 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (2 * t - 1)
  have hg₁ : Continuous g₁ :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
  have hg₂ : Continuous g₂ :=
    continuous_const.add
      (continuous_const.mul
        (Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).sub continuous_const)))
  have hreal : Continuous (fun t : ℝ ↦ if t ≤ 1 / 2 then g₁ t else g₂ t) := by
    refine Continuous.if (fun t ht ↦ ?_) hg₁ hg₂
    have hfront : frontier (Set.Iic (1 / 2 : ℝ)) = {1 / 2} := frontier_Iic
    change t ∈ frontier (Set.Iic (1 / 2 : ℝ)) at ht
    rw [hfront, mem_singleton_iff] at ht
    subst ht
    simp only [g₁, g₂]
    norm_num
  have heq : (Subtype.val ∘ splitSqrtFun) =
      (fun t : ℝ ↦ if t ≤ 1 / 2 then g₁ t else g₂ t) ∘ Subtype.val := by
    funext x
    exact splitSqrtFun_coe_eq_if_le x
  rw [heq]
  exact hreal.comp continuous_subtype_val

private lemma splitSqrtFun_monotone : Monotone splitSqrtFun := by
  intro x y hxy
  change (splitSqrtFun x).1 ≤ (splitSqrtFun y).1
  rw [splitSqrtFun_coe_eq_if_le x, splitSqrtFun_coe_eq_if_le y]
  split_ifs with hx hy1 hy2
  · gcongr
  · have h1 : (1 / 2 : ℝ) * Real.sqrt (2 * x.1) ≤ 1 / 2 := by
      have : Real.sqrt (2 * x.1) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
      linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (2 * y.1 - 1) := by
      linarith [Real.sqrt_nonneg (2 * y.1 - 1)]
    exact h1.trans h2
  · linarith [Subtype.mk_le_mk.mp hxy]
  · gcongr

private lemma splitSqrtFun_lt_half_iff {x : Set.Icc (0 : ℝ) 1} :
    (splitSqrtFun x).1 < 1 / 2 ↔ x.1 < 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hx
    have hx' : 1 / 2 ≤ x.1 := le_of_not_gt hx
    rw [splitSqrtFun_apply_ge hx'] at h
    have hnonneg : 0 ≤ Real.sqrt (2 * x.1 - 1) := Real.sqrt_nonneg _
    linarith
  · rw [splitSqrtFun_apply_lt h]
    have hlt : Real.sqrt (2 * x.1) < 1 := Real.sqrt_lt' one_pos |>.mpr (by linarith)
    linarith

private lemma splitSqrtFun_iterate_lt_half {x : Set.Icc (0 : ℝ) 1} (hx : x.1 < 1 / 2) (k : ℕ) :
    (splitSqrtFun^[k] x).1 < 1 / 2 := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact splitSqrtFun_lt_half_iff.mpr ih

private lemma splitSqrtFun_half :
    splitSqrtFun ⟨1 / 2, by norm_num⟩ = ⟨1 / 2, by norm_num⟩ := by
  ext
  rw [splitSqrtFun_apply_ge le_rfl]
  norm_num

private lemma splitSqrtFun_one :
    splitSqrtFun ⟨1, by norm_num⟩ = ⟨1, by norm_num⟩ := by
  ext
  rw [splitSqrtFun_apply_ge (by norm_num)]
  norm_num

private lemma splitSqrtFun_self_le (x : Set.Icc (0 : ℝ) 1) : x.1 ≤ (splitSqrtFun x).1 := by
  rw [splitSqrtFun_coe_eq_if_le]
  split_ifs with hx
  · have h0 : 0 ≤ x.1 := x.2.1
    have h1 : (2 * x.1) ^ 2 ≤ 2 * x.1 := by nlinarith
    have h2 : 2 * x.1 ≤ Real.sqrt (2 * x.1) := (Real.le_sqrt (by positivity) (by positivity)).mpr h1
    linarith
  · have hx' : 1 / 2 < x.1 := lt_of_not_ge hx
    have h1 : x.1 ≤ 1 := x.2.2
    have hsq1 : (2 * (x.1 - 1 / 2)) ^ 2 ≤ 2 * x.1 - 1 := by nlinarith
    have hsq2 : 2 * (x.1 - 1 / 2) ≤ Real.sqrt (2 * x.1 - 1) :=
      (Real.le_sqrt (by linarith) (by linarith)).mpr hsq1
    linarith

private lemma splitSqrtFun_iterate_mono_self (x : Set.Icc (0 : ℝ) 1) (k : ℕ) :
    x.1 ≤ (splitSqrtFun^[k] x).1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (splitSqrtFun_self_le _)

private lemma splitSqrtFun_sub_self_ge_left {t η : ℝ} (hη : 0 < η) (ht0 : η ≤ t)
    (ht1 : t ≤ 1 / 2 - η) :
    η ^ 2 ≤ (1 / 2 : ℝ) * Real.sqrt (2 * t) - t := by
  have ht_pos : 0 ≤ t := by linarith
  have hsq_le : Real.sqrt (2 * t) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  have hsum_le : (1 / 2 : ℝ) * Real.sqrt (2 * t) + t ≤ 1 := by linarith
  have hprod : ((1 / 2 : ℝ) * Real.sqrt (2 * t) - t) * ((1 / 2 : ℝ) * Real.sqrt (2 * t) + t) =
      t * (1 / 2 - t) := by
    have hsq : (Real.sqrt (2 * t)) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
    calc ((1 / 2 : ℝ) * Real.sqrt (2 * t) - t) * ((1 / 2 : ℝ) * Real.sqrt (2 * t) + t)
        = (1 / 4 : ℝ) * (Real.sqrt (2 * t)) ^ 2 - t ^ 2 := by ring
      _ = (1 / 4 : ℝ) * (2 * t) - t ^ 2 := by rw [hsq]
      _ = t * (1 / 2 - t) := by ring
  have hrhs : η ^ 2 ≤ t * (1 / 2 - t) := by nlinarith
  nlinarith [Real.sqrt_nonneg (2 * t)]

private lemma splitSqrtFun_sub_self_ge_right {t η : ℝ} (hη : 0 < η) (ht0 : 1 / 2 + η ≤ t)
    (ht1 : t ≤ 1 - η) :
    η ^ 2 ≤ 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (2 * t - 1) - t := by
  have h := splitSqrtFun_sub_self_ge_left hη (t := t - 1 / 2) (by linarith) (by linarith)
  simpa only [show 2 * (t - 1 / 2) = 2 * t - 1 by ring] using
    (by linarith : η ^ 2 ≤ 1 / 2 + (1 / 2 : ℝ) * Real.sqrt (2 * (t - 1 / 2)) - t)

private noncomputable def splitInvLeft (y : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨min (2 * y.1 ^ 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

private lemma splitInvLeft_coe {y : Set.Icc (0 : ℝ) 1} (hy : y.1 ≤ 1 / 2) :
    (splitInvLeft y).1 = 2 * y.1 ^ 2 := by
  have hle : 2 * y.1 ^ 2 ≤ 1 := by nlinarith [y.2.1]
  exact min_eq_left hle

private lemma splitInvLeft_le_self {y : Set.Icc (0 : ℝ) 1} (hy : y.1 ≤ 1 / 2) :
    (splitInvLeft y).1 ≤ y.1 := by
  rw [splitInvLeft_coe hy]
  nlinarith [y.2.1]

private lemma splitInvLeft_iterate_le {y : Set.Icc (0 : ℝ) 1} (hy : y.1 ≤ 1 / 2) :
    ∀ k : ℕ, 1 ≤ k → (splitInvLeft^[k] y).1 ≤ (splitInvLeft y).1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [Function.iterate_succ_apply']
    have hprev : (splitInvLeft^[k] y).1 ≤ 1 / 2 := ih.trans ((splitInvLeft_le_self hy).trans hy)
    exact (splitInvLeft_le_self hprev).trans ih

private lemma splitSqrtFun_splitInvLeft {y : Set.Icc (0 : ℝ) 1} (hy : y.1 ≤ 1 / 2) :
    splitSqrtFun (splitInvLeft y) = y := by
  ext
  have hcoe : (splitInvLeft y).1 = 2 * y.1 ^ 2 := splitInvLeft_coe hy
  have hhalf : (splitInvLeft y).1 ≤ 1 / 2 := (splitInvLeft_le_self hy).trans hy
  rw [splitSqrtFun_coe_eq_if_le, ite_eq_left hhalf, hcoe]
  have hsq : Real.sqrt (2 * (2 * y.1 ^ 2)) = 2 * y.1 := by
    rw [show 2 * (2 * y.1 ^ 2) = (2 * y.1) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith [y.2.1])
  rw [hsq]
  ring

private lemma splitSqrtFun_iterate_splitInvLeft {y : Set.Icc (0 : ℝ) 1} (hy : y.1 ≤ 1 / 2) :
    ∀ {i k : ℕ}, i ≤ k → splitSqrtFun^[i] (splitInvLeft^[k] y) = splitInvLeft^[k - i] y := by
  intro i k hik
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    have hik' : i ≤ k := Nat.le_of_succ_le hik
    rw [Function.iterate_succ_apply', ih hik']
    have hksub : k - i = (k - (i + 1)) + 1 := by omega
    rw [hksub, Function.iterate_succ_apply']
    have hle : (splitInvLeft^[k - (i + 1)] y).1 ≤ 1 / 2 := by
      rcases Nat.eq_zero_or_pos (k - (i + 1)) with h0 | hpos
      · simpa only [h0, Function.iterate_zero_apply] using hy
      · exact (splitInvLeft_iterate_le hy _ hpos).trans ((splitInvLeft_le_self hy).trans hy)
    exact splitSqrtFun_splitInvLeft hle

private noncomputable def splitInvRight (y : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨min (1 / 2 + 2 * (y.1 - 1 / 2) ^ 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

private lemma splitInvRight_coe {y : Set.Icc (0 : ℝ) 1} (hy : 1 / 2 ≤ y.1) :
    (splitInvRight y).1 = 1 / 2 + 2 * (y.1 - 1 / 2) ^ 2 := by
  have hle : 1 / 2 + 2 * (y.1 - 1 / 2) ^ 2 ≤ 1 := by nlinarith [y.2.2]
  exact min_eq_left hle

private lemma splitInvRight_ge_half {y : Set.Icc (0 : ℝ) 1} (hy : 1 / 2 ≤ y.1) :
    1 / 2 ≤ (splitInvRight y).1 := by
  rw [splitInvRight_coe hy]
  linarith [sq_nonneg (y.1 - 1 / 2)]

private lemma splitInvRight_iterate_ge_half {y : Set.Icc (0 : ℝ) 1} (hy : 1 / 2 ≤ y.1) (k : ℕ) :
    1 / 2 ≤ (splitInvRight^[k] y).1 := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact splitInvRight_ge_half ih

private lemma splitSqrtFun_splitInvRight {y : Set.Icc (0 : ℝ) 1} (hy : 1 / 2 ≤ y.1) :
    splitSqrtFun (splitInvRight y) = y := by
  ext
  have hcoe : (splitInvRight y).1 = 1 / 2 + 2 * (y.1 - 1 / 2) ^ 2 := splitInvRight_coe hy
  have hhalf : 1 / 2 ≤ (splitInvRight y).1 := splitInvRight_ge_half hy
  rw [splitSqrtFun_apply_ge hhalf, hcoe]
  have hsq : Real.sqrt (2 * (1 / 2 + 2 * (y.1 - 1 / 2) ^ 2) - 1) = 2 * (y.1 - 1 / 2) := by
    rw [show 2 * (1 / 2 + 2 * (y.1 - 1 / 2) ^ 2) - 1 = (2 * (y.1 - 1 / 2)) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq]
  ring

private lemma splitSqrtFun_iterate_splitInvRight {y : Set.Icc (0 : ℝ) 1} (hy : 1 / 2 ≤ y.1)
    (k : ℕ) :
    splitSqrtFun^[k] (splitInvRight^[k] y) = y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      splitSqrtFun_splitInvRight (splitInvRight_iterate_ge_half hy k), ih]

private lemma dist_Icc_eq_abs (u v : Set.Icc (0 : ℝ) 1) : dist u v = |u.1 - v.1| :=
  Real.dist_eq u.1 v.1

private lemma pseudoOrbit_stay_and_drift_of_gap {x : ℕ → Set.Icc (0 : ℝ) 1} {δ lo hi gap : ℝ}
    (hδ_le : δ ≤ gap / 2) (hgap_pos : 0 < gap) (hx : IsDeltaPseudoOrbit splitSqrtFun δ x)
    (hstep_gap : ∀ u : Set.Icc (0 : ℝ) 1, lo ≤ u.1 → u.1 ≤ hi → gap ≤ (splitSqrtFun u).1 - u.1) :
    (∀ {s m : ℕ}, lo ≤ (x s).1 → (∀ t ≤ m, (x (s + t)).1 ≤ hi) →
      ∀ t ≤ m, lo ≤ (x (s + t)).1 ∧ (x (s + t)).1 ≤ hi) ∧
    (∀ {s r : ℕ}, (∀ t < r, lo ≤ (x (s + t)).1 ∧ (x (s + t)).1 ≤ hi) →
      (x s).1 + r * (gap / 2) ≤ (x (s + r)).1) := by
  have hdrift : ∀ {s r : ℕ}, (∀ t < r, lo ≤ (x (s + t)).1 ∧ (x (s + t)).1 ≤ hi) →
      (x s).1 + r * (gap / 2) ≤ (x (s + r)).1 := by
    intro s r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have ih' := ih fun t ht ↦ hr t (Nat.lt_succ_of_lt ht)
      have hcur := hr r (Nat.lt_succ_self r)
      have hg := hstep_gap (x (s + r)) hcur.1 hcur.2
      have hd : |(splitSqrtFun (x (s + r))).1 - (x (s + r + 1)).1| < δ := by
        simpa only [dist_Icc_eq_abs] using hx (s + r)
      have hnext : (x (s + r)).1 + gap / 2 ≤ (x (s + r + 1)).1 := by
        linarith [(abs_sub_lt_iff.mp hd).1]
      push_cast
      rw [← add_assoc]
      linarith
  have hstay : ∀ {s m : ℕ}, lo ≤ (x s).1 → (∀ t ≤ m, (x (s + t)).1 ≤ hi) →
      ∀ t ≤ m, lo ≤ (x (s + t)).1 ∧ (x (s + t)).1 ≤ hi := by
    intro s m hs hle t ht
    refine ⟨?_, hle t ht⟩
    induction t with
    | zero => simpa only [add_zero] using hs
    | succ t iht =>
      have hprev_ge : lo ≤ (x (s + t)).1 := iht (Nat.le_of_succ_le ht)
      have hprev_le : (x (s + t)).1 ≤ hi := hle t (Nat.le_of_succ_le ht)
      have hg := hstep_gap (x (s + t)) hprev_ge hprev_le
      have hd : |(splitSqrtFun (x (s + t))).1 - (x (s + t + 1)).1| < δ := by
        simpa only [dist_Icc_eq_abs] using hx (s + t)
      have hnext : (x (s + t)).1 + gap / 2 ≤ (x (s + t + 1)).1 := by
        linarith [(abs_sub_lt_iff.mp hd).1]
      rw [← add_assoc]
      linarith
  exact ⟨hstay, hdrift⟩

private lemma pseudoOrbit_stay_and_drift_lt {x : ℕ → Set.Icc (0 : ℝ) 1} {δ lo hi gap : ℝ}
    (hδ_le : δ ≤ gap / 2) (hgap_pos : 0 < gap) (hx : IsDeltaPseudoOrbit splitSqrtFun δ x)
    (hstep_gap : ∀ u : Set.Icc (0 : ℝ) 1, lo ≤ u.1 → u.1 ≤ hi → gap ≤ (splitSqrtFun u).1 - u.1)
    {s r₀ : ℕ} (hs : lo ≤ (x s).1) (hle : ∀ t < r₀, (x (s + t)).1 ≤ hi) :
    ∀ t < r₀, lo ≤ (x (s + t)).1 ∧ (x (s + t)).1 ≤ hi := by
  intro t ht
  rcases Nat.eq_zero_or_pos r₀ with rfl | hr₀
  · omega
  · exact (pseudoOrbit_stay_and_drift_of_gap hδ_le hgap_pos hx hstep_gap).1
      (m := r₀ - 1) hs (fun u hu ↦ hle u (by omega)) t (by omega)

private lemma pseudoOrbit_exit_time_le {x : ℕ → Set.Icc (0 : ℝ) 1} {δ lo hi gap : ℝ} {M : ℕ}
    (hδ_le : δ ≤ gap / 2) (hgap_pos : 0 < gap) (hx : IsDeltaPseudoOrbit splitSqrtFun δ x)
    (hstep_gap : ∀ u : Set.Icc (0 : ℝ) 1, lo ≤ u.1 → u.1 ≤ hi → gap ≤ (splitSqrtFun u).1 - u.1)
    (hM_bound : (1 : ℝ) < (M + 1 : ℕ) * (gap / 2) + (1 / 2 : ℝ))
    {s d : ℕ} (hs : lo ≤ (x s).1) (hspan : hi - (x s).1 ≤ 1 / 2)
    (hexit : ∃ t ≤ d, hi < (x (s + t)).1) :
    Nat.find hexit ≤ M + 1 := by
  classical
  let r := Nat.find hexit
  have hr_spec := Nat.find_spec hexit
  have hlt : ∀ t < r, (x (s + t)).1 ≤ hi := fun t ht ↦
    le_of_not_gt fun hgt ↦ Nat.find_min hexit ht ⟨ht.le.trans hr_spec.1, hgt⟩
  have hmid := pseudoOrbit_stay_and_drift_lt hδ_le hgap_pos hx hstep_gap hs hlt
  by_cases hr0 : r = 0
  · omega
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    by_contra hbig
    have hgt : M + 1 ≤ r - 1 := by omega
    have hdr := (pseudoOrbit_stay_and_drift_of_gap hδ_le hgap_pos hx hstep_gap).2
      (s := s) (r := r - 1) fun t ht ↦ hmid t (lt_of_lt_of_le ht (Nat.sub_le r 1))
    have hle_prev : (x (s + (r - 1))).1 ≤ hi :=
      (hmid (r - 1) (Nat.sub_lt hr_pos Nat.zero_lt_one)).2
    have hmul : ((M + 1 : ℕ) : ℝ) * (gap / 2) ≤ ((r - 1 : ℕ) : ℝ) * (gap / 2) := by
      gcongr
    linarith

private lemma pseudoOrbit_stay_above {x : ℕ → Set.Icc (0 : ℝ) 1} {δ thresh hi gap : ℝ}
    (hgap_pos : 0 ≤ gap) (hδ_le_c : δ ≤ gap / 2) (hδ_le_th : δ ≤ hi - thresh)
    (hx : IsDeltaPseudoOrbit splitSqrtFun δ x)
    (hstep_gap : ∀ u : Set.Icc (0 : ℝ) 1, thresh ≤ u.1 → u.1 ≤ hi → gap ≤ (splitSqrtFun u).1 - u.1)
    {k₀ : ℕ} (hk₀ : thresh < (x k₀).1) (d : ℕ) :
    thresh < (x (k₀ + d)).1 := by
  induction d with
  | zero => simpa only [add_zero] using hk₀
  | succ d ih =>
    have hstep : ∀ k : ℕ, thresh < (x k).1 → thresh < (x (k + 1)).1 := by
      intro k hk
      by_cases hhi : hi < (x k).1
      · have hle_hi : hi ≤ (splitSqrtFun (x k)).1 :=
          hhi.le.trans (splitSqrtFun_self_le (x k))
        have hd : |(splitSqrtFun (x k)).1 - (x (k + 1)).1| < δ := by
          simpa only [dist_Icc_eq_abs] using hx k
        linarith [(abs_sub_lt_iff.mp hd).1]
      · have hle : (x k).1 ≤ hi := le_of_not_gt hhi
        have hgap := hstep_gap (x k) hk.le hle
        have hd : |(splitSqrtFun (x k)).1 - (x (k + 1)).1| < δ := by
          simpa only [dist_Icc_eq_abs] using hx k
        linarith [(abs_sub_lt_iff.mp hd).1]
    rw [← add_assoc]
    exact hstep (k₀ + d) ih

private lemma splitSqrtFun_left_step_gap {η : ℝ} (hη_pos : 0 < η) (lo : ℝ) (hlo : η ≤ lo)
    (u : Set.Icc (0 : ℝ) 1) (hu0 : lo ≤ u.1) (hu1 : u.1 ≤ 1 / 2 - η) :
    η ^ 2 ≤ (splitSqrtFun u).1 - u.1 := by
  rw [splitSqrtFun_apply_lt (by linarith)]
  exact splitSqrtFun_sub_self_ge_left hη_pos (hlo.trans hu0) hu1

private lemma splitSqrtFun_right_step_gap {η : ℝ} (hη_pos : 0 < η) (lo : ℝ)
    (hlo : 1 / 2 + η ≤ lo) (u : Set.Icc (0 : ℝ) 1) (hu0 : lo ≤ u.1) (hu1 : u.1 ≤ 1 - η) :
    η ^ 2 ≤ (splitSqrtFun u).1 - u.1 := by
  rw [splitSqrtFun_apply_ge (by linarith)]
  exact splitSqrtFun_sub_self_ge_right hη_pos (hlo.trans hu0) hu1

private lemma splitSqrtFun_shadow_left {x : ℕ → Set.Icc (0 : ℝ) 1} {ε₀ η δ : ℝ} {M : ℕ}
    (hη_def : η = ε₀ / 8) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 32)
    (hδ_le_c : δ ≤ η ^ 2 / 2) (hδ_le_eta : δ ≤ η / 2)
    (hM_bound : (1 : ℝ) < (M + 1 : ℕ) * (η ^ 2 / 2) + (1 / 2 : ℝ))
    (hx : IsDeltaPseudoOrbit splitSqrtFun δ x)
    (hiter_bound : ∀ (s r : ℕ), r ≤ M + 1 → dist (splitSqrtFun^[r] (x s)) (x (s + r)) < η) :
    ∃ a : Set.Icc (0 : ℝ) 1,
      ∀ i : ℕ, (x i).1 < 1 / 2 + η → dist (splitSqrtFun^[i] a) (x i) < ε₀ := by
  classical
  have hc_pos : 0 < η ^ 2 := by positivity
  have hgap_all := splitSqrtFun_left_step_gap hη_pos (1 / 2 - 2 * η) (by linarith)
  have hgap_eta := splitSqrtFun_left_step_gap hη_pos η le_rfl
  by_cases hex : ∃ i : ℕ, η ≤ (x i).1
  · let i₀ : ℕ := Nat.find hex
    have hi₀_ge : η ≤ (x i₀).1 := Nat.find_spec hex
    have hi₀_lt : ∀ i < i₀, (x i).1 < η := fun i hi ↦ lt_of_not_ge (Nat.find_min hex hi)
    by_cases hi₀_half : 1 / 2 - η < (x i₀).1
    · refine ⟨⟨1 / 2, by norm_num⟩, fun i hi ↦ ?_⟩
      have h0_gt : 1 / 2 - 2 * η < (x 0).1 := by
        rcases Nat.eq_zero_or_pos i₀ with hi0 | hi0
        · rw [hi0] at hi₀_half; linarith
        · have hprev := hi₀_lt (i₀ - 1) (Nat.sub_lt hi0 Nat.zero_lt_one)
          have hfx : (splitSqrtFun (x (i₀ - 1))).1 < (1 / 2 : ℝ) * Real.sqrt (2 * η) := by
            rw [splitSqrtFun_apply_lt (by linarith)]
            exact mul_lt_mul_of_pos_left
              (Real.sqrt_lt_sqrt (by linarith [(x (i₀ - 1)).2.1]) (by linarith)) (by norm_num)
          have hsq : Real.sqrt (2 * η) ≤ 1 / 4 :=
            Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
          have hd : |(splitSqrtFun (x (i₀ - 1))).1 - (x i₀).1| < δ := by
            simpa only [dist_Icc_eq_abs, Nat.sub_add_cancel hi0] using hx (i₀ - 1)
          linarith [(abs_sub_lt_iff.mp hd).2]
      have hx_stay : 1 / 2 - 2 * η < (x i).1 := by
        simpa only [zero_add] using
          pseudoOrbit_stay_above hc_pos.le hδ_le_c (by linarith) hx hgap_all h0_gt i
      rw [Function.iterate_fixed splitSqrtFun_half i, dist_Icc_eq_abs]
      exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    · have hi₀_le : (x i₀).1 ≤ 1 / 2 - η := le_of_not_gt hi₀_half
      refine ⟨splitInvLeft^[i₀] (x i₀), fun i hi ↦ ?_⟩
      by_cases hil : i < i₀
      · have hi₀_pos : 0 < i₀ := Nat.zero_lt_of_lt hil
        have hprev := hi₀_lt (i₀ - 1) (Nat.sub_lt hi₀_pos Nat.zero_lt_one)
        have hfx : (splitSqrtFun (x (i₀ - 1))).1 < (1 / 2 : ℝ) * Real.sqrt (2 * η) := by
          rw [splitSqrtFun_apply_lt (by linarith)]
          exact mul_lt_mul_of_pos_left
            (Real.sqrt_lt_sqrt (by linarith [(x (i₀ - 1)).2.1]) (by linarith)) (by norm_num)
        have hd : |(splitSqrtFun (x (i₀ - 1))).1 - (x i₀).1| < δ := by
          simpa only [dist_Icc_eq_abs, Nat.sub_add_cancel hi₀_pos] using hx (i₀ - 1)
        have hdelta_sqrt : δ < (1 / 2 : ℝ) * Real.sqrt (2 * η) := by
          have hsq : (η / 2) ^ 2 < 2 * η * (1 / 4) := by nlinarith
          have hlt : η / 2 < (1 / 2 : ℝ) * Real.sqrt (2 * η) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ η / 2)]
            have hmul_sq : (1 / 2 : ℝ) * Real.sqrt (2 * η) = Real.sqrt (2 * η * (1 / 4)) := by
              rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * η) (1 / 4),
                show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              ring
            rw [hmul_sq]
            exact Real.sqrt_lt_sqrt (by positivity) hsq
          exact hδ_le_eta.trans_lt hlt
        have hxi₀_lt : (x i₀).1 < Real.sqrt (2 * η) := by
          linarith [(abs_sub_lt_iff.mp hd).2]
        have hinv1 : (splitInvLeft (x i₀)).1 < 4 * η := by
          rw [splitInvLeft_coe (by linarith)]
          have hnonneg : 0 ≤ (x i₀).1 := (x i₀).2.1
          have hsq_lt : (x i₀).1 ^ 2 < 2 * η := by
            nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * η)]
          linarith
        have heq_iter : splitSqrtFun^[i] (splitInvLeft^[i₀] (x i₀)) =
            splitInvLeft^[i₀ - i] (x i₀) :=
          splitSqrtFun_iterate_splitInvLeft (by linarith) hil.le
        have hle_inv : (splitInvLeft^[i₀ - i] (x i₀)).1 ≤ (splitInvLeft (x i₀)).1 :=
          splitInvLeft_iterate_le (by linarith) (i₀ - i) (by omega)
        rw [heq_iter, dist_Icc_eq_abs]
        have hnonneg : 0 ≤ (splitInvLeft^[i₀ - i] (x i₀)).1 :=
          (splitInvLeft^[i₀ - i] (x i₀)).2.1
        have hxi_nonneg : 0 ≤ (x i).1 := (x i).2.1
        have hxi_lt := hi₀_lt i hil
        exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      · have hil' : i₀ ≤ i := le_of_not_gt hil
        have hiter_a : splitSqrtFun^[i] (splitInvLeft^[i₀] (x i₀)) =
            splitSqrtFun^[i - i₀] (x i₀) := by
          have hsplit : i = (i - i₀) + i₀ := by omega
          conv_lhs => rw [hsplit, Function.iterate_add_apply]
          rw [splitSqrtFun_iterate_splitInvLeft (by linarith) le_rfl, Nat.sub_self,
            Function.iterate_zero_apply]
        rw [hiter_a]
        by_cases hstay_mid : ∀ t ≤ i - i₀, (x (i₀ + t)).1 ≤ 1 / 2 - η
        · have hmid := (pseudoOrbit_stay_and_drift_of_gap hδ_le_c hc_pos hx hgap_eta).1
            hi₀_ge hstay_mid
          have hstep_len : i - i₀ ≤ M + 1 := by
            by_contra hbig
            have hgt : M + 1 < i - i₀ := lt_of_not_ge hbig
            have hdr := (pseudoOrbit_stay_and_drift_of_gap hδ_le_c hc_pos hx hgap_eta).2
              (s := i₀) (r := M + 1) fun t ht ↦ hmid t (ht.le.trans hgt.le)
            have hle1 : (x (i₀ + (M + 1))).1 ≤ 1 / 2 - η := hstay_mid (M + 1) hgt.le
            linarith [(x i₀).2.1]
          have hdr := hiter_bound i₀ (i - i₀) hstep_len
          rw [Nat.add_sub_cancel' hil'] at hdr
          exact hdr.trans (by linarith)
        · push Not at hstay_mid
          let r₀ : ℕ := Nat.find hstay_mid
          have hr₀_spec := Nat.find_spec hstay_mid
          have hr₀_le_N : r₀ ≤ M + 1 :=
            pseudoOrbit_exit_time_le hδ_le_c hc_pos hx hgap_eta hM_bound hi₀_ge
              (by linarith [(x i₀).2.1]) hstay_mid
          have hdr := hiter_bound i₀ r₀ hr₀_le_N
          rw [dist_Icc_eq_abs] at hdr
          have hfr₀_gt : 1 / 2 - 2 * η < (splitSqrtFun^[r₀] (x i₀)).1 := by
            linarith [(abs_sub_lt_iff.mp hdr).2, hr₀_spec.2]
          have hfi_ge : 1 / 2 - 2 * η < (splitSqrtFun^[i - i₀] (x i₀)).1 := by
            have hsplit : i - i₀ = (i - i₀ - r₀) + r₀ := by omega
            rw [hsplit, Function.iterate_add_apply]
            exact hfr₀_gt.trans_le (splitSqrtFun_iterate_mono_self _ _)
          have hfi_le : (splitSqrtFun^[i - i₀] (x i₀)).1 ≤ 1 / 2 :=
            (splitSqrtFun_iterate_lt_half (by linarith) (i - i₀)).le
          have hxi_ge : 1 / 2 - 2 * η < (x i).1 := by
            have hsub : i = (i₀ + r₀) + (i - (i₀ + r₀)) := by omega
            rw [hsub]
            exact pseudoOrbit_stay_above hc_pos.le hδ_le_c (by linarith) hx hgap_all
              (by linarith [hr₀_spec.2]) _
          rw [dist_Icc_eq_abs]
          exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  · push Not at hex
    refine ⟨⟨0, by norm_num⟩, fun i _ ↦ ?_⟩
    have h0 : splitSqrtFun ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := by
      ext; rw [splitSqrtFun_apply_lt (by norm_num)]; norm_num
    rw [Function.iterate_fixed h0 i, dist_Icc_eq_abs]
    have hxi_ge : 0 ≤ (x i).1 := (x i).2.1
    have hxi_lt := hex i
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

private lemma splitSqrtFun_shadow_right {x : ℕ → Set.Icc (0 : ℝ) 1} {ε₀ η δ : ℝ} {M : ℕ}
    (hη_def : η = ε₀ / 8) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 32)
    (hδ_le_c : δ ≤ η ^ 2 / 2)
    (hM_bound : (1 : ℝ) < (M + 1 : ℕ) * (η ^ 2 / 2) + (1 / 2 : ℝ))
    (hx : IsDeltaPseudoOrbit splitSqrtFun δ x)
    (hiter_bound : ∀ (s r : ℕ), r ≤ M + 1 → dist (splitSqrtFun^[r] (x s)) (x (s + r)) < η) :
    ∃ b : Set.Icc (0 : ℝ) 1,
      ∀ i : ℕ, 1 / 2 + η ≤ (x i).1 → dist (splitSqrtFun^[i] b) (x i) < ε₀ := by
  classical
  have hc_pos : 0 < η ^ 2 := by positivity
  have hδ_le_eta : δ ≤ η := by nlinarith
  have hgap_all := splitSqrtFun_right_step_gap hη_pos (1 - 2 * η) (by linarith)
  have hgap_half := splitSqrtFun_right_step_gap hη_pos (1 / 2 + η) le_rfl
  by_cases hex : ∃ j : ℕ, 1 / 2 + η ≤ (x j).1
  · let j₀ : ℕ := Nat.find hex
    have hj₀_ge : 1 / 2 + η ≤ (x j₀).1 := Nat.find_spec hex
    refine ⟨splitInvRight^[j₀] (x j₀), fun i hi ↦ ?_⟩
    by_cases hij : i < j₀
    · exact absurd hi (not_le_of_gt (lt_of_not_ge (Nat.find_min hex hij)))
    · have hij' : j₀ ≤ i := le_of_not_gt hij
      have hiter_b : splitSqrtFun^[i] (splitInvRight^[j₀] (x j₀)) =
          splitSqrtFun^[i - j₀] (x j₀) := by
        have hsplit : i = (i - j₀) + j₀ := by omega
        conv_lhs => rw [hsplit, Function.iterate_add_apply]
        rw [splitSqrtFun_iterate_splitInvRight (by linarith) j₀]
      rw [hiter_b]
      by_cases hstay_hi : ∀ t ≤ i - j₀, (x (j₀ + t)).1 ≤ 1 - η
      · have hmid := (pseudoOrbit_stay_and_drift_of_gap hδ_le_c hc_pos hx hgap_half).1
          hj₀_ge hstay_hi
        have hstep_len : i - j₀ ≤ M + 1 := by
          by_contra hbig
          have hgt : M + 1 < i - j₀ := lt_of_not_ge hbig
          have hdr := (pseudoOrbit_stay_and_drift_of_gap hδ_le_c hc_pos hx hgap_half).2
            (s := j₀) (r := M + 1) fun t ht ↦ hmid t (ht.le.trans hgt.le)
          have hle1 : (x (j₀ + (M + 1))).1 ≤ 1 - η := hstay_hi (M + 1) hgt.le
          linarith
        have hdr := hiter_bound j₀ (i - j₀) hstep_len
        rw [Nat.add_sub_cancel' hij'] at hdr
        exact hdr.trans (by linarith)
      · push Not at hstay_hi
        let r₁ : ℕ := Nat.find hstay_hi
        have hr₁_spec := Nat.find_spec hstay_hi
        have hr₁_le_N : r₁ ≤ M + 1 :=
          pseudoOrbit_exit_time_le hδ_le_c hc_pos hx hgap_half hM_bound hj₀_ge
            (by linarith) hstay_hi
        have hdr := hiter_bound j₀ r₁ hr₁_le_N
        rw [dist_Icc_eq_abs] at hdr
        have hfr₁_gt : 1 - 2 * η < (splitSqrtFun^[r₁] (x j₀)).1 := by
          linarith [(abs_sub_lt_iff.mp hdr).2, hr₁_spec.2]
        have hfi_ge : 1 - 2 * η < (splitSqrtFun^[i - j₀] (x j₀)).1 := by
          have hsplit : i - j₀ = (i - j₀ - r₁) + r₁ := by omega
          rw [hsplit, Function.iterate_add_apply]
          exact hfr₁_gt.trans_le (splitSqrtFun_iterate_mono_self _ _)
        have hfi_le : (splitSqrtFun^[i - j₀] (x j₀)).1 ≤ 1 :=
          (splitSqrtFun^[i - j₀] (x j₀)).2.2
        have hxi_ge : 1 - 2 * η < (x i).1 := by
          have hsub : i = (j₀ + r₁) + (i - (j₀ + r₁)) := by omega
          rw [hsub]
          exact pseudoOrbit_stay_above hc_pos.le hδ_le_c (by linarith) hx hgap_all
            (by linarith [hr₁_spec.2]) _
        have hxi_le : (x i).1 ≤ 1 := (x i).2.2
        rw [dist_Icc_eq_abs]
        exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  · push Not at hex
    exact ⟨⟨1, by norm_num⟩, fun i hi ↦ absurd hi (not_le_of_gt (hex i))⟩

/-- The piecewise square-root map `Dynamics.splitSqrtFun` on `[0, 1]` has the $2$-shadowing
property. -/
theorem splitSqrtFun_hasNShadowing_two : HasNShadowing 2 splitSqrtFun := by
  intro ε hε
  let ε₀ : ℝ := min ε (1 / 4)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left ε (1 / 4)
  have hε₀_quarter : ε₀ ≤ 1 / 4 := min_le_right ε (1 / 4)
  let η : ℝ := ε₀ / 8
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 32 := by dsimp only [η]; linarith
  let c : ℝ := η ^ 2
  have hc_pos : 0 < c := by positivity
  let M : ℕ := Nat.ceil (1 / c)
  obtain ⟨δ₁, hδ₁_pos, hdrift_iter⟩ :=
    exists_delta_iterate_lt_of_compact continuous_splitSqrtFun hη_pos (M + 1)
  let δ : ℝ := min δ₁ (min (c / 2) (η / 2))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hiter_bound : ∀ (s r : ℕ), r ≤ M + 1 → dist (splitSqrtFun^[r] (x s)) (x (s + r)) < η :=
    fun s r hr ↦ hdrift_iter x s
      (fun t _ ↦ (hx (s + t)).trans_le (min_le_left _ _)) r hr
  have hM_bound : (1 : ℝ) < (M + 1 : ℕ) * (c / 2) + (1 / 2 : ℝ) := by
    have hceil : 1 / c ≤ (M : ℝ) := Nat.le_ceil _
    have hmul : 1 ≤ (M : ℝ) * c := by
      have := mul_le_mul_of_nonneg_right hceil hc_pos.le
      rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
    push_cast
    nlinarith
  have hδ_le_c : δ ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_eta : δ ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a, ha⟩ := splitSqrtFun_shadow_left rfl hη_pos hη_le hδ_le_c hδ_le_eta hM_bound hx
    hiter_bound
  obtain ⟨b, hb⟩ := splitSqrtFun_shadow_right rfl hη_pos hη_le hδ_le_c hM_bound hx hiter_bound
  refine ⟨{a, b}, (finite_singleton b).insert a,
    (ncard_insert_le a {b}).trans (by rw [ncard_singleton]), fun i ↦ ?_⟩
  by_cases hi : (x i).1 < 1 / 2 + η
  · exact ⟨a, mem_insert a {b}, (ha i hi).trans_le hε₀_le⟩
  · exact ⟨b, mem_insert_of_mem a rfl, (hb i (le_of_not_gt hi)).trans_le hε₀_le⟩

private noncomputable def splitNextPt (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ ≤ 1 / 4)
    (y : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if y.1 = 0 then ⟨δ₀, hδ₀.le, by linarith⟩
  else if y.1 < 1 / 2 then
    if 1 / 2 - δ₀ < (splitSqrtFun y).1 then ⟨1 / 2, by norm_num⟩ else splitSqrtFun y
  else if y.1 = 1 / 2 then ⟨1 / 2 + δ₀, by linarith, by linarith⟩
  else if y.1 < 1 then
    if 1 - δ₀ < (splitSqrtFun y).1 then ⟨1, by norm_num⟩ else splitSqrtFun y
  else ⟨1, by norm_num⟩

private def splitPtInv (δ₀ : ℝ) (y : Set.Icc (0 : ℝ) 1) : Prop :=
  y.1 = 0 ∨ (δ₀ ≤ y.1 ∧ y.1 ≤ 1 / 2) ∨ 1 / 2 + δ₀ ≤ y.1

private lemma dist_splitSqrtFun_splitNextPt {δ δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ ≤ 1 / 4)
    (hδ₀_lt : δ₀ < δ) (y : Set.Icc (0 : ℝ) 1) :
    dist (splitSqrtFun y) (splitNextPt δ₀ hδ₀ hδ₀' y) < δ := by
  rw [dist_Icc_eq_abs]
  dsimp only [splitNextPt]
  split_ifs with h0 hhalf hsnap1 heq12 h1 hsnap2
  · have hfz : (splitSqrtFun y).1 = 0 := by
      rw [splitSqrtFun_apply_lt (by linarith), h0]; norm_num
    rw [hfz, zero_sub, abs_neg, abs_of_pos hδ₀]; exact hδ₀_lt
  · have hlt := splitSqrtFun_lt_half_iff.mpr hhalf
    rw [abs_of_neg (by linarith)]; linarith
  · simp only [sub_self, abs_zero]; exact hδ₀.trans hδ₀_lt
  · have hfh : (splitSqrtFun y).1 = 1 / 2 := by
      rw [splitSqrtFun_apply_ge (le_of_eq heq12.symm), heq12]; norm_num
    rw [hfh, show (1 / 2 : ℝ) - (1 / 2 + δ₀) = -δ₀ by ring, abs_neg, abs_of_pos hδ₀]
    exact hδ₀_lt
  · have hle : (splitSqrtFun y).1 ≤ 1 := (splitSqrtFun y).2.2
    rw [abs_of_nonpos (by linarith)]; linarith
  · simp only [sub_self, abs_zero]; exact hδ₀.trans hδ₀_lt
  · have hy1 : y.1 = 1 := le_antisymm y.2.2 (le_of_not_gt h1)
    have hfy : splitSqrtFun y = ⟨1, by norm_num⟩ := by
      have : y = ⟨1, by norm_num⟩ := Subtype.ext hy1
      rw [this, splitSqrtFun_one]
    rw [hfy, sub_self, abs_zero]; exact hδ₀.trans hδ₀_lt

private lemma splitNextPt_step_inv {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ ≤ 1 / 4)
    {y : Set.Icc (0 : ℝ) 1} (hy : splitPtInv δ₀ y) :
    splitPtInv δ₀ (splitNextPt δ₀ hδ₀ hδ₀' y) ∧
    y.1 ≤ (splitNextPt δ₀ hδ₀ hδ₀' y).1 ∧
    ((splitNextPt δ₀ hδ₀ hδ₀' y).1 = 1 ∨ y.1 + δ₀ ^ 2 ≤ (splitNextPt δ₀ hδ₀ hδ₀' y).1 ∨
      ((splitNextPt δ₀ hδ₀ hδ₀' y).1 = 1 / 2 ∧ y.1 < 1 / 2)) := by
  dsimp only [splitNextPt, splitPtInv] at hy ⊢
  have hsq_le : δ₀ ^ 2 ≤ δ₀ := by nlinarith
  split_ifs with h0 hhalf hsnap1 heq12 h1 hsnap2
  · refine ⟨Or.inr (Or.inl ⟨le_rfl, by linarith⟩), by linarith [y.2.1], Or.inr (Or.inl ?_)⟩
    rw [h0, zero_add]; exact hsq_le
  · refine ⟨Or.inr (Or.inl ⟨by linarith, le_rfl⟩), hhalf.le, Or.inr (Or.inr ⟨rfl, hhalf⟩)⟩
  · have hy_ge : δ₀ ≤ y.1 := by
      rcases hy with hy0 | ⟨hy1, _⟩ | hy2
      · exact absurd hy0 h0
      · exact hy1
      · linarith
    have hle1 : (splitSqrtFun y).1 ≤ 1 / 2 - δ₀ := le_of_not_gt hsnap1
    have hy_le : y.1 ≤ 1 / 2 - δ₀ := (splitSqrtFun_self_le y).trans hle1
    have hgap : δ₀ ^ 2 ≤ (splitSqrtFun y).1 - y.1 := by
      rw [splitSqrtFun_apply_lt hhalf]
      exact splitSqrtFun_sub_self_ge_left hδ₀ hy_ge hy_le
    refine ⟨Or.inr (Or.inl ⟨hy_ge.trans (splitSqrtFun_self_le y),
      (splitSqrtFun_lt_half_iff.mpr hhalf).le⟩),
      splitSqrtFun_self_le y, Or.inr (Or.inl (by linarith))⟩
  · refine ⟨Or.inr (Or.inr le_rfl), by linarith, Or.inr (Or.inl ?_)⟩
    rw [heq12]; linarith
  · exact ⟨Or.inr (Or.inr (by linarith)), y.2.2, Or.inl rfl⟩
  · have hy_ge : 1 / 2 + δ₀ ≤ y.1 := by
      rcases hy with hy0 | ⟨_, hy1⟩ | hy2
      · exact absurd hy0 h0
      · exact absurd (lt_of_le_of_ne hy1 heq12) hhalf
      · exact hy2
    have hle1 : (splitSqrtFun y).1 ≤ 1 - δ₀ := le_of_not_gt hsnap2
    have hy_le : y.1 ≤ 1 - δ₀ := (splitSqrtFun_self_le y).trans hle1
    have hgap : δ₀ ^ 2 ≤ (splitSqrtFun y).1 - y.1 := by
      rw [splitSqrtFun_apply_ge (by linarith)]
      exact splitSqrtFun_sub_self_ge_right hδ₀ hy_ge hy_le
    exact ⟨Or.inr (Or.inr (hy_ge.trans (splitSqrtFun_self_le y))),
      splitSqrtFun_self_le y, Or.inr (Or.inl (by linarith))⟩
  · exact ⟨Or.inr (Or.inr (by linarith)), y.2.2, Or.inl rfl⟩

private lemma splitNextPt_two_step {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ ≤ 1 / 4)
    {y : Set.Icc (0 : ℝ) 1} (hy : splitPtInv δ₀ y) :
    splitPtInv δ₀ ((splitNextPt δ₀ hδ₀ hδ₀')^[2] y) ∧
    (((splitNextPt δ₀ hδ₀ hδ₀')^[2] y).1 = 1 ∨
      y.1 + δ₀ ^ 2 ≤ ((splitNextPt δ₀ hδ₀ hδ₀')^[2] y).1) := by
  let y₁ := splitNextPt δ₀ hδ₀ hδ₀' y
  have ⟨hy1, hy1_ge, hy1_prog⟩ := splitNextPt_step_inv hδ₀ hδ₀' hy
  have ⟨hy2, hy2_ge, hy2_prog⟩ := splitNextPt_step_inv hδ₀ hδ₀' hy1
  change splitPtInv δ₀ (splitNextPt δ₀ hδ₀ hδ₀' y₁) ∧
    ((splitNextPt δ₀ hδ₀ hδ₀' y₁).1 = 1 ∨ y.1 + δ₀ ^ 2 ≤ (splitNextPt δ₀ hδ₀ hδ₀' y₁).1)
  refine ⟨hy2, ?_⟩
  rcases hy1_prog with h1_eq | h1_jump | ⟨h1_half, _⟩
  · have hy2_eq1 : (splitNextPt δ₀ hδ₀ hδ₀' y₁).1 = 1 :=
      le_antisymm (splitNextPt δ₀ hδ₀ hδ₀' y₁).2.2 (by linarith [hy2_ge])
    exact Or.inl hy2_eq1
  · exact Or.inr (h1_jump.trans hy2_ge)
  · have hnext : splitNextPt δ₀ hδ₀ hδ₀' y₁ = ⟨1 / 2 + δ₀, by linarith, by linarith⟩ := by
      dsimp only [splitNextPt]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h1_half]
    rw [hnext]
    have hsq_le : δ₀ ^ 2 ≤ δ₀ := by nlinarith
    exact Or.inr (by linarith)

private lemma exists_splitNextPt_iterate_eq_one {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀' : δ₀ ≤ 1 / 4) :
    ∃ K : ℕ, (splitNextPt δ₀ hδ₀ hδ₀')^[K] ⟨0, by norm_num⟩ = ⟨1, by norm_num⟩ := by
  let y₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hy₀ : splitPtInv δ₀ y₀ := Or.inl rfl
  have hstep : ∀ m : ℕ,
      splitPtInv δ₀ ((splitNextPt δ₀ hδ₀ hδ₀')^[2 * m] y₀) ∧
      ((splitNextPt δ₀ hδ₀ hδ₀')^[2 * m] y₀).1 = 1 ∨
      (m : ℝ) * δ₀ ^ 2 ≤ ((splitNextPt δ₀ hδ₀ hδ₀')^[2 * m] y₀).1 := by
    intro m
    induction m with
    | zero => exact Or.inr (by simp [y₀])
    | succ m ih =>
      have hinv_m : splitPtInv δ₀ ((splitNextPt δ₀ hδ₀ hδ₀')^[2 * m] y₀) := by
        clear ih
        induction m with
        | zero => exact hy₀
        | succ m ihm =>
          rw [mul_add, mul_one, add_comm, Function.iterate_add_apply]
          exact (splitNextPt_two_step hδ₀ hδ₀' ihm).1
      rw [mul_add, mul_one, add_comm (2 * m) 2, Function.iterate_add_apply]
      have ⟨_, hprog⟩ := splitNextPt_two_step hδ₀ hδ₀' hinv_m
      rcases ih with ⟨_, hm1⟩ | hle
      · refine Or.inl ⟨(splitNextPt_two_step hδ₀ hδ₀' hinv_m).1, ?_⟩
        rcases hprog with h1 | h2
        · exact h1
        · exact le_antisymm (((splitNextPt δ₀ hδ₀ hδ₀')^[2] _).2.2) (by nlinarith)
      · rcases hprog with h1 | h2
        · exact Or.inl ⟨(splitNextPt_two_step hδ₀ hδ₀' hinv_m).1, h1⟩
        · refine Or.inr ?_
          push_cast
          linarith
  let m := Nat.ceil (1 / δ₀ ^ 2) + 1
  refine ⟨2 * m, Subtype.ext ?_⟩
  rcases hstep m with ⟨_, hm1⟩ | hm_le
  · exact hm1
  · exfalso
    have hc_pos : 0 < δ₀ ^ 2 := by positivity
    have hceil : 1 / δ₀ ^ 2 ≤ (Nat.ceil (1 / δ₀ ^ 2) : ℝ) := Nat.le_ceil _
    have h1 : 1 < (m : ℝ) * δ₀ ^ 2 := by
      have hm_eq : (m : ℝ) = (Nat.ceil (1 / δ₀ ^ 2) : ℝ) + 1 := by
        simp only [m, Nat.cast_add, Nat.cast_one]
      have hmul : 1 ≤ (Nat.ceil (1 / δ₀ ^ 2) : ℝ) * δ₀ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hceil hc_pos.le
        rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
      nlinarith
    linarith [((splitNextPt δ₀ hδ₀ hδ₀')^[2 * m] y₀).2.2]

/-- The piecewise square-root map `Dynamics.splitSqrtFun` does not have neighborhood $N$-shadowing
for any $N \in \mathbb{N}$. -/
theorem not_hasNeighborhoodNShadowing_splitSqrtFun (N : ℕ) :
    ¬ HasNeighborhoodNShadowing N splitSqrtFun := by
  intro hshad
  obtain ⟨δ, hδ_pos, hδ_shad⟩ :=
    hasNeighborhoodNShadowing_iff_pairwise_dist.mp hshad (1 / 4) (by norm_num)
  let δ₀ : ℝ := min (δ / 2) (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_right _ _
  have hδ₀_lt : δ₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let x : ℕ → Set.Icc (0 : ℝ) 1 := fun i ↦ (splitNextPt δ₀ hδ₀_pos hδ₀_le)^[i] ⟨0, by norm_num⟩
  have hx : IsDeltaPseudoOrbit splitSqrtFun δ x := fun i ↦ by
    dsimp only [x]
    rw [Function.iterate_succ_apply']
    exact dist_splitSqrtFun_splitNextPt hδ₀_pos hδ₀_le hδ₀_lt _
  obtain ⟨A, _, _, hpair, hA⟩ := hδ_shad x hx
  obtain ⟨a, haA, ha0⟩ := hA 0
  have ha_lt : a.1 < 1 / 4 := by
    rw [Function.iterate_zero_apply, dist_Icc_eq_abs] at ha0
    have h0 : (x 0).1 = 0 := rfl
    rw [h0, sub_zero, abs_of_nonneg a.2.1] at ha0
    exact ha0
  have hA_lt_half : ∀ z ∈ A, z.1 < 1 / 2 := fun z hz ↦ by
    have hza : dist z a < 1 / 4 := hpair z hz a haA
    rw [dist_Icc_eq_abs] at hza
    linarith [(abs_sub_lt_iff.mp hza).1]
  obtain ⟨K, hK⟩ := exists_splitNextPt_iterate_eq_one hδ₀_pos hδ₀_le
  obtain ⟨z, hzA, hzK⟩ := hA K
  have hfz_lt : (splitSqrtFun^[K] z).1 < 1 / 2 :=
    splitSqrtFun_iterate_lt_half (hA_lt_half z hzA) K
  have hxK : (x K).1 = 1 := congrArg Subtype.val hK
  rw [dist_Icc_eq_abs, hxK] at hzK
  linarith [(abs_sub_lt_iff.mp hzK).2]

/-- The piecewise square-root map `Dynamics.splitSqrtFun` does not have the shadowing property. -/
theorem not_hasShadowing_splitSqrtFun : ¬ HasShadowing splitSqrtFun :=
  mt hasNeighborhoodNShadowing_one_iff_hasShadowing.mpr
    (not_hasNeighborhoodNShadowing_splitSqrtFun 1)

end SplitSqrtExample

/-! ### Section 4: Infinite specification, neighborhood $2$-shadowing, and mixing -/

section SpecificationAndMixing

/-- **Infinite-segment specification lemma**: on a compact pseudometric space, a continuous map
with `Dynamics.HasOrbitSpecification` admits a single point simultaneously tracking any countable
sequence of orbits on intervals $[j_s, k_s]$ separated by gaps $j_{s+1} - k_s \ge M$. -/
theorem HasOrbitSpecification.infinite_of_compactSpace {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) (hspec : HasOrbitSpecification f) :
    ∀ η > 0, ∃ M > 0, ∀ (y : ℕ → X) (j k : ℕ → ℕ),
      (∀ s : ℕ, j s ≤ k s) →
      (∀ s : ℕ, k s + M ≤ j (s + 1)) →
      ∃ z : X, ∀ s i : ℕ, j s ≤ i → i ≤ k s → dist (f^[i] z) (f^[i] (y s)) < η :=
  PaperLib.Dynamics.hasInfiniteOrbitSpecification_iff_exists_gap.mp
    (PaperLib.Dynamics.hasInfiniteOrbitSpecification_of_hasOrbitSpecification hf hspec)

/-- **Infinite-segment specification lemma** for `Dynamics.HasSpecification` on a compact
pseudometric space. -/
theorem HasSpecification.infinite_of_compactSpace {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) (hspec : HasSpecification f) :
    ∀ η > 0, ∃ M > 0, ∀ (y : ℕ → X) (j k : ℕ → ℕ),
      (∀ s : ℕ, j s ≤ k s) →
      (∀ s : ℕ, k s + M ≤ j (s + 1)) →
      ∃ z : X, ∀ s i : ℕ, j s ≤ i → i ≤ k s → dist (f^[i] z) (f^[i] (y s)) < η :=
  (HasSpecification.hasOrbitSpecification hspec).infinite_of_compactSpace hf

private lemma spec_interval_shadow {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hsurj : Surjective f) {M : ℕ} {ε : ℝ} {x : ℕ → X}
    (hM : ∀ (y : ℕ → X) (j k : ℕ → ℕ), (∀ s : ℕ, j s ≤ k s) → (∀ s : ℕ, k s + M ≤ j (s + 1)) →
      ∃ z : X, ∀ s i : ℕ, j s ≤ i → i ≤ k s → dist (f^[i] z) (f^[i] (y s)) < ε / 2)
    (hdrift : ∀ (s r : ℕ), r ≤ 2 * M → dist (f^[r] (x s)) (x (s + r)) < ε / 2)
    (a b : ℕ → ℕ) (ha0 : a 0 = 0) (hab : ∀ s : ℕ, a s ≤ b s)
    (hlen : ∀ s : ℕ, b s - a s ≤ 2 * M) (hgap : ∀ s : ℕ, b s + M ≤ a (s + 1)) :
    ∃ z : X, dist z (x 0) < ε / 2 ∧ ∀ s i : ℕ, a s ≤ i → i ≤ b s → dist (f^[i] z) (x i) < ε := by
  choose y hy using fun s : ℕ ↦ (hsurj.iterate (a s)) (x (a s))
  obtain ⟨z, hz⟩ := hM y a b hab hgap
  refine ⟨z, ?_, fun s i hai hib ↦ ?_⟩
  · have hz0 := hz 0 0 (by omega) (Nat.zero_le _)
    have hy0 : y 0 = x 0 := by simpa only [ha0, Function.iterate_zero_apply] using hy 0
    simpa only [Function.iterate_zero_apply, hy0] using hz0
  · have hz_si := hz s i hai hib
    have hiter : f^[i] (y s) = f^[i - a s] (x (a s)) := by
      rw [← hy s, ← Function.iterate_add_apply, Nat.sub_add_cancel hai]
    have hdr := hdrift (a s) (i - a s) ((Nat.sub_le_sub_right hib (a s)).trans (hlen s))
    rw [Nat.add_sub_cancel' hai] at hdr
    rw [hiter] at hz_si
    linarith [dist_triangle (f^[i] z) (f^[i - a s] (x (a s))) (x i)]

/-- Every continuous surjective map on a compact pseudometric space satisfying
`Dynamics.HasOrbitSpecification` has the neighborhood $2$-shadowing property. -/
theorem HasOrbitSpecification.hasNeighborhoodNShadowing_two_of_compactSpace {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f)
    (hsurj : Surjective f) (hspec : HasOrbitSpecification f) :
    HasNeighborhoodNShadowing 2 f := by
  refine hasNeighborhoodNShadowing_two_of_exists_pair fun ε hε ↦ ?_
  obtain ⟨M, hM_pos, hM⟩ := hspec.infinite_of_compactSpace hf (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_delta_iterate_lt_of_compact hf (half_pos hε) (2 * M)
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hdrift : ∀ (s r : ℕ), r ≤ 2 * M → dist (f^[r] (x s)) (x (s + r)) < ε / 2 :=
    fun s r hr ↦ hδ x s (fun t _ ↦ hx (s + t)) r hr
  let j : ℕ → ℕ := fun s ↦ 2 * s * M
  let k : ℕ → ℕ := fun s ↦ j s + M
  let p : ℕ → ℕ := fun s ↦ if s = 0 then 0 else k s
  let q : ℕ → ℕ := fun s ↦ j (s + 1)
  have hj_succ : ∀ s : ℕ, j (s + 1) = 2 * s * M + 2 * M := fun s ↦ by dsimp only [j]; ring
  obtain ⟨z, hz0, hz⟩ := spec_interval_shadow hsurj hM hdrift j k (by simp [j])
    (fun s ↦ by dsimp only [j, k]; omega)
    (fun s ↦ by dsimp only [j, k]; omega)
    (fun s ↦ by dsimp only [k]; rw [hj_succ s]; dsimp only [j]; omega)
  obtain ⟨w, hw0, hw⟩ := spec_interval_shadow hsurj hM hdrift p q rfl
    (fun s ↦ by
      dsimp only [p, q, k]
      split_ifs with hs0
      · exact Nat.zero_le _
      · rw [hj_succ s]; dsimp only [j]; omega)
    (fun s ↦ by
      dsimp only [p, q, k]
      split_ifs with hs0
      · subst hs0; rw [hj_succ 0]; omega
      · rw [hj_succ s]; dsimp only [j]; omega)
    (fun s ↦ by
      dsimp only [p, q, k]
      rw [ite_eq_right (Nat.succ_ne_zero s)])
  refine ⟨z, w, (dist_triangle z (x 0) w).trans_lt ?_, fun i ↦ ?_⟩
  · rw [dist_comm (x 0) w]
    linarith
  · let s : ℕ := i / (2 * M)
    have hmod : i = 2 * s * M + i % (2 * M) := by
      have hdm := Nat.div_add_mod i (2 * M)
      have hmul : 2 * M * s = 2 * s * M := by ring
      dsimp only [s] at hmul ⊢
      omega
    have hrem : i % (2 * M) < 2 * M := Nat.mod_lt i (by omega)
    by_cases hr : i % (2 * M) ≤ M
    · exact Or.inl (hz s i (by dsimp only [j]; omega) (by dsimp only [j, k]; omega))
    · refine Or.inr (hw s i ?_ ?_)
      · dsimp only [p, k, j]
        split_ifs
        · exact Nat.zero_le i
        · omega
      · dsimp only [q]
        rw [hj_succ s]
        omega

/-- Every continuous surjective map on a compact pseudometric space satisfying
`Dynamics.HasSpecification` has the neighborhood $2$-shadowing property. -/
theorem HasSpecification.hasNeighborhoodNShadowing_two_of_compactSpace {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f)
    (hsurj : Surjective f) (hspec : HasSpecification f) :
    HasNeighborhoodNShadowing 2 f :=
  (HasSpecification.hasOrbitSpecification hspec).hasNeighborhoodNShadowing_two_of_compactSpace
    hf hsurj

/-- Every continuous topologically weakly mixing map with dense small periodic sets and neighborhood
$N$-shadowing (for some $N \in \mathbb{N}$) on a Hausdorff pseudometric space is topologically
mixing. -/
theorem HasNeighborhoodNShadowing.isTopologicallyMixing_of_weaklyMixing_denseSmallPeriodicSets
    {X : Type*} [PseudoMetricSpace X] [T2Space X] {f : X → X}
    (hf : Continuous f) (hwm : IsTopologicallyWeaklyMixing f)
    (hdsp : HasDenseSmallPeriodicSets f) {N : ℕ} (hshad : HasNeighborhoodNShadowing N f) :
    IsTopologicallyMixing f := by
  rw [isTopologicallyMixing_iff]
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨r₁, hr₁, hballU⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨r₂, hr₂, hballV⟩ := Metric.isOpen_iff.mp hV v hv
  let ε : ℝ := min r₁ r₂ / 3
  have hε : 0 < ε := by positivity
  have hU3 : Metric.ball u (3 * ε) ⊆ U := fun w hw ↦ hballU <| by
    rw [Metric.mem_ball] at hw ⊢
    exact hw.trans_le (by dsimp only [ε]; linarith [min_le_left r₁ r₂])
  have hV3 : Metric.ball v (3 * ε) ⊆ V := fun w hw ↦ hballV <| by
    rw [Metric.mem_ball] at hw ⊢
    exact hw.trans_le (by dsimp only [ε]; linarith [min_le_right r₁ r₂])
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨γ₀, hγ₀, hshad_γ₀⟩ :=
    hasNeighborhoodNShadowing_iff_pairwise_dist.mp hshad (δ / 2) (half_pos hδ)
  let γ : ℝ := min γ₀ (δ / 2)
  have hγ : 0 < γ := lt_min hγ₀ (half_pos hδ)
  have hγ_le_γ₀ : γ ≤ γ₀ := min_le_left _ _
  have hγ_le_δ2 : γ ≤ δ / 2 := min_le_right _ _
  obtain ⟨A, ⟨a₀, ha₀⟩, _, hAsub, n, hn, hAn⟩ :=
    hdsp (Metric.ball u (γ / 4)) Metric.isOpen_ball (Metric.nonempty_ball.mpr (by positivity))
  have hfn_a₀ : f^[n] a₀ ∈ A := hAn ▸ mem_image_of_mem _ ha₀
  let aSeq : ℕ → X := fun k ↦ f^[k % n] a₀
  have haSeq_po : IsDeltaPseudoOrbit f γ aSeq := by
    intro k
    dsimp only [aSeq]
    have hlt : k % n < n := Nat.mod_lt k hn
    rcases Nat.lt_or_eq_of_le (Nat.add_one_le_of_lt hlt) with hsucc_lt | hsucc_eq
    · have hmod : (k + 1) % n = k % n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hsucc_lt]
      rw [hmod, Function.iterate_succ_apply', dist_self]
      exact hγ
    · have hmod : (k + 1) % n = 0 := by
        by_cases hn1 : n = 1
        · subst hn1; omega
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), hsucc_eq, Nat.mod_self]
      have hf_eq : f (f^[k % n] a₀) = f^[n] a₀ := by
        rw [← Function.iterate_succ_apply' f (k % n) a₀, Nat.succ_eq_add_one, hsucc_eq]
      rw [hmod, Function.iterate_zero_apply, hf_eq]
      have hd1 : dist (f^[n] a₀) u < γ / 4 := Metric.mem_ball.mp (hAsub hfn_a₀)
      have hd2 : dist a₀ u < γ / 4 := Metric.mem_ball.mp (hAsub ha₀)
      exact (dist_triangle _ u _).trans_lt (by rw [dist_comm u a₀]; linarith)
  obtain ⟨m, hm_pos, hm⟩ :=
    IsTopologicallyWeaklyMixing.exists_nat_forall_lt_inter_nonempty hwm hf
      Metric.isOpen_ball (Metric.nonempty_ball.mpr (by positivity : 0 < γ / 4))
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hε) n
  refine ⟨m, fun l hl ↦ ?_⟩
  let s : ℕ := (l - m) / n
  let j₀ : ℕ := (l - m) % n
  have hj₀_lt : j₀ < n := Nat.mod_lt _ hn
  have hl_eq : l = m + j₀ + s * n := by
    have hdm := Nat.div_add_mod (l - m) n
    rw [mul_comm n] at hdm
    dsimp only [s, j₀]
    omega
  obtain ⟨z₀, hz₀_u, hz₀_v⟩ := hm j₀ hj₀_lt
  let y : ℕ → X := fun t ↦ if t < s * n then aSeq t else f^[t - s * n] z₀
  have hy_po : IsDeltaPseudoOrbit f γ₀ y := by
    intro t
    refine lt_of_lt_of_le ?_ hγ_le_γ₀
    dsimp only [y]
    by_cases ht1 : t + 1 < s * n
    · rw [ite_eq_left (by omega), ite_eq_left ht1]
      exact haSeq_po t
    · by_cases ht : t < s * n
      · have htsn : t + 1 = s * n := by omega
        rw [ite_eq_left ht, ite_eq_right ht1, htsn, Nat.sub_self, Function.iterate_zero_apply]
        have hmod1 : (t + 1) % n = 0 := by rw [htsn, Nat.mul_mod_left]
        have hsucc_eq : t % n + 1 = n := by
          have h1 : (t % n + 1) % n = 0 := by
            rwa [Nat.mod_add_mod]
          have hlt := Nat.mod_lt t hn
          by_contra hne
          have hlt' : t % n + 1 < n := by omega
          rw [Nat.mod_eq_of_lt hlt'] at h1
          omega
        change dist (f (aSeq t)) z₀ < γ
        dsimp only [aSeq]
        have hf_eq : f (f^[t % n] a₀) = f^[n] a₀ := by
          rw [← Function.iterate_succ_apply' f (t % n) a₀, Nat.succ_eq_add_one, hsucc_eq]
        rw [hf_eq]
        have hd1 : dist (f^[n] a₀) u < γ / 4 := Metric.mem_ball.mp (hAsub hfn_a₀)
        have hd2 : dist z₀ u < γ / 4 := Metric.mem_ball.mp hz₀_u
        exact (dist_triangle _ u _).trans_lt (by rw [dist_comm u z₀]; linarith)
      · rw [ite_eq_right ht, ite_eq_right (by omega),
          show t + 1 - s * n = (t - s * n) + 1 by omega, Function.iterate_succ_apply', dist_self]
        exact hγ
  obtain ⟨K, _, _, hKpair, hKy⟩ := hshad_γ₀ y hy_po
  obtain ⟨b, hbK, hb0⟩ := hKy 0
  have hy0_u : dist (y 0) u < γ / 4 := by
    dsimp only [y]
    split_ifs with h0
    · simpa only [aSeq, Nat.zero_mod, Function.iterate_zero_apply] using
        Metric.mem_ball.mp (hAsub ha₀)
    · simpa only [Nat.zero_sub, Function.iterate_zero_apply] using Metric.mem_ball.mp hz₀_u
  have hKU : K ⊆ U := fun w hwK ↦ hU3 <| Metric.mem_ball.mpr <| by
    have hwb : dist w b < δ / 2 := hKpair w hwK b hbK
    rw [Function.iterate_zero_apply] at hb0
    dsimp only [δ] at hwb hb0 hγ_le_δ2
    linarith [dist_triangle w b (y 0), dist_triangle w (y 0) u]
  obtain ⟨x_hit, hxK, hx_hit⟩ := hKy l
  have hyl : y l = f^[m + j₀] z₀ := by
    dsimp only [y]
    rw [ite_eq_right (by omega), show l - s * n = m + j₀ by omega]
  rw [hyl] at hx_hit
  have hv_hit : f^[l] x_hit ∈ V := hV3 <| Metric.mem_ball.mpr <| by
    have h1 : dist (f^[m + j₀] z₀) v < ε := Metric.mem_ball.mp hz₀_v
    dsimp only [δ] at hx_hit
    linarith [dist_triangle (f^[l] x_hit) (f^[m + j₀] z₀) v]
  exact ⟨f^[l] x_hit, mem_image_of_mem _ (hKU hxK), hv_hit⟩

end SpecificationAndMixing

end Papers.arxiv_2509_04312.Dynamics
