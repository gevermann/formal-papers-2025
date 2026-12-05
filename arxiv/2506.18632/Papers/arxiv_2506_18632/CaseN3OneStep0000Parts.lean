module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18632.CaseN3OneStep1000

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case `n = 3`: One-Step `0000` Cylinder Helpers and Cases `k = 0, 1`

Supporting local-window rules, bit-evaluation lemmas, and `firstOpenSet (-2) 0`/`1` partition
lower bounds for the `(0, 0, 0, 0)` transition in `CaseN3OneStep0000`. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section OneStep0000PartsN3

/-- Local-window update rules when `z` begins with `(0, 0, 0, 0)` for `n = 3`. -/
theorem nextBoundarySeq3_zero_0000_ge_neg_one {z : ℕ → Bool}
    (u : NoiseLayer) {a' : ℤ} {m : ℕ} (hi : -1 ≤ a' - (m : ℤ)) :
    nextBoundarySeq3 z 0 u a' m = decide (u (a' - (m : ℤ)) = .forceOne) :=
  nextBoundarySeq3_zero_eq_decide_forceOne_of_ge_neg_one hi

theorem nextBoundarySeq3_zero_0000_m23 {z : ℕ → Bool}
    (hz3 : z 3 = false) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    (u : NoiseLayer) {a' : ℤ} {m : ℕ} (hi : a' - (m : ℤ) = -2 ∨ a' - (m : ℤ) = -3) :
    nextBoundarySeq3 z 0 u a' m = decide (u (a' - (m : ℤ)) ≠ .forceZero) := by
  refine nextBoundarySeq3_zero_eq_decide_ne_forceZero_of_all_zero fun k ↦ ?_
  have hle : a' - (m : ℤ) + (k.1 : ℤ) ≤ 0 := by omega
  rw [padRight_of_le hle]
  have hk_val : (0 - (a' - (m : ℤ) + (k.1 : ℤ))).toNat = 0 ∨
      (0 - (a' - (m : ℤ) + (k.1 : ℤ))).toNat = 1 ∨
      (0 - (a' - (m : ℤ) + (k.1 : ℤ))).toNat = 2 ∨
      (0 - (a' - (m : ℤ) + (k.1 : ℤ))).toNat = 3 := by omega
  rcases hk_val with h | h | h | h <;> rw [h] <;> simp [hz0, hz1, hz2, hz3]

theorem nextBoundarySeq3_zero_0000_force {z : ℕ → Bool} (u : NoiseLayer) (a' : ℤ) (m : ℕ) :
    (u (a' - (m : ℤ)) = .forceOne → nextBoundarySeq3 z 0 u a' m = true) ∧
    (u (a' - (m : ℤ)) = .forceZero → nextBoundarySeq3 z 0 u a' m = false) := by
  rw [nextBoundarySeq3_zero_eval]
  constructor
  · intro h1; rw [h1]; simp
  · intro h0; rw [h0]; simp

theorem rightBaseN3_of_0000 {z : ℕ → Bool} (hz1 : z 1 = false) (hz0 : z 0 = false) :
    rightBaseN3 z = -2 := rightBaseN3_of_1000 hz1 hz0

theorem n3EvalCost_ge_min {z' : ℕ → Bool} {dS1 d1000 d0000 : ℝ}
    (hd0 : d0000 ≤ dS1) :
    min d0000 d1000 ≤ n3EvalCost z' dS1 d1000 d0000 := by
  rw [n3EvalCost_eq]
  split_ifs
  · exact le_trans (min_le_left _ _) hd0
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem n3EvalCost_ge_1000 {z' : ℕ → Bool} (hz'3 : z' 3 = true)
    {dS1 d1000 d0000 : ℝ} (hd1 : d1000 ≤ dS1) :
    d1000 ≤ n3EvalCost z' dS1 d1000 d0000 := by
  rw [n3EvalCost_eq, hz'3]
  simp only [↓reduceIte]
  split_ifs
  · exact hd1
  · exact le_rfl

theorem n3StepInc_of_bits {z : ℕ → Bool} {u : NoiseLayer} {b' : ℤ}
    (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    (ha' : nextRightBoundary3 z 0 u = b')
    (hb2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false)
    (hb1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false)
    (hb0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false) :
    n3StepInc z 0 u = (b' : ℝ) := by
  rw [n3StepInc_def]; dsimp only
  rw [modPos3_eq, modPos3_eq, hb2, hb1, hb0, ha', modOffset3_of_x000 hz2 hz1 hz0]
  simp

theorem eval_0000_S1_0 {z : ℕ → Bool} {u : NoiseLayer} {b' : ℤ}
    (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    (ha' : nextRightBoundary3 z 0 u = b')
    (hb0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = true)
    (c : ℝ) (hbc : (b' : ℝ) + 1 = c) (dS1 d1000 d0000 : ℝ) :
    n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
      dS1 d1000 d0000 = c + dS1 := by
  have h1 : n3StepInc z 0 u = c := by
    rw [n3StepInc_def]; dsimp only
    rw [modPos3_eq, modPos3_eq, hb0, ha', modOffset3_of_x000 hz2 hz1 hz0]; simp; linarith
  have h2 : n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u)) dS1 d1000 d0000 =
      dS1 := by
    rw [n3EvalCost_eq, hb0]; simp
  rw [h1, h2]

theorem eval_0000_S1_1 {z : ℕ → Bool} {u : NoiseLayer} {b' : ℤ}
    (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    (ha' : nextRightBoundary3 z 0 u = b')
    (hb0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false)
    (hb1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = true)
    (c : ℝ) (hbc : (b' : ℝ) = c) (dS1 d1000 d0000 : ℝ) :
    n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
      dS1 d1000 d0000 = c + dS1 := by
  have h1 : n3StepInc z 0 u = c := by
    rw [n3StepInc_def]; dsimp only
    rw [modPos3_eq, modPos3_eq, hb0, hb1, ha', modOffset3_of_x000 hz2 hz1 hz0]; simp; linarith
  have h2 : n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u)) dS1 d1000 d0000 =
      dS1 := by
    rw [n3EvalCost_eq, hb1]; simp
  rw [h1, h2]

theorem eval_0000_S1_2 {z : ℕ → Bool} {u : NoiseLayer} {b' : ℤ}
    (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    (ha' : nextRightBoundary3 z 0 u = b')
    (hb0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false)
    (hb1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false)
    (hb2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = true)
    (c : ℝ) (hbc : (b' : ℝ) - 1 = c) (dS1 d1000 d0000 : ℝ) :
    n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
      dS1 d1000 d0000 = c + dS1 := by
  have h1 : n3StepInc z 0 u = c := by
    rw [n3StepInc_def]; dsimp only
    rw [modPos3_eq, modPos3_eq, hb0, hb1, hb2, ha', modOffset3_of_x000 hz2 hz1 hz0]; simp; linarith
  have h2 : n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u)) dS1 d1000 d0000 =
      dS1 := by
    rw [n3EvalCost_eq, hb2]; simp
  rw [h1, h2]

theorem eval_0000_1000 {z : ℕ → Bool} {u : NoiseLayer} {b' : ℤ}
    (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    (ha' : nextRightBoundary3 z 0 u = b')
    (hb0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false)
    (hb1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false)
    (hb2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false)
    (hb3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = true)
    (c : ℝ) (hbc : (b' : ℝ) = c) (dS1 d1000 d0000 : ℝ) :
    n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
      dS1 d1000 d0000 = c + d1000 := by
  have h1 : n3StepInc z 0 u = c := hbc ▸ n3StepInc_of_bits hz2 hz1 hz0 ha' hb2 hb1 hb0
  have h2 : n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u)) dS1 d1000 d0000 =
      d1000 := by
    rw [n3EvalCost_eq, hb2, hb1, hb0, hb3]; simp
  rw [h1, h2]

theorem eval_0000_0000 {z : ℕ → Bool} {u : NoiseLayer} {b' : ℤ}
    (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    (ha' : nextRightBoundary3 z 0 u = b')
    (hb0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false)
    (hb1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false)
    (hb2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false)
    (hb3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = false)
    (c : ℝ) (hbc : (b' : ℝ) = c) (dS1 d1000 d0000 : ℝ) :
    n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
      dS1 d1000 d0000 = c + d0000 := by
  have h1 : n3StepInc z 0 u = c := hbc ▸ n3StepInc_of_bits hz2 hz1 hz0 ha' hb2 hb1 hb0
  have h2 : n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u)) dS1 d1000 d0000 =
      d0000 := by
    rw [n3EvalCost_eq, hb2, hb1, hb0, hb3]; simp
  rw [h1, h2]

theorem eval_0000_min {z : ℕ → Bool} {u : NoiseLayer} {b' : ℤ}
    (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    (ha' : nextRightBoundary3 z 0 u = b')
    (hb0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false)
    (hb1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false)
    (hb2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false)
    (c : ℝ) (hbc : (b' : ℝ) = c) {dS1 d1000 d0000 : ℝ} (hd0 : d0000 ≤ dS1) :
    c + min d0000 d1000 ≤
      n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
        dS1 d1000 d0000 := by
  have h1 : n3StepInc z 0 u = c := hbc ▸ n3StepInc_of_bits hz2 hz1 hz0 ha' hb2 hb1 hb0
  have h2 := n3EvalCost_ge_min (z' := nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
    (d1000 := d1000) hd0
  linarith

theorem sum_le_setIntegral_0000 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {k : ℕ} {g : NoiseLayer → ℝ}
    (hg : IntegrableOn g (firstOpenSet (-2) k) (noiseLayerMeasure ε₀ ε₁ h))
    (ps : List (List (ℤ × Set LocalNoise) × ℝ))
    (hnd : ∀ p ∈ ps, (p.1.map Prod.fst).Nodup)
    (hdisj : (ps.map fun p ↦ cylOfList p.1).Pairwise Disjoint)
    (hcov : (⋃ p ∈ ps, cylOfList p.1) = firstOpenSet (-2) k)
    (hlb : ∀ p ∈ ps, ∀ u ∈ cylOfList p.1, p.2 ≤ g u) :
    (ps.map fun p ↦ p.2 * (p.1.map fun q ↦ (noisePMF ε₀ ε₁ h).toMeasure.real q.2).prod).sum ≤
      ∫ u in firstOpenSet (-2) k, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  have hsum := sum_le_setIntegral_of_cylPartition hg ps hdisj hcov hlb
  have hmap :
      (ps.map fun p ↦ p.2 * (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList p.1)) =
      ps.map fun p ↦ p.2 * (p.1.map fun q ↦ (noisePMF ε₀ ε₁ h).toMeasure.real q.2).prod :=
    List.map_congr_left fun p hp ↦ by rw [noiseLayerMeasure_cylOfList_real h p.1 (hnd p hp)]
  rwa [← hmap]

theorem setIntegral_firstOpen_zero_0000_le {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {z : ℕ → Bool} (hz3 : z 3 = false) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    {g : NoiseLayer → ℝ} (hg : IntegrableOn g (firstOpenSet (-2) 0) (noiseLayerMeasure ε₀ ε₁ h))
    (dS1 d1000 d0000 : ℝ) (hd0 : d0000 ≤ dS1) (hd1 : d1000 ≤ dS1)
    (hstep : ∀ u ∈ firstOpenSet (-2) 0,
      n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
        dS1 d1000 d0000 ≤ g u) :
    let dmin := min d0000 d1000
    rParam ε₀ ε₁ *
      ((-1 + dS1) * (1 - ε₀) + (-2 + dS1) * (ε₀ * (1 - ε₀)) +
       (-3 + dS1) * (ε₀ ^ 2 * ε₁) + (-3 + d1000) * (ε₀ ^ 2 * rParam ε₀ ε₁ * ε₁) +
       (-3 + dmin) * (ε₀ ^ 2 * rParam ε₀ ε₁ * (1 - ε₁)) +
       (-2 + d1000) * (ε₀ ^ 3 * ε₁) + (-2 + d0000) * ε₀ ^ 4 +
       (-2 + dmin) * (ε₀ ^ 3 * rParam ε₀ ε₁)) ≤
      ∫ u in firstOpenSet (-2) 0, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let dmin := min d0000 d1000
  let ne0 : Set LocalNoise := {y | y ≠ .forceZero}
  let ne1 : Set LocalNoise := {y | y ≠ .forceOne}
  let c1 : List (ℤ × Set LocalNoise) := [(-2, ne0), (-1, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) := [(-2, {.forceZero}), (-3, ne0), (-1, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(-2, {.forceZero}), (-3, {.forceZero}), (-4, {.forceOne}), (-1, {.openSite})]
  let c4 : List (ℤ × Set LocalNoise) :=
    [(-2, {.forceZero}), (-3, {.forceZero}), (-4, {.openSite}), (-5, {.forceOne}),
     (-1, {.openSite})]
  let c5 : List (ℤ × Set LocalNoise) :=
    [(-2, {.forceZero}), (-3, {.forceZero}), (-4, {.openSite}), (-5, ne1), (-1, {.openSite})]
  let c6 : List (ℤ × Set LocalNoise) :=
    [(-2, {.forceZero}), (-3, {.forceZero}), (-4, {.forceZero}), (-5, {.forceOne}),
     (-1, {.openSite})]
  let c7 : List (ℤ × Set LocalNoise) :=
    [(-2, {.forceZero}), (-3, {.forceZero}), (-4, {.forceZero}), (-5, {.forceZero}),
     (-1, {.openSite})]
  let c8 : List (ℤ × Set LocalNoise) :=
    [(-2, {.forceZero}), (-3, {.forceZero}), (-4, {.forceZero}), (-5, {.openSite}),
     (-1, {.openSite})]
  let ps : List (List (ℤ × Set LocalNoise) × ℝ) :=
    [(c1, -1 + dS1), (c2, -2 + dS1), (c3, -3 + dS1), (c4, -3 + d1000),
     (c5, -3 + dmin), (c6, -2 + d1000), (c7, -2 + d0000), (c8, -2 + dmin)]
  have hcov : (⋃ p ∈ ps, cylOfList p.1) = firstOpenSet (-2) 0 := by
    ext u
    simp only [ps, c1, c2, c3, c4, c5, c6, c7, c8, ne0, ne1, List.mem_cons, List.not_mem_nil,
      or_false, Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons,
      cylOfList_nil, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ,
      and_true, firstOpenSet_def, Nat.not_lt_zero, IsEmpty.forall_iff, Int.ofNat_zero, add_zero]
    refine ⟨fun hu ↦ ⟨fun _ ↦ trivial, ?_⟩, fun ⟨_, hop⟩ ↦ ?_⟩
    · rcases hu with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
      · exact h1.2
      · exact h2.2.2
      · exact h3.2.2.2
      · exact h4.2.2.2.2
      · exact h5.2.2.2.2
      · exact h6.2.2.2.2
      · exact h7.2.2.2.2
      · exact h8.2.2.2.2
    · have hop' : u (-1) = .openSite := by simpa using hop
      cases h2 : u (-2) <;> cases h3 : u (-3) <;> cases h4 : u (-4) <;> cases h5 : u (-5) <;>
        simp_all
  have hdisj : (ps.map fun p ↦ cylOfList p.1).Pairwise Disjoint := by
    dsimp only [ps]
    refine pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_
      (pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_
        (pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_
          (pairwise_cylOfList_cons ?_ (by simp)))))))
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact disj_cylOfList (-2) disj_zero_neZero.symm (by simp [c1, ne0])
          (by simp [c2, c3, c4, c5, c6, c7, c8])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact disj_cylOfList (-3) disj_zero_neZero.symm (by simp [c2, ne0])
          (by simp [c3, c4, c5, c6, c7, c8])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact disj_cylOfList (-4) disj_open_one.symm (by simp [c3]) (by simp [c4])
      · exact disj_cylOfList (-4) disj_open_one.symm (by simp [c3]) (by simp [c5])
      · exact disj_cylOfList (-4) disj_one_zero (by simp [c3]) (by simp [c6])
      · exact disj_cylOfList (-4) disj_one_zero (by simp [c3]) (by simp [c7])
      · exact disj_cylOfList (-4) disj_one_zero (by simp [c3]) (by simp [c8])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact disj_cylOfList (-5) disj_one_neOne (by simp [c4]) (by simp [c5, ne1])
      · exact disj_cylOfList (-4) disj_open_zero (by simp [c4]) (by simp [c6])
      · exact disj_cylOfList (-4) disj_open_zero (by simp [c4]) (by simp [c7])
      · exact disj_cylOfList (-4) disj_open_zero (by simp [c4]) (by simp [c8])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact disj_cylOfList (-4) disj_open_zero (by simp [c5]) (by simp [c6, c7, c8])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact disj_cylOfList (-5) disj_one_zero (by simp [c6]) (by simp [c7])
      · exact disj_cylOfList (-5) disj_open_one.symm (by simp [c6]) (by simp [c8])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      exact disj_cylOfList (-5) disj_open_zero.symm (by simp [c7]) (by simp [c8])
  have hnd : ∀ p ∈ ps, (p.1.map Prod.fst).Nodup := fun p hp ↦ by
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hlb : ∀ p ∈ ps, ∀ u ∈ cylOfList p.1, p.2 ≤ g u := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet (-2) 0 := by rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    have hb : rightBaseN3 z = -2 := rightBaseN3_of_0000 hz1 hz0
    have ha' : nextRightBoundary3 z 0 u = -2 := by
      have := nextRightBoundary3_zero_eq_of_firstOpen_rightBase (hb ▸ hfo)
      rw [hb] at this; exact this
    have hm2 : ∀ {m : ℕ}, (-2 : ℤ) - (m : ℤ) = -2 ∨ (-2 : ℤ) - (m : ℤ) = -3 →
        nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) m =
          decide (u ((-2 : ℤ) - (m : ℤ)) ≠ .forceZero) := fun {m} hi ↦ by
      rw [ha']; exact nextBoundarySeq3_zero_0000_m23 hz3 hz2 hz1 hz0 u hi
    have hge := n3_step_ge_neg_three z 0 u
    have hstep_u := hstep u hfo
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [c1, c2, c3, c4, c5, c6, c7, c8, ne0, ne1, cylOfList_cons, cylOfList_nil,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true] at hu
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = true := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_true hu.1
      dsimp only
      linarith [eval_0000_S1_0 hz2 hz1 hz0 ha' hz'0 (-1) (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.1)
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = true := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_true hu.2.1
      dsimp only
      linarith [eval_0000_S1_1 hz2 hz1 hz0 ha' hz'0 hz'1 (-2) (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.1)
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_false (not_not.mpr hu.2.1)
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = true :=
        (nextBoundarySeq3_zero_0000_force u (nextRightBoundary3 z 0 u) 2).1
          (by rw [ha']; exact hu.2.2.1)
      dsimp only
      linarith [eval_0000_S1_2 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 (-3) (by norm_num) dS1 d1000 d0000]
    · have hz'3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = true :=
        (nextBoundarySeq3_zero_0000_force u (nextRightBoundary3 z 0 u) 3).1
          (by rw [ha']; exact hu.2.2.2.1)
      dsimp only; linarith [n3EvalCost_ge_1000 hz'3 (d0000 := d0000) hd1]
    · dsimp only
      linarith [n3EvalCost_ge_min (z' := nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
        (d1000 := d1000) hd0]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.1)
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_false (not_not.mpr hu.2.1)
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false :=
        (nextBoundarySeq3_zero_0000_force u (nextRightBoundary3 z 0 u) 2).2
          (by rw [ha']; exact hu.2.2.1)
      have hz'3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = true :=
        (nextBoundarySeq3_zero_0000_force u (nextRightBoundary3 z 0 u) 3).1
          (by rw [ha']; exact hu.2.2.2.1)
      dsimp only
      linarith [eval_0000_1000 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 hz'3 (-2) (by norm_num)
        dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.1)
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_false (not_not.mpr hu.2.1)
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false :=
        (nextBoundarySeq3_zero_0000_force u (nextRightBoundary3 z 0 u) 2).2
          (by rw [ha']; exact hu.2.2.1)
      have hz'3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = false :=
        (nextBoundarySeq3_zero_0000_force u (nextRightBoundary3 z 0 u) 3).2
          (by rw [ha']; exact hu.2.2.2.1)
      dsimp only
      linarith [eval_0000_0000 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 hz'3 (-2) (by norm_num)
        dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.1)
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_false (not_not.mpr hu.2.1)
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false :=
        (nextBoundarySeq3_zero_0000_force u (nextRightBoundary3 z 0 u) 2).2
          (by rw [ha']; exact hu.2.2.1)
      dsimp only
      linarith [eval_0000_min hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 (-2) (by norm_num) (d1000 := d1000)
        hd0]
  have hsum := sum_le_setIntegral_0000 h hg ps hnd hdisj hcov hlb
  refine le_trans (le_of_eq ?_) hsum
  simp only [ps, c1, c2, c3, c4, c5, c6, c7, c8, ne0, ne1, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, add_zero,
    pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton, rParam_eq]
  dsimp only [dmin]; ring

theorem setIntegral_firstOpen_one_0000_le {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {z : ℕ → Bool} (hz3 : z 3 = false) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    {g : NoiseLayer → ℝ} (hg : IntegrableOn g (firstOpenSet (-2) 1) (noiseLayerMeasure ε₀ ε₁ h))
    (dS1 d1000 d0000 : ℝ) (hd0 : d0000 ≤ dS1)
    (hstep : ∀ u ∈ firstOpenSet (-2) 1,
      n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
        dS1 d1000 d0000 ≤ g u) :
    let dmin := min d0000 d1000
    rParam ε₀ ε₁ *
      ((0 + dS1) * ε₁ + (-1 + dS1) * (ε₀ * (1 - ε₀)) + (-2 + dS1) * (ε₀ ^ 2 * (1 - ε₀)) +
       (-1 + d1000) * (ε₀ ^ 3 * ε₁) + (-1 + d0000) * ε₀ ^ 4 +
       (-1 + dmin) * (ε₀ ^ 3 * rParam ε₀ ε₁)) ≤
      ∫ u in firstOpenSet (-2) 1, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let dmin := min d0000 d1000
  let ne0 : Set LocalNoise := {y | y ≠ .forceZero}
  let c1 : List (ℤ × Set LocalNoise) := [(-1, {.forceOne}), (0, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) := [(-1, {.forceZero}), (-2, ne0), (0, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(-1, {.forceZero}), (-2, {.forceZero}), (-3, ne0), (0, {.openSite})]
  let c4 : List (ℤ × Set LocalNoise) :=
    [(-1, {.forceZero}), (-2, {.forceZero}), (-3, {.forceZero}), (-4, {.forceOne}),
     (0, {.openSite})]
  let c5 : List (ℤ × Set LocalNoise) :=
    [(-1, {.forceZero}), (-2, {.forceZero}), (-3, {.forceZero}), (-4, {.forceZero}),
     (0, {.openSite})]
  let c6 : List (ℤ × Set LocalNoise) :=
    [(-1, {.forceZero}), (-2, {.forceZero}), (-3, {.forceZero}), (-4, {.openSite}),
     (0, {.openSite})]
  let ps : List (List (ℤ × Set LocalNoise) × ℝ) :=
    [(c1, 0 + dS1), (c2, -1 + dS1), (c3, -2 + dS1),
     (c4, -1 + d1000), (c5, -1 + d0000), (c6, -1 + dmin)]
  have hcov : (⋃ p ∈ ps, cylOfList p.1) = firstOpenSet (-2) 1 := by
    ext u
    simp only [ps, c1, c2, c3, c4, c5, c6, ne0, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons, cylOfList_nil,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true,
      firstOpenSet_def]
    refine ⟨?_, ?_⟩
    · rintro (⟨hm1, h0⟩ | ⟨hm1, _, h0⟩ | ⟨hm1, _, _, h0⟩ | ⟨hm1, _, _, _, h0⟩ |
        ⟨hm1, _, _, _, h0⟩ | ⟨hm1, _, _, _, h0⟩) <;>
      · refine ⟨fun m hm ↦ ?_, by convert h0 using 2; omega⟩
        have : m = 0 := by omega
        subst this; simp [hm1]
    · rintro ⟨hprev, h0⟩
      have hm1 : u (-1) ≠ .openSite := by simpa using hprev 0 (by omega)
      have h0' : u 0 = .openSite := by convert h0 using 2; omega
      cases h1 : u (-1) <;> cases h2 : u (-2) <;> cases h3 : u (-3) <;> cases h4 : u (-4) <;>
        simp_all
  have hdisj : (ps.map fun p ↦ cylOfList p.1).Pairwise Disjoint := by
    dsimp only [ps]
    refine pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_
      (pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_
        (pairwise_cylOfList_cons ?_ (by simp)))))
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        exact disj_cylOfList (-1) disj_one_zero (by simp [c1]) (by simp [c2, c3, c4, c5, c6])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact disj_cylOfList (-2) disj_zero_neZero.symm (by simp [c2, ne0])
          (by simp [c3, c4, c5, c6])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact disj_cylOfList (-3) disj_zero_neZero.symm (by simp [c3, ne0]) (by simp [c4, c5, c6])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact disj_cylOfList (-4) disj_one_zero (by simp [c4]) (by simp [c5])
      · exact disj_cylOfList (-4) disj_open_one.symm (by simp [c4]) (by simp [c6])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      exact disj_cylOfList (-4) disj_open_zero.symm (by simp [c5]) (by simp [c6])
  have hnd : ∀ p ∈ ps, (p.1.map Prod.fst).Nodup := fun p hp ↦ by
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hlb : ∀ p ∈ ps, ∀ u ∈ cylOfList p.1, p.2 ≤ g u := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet (-2) 1 := by rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    have hb : rightBaseN3 z = -2 := rightBaseN3_of_0000 hz1 hz0
    have ha' : nextRightBoundary3 z 0 u = -1 := by
      have := nextRightBoundary3_zero_eq_of_firstOpen_rightBase (hb ▸ hfo)
      rw [hb] at this; exact this
    have hm2 : ∀ {m : ℕ}, (-1 : ℤ) - (m : ℤ) = -2 ∨ (-1 : ℤ) - (m : ℤ) = -3 →
        nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) m =
          decide (u ((-1 : ℤ) - (m : ℤ)) ≠ .forceZero) := fun {m} hi ↦ by
      rw [ha']; exact nextBoundarySeq3_zero_0000_m23 hz3 hz2 hz1 hz0 u hi
    have hstep_u := hstep u hfo
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [c1, c2, c3, c4, c5, c6, ne0, cylOfList_cons, cylOfList_nil, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true] at hu
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = true := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      dsimp only
      linarith [eval_0000_S1_0 hz2 hz1 hz0 ha' hz'0 0 (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = true := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_true hu.2.1
      dsimp only
      linarith [eval_0000_S1_1 hz2 hz1 hz0 ha' hz'0 hz'1 (-1) (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.2.1)
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = true := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_true hu.2.2.1
      dsimp only
      linarith [eval_0000_S1_2 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 (-2) (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.2.1)
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_false (not_not.mpr hu.2.2.1)
      have hz'3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = true :=
        (nextBoundarySeq3_zero_0000_force u (nextRightBoundary3 z 0 u) 3).1
          (by rw [ha']; exact hu.2.2.2.1)
      dsimp only
      linarith [eval_0000_1000 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 hz'3 (-1) (by norm_num)
        dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.2.1)
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_false (not_not.mpr hu.2.2.1)
      have hz'3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = false :=
        (nextBoundarySeq3_zero_0000_force u (nextRightBoundary3 z 0 u) 3).2
          (by rw [ha']; exact hu.2.2.2.1)
      dsimp only
      linarith [eval_0000_0000 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 hz'3 (-1) (by norm_num)
        dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.2.1)
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_false (not_not.mpr hu.2.2.1)
      dsimp only
      linarith [eval_0000_min hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 (-1) (by norm_num) (d1000 := d1000)
        hd0]
  have hsum := sum_le_setIntegral_0000 h hg ps hnd hdisj hcov hlb
  refine le_trans (le_of_eq ?_) hsum
  simp only [ps, c1, c2, c3, c4, c5, c6, ne0, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, add_zero, pmf_toMeasure_real_compl_singleton,
    pmf_toMeasure_real_singleton, rParam_eq]
  dsimp only [dmin]; ring

end OneStep0000PartsN3

end Papers.arxiv_2506_18632
