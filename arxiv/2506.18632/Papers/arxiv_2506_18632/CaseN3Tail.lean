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

public import Papers.arxiv_2506_18632.CaseN3Transitions

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case `n = 3`: Local Window Evaluation and Unified `(m + 4)` Geometric Tail Cylinders

Formalizes the local-window evaluation lemmas for `nextBoundarySeq3`, coordinate-uniqueness
cylinder helpers (`nodup_of_distinct{2,3,4,5}`), and the unified `(m + 4)` tail cylinder
integrals `setIntegral_firstOpen_add_four_general_N3` and `integral_firstOpen_add_four_n3StepInc`
for Casse–Marcovici–Poutrel (`arXiv:2506.18632v1`). Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Local Window Evaluation Rules and Cylinder Distinctness Helpers -/

section TailCylinderN3

/-- Unfolding `nextBoundarySeq3 z 0 u a' m` to its single local window evaluation. -/
theorem nextBoundarySeq3_zero_eval {z : ℕ → Bool} {u : NoiseLayer} {a' : ℤ} (m : ℕ) :
    nextBoundarySeq3 z 0 u a' m =
      decide (envelopeLocalFn 3 (fun k : Fin 3 ↦ padRight z 0 (a' - (m : ℤ) + (k.1 : ℤ)))
        (u (a' - (m : ℤ))) = .one) := by
  simp only [nextBoundarySeq3_apply, graphicalStep_apply]
  rw [show windowAt 3 (padRight z 0) (a' - (m : ℤ)) =
      fun k : Fin 3 ↦ padRight z 0 (a' - (m : ℤ) + (k.1 : ℤ)) from
    funext (windowAt_apply 3 (padRight z 0) (a' - (m : ℤ)))]

/-- If any entry in `windowAt 3 (padRight z 0) i` is `.one` or `.unknown`, the updated site is
`.one` iff `u i = .forceOne`. -/
theorem nextBoundarySeq3_zero_eq_decide_forceOne_of_not_all_zero {z : ℕ → Bool}
    {u : NoiseLayer} {a' : ℤ} {m : ℕ}
    (hnot0 : ¬ ∀ k : Fin 3, padRight z 0 (a' - (m : ℤ) + (k.1 : ℤ)) = .zero) :
    nextBoundarySeq3 z 0 u a' m = decide (u (a' - (m : ℤ)) = .forceOne) := by
  rw [nextBoundarySeq3_zero_eval m]
  cases hu : u (a' - (m : ℤ)) with
  | forceZero => simp
  | forceOne => simp
  | openSite =>
    simp only [envelopeLocalFn_openSite, ite_eq_right hnot0]
    split_ifs <;> simp

/-- For `i ≥ -1`, `padRight z 0 (i + 2) = .unknown`, so `nextBoundarySeq3` equals
`decide (u i = .forceOne)`. -/
theorem nextBoundarySeq3_zero_eq_decide_forceOne_of_ge_neg_one {z : ℕ → Bool}
    {u : NoiseLayer} {a' : ℤ} {m : ℕ} (hi : -1 ≤ a' - (m : ℤ)) :
    nextBoundarySeq3 z 0 u a' m = decide (u (a' - (m : ℤ)) = .forceOne) := by
  refine nextBoundarySeq3_zero_eq_decide_forceOne_of_not_all_zero fun hall ↦ ?_
  have h2 := hall 2
  rw [padRight_of_gt (by omega)] at h2
  simp at h2

/-- If all three window entries at `a' - m` are `.zero`, then `nextBoundarySeq3` equals
`decide (u (a' - m) ≠ .forceZero)`. -/
theorem nextBoundarySeq3_zero_eq_decide_ne_forceZero_of_all_zero {z : ℕ → Bool}
    {u : NoiseLayer} {a' : ℤ} {m : ℕ}
    (hall : ∀ k : Fin 3, padRight z 0 (a' - (m : ℤ) + (k.1 : ℤ)) = .zero) :
    nextBoundarySeq3 z 0 u a' m = decide (u (a' - (m : ℤ)) ≠ .forceZero) := by
  rw [nextBoundarySeq3_zero_eval m]
  cases hu : u (a' - (m : ℤ)) with
  | forceZero => simp
  | forceOne => simp
  | openSite =>
    simp only [envelopeLocalFn_openSite]
    rw [ite_eq_left hall]
    simp

/-- When `(z 2, z 1, z 0) ∈ S₁`, every site `i ≥ rightBaseN3 z - 2` satisfies
`nextBoundarySeq3 z 0 u a' m = decide (u i = .forceOne)`. -/
theorem nextBoundarySeq3_zero_S1_ge {z : ℕ → Bool}
    (hz : z 2 = true ∨ z 1 = true ∨ z 0 = true) (u : NoiseLayer) {a' : ℤ} {m : ℕ}
    (hi : rightBaseN3 z - 2 ≤ a' - (m : ℤ)) :
    nextBoundarySeq3 z 0 u a' m = decide (u (a' - (m : ℤ)) = .forceOne) := by
  by_cases hge : -1 ≤ a' - (m : ℤ)
  · exact nextBoundarySeq3_zero_eq_decide_forceOne_of_ge_neg_one hge
  · refine nextBoundarySeq3_zero_eq_decide_forceOne_of_not_all_zero fun hall ↦ ?_
    have hlt : a' - (m : ℤ) ≤ -2 := by omega
    cases hz0 : z 0
    · cases hz1 : z 1
      · have hz2 : z 2 = true := hz.resolve_right (by simp [hz1, hz0])
        have hb : rightBaseN3 z = -2 := by simp [rightBaseN3_def, hz0, hz1]
        have hi' : -4 ≤ a' - (m : ℤ) := by omega
        have hk_lt : (-2 - (a' - (m : ℤ))).toNat < 3 := by omega
        have hcell := hall ⟨(-2 - (a' - (m : ℤ))).toNat, hk_lt⟩
        have hidx : a' - (m : ℤ) + ((-2 - (a' - (m : ℤ))).toNat : ℤ) = -2 := by omega
        rw [hidx, padRight_of_le (by omega)] at hcell
        have : (0 - (-2 : ℤ)).toNat = 2 := by decide
        rw [this, hz2] at hcell; simp at hcell
      · have hb : rightBaseN3 z = -1 := by simp [rightBaseN3_def, hz0, hz1]
        have hi' : -3 ≤ a' - (m : ℤ) := by omega
        have hk_lt : (-1 - (a' - (m : ℤ))).toNat < 3 := by omega
        have hcell := hall ⟨(-1 - (a' - (m : ℤ))).toNat, hk_lt⟩
        have hidx : a' - (m : ℤ) + ((-1 - (a' - (m : ℤ))).toNat : ℤ) = -1 := by omega
        rw [hidx, padRight_of_le (by omega)] at hcell
        have : (0 - (-1 : ℤ)).toNat = 1 := by decide
        rw [this, hz1] at hcell; simp at hcell
    · have hb : rightBaseN3 z = 0 := by simp [rightBaseN3_def, hz0]
      have hi' : -2 ≤ a' - (m : ℤ) := by omega
      have hk_lt : (-(a' - (m : ℤ))).toNat < 3 := by omega
      have hcell := hall ⟨(-(a' - (m : ℤ))).toNat, hk_lt⟩
      have hidx : a' - (m : ℤ) + ((-(a' - (m : ℤ))).toNat : ℤ) = 0 := by omega
      rw [hidx, padRight_of_le (by omega)] at hcell
      simp [hz0] at hcell

theorem nodup_of_distinct2 {a₁ a₂ : ℤ} (h12 : a₁ ≠ a₂) (s₁ s₂ : Set LocalNoise) :
    ([(a₁, s₁), (a₂, s₂)].map Prod.fst).Nodup := by
  simp [h12]

theorem nodup_of_distinct3 {a₁ a₂ a₃ : ℤ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (s₁ s₂ s₃ : Set LocalNoise) :
    ([(a₁, s₁), (a₂, s₂), (a₃, s₃)].map Prod.fst).Nodup := by
  simp [h12, h13, h23]

theorem nodup_of_distinct4 {a₁ a₂ a₃ a₄ : ℤ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃)
    (h14 : a₁ ≠ a₄) (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄)
    (s₁ s₂ s₃ s₄ : Set LocalNoise) :
    ([(a₁, s₁), (a₂, s₂), (a₃, s₃), (a₄, s₄)].map Prod.fst).Nodup := by
  simp [h12, h13, h14, h23, h24, h34]

theorem nodup_of_distinct5 {a₁ a₂ a₃ a₄ a₅ : ℤ} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃)
    (h14 : a₁ ≠ a₄) (h15 : a₁ ≠ a₅) (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h25 : a₂ ≠ a₅)
    (h34 : a₃ ≠ a₄) (h35 : a₃ ≠ a₅) (h45 : a₄ ≠ a₅)
    (s₁ s₂ s₃ s₄ s₅ : Set LocalNoise) :
    ([(a₁, s₁), (a₂, s₂), (a₃, s₃), (a₄, s₄), (a₅, s₅)].map Prod.fst).Nodup := by
  simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]

/-! ### Part 2: Unified `(m + 4)` Geometric Tail Cylinder Integrals -/

/-- Exact evaluation of `a'` and `(z' 3, z' 2, z' 1, z' 0)` on
`firstOpenSet (rightBaseN3 z) (m + 4)` for any `z : ℕ → Bool` and `m : ℕ`. -/
theorem step_of_firstOpen_add_four_N3 {z : ℕ → Bool} {u : NoiseLayer} {m : ℕ}
    (hu : u ∈ firstOpenSet (rightBaseN3 z) (m + 4)) :
    let b := rightBaseN3 z
    let z' := nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u)
    nextRightBoundary3 z 0 u = b + 4 + (m : ℤ) ∧
    z' 3 = decide (u (b + 1 + (m : ℤ)) = .forceOne) ∧
    z' 2 = decide (u (b + 2 + (m : ℤ)) = .forceOne) ∧
    z' 1 = decide (u (b + 3 + (m : ℤ)) = .forceOne) ∧
    z' 0 = decide (u (b + 4 + (m : ℤ)) = .forceOne) := by
  dsimp only
  set b := rightBaseN3 z
  have ha' : nextRightBoundary3 z 0 u = b + 4 + (m : ℤ) := by
    have he := nextRightBoundary3_zero_eq_of_firstOpen_rightBase hu
    rw [he]; push_cast; ring
  have hb_ge : -2 ≤ b := by
    rw [show b = rightBaseN3 z from rfl, rightBaseN3_def]; split_ifs <;> omega
  have hbit : ∀ r ∈ Finset.Icc 1 4,
      nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) (4 - r) =
        decide (u (b + (r : ℤ) + (m : ℤ)) = .forceOne) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [ha']
    have hidx : b + 4 + (m : ℤ) - ((4 - r : ℕ) : ℤ) = b + (r : ℤ) + (m : ℤ) := by omega
    have hge : -1 ≤ b + 4 + (m : ℤ) - ((4 - r : ℕ) : ℤ) := by omega
    rw [nextBoundarySeq3_zero_eq_decide_forceOne_of_ge_neg_one hge, hidx]
  refine ⟨ha', ?_, ?_, ?_, ?_⟩
  · simpa using hbit 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · simpa using hbit 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · simpa using hbit 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · simpa using hbit 4 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private def addFourCylN3 (b : ℤ) (m : ℕ) (s3 s2 s1 s0 : Set LocalNoise) :
    List (ℤ × Set LocalNoise) :=
  (b + 4 + (m : ℤ), s0) :: (b + 3 + (m : ℤ), s1) :: (b + 2 + (m : ℤ), s2) ::
    (b + 1 + (m : ℤ), s3) :: (b + 5 + (m : ℤ), {.openSite}) :: avoidOpenPrefixFrom (b + 1) m

private lemma addFourCylN3_nodup (b : ℤ) (m : ℕ) (s3 s2 s1 s0 : Set LocalNoise) :
    ((addFourCylN3 b m s3 s2 s1 s0).map Prod.fst).Nodup := by
  simp only [addFourCylN3, List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or]
  refine ⟨⟨by omega, by omega, by omega, by omega, ?_⟩,
    ⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, ?_⟩, ⟨by omega, ?_⟩, ?_,
    nodup_avoidOpenPrefixFrom_fst (b + 1) m⟩
  · rintro ⟨p, hp, h⟩; have := mem_avoidOpenPrefixFrom_bounds (b + 1) m p hp; omega
  · rintro ⟨p, hp, h⟩; have := mem_avoidOpenPrefixFrom_bounds (b + 1) m p hp; omega
  · rintro ⟨p, hp, h⟩; have := mem_avoidOpenPrefixFrom_bounds (b + 1) m p hp; omega
  · rintro ⟨p, hp, h⟩; have := mem_avoidOpenPrefixFrom_bounds (b + 1) m p hp; omega
  · rintro ⟨p, hp, h⟩; have := mem_avoidOpenPrefixFrom_bounds (b + 1) m p hp; omega

private noncomputable def addFourPiecesN3 (b : ℤ) (m : ℕ) (v1s v10 v100 v1000 v0000 : ℝ) :
    List (Set NoiseLayer × ℝ) :=
  let noOpen : Set LocalNoise := {y | y ≠ .openSite}
  [(cylOfList (addFourCylN3 b m noOpen noOpen noOpen {.forceOne}), v1s),
   (cylOfList (addFourCylN3 b m noOpen noOpen {.forceOne} {.forceZero}), v10),
   (cylOfList (addFourCylN3 b m noOpen {.forceOne} {.forceZero} {.forceZero}), v100),
   (cylOfList (addFourCylN3 b m {.forceOne} {.forceZero} {.forceZero} {.forceZero}), v1000),
   (cylOfList (addFourCylN3 b m {.forceZero} {.forceZero} {.forceZero} {.forceZero}), v0000)]

private lemma addFourPiecesN3_props (b : ℤ) (m : ℕ) (v1s v10 v100 v1000 v0000 : ℝ) :
    let pieces := addFourPiecesN3 b m v1s v10 v100 v1000 v0000
    (⋃ p ∈ pieces, p.1) = firstOpenSet b (m + 4) ∧
    (pieces.map Prod.fst).Pairwise Disjoint ∧
    (∀ p ∈ pieces, MeasurableSet p.1) := by
  refine ⟨?_, ?_, ?_⟩
  · ext u
    simp only [addFourPiecesN3, addFourCylN3, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      mem_cylOfList_avoidOpenPrefixFrom_iff, firstOpenSet_def]
    refine ⟨?_, ?_⟩
    · rintro (⟨h4, h3, h2, h1, h5, hp⟩ | ⟨h4, h3, h2, h1, h5, hp⟩ |
              ⟨h4, h3, h2, h1, h5, hp⟩ | ⟨h4, h3, h2, h1, h5, hp⟩ |
              ⟨h4, h3, h2, h1, h5, hp⟩) <;>
      · refine ⟨fun j hj ↦ ?_, by convert h5 using 2; omega⟩
        by_cases hj0 : j = m
        · rw [hj0]; cases h1' : u (b + 1 + (m : ℤ)) <;> simp_all
        · by_cases hj1 : j = m + 1
          · rw [hj1]
            have : u (b + 2 + (m : ℤ)) ≠ .openSite := by
              cases h2' : u (b + 2 + (m : ℤ)) <;> simp_all
            convert this using 2; omega
          · by_cases hj2 : j = m + 2
            · rw [hj2]
              have : u (b + 3 + (m : ℤ)) ≠ .openSite := by
                cases h3' : u (b + 3 + (m : ℤ)) <;> simp_all
              convert this using 2; omega
            · by_cases hj3 : j = m + 3
              · rw [hj3]
                have : u (b + 4 + (m : ℤ)) ≠ .openSite := by
                  cases h4' : u (b + 4 + (m : ℤ)) <;> simp_all
                convert this using 2; omega
              · exact hp j (by omega)
    · rintro ⟨hp, hopen⟩
      have h1 : u (b + 1 + (m : ℤ)) ≠ .openSite := by simpa using hp m (by omega)
      have h2 : u (b + 2 + (m : ℤ)) ≠ .openSite := by
        have := hp (m + 1) (by omega); convert this using 2; omega
      have h3 : u (b + 3 + (m : ℤ)) ≠ .openSite := by
        have := hp (m + 2) (by omega); convert this using 2; omega
      have h4 : u (b + 4 + (m : ℤ)) ≠ .openSite := by
        have := hp (m + 3) (by omega); convert this using 2; omega
      have h5 : u (b + 5 + (m : ℤ)) = .openSite := by convert hopen using 2; omega
      have hpr : ∀ j < m, u (b + 1 + (j : ℤ)) ≠ .openSite := fun j hj ↦ hp j (by omega)
      by_cases u4 : u (b + 4 + (m : ℤ)) = .forceOne
      · left; exact ⟨u4, h3, h2, h1, h5, hpr⟩
      · have h4z : u (b + 4 + (m : ℤ)) = .forceZero := by
          cases hc : u (b + 4 + (m : ℤ)) <;> simp_all
        by_cases u3 : u (b + 3 + (m : ℤ)) = .forceOne
        · right; left; exact ⟨h4z, u3, h2, h1, h5, hpr⟩
        · have h3z : u (b + 3 + (m : ℤ)) = .forceZero := by
            cases hc : u (b + 3 + (m : ℤ)) <;> simp_all
          by_cases u2 : u (b + 2 + (m : ℤ)) = .forceOne
          · right; right; left; exact ⟨h4z, h3z, u2, h1, h5, hpr⟩
          · have h2z : u (b + 2 + (m : ℤ)) = .forceZero := by
              cases hc : u (b + 2 + (m : ℤ)) <;> simp_all
            by_cases u1 : u (b + 1 + (m : ℤ)) = .forceOne
            · right; right; right; left; exact ⟨h4z, h3z, h2z, u1, h5, hpr⟩
            · have h1z : u (b + 1 + (m : ℤ)) = .forceZero := by
                cases hc : u (b + 1 + (m : ℤ)) <;> simp_all
              right; right; right; right; exact ⟨h4z, h3z, h2z, h1z, h5, hpr⟩
  · simp only [addFourPiecesN3, addFourCylN3, List.map_cons, List.map_nil, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
      implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, trivial, .nil⟩ <;>
      · rw [Set.disjoint_left]; intro u h1 h2
        simp only [cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff] at h1 h2
        simp_all
  · intro p hp
    simp only [addFourPiecesN3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact measurableSet_cylOfList _

private lemma addFourPiecesN3_sum {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (b : ℤ) (m : ℕ)
    (v1s v10 v100 v1000 v0000 : ℝ) :
    ((addFourPiecesN3 b m v1s v10 v100 v1000 v0000).map
      (fun p ↦ p.2 * (noiseLayerMeasure ε₀ ε₁ h).real p.1)).sum =
      (1 - rParam ε₀ ε₁) ^ m * rParam ε₀ ε₁ *
        (v1s * ((ε₀ + ε₁) ^ 3 * ε₁) + v10 * ((ε₀ + ε₁) ^ 2 * ε₁ * ε₀) +
          v100 * ((ε₀ + ε₁) * ε₁ * ε₀ ^ 2) + v1000 * (ε₁ * ε₀ ^ 3) + v0000 * ε₀ ^ 4) := by
  let noOpen : Set LocalNoise := {y | y ≠ .openSite}
  have hp1 := noiseLayerMeasure_cylOfList_real h
    (addFourCylN3 b m noOpen noOpen noOpen {.forceOne}) (addFourCylN3_nodup b m _ _ _ _)
  have hp2 := noiseLayerMeasure_cylOfList_real h
    (addFourCylN3 b m noOpen noOpen {.forceOne} {.forceZero}) (addFourCylN3_nodup b m _ _ _ _)
  have hp3 := noiseLayerMeasure_cylOfList_real h
    (addFourCylN3 b m noOpen {.forceOne} {.forceZero} {.forceZero})
    (addFourCylN3_nodup b m _ _ _ _)
  have hp4 := noiseLayerMeasure_cylOfList_real h
    (addFourCylN3 b m {.forceOne} {.forceZero} {.forceZero} {.forceZero})
    (addFourCylN3_nodup b m _ _ _ _)
  have hp5 := noiseLayerMeasure_cylOfList_real h
    (addFourCylN3 b m {.forceZero} {.forceZero} {.forceZero} {.forceZero})
    (addFourCylN3_nodup b m _ _ _ _)
  have hno : (noisePMF ε₀ ε₁ h).toMeasure.real noOpen = ε₀ + ε₁ := by
    rw [pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton, rParam_eq]; ring
  simp only [addFourPiecesN3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hp1, hp2, hp3, hp4, hp5]
  simp only [addFourCylN3, List.map_cons, List.prod_cons, pmf_toMeasure_real_singleton,
    prod_avoidOpenPrefixFrom_real h (b + 1) m]
  simp only [hno]
  ring

private lemma addFourPiecesN3_eval {z : ℕ → Bool} {u : NoiseLayer} {m : ℕ}
    (hfo : u ∈ firstOpenSet (rightBaseN3 z) (m + 4))
    (dS1 d1000 d0000 : ℝ) {p : Set NoiseLayer × ℝ}
    (hp : p ∈ addFourPiecesN3 (rightBaseN3 z) m
      ((rightBaseN3 z : ℝ) + (m : ℝ) + 4 -
        (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) + dS1)
      ((rightBaseN3 z : ℝ) + (m : ℝ) + 3 -
        (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) + dS1)
      ((rightBaseN3 z : ℝ) + (m : ℝ) + 2 -
        (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) + dS1)
      ((rightBaseN3 z : ℝ) + (m : ℝ) + 3 -
        (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) + d1000)
      ((rightBaseN3 z : ℝ) + (m : ℝ) + 3 -
        (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) + d0000))
    (hu : u ∈ p.1) :
    let z' := nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u)
    p.2 = n3StepInc z 0 u +
      (if z' 2 = true ∨ z' 1 = true ∨ z' 0 = true then dS1
       else if z' 3 = true then d1000 else d0000) := by
  let b := rightBaseN3 z
  obtain ⟨ha', hz'3, hz'2, hz'1, hz'0⟩ := step_of_firstOpen_add_four_N3 hfo
  dsimp only
  rw [n3StepInc_def]; dsimp only
  rw [modPos3_eq, modPos3_eq, hz'3, hz'2, hz'1, hz'0, ha']
  simp only [addFourPiecesN3, addFourCylN3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp only [cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hu
  · rw [hu.1]; simp; ring
  · rcases hu with ⟨h4, h3, _⟩
    rw [h4, h3]; simp; ring
  · rcases hu with ⟨h4, h3, h2, _⟩
    rw [h4, h3, h2]; simp; ring
  · rcases hu with ⟨h4, h3, h2, h1, _⟩
    rw [h4, h3, h2, h1]; simp; ring
  · rcases hu with ⟨h4, h3, h2, h1, _⟩
    rw [h4, h3, h2, h1]; simp; ring

/-- Unified lower bound on `firstOpenSet (rightBaseN3 z) (m + 4)` for any `z : ℕ → Bool`. -/
theorem setIntegral_firstOpen_add_four_general_N3 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (z : ℕ → Bool) (m : ℕ) {g : NoiseLayer → ℝ}
    (hg : IntegrableOn g (firstOpenSet (rightBaseN3 z) (m + 4)) (noiseLayerMeasure ε₀ ε₁ h))
    (dS1 d1000 d0000 : ℝ)
    (hstep : ∀ u ∈ firstOpenSet (rightBaseN3 z) (m + 4),
      let z' := nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u)
      n3StepInc z 0 u +
        (if z' 2 = true ∨ z' 1 = true ∨ z' 0 = true then dS1
         else if z' 3 = true then d1000 else d0000) ≤ g u) :
    let b := rightBaseN3 z
    let old := (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ)
    (1 - rParam ε₀ ε₁) ^ m * rParam ε₀ ε₁ *
      (((b : ℝ) + (m : ℝ) + 4 - old + dS1) * ((ε₀ + ε₁) ^ 3 * ε₁) +
       ((b : ℝ) + (m : ℝ) + 3 - old + dS1) * ((ε₀ + ε₁) ^ 2 * ε₁ * ε₀) +
       ((b : ℝ) + (m : ℝ) + 2 - old + dS1) * ((ε₀ + ε₁) * ε₁ * ε₀ ^ 2) +
       ((b : ℝ) + (m : ℝ) + 3 - old + d1000) * (ε₁ * ε₀ ^ 3) +
       ((b : ℝ) + (m : ℝ) + 3 - old + d0000) * ε₀ ^ 4) ≤
      ∫ u in firstOpenSet (rightBaseN3 z) (m + 4), g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let b := rightBaseN3 z
  let old := (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ)
  let v1s := (b : ℝ) + (m : ℝ) + 4 - old + dS1
  let v10 := (b : ℝ) + (m : ℝ) + 3 - old + dS1
  let v100 := (b : ℝ) + (m : ℝ) + 2 - old + dS1
  let v1000 := (b : ℝ) + (m : ℝ) + 3 - old + d1000
  let v0000 := (b : ℝ) + (m : ℝ) + 3 - old + d0000
  let pieces := addFourPiecesN3 b m v1s v10 v100 v1000 v0000
  obtain ⟨hcov, hdisj, hmeas⟩ := addFourPiecesN3_props b m v1s v10 v100 v1000 v0000
  have hlb : ∀ p ∈ pieces, ∀ u ∈ p.1, p.2 ≤ g u := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet b (m + 4) := by
      rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    have hev := addFourPiecesN3_eval hfo dS1 d1000 d0000 hp hu
    exact hev.symm ▸ hstep u hfo
  have hsum := sum_le_setIntegral_of_partition hg pieces hmeas hdisj hcov hlb
  dsimp only [pieces] at hsum
  rw [addFourPiecesN3_sum h b m v1s v10 v100 v1000 v0000] at hsum
  exact hsum

/-- Exact integral of `n3StepInc z 0` on `firstOpenSet (rightBaseN3 z) (m + 4)`. -/
theorem integral_firstOpen_add_four_n3StepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (z : ℕ → Bool) (m : ℕ)
    (hint : IntegrableOn (n3StepInc z 0)
      (firstOpenSet (rightBaseN3 z) (m + 4)) (noiseLayerMeasure ε₀ ε₁ h)) :
    let old := (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ)
    ∫ u in firstOpenSet (rightBaseN3 z) (m + 4), n3StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      (1 - rParam ε₀ ε₁) ^ m * rParam ε₀ ε₁ *
        (((rightBaseN3 z : ℝ) + (m : ℝ) + 4 - old) * ((ε₀ + ε₁) ^ 3 * ε₁) +
         ((rightBaseN3 z : ℝ) + (m : ℝ) + 3 - old) * ((ε₀ + ε₁) ^ 2 * ε₁ * ε₀) +
         ((rightBaseN3 z : ℝ) + (m : ℝ) + 2 - old) * ((ε₀ + ε₁) * ε₁ * ε₀ ^ 2) +
         ((rightBaseN3 z : ℝ) + (m : ℝ) + 3 - old) * (ε₁ * ε₀ ^ 3) +
         ((rightBaseN3 z : ℝ) + (m : ℝ) + 3 - old) * ε₀ ^ 4) := by
  let b := rightBaseN3 z
  let old := (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ)
  let v1s := (b : ℝ) + (m : ℝ) + 4 - old + 0
  let v10 := (b : ℝ) + (m : ℝ) + 3 - old + 0
  let v100 := (b : ℝ) + (m : ℝ) + 2 - old + 0
  let v1000 := (b : ℝ) + (m : ℝ) + 3 - old + 0
  let v0000 := (b : ℝ) + (m : ℝ) + 3 - old + 0
  let pieces := addFourPiecesN3 b m v1s v10 v100 v1000 v0000
  obtain ⟨hcov, hdisj, hmeas⟩ := addFourPiecesN3_props b m v1s v10 v100 v1000 v0000
  have heq : ∀ p ∈ pieces, ∀ u ∈ p.1, n3StepInc z 0 u = p.2 := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet b (m + 4) := by
      rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    have hev := addFourPiecesN3_eval hfo 0 0 0 hp hu
    simp only [add_zero, ite_self] at hev
    exact hev.symm
  rw [eq_setIntegral_of_partition hint pieces hmeas hdisj hcov heq]
  dsimp only [pieces]
  rw [addFourPiecesN3_sum h b m v1s v10 v100 v1000 v0000]
  simp only [v1s, v10, v100, v1000, v0000, add_zero]
  dsimp only [b, old]

end TailCylinderN3

end Papers.arxiv_2506_18632
