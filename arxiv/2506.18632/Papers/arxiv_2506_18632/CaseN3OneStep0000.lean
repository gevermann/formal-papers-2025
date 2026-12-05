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

public import Papers.arxiv_2506_18632.CaseN3OneStep0000Parts

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case `n = 3`: One-Step Drift Lower Bound from `(0, 0, 0, 0)` and Uniform Min Bound

Formalizes the transition lower-bound partition from `f_t = (0, 0, 0, 0)` (`eq:trans0000`, `eq:I0`,
Section 4.2, `Ergodicity.tex:657-697`) for Casse–Marcovici–Poutrel (`arXiv:2506.18632v1`),
providing `integral_n3_0000_general_le`, `I0_N3_le_integral_n3StepInc`, and the universal bound
`min_I0_1000_le_integral_n3StepInc_all`. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section OneStep0000N3

private lemma setIntegral_firstOpen_two_0000_le {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {z : ℕ → Bool} (hz3 : z 3 = false) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    {g : NoiseLayer → ℝ} (hg : IntegrableOn g (firstOpenSet (-2) 2) (noiseLayerMeasure ε₀ ε₁ h))
    (dS1 d1000 d0000 : ℝ)
    (hstep : ∀ u ∈ firstOpenSet (-2) 2,
      n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
        dS1 d1000 d0000 ≤ g u) :
    rParam ε₀ ε₁ *
      ((1 + dS1) * ((ε₀ + ε₁) * ε₁) + (0 + dS1) * (ε₀ * ε₁) +
       (-1 + dS1) * (ε₀ ^ 2 * (1 - ε₀)) + (0 + d1000) * (ε₀ ^ 3 * (1 - ε₀)) +
       (0 + d0000) * ε₀ ^ 4) ≤
      ∫ u in firstOpenSet (-2) 2, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let ne0 : Set LocalNoise := {y | y ≠ .forceZero}
  let noOpen : Set LocalNoise := {y | y ≠ .openSite}
  let c1 : List (ℤ × Set LocalNoise) := [(0, {.forceOne}), (-1, noOpen), (1, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) := [(0, {.forceZero}), (-1, {.forceOne}), (1, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(0, {.forceZero}), (-1, {.forceZero}), (-2, ne0), (1, {.openSite})]
  let c4 : List (ℤ × Set LocalNoise) :=
    [(0, {.forceZero}), (-1, {.forceZero}), (-2, {.forceZero}), (-3, ne0), (1, {.openSite})]
  let c5 : List (ℤ × Set LocalNoise) :=
    [(0, {.forceZero}), (-1, {.forceZero}), (-2, {.forceZero}), (-3, {.forceZero}),
     (1, {.openSite})]
  let ps : List (List (ℤ × Set LocalNoise) × ℝ) :=
    [(c1, 1 + dS1), (c2, 0 + dS1), (c3, -1 + dS1), (c4, 0 + d1000), (c5, 0 + d0000)]
  have hcov : (⋃ p ∈ ps, cylOfList p.1) = firstOpenSet (-2) 2 := by
    ext u
    simp only [ps, c1, c2, c3, c4, c5, ne0, noOpen, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons, cylOfList_nil,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true,
      firstOpenSet_def]
    refine ⟨?_, ?_⟩
    · rintro (⟨h0, hm1, h1⟩ | ⟨h0, hm1, h1⟩ | ⟨h0, hm1, _, h1⟩ |
        ⟨h0, hm1, _, _, h1⟩ | ⟨h0, hm1, _, _, h1⟩) <;>
      · refine ⟨fun m hm ↦ ?_, by convert h1 using 2; omega⟩
        rcases show m = 0 ∨ m = 1 by omega with rfl | rfl
        · simp [hm1]
        · convert show u 0 ≠ .openSite by simp_all using 2; omega
    · rintro ⟨hprev, h1⟩
      have hm1 : u (-1) ≠ .openSite := by simpa using hprev 0 (by omega)
      have h0 : u 0 ≠ .openSite := by
        have := hprev 1 (by omega); convert this using 2; omega
      have h1' : u 1 = .openSite := by convert h1 using 2; omega
      cases hu0 : u 0 <;> cases hum1 : u (-1) <;> cases hum2 : u (-2) <;>
        cases hum3 : u (-3) <;> simp_all
  have hdisj : (ps.map fun p ↦ cylOfList p.1).Pairwise Disjoint := by
    dsimp only [ps]
    refine pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_
      (pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_ (by simp))))
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact disj_cylOfList 0 disj_one_zero (by simp [c1]) (by simp [c2, c3, c4, c5])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact disj_cylOfList (-1) disj_one_zero (by simp [c2]) (by simp [c3, c4, c5])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact disj_cylOfList (-2) disj_zero_neZero.symm (by simp [c3, ne0]) (by simp [c4, c5])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      exact disj_cylOfList (-3) disj_zero_neZero.symm (by simp [c4, ne0]) (by simp [c5])
  have hnd : ∀ p ∈ ps, (p.1.map Prod.fst).Nodup := fun p hp ↦ by
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hlb : ∀ p ∈ ps, ∀ u ∈ cylOfList p.1, p.2 ≤ g u := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet (-2) 2 := by rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    have hb : rightBaseN3 z = -2 := rightBaseN3_of_0000 hz1 hz0
    have ha' : nextRightBoundary3 z 0 u = 0 := by
      have := nextRightBoundary3_zero_eq_of_firstOpen_rightBase (hb ▸ hfo)
      rw [hb] at this; exact this
    have hm2 : ∀ {m : ℕ}, (0 : ℤ) - (m : ℤ) = -2 ∨ (0 : ℤ) - (m : ℤ) = -3 →
        nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) m =
          decide (u ((0 : ℤ) - (m : ℤ)) ≠ .forceZero) := fun {m} hi ↦ by
      rw [ha']; exact nextBoundarySeq3_zero_0000_m23 hz3 hz2 hz1 hz0 u hi
    have hstep_u := hstep u hfo
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      simp only [c1, c2, c3, c4, c5, ne0, noOpen, cylOfList_cons, cylOfList_nil, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true] at hu
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = true := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      dsimp only
      linarith [eval_0000_S1_0 hz2 hz1 hz0 ha' hz'0 1 (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = true := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.1]
      dsimp only
      linarith [eval_0000_S1_1 hz2 hz1 hz0 ha' hz'0 hz'1 0 (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.1]
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = true := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_true hu.2.2.1
      dsimp only
      linarith [eval_0000_S1_2 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 (-1) (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.1]
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.2.2.1)
      have hz'3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = true := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_true hu.2.2.2.1
      dsimp only
      linarith [eval_0000_1000 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 hz'3 0 (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.1]
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.2.2.1)
      have hz'3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = false := by
        rw [hm2 (Or.inr (by omega))]; exact decide_eq_false (not_not.mpr hu.2.2.2.1)
      dsimp only
      linarith [eval_0000_0000 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 hz'3 0 (by norm_num) dS1 d1000 d0000]
  have hsum := sum_le_setIntegral_0000 h hg ps hnd hdisj hcov hlb
  refine le_trans (le_of_eq ?_) hsum
  simp only [ps, c1, c2, c3, c4, c5, ne0, noOpen, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, add_zero, pmf_toMeasure_real_compl_singleton,
    pmf_toMeasure_real_singleton, rParam_eq]
  ring

private lemma setIntegral_firstOpen_three_0000_le {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {z : ℕ → Bool} (hz3 : z 3 = false) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    {g : NoiseLayer → ℝ} (hg : IntegrableOn g (firstOpenSet (-2) 3) (noiseLayerMeasure ε₀ ε₁ h))
    (dS1 d1000 d0000 : ℝ)
    (hstep : ∀ u ∈ firstOpenSet (-2) 3,
      n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
        dS1 d1000 d0000 ≤ g u) :
    rParam ε₀ ε₁ *
      ((2 + dS1) * ((ε₀ + ε₁) ^ 2 * ε₁) + (1 + dS1) * ((ε₀ + ε₁) * ε₀ * ε₁) +
       (0 + dS1) * (ε₀ ^ 2 * ε₁) + (1 + d1000) * (ε₀ ^ 3 * (1 - ε₀)) +
       (1 + d0000) * ε₀ ^ 4) ≤
      ∫ u in firstOpenSet (-2) 3, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let ne0 : Set LocalNoise := {y | y ≠ .forceZero}
  let noOpen : Set LocalNoise := {y | y ≠ .openSite}
  let c1 : List (ℤ × Set LocalNoise) :=
    [(1, {.forceOne}), (0, noOpen), (-1, noOpen), (2, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) :=
    [(1, {.forceZero}), (0, {.forceOne}), (-1, noOpen), (2, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(1, {.forceZero}), (0, {.forceZero}), (-1, {.forceOne}), (2, {.openSite})]
  let c4 : List (ℤ × Set LocalNoise) :=
    [(1, {.forceZero}), (0, {.forceZero}), (-1, {.forceZero}), (-2, ne0), (2, {.openSite})]
  let c5 : List (ℤ × Set LocalNoise) :=
    [(1, {.forceZero}), (0, {.forceZero}), (-1, {.forceZero}), (-2, {.forceZero}), (2, {.openSite})]
  let ps : List (List (ℤ × Set LocalNoise) × ℝ) :=
    [(c1, 2 + dS1), (c2, 1 + dS1), (c3, 0 + dS1), (c4, 1 + d1000), (c5, 1 + d0000)]
  have hcov : (⋃ p ∈ ps, cylOfList p.1) = firstOpenSet (-2) 3 := by
    ext u
    simp only [ps, c1, c2, c3, c4, c5, ne0, noOpen, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons, cylOfList_nil,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true,
      firstOpenSet_def]
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h0, hm1, h2⟩ | ⟨h1, h0, hm1, h2⟩ | ⟨h1, h0, hm1, h2⟩ |
        ⟨h1, h0, hm1, _, h2⟩ | ⟨h1, h0, hm1, _, h2⟩) <;>
      · refine ⟨fun m hm ↦ ?_, by convert h2 using 2; omega⟩
        rcases show m = 0 ∨ m = 1 ∨ m = 2 by omega with rfl | rfl | rfl
        · simp [hm1]
        · convert show u 0 ≠ .openSite by simp_all using 2; omega
        · convert show u 1 ≠ .openSite by simp_all using 2; omega
    · rintro ⟨hprev, h2⟩
      have hm1 : u (-1) ≠ .openSite := by simpa using hprev 0 (by omega)
      have h0 : u 0 ≠ .openSite := by
        have := hprev 1 (by omega); convert this using 2; omega
      have h1 : u 1 ≠ .openSite := by
        have := hprev 2 (by omega); convert this using 2; omega
      have h2' : u 2 = .openSite := by convert h2 using 2; omega
      cases hu1 : u 1 <;> cases hu0 : u 0 <;> cases hum1 : u (-1) <;>
        cases hum2 : u (-2) <;> simp_all
  have hdisj : (ps.map fun p ↦ cylOfList p.1).Pairwise Disjoint := by
    dsimp only [ps]
    refine pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_
      (pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_ (by simp))))
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact disj_cylOfList 1 disj_one_zero (by simp [c1]) (by simp [c2, c3, c4, c5])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact disj_cylOfList 0 disj_one_zero (by simp [c2]) (by simp [c3, c4, c5])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact disj_cylOfList (-1) disj_one_zero (by simp [c3]) (by simp [c4, c5])
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      exact disj_cylOfList (-2) disj_zero_neZero.symm (by simp [c4, ne0]) (by simp [c5])
  have hnd : ∀ p ∈ ps, (p.1.map Prod.fst).Nodup := fun p hp ↦ by
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  have hlb : ∀ p ∈ ps, ∀ u ∈ cylOfList p.1, p.2 ≤ g u := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet (-2) 3 := by rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    have hb : rightBaseN3 z = -2 := rightBaseN3_of_0000 hz1 hz0
    have ha' : nextRightBoundary3 z 0 u = 1 := by
      have := nextRightBoundary3_zero_eq_of_firstOpen_rightBase (hb ▸ hfo)
      rw [hb] at this; exact this
    have hm2 : ∀ {m : ℕ}, (1 : ℤ) - (m : ℤ) = -2 ∨ (1 : ℤ) - (m : ℤ) = -3 →
        nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) m =
          decide (u ((1 : ℤ) - (m : ℤ)) ≠ .forceZero) := fun {m} hi ↦ by
      rw [ha']; exact nextBoundarySeq3_zero_0000_m23 hz3 hz2 hz1 hz0 u hi
    have hstep_u := hstep u hfo
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      simp only [c1, c2, c3, c4, c5, ne0, noOpen, cylOfList_cons, cylOfList_nil, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true] at hu
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = true := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      dsimp only
      linarith [eval_0000_S1_0 hz2 hz1 hz0 ha' hz'0 2 (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = true := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.1]
      dsimp only
      linarith [eval_0000_S1_1 hz2 hz1 hz0 ha' hz'0 hz'1 1 (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.1]
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = true := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.2.1]
      dsimp only
      linarith [eval_0000_S1_2 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 0 (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.1]
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.2.1]
      have hz'3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = true := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_true hu.2.2.2.1
      dsimp only
      linarith [eval_0000_1000 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 hz'3 1 (by norm_num) dS1 d1000 d0000]
    · have hz'0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.1]
      have hz'1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.1]
      have hz'2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 = false := by
        rw [ha', nextBoundarySeq3_zero_0000_ge_neg_one u (by omega)]; simp [hu.2.2.1]
      have hz'3 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 3 = false := by
        rw [hm2 (Or.inl (by omega))]; exact decide_eq_false (not_not.mpr hu.2.2.2.1)
      dsimp only
      linarith [eval_0000_0000 hz2 hz1 hz0 ha' hz'0 hz'1 hz'2 hz'3 1 (by norm_num) dS1 d1000 d0000]
  have hsum := sum_le_setIntegral_0000 h hg ps hnd hdisj hcov hlb
  refine le_trans (le_of_eq ?_) hsum
  simp only [ps, c1, c2, c3, c4, c5, ne0, noOpen, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, add_zero, pmf_toMeasure_real_compl_singleton,
    pmf_toMeasure_real_singleton, rParam_eq]
  ring

private lemma driftN3_0000_sum_id {ε₀ ε₁ : ℝ} (hr : rParam ε₀ ε₁ ≠ 0)
    (dS1 d1000 d0000 dmin : ℝ) :
    let r := rParam ε₀ ε₁
    let c1 : ℝ := (ε₀ + ε₁) ^ 3 * ε₁ + (ε₀ + ε₁) ^ 2 * ε₁ * ε₀ +
      (ε₀ + ε₁) * ε₁ * ε₀ ^ 2 + ε₁ * ε₀ ^ 3 + ε₀ ^ 4
    let c0 : ℝ := (3 + dS1) * ((ε₀ + ε₁) ^ 3 * ε₁) + (2 + dS1) * ((ε₀ + ε₁) ^ 2 * ε₁ * ε₀) +
      (1 + dS1) * ((ε₀ + ε₁) * ε₁ * ε₀ ^ 2) + (2 + d1000) * (ε₁ * ε₀ ^ 3) +
      (2 + d0000) * ε₀ ^ 4
    I0_N3 ε₀ ε₁ +
      probN3_0000_0000 ε₀ ε₁ * d0000 +
      probN3_0000_S1 ε₀ ε₁ * dS1 +
      probN3_0000_1000_or_1star00 ε₀ ε₁ * d1000 +
      probN3_0000_star000_or_Estar ε₀ ε₁ * dmin =
    r * ((-1 + dS1) * (1 - ε₀) + (-2 + dS1) * (ε₀ * (1 - ε₀)) + (-3 + dS1) * (ε₀ ^ 2 * ε₁) +
         (-3 + d1000) * (ε₀ ^ 2 * r * ε₁) + (-3 + dmin) * (ε₀ ^ 2 * r * (1 - ε₁)) +
         (-2 + d1000) * (ε₀ ^ 3 * ε₁) + (-2 + d0000) * ε₀ ^ 4 + (-2 + dmin) * (ε₀ ^ 3 * r)) +
      r * ((0 + dS1) * ε₁ + (-1 + dS1) * (ε₀ * (1 - ε₀)) + (-2 + dS1) * (ε₀ ^ 2 * (1 - ε₀)) +
           (-1 + d1000) * (ε₀ ^ 3 * ε₁) + (-1 + d0000) * ε₀ ^ 4 + (-1 + dmin) * (ε₀ ^ 3 * r)) +
      r * ((1 + dS1) * ((ε₀ + ε₁) * ε₁) + (0 + dS1) * (ε₀ * ε₁) +
           (-1 + dS1) * (ε₀ ^ 2 * (1 - ε₀)) + (0 + d1000) * (ε₀ ^ 3 * (1 - ε₀)) +
           (0 + d0000) * ε₀ ^ 4) +
      r * ((2 + dS1) * ((ε₀ + ε₁) ^ 2 * ε₁) + (1 + dS1) * ((ε₀ + ε₁) * ε₀ * ε₁) +
           (0 + dS1) * (ε₀ ^ 2 * ε₁) + (1 + d1000) * (ε₀ ^ 3 * (1 - ε₀)) +
           (1 + d0000) * ε₀ ^ 4) +
      (((ε₀ + ε₁) / r) * c1 + c0) := by
  dsimp only
  have hr' : 1 - ε₀ - ε₁ ≠ 0 := by simpa [rParam_eq] using hr
  rw [I0_N3_def, probN3_0000_0000_def, probN3_0000_S1_def,
    probN3_0000_1000_or_1star00_def, probN3_0000_star000_or_Estar_def, rParam_eq]
  field_simp [hr']
  ring

private lemma tailTerm0000_eq (ε₀ ε₁ dS1 d1000 d0000 : ℝ) (m : ℕ) :
    let c1 : ℝ := (ε₀ + ε₁) ^ 3 * ε₁ + (ε₀ + ε₁) ^ 2 * ε₁ * ε₀ +
      (ε₀ + ε₁) * ε₁ * ε₀ ^ 2 + ε₁ * ε₀ ^ 3 + ε₀ ^ 4
    let c0 : ℝ := (3 + dS1) * ((ε₀ + ε₁) ^ 3 * ε₁) + (2 + dS1) * ((ε₀ + ε₁) ^ 2 * ε₁ * ε₀) +
      (1 + dS1) * ((ε₀ + ε₁) * ε₁ * ε₀ ^ 2) + (2 + d1000) * (ε₁ * ε₀ ^ 3) +
      (2 + d0000) * ε₀ ^ 4
    ((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * c1 + ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * c0 =
      (ε₀ + ε₁) ^ m * rParam ε₀ ε₁ *
        ((((-2 : ℤ) : ℝ) + (m : ℝ) + 4 - ((-1 : ℤ) : ℝ) + dS1) * ((ε₀ + ε₁) ^ 3 * ε₁) +
         (((-2 : ℤ) : ℝ) + (m : ℝ) + 3 - ((-1 : ℤ) : ℝ) + dS1) * ((ε₀ + ε₁) ^ 2 * ε₁ * ε₀) +
         (((-2 : ℤ) : ℝ) + (m : ℝ) + 2 - ((-1 : ℤ) : ℝ) + dS1) * ((ε₀ + ε₁) * ε₁ * ε₀ ^ 2) +
         (((-2 : ℤ) : ℝ) + (m : ℝ) + 3 - ((-1 : ℤ) : ℝ) + d1000) * (ε₁ * ε₀ ^ 3) +
         (((-2 : ℤ) : ℝ) + (m : ℝ) + 3 - ((-1 : ℤ) : ℝ) + d0000) * ε₀ ^ 4) := by
  dsimp only; ring

/-- General one-step partition lower bound from `f_t = (0, 0, 0, 0)` for `n = 3`. -/
theorem integral_n3_0000_general_le {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool}
    (hz3 : z 3 = false) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    {g : NoiseLayer → ℝ} (hg : Integrable g (noiseLayerMeasure ε₀ ε₁ h))
    (dS1 d1000 d0000 C : ℝ) (hd0 : d0000 ≤ dS1) (hd1 : d1000 ≤ dS1) (hC : 0 ≤ C)
    (hstep : ∀ u : NoiseLayer,
      let z' := nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u)
      n3StepInc z 0 u + n3EvalCost z' dS1 d1000 d0000 ≤ g u)
    (hbound : ∀ k : ℕ, ∀ u ∈ firstOpenSet (-2) k, |g u| ≤ ((k : ℝ) + 4) ^ 2 + C) :
    I0_N3 ε₀ ε₁ +
      probN3_0000_0000 ε₀ ε₁ * d0000 +
      probN3_0000_S1 ε₀ ε₁ * dS1 +
      probN3_0000_1000_or_1star00 ε₀ ε₁ * d1000 +
      probN3_0000_star000_or_Estar ε₀ ε₁ * min d0000 d1000 ≤
      ∫ u, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  obtain ⟨hsum, hdec⟩ := integral_firstOpen_decomp4 h hr (-2) hg C hC hbound
  have hb : rightBaseN3 z = -2 := rightBaseN3_of_0000 hz1 hz0
  have hold := modOffset3_of_x000 hz2 hz1 hz0
  have hk0 := setIntegral_firstOpen_zero_0000_le h hz3 hz2 hz1 hz0 hg.integrableOn
    dS1 d1000 d0000 hd0 hd1 (fun u _ ↦ hstep u)
  have hk1 := setIntegral_firstOpen_one_0000_le h hz3 hz2 hz1 hz0 hg.integrableOn
    dS1 d1000 d0000 hd0 (fun u _ ↦ hstep u)
  have hk2 := setIntegral_firstOpen_two_0000_le h hz3 hz2 hz1 hz0 hg.integrableOn
    dS1 d1000 d0000 (fun u _ ↦ hstep u)
  have hk3 := setIntegral_firstOpen_three_0000_le h hz3 hz2 hz1 hz0 hg.integrableOn
    dS1 d1000 d0000 (fun u _ ↦ hstep u)
  have hq : 1 - rParam ε₀ ε₁ = ε₀ + ε₁ := by rw [rParam_eq]; ring
  let c1 : ℝ := (ε₀ + ε₁) ^ 3 * ε₁ + (ε₀ + ε₁) ^ 2 * ε₁ * ε₀ +
    (ε₀ + ε₁) * ε₁ * ε₀ ^ 2 + ε₁ * ε₀ ^ 3 + ε₀ ^ 4
  let c0 : ℝ := (3 + dS1) * ((ε₀ + ε₁) ^ 3 * ε₁) + (2 + dS1) * ((ε₀ + ε₁) ^ 2 * ε₁ * ε₀) +
    (1 + dS1) * ((ε₀ + ε₁) * ε₁ * ε₀ ^ 2) + (2 + d1000) * (ε₁ * ε₀ ^ 3) +
    (2 + d0000) * ε₀ ^ 4
  have htail_le : ((ε₀ + ε₁) / rParam ε₀ ε₁) * c1 + c0 ≤
      ∑' m : ℕ, ∫ u in firstOpenSet (-2) (m + 4), g u ∂P := by
    rw [← tailLinearGeomN3_tsum h hr c1 c0]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) (tailLinearGeomN3_summable h hr c1 c0)
      ((summable_nat_add_iff 4).mpr hsum)
    have hle := setIntegral_firstOpen_add_four_general_N3 h z m
      (hg.integrableOn (s := firstOpenSet (rightBaseN3 z) (m + 4))) dS1 d1000 d0000
      (fun u _ ↦ by simpa only [n3EvalCost_eq] using hstep u)
    rw [hb, hold, hq] at hle
    simpa only [← tailTerm0000_eq ε₀ ε₁ dS1 d1000 d0000 m] using hle
  have hid := driftN3_0000_sum_id hr.ne' dS1 d1000 d0000 (min d0000 d1000)
  dsimp only at hk0 hk1 hid
  linarith

/-- One-step drift lower bound `I0_N3 ε₀ ε₁ ≤ E[Δj̃ | f_t = (0, 0, 0, 0)]` (`eq:I0`,
`Ergodicity.tex:696`). -/
theorem I0_N3_le_integral_n3StepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool}
    (hz3 : z 3 = false) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false) (a : ℤ) :
    I0_N3 ε₀ ε₁ ≤ ∫ u, n3StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  rw [integral_n3StepInc_eq_zero h hr z a]
  have hb : rightBaseN3 z = -2 := rightBaseN3_of_0000 hz1 hz0
  have hlow := integral_n3_0000_general_le h hr hz3 hz2 hz1 hz0
    (integrable_n3StepInc h hr z 0) 0 0 0 1 le_rfl le_rfl zero_le_one
    (fun u ↦ by simp only [n3EvalCost_eq, ite_self, add_zero, le_rfl])
    (fun k u hu ↦ by
      have habs := n3StepInc_abs_le_of_firstOpen_rightBase (hb ▸ hu)
      nlinarith [sq_nonneg (|n3StepInc z 0 u| - 1), sq_abs (n3StepInc z 0 u)])
  simp only [mul_zero, min_self, add_zero] at hlow
  exact hlow

/-- Uniform one-step drift lower bound `min (I0_N3 ε₀ ε₁) (driftN3_1000 ε₀ ε₁) ≤ E[Δj̃]` for every
`z : ℕ → Bool` when `ε₀, ε₁ ≤ 1/2` (`Ergodicity.tex:720-729`). -/
theorem min_I0_1000_le_integral_n3StepInc_all {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2) (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    min (I0_N3 ε₀ ε₁) (driftN3_1000 ε₀ ε₁) ≤
      ∫ u, n3StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  obtain ⟨h0a, h1a, _⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  by_cases hz : z 2 = true ∨ z 1 = true ∨ z 0 = true
  · rw [integral_n3StepInc_eq_driftN3_S1 h hr hz a]
    exact le_trans (min_le_right _ _) (driftN3_1000_le_driftN3_S1 h0a h0b h1a h1b hr)
  · push Not at hz
    have h2 : z 2 = false := Bool.eq_false_iff.mpr hz.1
    have h1 : z 1 = false := Bool.eq_false_iff.mpr hz.2.1
    have h0 : z 0 = false := Bool.eq_false_iff.mpr hz.2.2
    cases hz3 : z 3
    · exact le_trans (min_le_left _ _) (I0_N3_le_integral_n3StepInc h hr hz3 h2 h1 h0 a)
    · rw [integral_n3StepInc_eq_driftN3_1000 h hr hz3 h2 h1 h0 a]
      exact min_le_right _ _

/-- Uniform one-step drift lower bound `driftN3_1000 ε₀ ε₁ ≤ E[Δj̃]` whenever `z 3 = true`
(covering both `(1, 0, 0, 0)` and `(1, *, 0, 0)` in `eq:lb0000`, `Ergodicity.tex:727`). -/
theorem driftN3_1000_le_integral_n3StepInc_of_z3 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2) (hr : 0 < rParam ε₀ ε₁)
    {z : ℕ → Bool} (hz3 : z 3 = true) (a : ℤ) :
    driftN3_1000 ε₀ ε₁ ≤ ∫ u, n3StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  obtain ⟨h0a, h1a, _⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  by_cases hz : z 2 = true ∨ z 1 = true ∨ z 0 = true
  · rw [integral_n3StepInc_eq_driftN3_S1 h hr hz a]
    exact driftN3_1000_le_driftN3_S1 h0a h0b h1a h1b hr
  · push Not at hz
    rw [integral_n3StepInc_eq_driftN3_1000 h hr hz3 (Bool.eq_false_iff.mpr hz.1)
      (Bool.eq_false_iff.mpr hz.2.1) (Bool.eq_false_iff.mpr hz.2.2) a]

end OneStep0000N3

end Papers.arxiv_2506_18632
