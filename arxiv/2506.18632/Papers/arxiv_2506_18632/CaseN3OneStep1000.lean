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

public import Papers.arxiv_2506_18632.CaseN3S1

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case `n = 3`: One-Step Drift and General Partition Lower Bound from `(1, 0, 0, 0)`

Formalizes the exact transition partition and one-step drift from `f_t = (1, 0, 0, 0)`
(`eq:trans1000`, `eq:1step1000`, Section 4.2, `Ergodicity.tex:642`) for
Casse–Marcovici–Poutrel (`arXiv:2506.18632v1`), providing both the general continuation lower bound
`integral_n3_1000_general_le` (for the two-step bound) and the exact one-step drift identity
`integral_n3StepInc_eq_driftN3_1000`. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section OneStep1000N3

/-- Cost assigned to a 4-bit boundary vector `(z' 3, z' 2, z' 1, z' 0)` at the next time step. -/
noncomputable def n3EvalCost (z' : ℕ → Bool) (dS1 d1000 d0000 : ℝ) : ℝ :=
  if z' 2 = true ∨ z' 1 = true ∨ z' 0 = true then dS1
  else if z' 3 = true then d1000 else d0000

@[simp] theorem n3EvalCost_eq (z' : ℕ → Bool) (dS1 d1000 d0000 : ℝ) :
    n3EvalCost z' dS1 d1000 d0000 =
      if z' 2 = true ∨ z' 1 = true ∨ z' 0 = true then dS1
      else if z' 3 = true then d1000 else d0000 := by
  exact rfl

lemma rightBaseN3_of_1000 {z : ℕ → Bool} (hz1 : z 1 = false) (hz0 : z 0 = false) :
    rightBaseN3 z = -2 := by
  rw [rightBaseN3_def, hz0, hz1]; rfl

lemma modOffset3_of_x000 {z : ℕ → Bool} (hz2 : z 2 = false) (hz1 : z 1 = false)
    (hz0 : z 0 = false) :
    modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) = -1 := by
  rw [hz2, hz1, hz0]; simp

/-- When `z` starts with `(1, 0, 0, 0)`, every site `i ≥ -5` satisfies an explicit deterministic
noise predicate for `nextBoundarySeq3 z 0 u a' m`. -/
theorem nextBoundarySeq3_zero_1000 {z : ℕ → Bool}
    (hz3 : z 3 = true) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    (u : NoiseLayer) {a' : ℤ} {m : ℕ} (hi : -5 ≤ a' - (m : ℤ)) :
    nextBoundarySeq3 z 0 u a' m =
      if a' - (m : ℤ) = -2 then decide (u (-2) ≠ .forceZero)
      else decide (u (a' - (m : ℤ)) = .forceOne) := by
  by_cases hm2 : a' - (m : ℤ) = -2
  · rw [ite_eq_left hm2]
    have hall : ∀ k : Fin 3, padRight z 0 (a' - (m : ℤ) + (k.1 : ℤ)) = .zero := by
      intro k; rw [hm2]; fin_cases k
      · simp [hz2]
      · simp [hz1]
      · simp [hz0]
    rw [nextBoundarySeq3_zero_eq_decide_ne_forceZero_of_all_zero hall, hm2]
  · rw [ite_eq_right hm2]
    by_cases hge : -1 ≤ a' - (m : ℤ)
    · exact nextBoundarySeq3_zero_eq_decide_forceOne_of_ge_neg_one hge
    · refine nextBoundarySeq3_zero_eq_decide_forceOne_of_not_all_zero fun hall ↦ ?_
      have hle : a' - (m : ℤ) ≤ -3 := by omega
      have hk_lt : (-3 - (a' - (m : ℤ))).toNat < 3 := by omega
      have hcell := hall ⟨(-3 - (a' - (m : ℤ))).toNat, hk_lt⟩
      have hidx : a' - (m : ℤ) + ((-3 - (a' - (m : ℤ))).toNat : ℤ) = -3 := by omega
      rw [hidx, padRight_of_le (by omega)] at hcell
      have hnat : (0 - (-3 : ℤ)).toNat = 3 := by decide
      rw [hnat, hz3] at hcell; simp at hcell

private def bitOneSet1000 (i : ℤ) : Set LocalNoise :=
  if i = -2 then {y | y ≠ .forceZero} else {.forceOne}

private def bitZeroSet1000 (k : ℕ) (i : ℤ) : Set LocalNoise :=
  if -1 ≤ i ∧ i ≤ -2 + (k : ℤ) then {.forceZero}
  else if i = -2 then {.forceZero} else {y | y ≠ .forceOne}

private lemma disjoint_bitOne_bitZero_1000 (k : ℕ) (i : ℤ) :
    Disjoint (bitOneSet1000 i) (bitZeroSet1000 k i) := by
  dsimp only [bitOneSet1000, bitZeroSet1000]
  split_ifs <;> simp

private lemma bitOne_of_ge_neg_one (i : ℤ) (hi : -1 ≤ i) :
    bitOneSet1000 i = {.forceOne} := by
  dsimp only [bitOneSet1000]; rw [ite_eq_right (by omega)]

private lemma bitZero_of_inRange (k : ℕ) (i : ℤ) (h1 : -1 ≤ i) (h2 : i ≤ -2 + (k : ℤ)) :
    bitZeroSet1000 k i = {.forceZero} := by
  dsimp only [bitZeroSet1000]; rw [ite_eq_left ⟨h1, h2⟩]

private noncomputable def pieces1000 (k : ℕ) (dS1 d1000 d0000 : ℝ) :
    List (List (ℤ × Set LocalNoise) × ℝ) :=
  let a' : ℤ := -2 + (k : ℤ)
  let c1 : List (ℤ × Set LocalNoise) :=
    (a', bitOneSet1000 a') :: (a' + 1, {.openSite}) :: avoidOpenPrefixFrom (-1) (k - 1)
  let c2 : List (ℤ × Set LocalNoise) :=
    (a', bitZeroSet1000 k a') :: (a' - 1, bitOneSet1000 (a' - 1)) ::
      (a' + 1, {.openSite}) :: avoidOpenPrefixFrom (-1) (k - 2)
  let c3 : List (ℤ × Set LocalNoise) :=
    (a', bitZeroSet1000 k a') :: (a' - 1, bitZeroSet1000 k (a' - 1)) ::
      (a' - 2, bitOneSet1000 (a' - 2)) ::
      (a' + 1, {.openSite}) :: avoidOpenPrefixFrom (-1) (k - 3)
  let c4 : List (ℤ × Set LocalNoise) :=
    [(a', bitZeroSet1000 k a'), (a' - 1, bitZeroSet1000 k (a' - 1)),
     (a' - 2, bitZeroSet1000 k (a' - 2)), (a' - 3, bitOneSet1000 (a' - 3)),
     (a' + 1, {.openSite})]
  let c5 : List (ℤ × Set LocalNoise) :=
    [(a', bitZeroSet1000 k a'), (a' - 1, bitZeroSet1000 k (a' - 1)),
     (a' - 2, bitZeroSet1000 k (a' - 2)), (a' - 3, bitZeroSet1000 k (a' - 3)),
     (a' + 1, {.openSite})]
  [(c1, (k : ℝ) - 1 + dS1), (c2, (k : ℝ) - 2 + dS1), (c3, (k : ℝ) - 3 + dS1),
   (c4, (k : ℝ) - 2 + d1000), (c5, (k : ℝ) - 2 + d0000)]

private lemma mem_bitOne_or_bitZero_1000 {k : ℕ} {u : NoiseLayer}
    (hfo : u ∈ firstOpenSet (-2) k) (i : ℤ) (hi : i ≤ -2 + (k : ℤ)) :
    u i ∈ bitOneSet1000 i ∨ u i ∈ bitZeroSet1000 k i := by
  by_cases hi1 : -1 ≤ i
  · have hne : u i ≠ .openSite := by
      have hm := (firstOpenSet_def (-2) k ▸ hfo).1 (i + 1).toNat (by omega)
      convert hm using 2; omega
    rw [bitOne_of_ge_neg_one i hi1, bitZero_of_inRange k i hi1 hi]
    cases hu : u i <;> simp_all
  · have hnot : ¬ (-1 ≤ i ∧ i ≤ -2 + (k : ℤ)) := by omega
    dsimp only [bitOneSet1000, bitZeroSet1000]
    rw [ite_eq_right hnot]
    by_cases him2 : i = -2
    · rw [ite_eq_left him2, ite_eq_left him2]
      by_cases hu : u i = .forceZero <;> simp [hu]
    · rw [ite_eq_right him2, ite_eq_right him2]
      by_cases hu : u i = .forceOne <;> simp [hu]

private lemma pieces1000_disj {k : ℕ} (dS1 d1000 d0000 : ℝ) :
    ((pieces1000 k dS1 d1000 d0000).map fun p ↦ cylOfList p.1).Pairwise Disjoint := by
  let a' : ℤ := -2 + (k : ℤ)
  have hd : ∀ (i : ℤ) {c₁ c₂ : List (ℤ × Set LocalNoise)},
      (i, bitOneSet1000 i) ∈ c₁ → (i, bitZeroSet1000 k i) ∈ c₂ →
      Disjoint (cylOfList c₁) (cylOfList c₂) := fun i {c₁ c₂} h1 h2 ↦
    disj_cylOfList i (disjoint_bitOne_bitZero_1000 k i) h1 h2
  dsimp only [pieces1000]
  refine pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_
    (pairwise_cylOfList_cons ?_ (pairwise_cylOfList_cons ?_ (by simp))))
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact hd a' (by simp [a']) (by simp [a'])
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact hd (a' - 1) (by simp [a']) (by simp [a'])
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact hd (a' - 2) (by simp [a']) (by simp [a'])
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact hd (a' - 3) (by simp [a']) (by simp [a'])

private lemma pieces1000_cov {k : ℕ} (hk : k ≤ 3) (dS1 d1000 d0000 : ℝ) :
    (⋃ p ∈ pieces1000 k dS1 d1000 d0000, cylOfList p.1) = firstOpenSet (-2) k := by
  let a' : ℤ := -2 + (k : ℤ)
  ext u
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨p, hp, hup⟩
    rw [firstOpenSet_def]
    have hmem := (mem_cylOfList_iff u p.1).mp hup
    have hop : u (-2 + 1 + (k : ℤ)) = .openSite := by
      have hop0 : (a' + 1, ({.openSite} : Set LocalNoise)) ∈ p.1 := by
        simp only [pieces1000, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [a']
      have hh := hmem _ hop0
      rw [show (-2 : ℤ) + 1 + (k : ℤ) = a' + 1 by dsimp only [a']; omega]
      exact hh
    refine ⟨fun m hm ↦ ?_, hop⟩
    have hnot_open_bit : ∀ i, -1 ≤ i → i ≤ a' →
        (u i ∈ bitOneSet1000 i ∨ u i ∈ bitZeroSet1000 k i) → u i ≠ .openSite := by
      intro i hi1 hi2 hor
      rw [bitOne_of_ge_neg_one i hi1, bitZero_of_inRange k i hi1 hi2] at hor
      rcases hor with h | h <;> simp_all
    simp only [pieces1000, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · by_cases hma : -2 + 1 + (m : ℤ) = a'
      · rw [hma]; exact hnot_open_bit a' (by omega) le_rfl (Or.inl (hmem _ List.mem_cons_self))
      · have hlt : m < k - 1 := by dsimp only [a'] at hma; omega
        have hav : u ∈ cylOfList (avoidOpenPrefixFrom (-1) (k - 1)) :=
          (mem_cylOfList_iff u _).mpr fun q hq ↦
            hmem q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
        have hu := (mem_cylOfList_avoidOpenPrefixFrom_iff (-1) u (k - 1)).mp hav m hlt
        rwa [show (-2 : ℤ) + 1 + (m : ℤ) = -1 + (m : ℤ) by omega]
    · by_cases hma : -2 + 1 + (m : ℤ) = a'
      · rw [hma]; exact hnot_open_bit a' (by omega) le_rfl (Or.inr (hmem _ List.mem_cons_self))
      · by_cases hma1 : -2 + 1 + (m : ℤ) = a' - 1
        · rw [hma1]
          exact hnot_open_bit (a' - 1) (by omega) (by omega)
            (Or.inl (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        · have hlt : m < k - 2 := by dsimp only [a'] at hma hma1; omega
          have hav : u ∈ cylOfList (avoidOpenPrefixFrom (-1) (k - 2)) :=
            (mem_cylOfList_iff u _).mpr fun q hq ↦
              hmem q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)))
          have hu := (mem_cylOfList_avoidOpenPrefixFrom_iff (-1) u (k - 2)).mp hav m hlt
          rwa [show (-2 : ℤ) + 1 + (m : ℤ) = -1 + (m : ℤ) by omega]
    · by_cases hma : -2 + 1 + (m : ℤ) = a'
      · rw [hma]; exact hnot_open_bit a' (by omega) le_rfl (Or.inr (hmem _ List.mem_cons_self))
      · by_cases hma1 : -2 + 1 + (m : ℤ) = a' - 1
        · rw [hma1]
          exact hnot_open_bit (a' - 1) (by omega) (by omega)
            (Or.inr (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        · have hma2 : -2 + 1 + (m : ℤ) = a' - 2 := by dsimp only [a'] at hma hma1 ⊢; omega
          rw [hma2]
          exact hnot_open_bit (a' - 2) (by omega) (by omega)
            (Or.inl (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    all_goals
      have hc : -2 + 1 + (m : ℤ) = a' ∨ -2 + 1 + (m : ℤ) = a' - 1 ∨
          -2 + 1 + (m : ℤ) = a' - 2 := by dsimp only [a']; omega
      rcases hc with h | h | h <;> rw [h]
      · exact hnot_open_bit a' (by omega) le_rfl (Or.inr (hmem _ List.mem_cons_self))
      · exact hnot_open_bit (a' - 1) (by omega) (by omega)
          (Or.inr (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact hnot_open_bit (a' - 2) (by omega) (by omega)
          (Or.inr (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · intro hfo
    have hfo' := hfo
    rw [firstOpenSet_def] at hfo'
    have hop : u (a' + 1) = .openSite := by
      rw [show a' + 1 = (-2 : ℤ) + 1 + (k : ℤ) by dsimp only [a']; omega]
      exact hfo'.2
    have hpre : ∀ d ≤ k, u ∈ cylOfList (avoidOpenPrefixFrom (-1) d) := fun d hd ↦
      (mem_cylOfList_avoidOpenPrefixFrom_iff (-1) u d).mpr fun j hj ↦ by
        rw [show (-1 : ℤ) + (j : ℤ) = (-2 : ℤ) + 1 + (j : ℤ) by omega]
        exact hfo'.1 j (by omega)
    have h0 := mem_bitOne_or_bitZero_1000 hfo a' (by dsimp only [a']; omega)
    have h1 := mem_bitOne_or_bitZero_1000 hfo (a' - 1) (by dsimp only [a']; omega)
    have h2 := mem_bitOne_or_bitZero_1000 hfo (a' - 2) (by dsimp only [a']; omega)
    have h3 := mem_bitOne_or_bitZero_1000 hfo (a' - 3) (by dsimp only [a']; omega)
    rcases h0 with u0 | u0
    · refine ⟨_, List.mem_cons_self, (mem_cylOfList_iff u _).mpr ?_⟩
      intro q hq; simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · exact u0
      · exact hop
      · exact (mem_cylOfList_iff u _).mp (hpre (k - 1) (by omega)) q hq
    · rcases h1 with u1 | u1
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, (mem_cylOfList_iff u _).mpr ?_⟩
        intro q hq; simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | hq
        · exact u0
        · exact u1
        · exact hop
        · exact (mem_cylOfList_iff u _).mp (hpre (k - 2) (by omega)) q hq
      · rcases h2 with u2 | u2
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            (mem_cylOfList_iff u _).mpr ?_⟩
          intro q hq; simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | rfl | rfl | hq
          · exact u0
          · exact u1
          · exact u2
          · exact hop
          · exact (mem_cylOfList_iff u _).mp (hpre (k - 3) (by omega)) q hq
        · rcases h3 with u3 | u3
          · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              List.mem_cons_self)), (mem_cylOfList_iff u _).mpr ?_⟩
            intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
          · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))), (mem_cylOfList_iff u _).mpr ?_⟩
            intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma bit_eval_1000 {z : ℕ → Bool}
    (hz3 : z 3 = true) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    {k : ℕ} (hk : k ≤ 3) {u : NoiseLayer} (hu : u ∈ firstOpenSet (-2) k)
    (m : ℕ) (hm : m ≤ 3) :
    let a' := -2 + (k : ℤ)
    (u (a' - (m : ℤ)) ∈ bitOneSet1000 (a' - (m : ℤ)) →
      nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) m = true) ∧
    (u (a' - (m : ℤ)) ∈ bitZeroSet1000 k (a' - (m : ℤ)) →
      nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) m = false) := by
  have hb : rightBaseN3 z = -2 := rightBaseN3_of_1000 hz1 hz0
  have ha' : nextRightBoundary3 z 0 u = -2 + (k : ℤ) := by
    have := nextRightBoundary3_zero_eq_of_firstOpen_rightBase (hb ▸ hu)
    rw [hb] at this; exact this
  rw [ha', nextBoundarySeq3_zero_1000 hz3 hz2 hz1 hz0 u (by omega)]
  let i : ℤ := -2 + (k : ℤ) - (m : ℤ)
  change (u i ∈ bitOneSet1000 i → _) ∧ (u i ∈ bitZeroSet1000 k i → _)
  constructor
  · intro hi
    by_cases him2 : i = -2
    · rw [ite_eq_left him2]; dsimp only [bitOneSet1000] at hi
      rw [ite_eq_left him2] at hi
      exact decide_eq_true (by simpa [i, him2] using hi)
    · rw [ite_eq_right him2]; dsimp only [bitOneSet1000] at hi
      rw [ite_eq_right him2] at hi
      exact decide_eq_true hi
  · intro hi
    by_cases him2 : i = -2
    · rw [ite_eq_left him2]; dsimp only [bitZeroSet1000] at hi
      have hnot : ¬ (-1 ≤ i ∧ i ≤ -2 + (k : ℤ)) := by dsimp only [i] at him2 ⊢; omega
      rw [ite_eq_right hnot, ite_eq_left him2] at hi
      have hfz : u (-2) = .forceZero := by simpa [i, him2] using hi
      simp [hfz]
    · rw [ite_eq_right him2]; dsimp only [bitZeroSet1000] at hi
      rw [ite_eq_right him2] at hi
      split_ifs at hi
      · have hfz : u i = .forceZero := hi
        dsimp only [i] at hfz
        simp [hfz]
      · exact decide_eq_false hi

private lemma pieces1000_eval {z : ℕ → Bool}
    (hz3 : z 3 = true) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    {k : ℕ} (hk : k ≤ 3) (dS1 d1000 d0000 : ℝ) :
    ∀ p ∈ pieces1000 k dS1 d1000 d0000, ∀ u ∈ cylOfList p.1,
      n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
        dS1 d1000 d0000 = p.2 := by
  intro p hp u hu
  have hfo : u ∈ firstOpenSet (-2) k := by
    rw [← pieces1000_cov hk dS1 d1000 d0000]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
  have hb : rightBaseN3 z = -2 := rightBaseN3_of_1000 hz1 hz0
  have ha' : nextRightBoundary3 z 0 u = -2 + (k : ℤ) := by
    have := nextRightBoundary3_zero_eq_of_firstOpen_rightBase (hb ▸ hfo)
    rw [hb] at this; exact this
  have hmem := (mem_cylOfList_iff u p.1).mp hu
  have ev := bit_eval_1000 hz3 hz2 hz1 hz0 hk hfo
  have hold := modOffset3_of_x000 hz2 hz1 hz0
  rw [n3StepInc_def]; dsimp only
  rw [modPos3_eq, modPos3_eq, hold, n3EvalCost_eq]
  simp only [pieces1000, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · have hb0 := (ev 0 (by omega)).1 (by simpa using hmem _ List.mem_cons_self)
    rw [hb0, ha']; simp; ring
  · have hb0 := (ev 0 (by omega)).2 (by simpa using hmem _ List.mem_cons_self)
    have hb1 := (ev 1 (by omega)).1
      (by simpa using hmem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hb0, hb1, ha']; simp; ring
  · have hb0 := (ev 0 (by omega)).2 (by simpa using hmem _ List.mem_cons_self)
    have hb1 := (ev 1 (by omega)).2
      (by simpa using hmem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hb2 := (ev 2 (by omega)).1
      (by simpa using hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [hb0, hb1, hb2, ha']; simp; ring
  · have hb0 := (ev 0 (by omega)).2 (by simpa using hmem _ List.mem_cons_self)
    have hb1 := (ev 1 (by omega)).2
      (by simpa using hmem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hb2 := (ev 2 (by omega)).2
      (by simpa using hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hb3 := (ev 3 (by omega)).1
      (by simpa using hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [hb0, hb1, hb2, hb3, ha']; simp; ring
  · have hb0 := (ev 0 (by omega)).2 (by simpa using hmem _ List.mem_cons_self)
    have hb1 := (ev 1 (by omega)).2
      (by simpa using hmem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hb2 := (ev 2 (by omega)).2
      (by simpa using hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hb3 := (ev 3 (by omega)).2
      (by simpa using hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    rw [hb0, hb1, hb2, hb3, ha']; simp; ring

private lemma pieces1000_nodup {k : ℕ} (hk : k ≤ 3) (dS1 d1000 d0000 : ℝ) :
    ∀ p ∈ pieces1000 k dS1 d1000 d0000, (p.1.map Prod.fst).Nodup := by
  intro p hp
  simp only [pieces1000, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or]
    refine ⟨⟨by omega, ?_⟩, ?_, nodup_avoidOpenPrefixFrom_fst (-1) (k - 1)⟩
    · rintro ⟨q, hq, heq⟩; have := mem_avoidOpenPrefixFrom_bounds (-1) (k - 1) q hq; omega
    · rintro ⟨q, hq, heq⟩; have := mem_avoidOpenPrefixFrom_bounds (-1) (k - 1) q hq; omega
  · simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or]
    refine ⟨⟨by omega, by omega, ?_⟩, ⟨by omega, ?_⟩, ?_,
      nodup_avoidOpenPrefixFrom_fst (-1) (k - 2)⟩
    · rintro ⟨q, hq, heq⟩; have := mem_avoidOpenPrefixFrom_bounds (-1) (k - 2) q hq; omega
    · rintro ⟨q, hq, heq⟩; have := mem_avoidOpenPrefixFrom_bounds (-1) (k - 2) q hq; omega
    · rintro ⟨q, hq, heq⟩; have := mem_avoidOpenPrefixFrom_bounds (-1) (k - 2) q hq; omega
  · have hk0 : k - 3 = 0 := by omega
    rw [hk0, avoidOpenPrefixFrom_zero]
    exact nodup_of_distinct4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      _ _ _ _
  · exact nodup_of_distinct5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) _ _ _ _ _
  · exact nodup_of_distinct5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) _ _ _ _ _

private lemma pieces1000_sum_eq {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (k : ℕ) (hk : k ≤ 3)
    (dS1 d1000 d0000 : ℝ) :
    ((pieces1000 k dS1 d1000 d0000).map
      fun p ↦ p.2 * (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList p.1)).sum =
    if k = 0 then rParam ε₀ ε₁ *
        ((-1 + dS1) * (1 - ε₀) + (-2 + dS1) * (ε₀ * ε₁) + (-3 + dS1) * (ε₀ * (1 - ε₁) * ε₁) +
         (-2 + d1000) * (ε₀ * (1 - ε₁) ^ 2 * ε₁) + (-2 + d0000) * (ε₀ * (1 - ε₁) ^ 3))
    else if k = 1 then rParam ε₀ ε₁ *
        ((0 + dS1) * ε₁ + (-1 + dS1) * (ε₀ * (1 - ε₀)) + (-2 + dS1) * (ε₀ ^ 2 * ε₁) +
         (-1 + d1000) * (ε₀ ^ 2 * (1 - ε₁) * ε₁) + (-1 + d0000) * (ε₀ ^ 2 * (1 - ε₁) ^ 2))
    else if k = 2 then rParam ε₀ ε₁ *
        ((1 + dS1) * ((ε₀ + ε₁) * ε₁) + (0 + dS1) * (ε₀ * ε₁) +
         (-1 + dS1) * (ε₀ ^ 2 * (1 - ε₀)) + (0 + d1000) * (ε₀ ^ 3 * ε₁) +
         (0 + d0000) * (ε₀ ^ 3 * (1 - ε₁)))
    else rParam ε₀ ε₁ *
        ((2 + dS1) * ((ε₀ + ε₁) ^ 2 * ε₁) + (1 + dS1) * ((ε₀ + ε₁) * ε₀ * ε₁) +
         (0 + dS1) * (ε₀ ^ 2 * ε₁) + (1 + d1000) * (ε₀ ^ 3 * (1 - ε₀)) +
         (1 + d0000) * ε₀ ^ 4) := by
  have hnd := pieces1000_nodup hk dS1 d1000 d0000
  have hreal : ∀ p ∈ pieces1000 k dS1 d1000 d0000,
      (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList p.1) =
        (p.1.map fun q ↦ (noisePMF ε₀ ε₁ h).toMeasure.real q.2).prod := fun p hp ↦
    noiseLayerMeasure_cylOfList_real h p.1 (hnd p hp)
  have hmap : ((pieces1000 k dS1 d1000 d0000).map
      fun p ↦ p.2 * (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList p.1)) =
      (pieces1000 k dS1 d1000 d0000).map
        fun p ↦ p.2 * (p.1.map fun q ↦ (noisePMF ε₀ ε₁ h).toMeasure.real q.2).prod :=
    List.map_congr_left fun p hp ↦ by rw [hreal p hp]
  rw [hmap]
  interval_cases k <;>
    (simp only [pieces1000, bitOneSet1000, bitZeroSet1000, List.map_cons, List.map_nil,
       List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, add_zero,
       prod_avoidOpenPrefixFrom_real];
     norm_num;
     simp only [← ne_eq, pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton,
       rParam_eq];
     ring)

private lemma setIntegral_firstOpen_1000_le {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {z : ℕ → Bool} (hz3 : z 3 = true) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    (k : ℕ) (hk : k ≤ 3) {g : NoiseLayer → ℝ}
    (hg : IntegrableOn g (firstOpenSet (-2) k) (noiseLayerMeasure ε₀ ε₁ h))
    (dS1 d1000 d0000 : ℝ)
    (hstep : ∀ u ∈ firstOpenSet (-2) k,
      n3StepInc z 0 u + n3EvalCost (nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u))
        dS1 d1000 d0000 ≤ g u) :
    ((pieces1000 k dS1 d1000 d0000).map
        fun p ↦ p.2 * (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList p.1)).sum ≤
      ∫ u in firstOpenSet (-2) k, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  refine sum_le_setIntegral_of_cylPartition hg (pieces1000 k dS1 d1000 d0000)
    (pieces1000_disj dS1 d1000 d0000) (pieces1000_cov hk dS1 d1000 d0000) fun p hp u hu ↦ ?_
  have hfo : u ∈ firstOpenSet (-2) k := by
    rw [← pieces1000_cov hk dS1 d1000 d0000]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
  have hev := pieces1000_eval hz3 hz2 hz1 hz0 hk dS1 d1000 d0000 p hp u hu
  linarith [hstep u hfo]

/-- Decomposition of `∫ g ∂P` into `firstOpenSet b k` (`k = 0..3`) plus the `(m + 4)` tail. -/
theorem integral_firstOpen_decomp4 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (b : ℤ) {g : NoiseLayer → ℝ}
    (hg : Integrable g (noiseLayerMeasure ε₀ ε₁ h)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ k : ℕ, ∀ u ∈ firstOpenSet b k, |g u| ≤ ((k : ℝ) + 4) ^ 2 + C) :
    Summable (fun k : ℕ ↦
      ∫ u in firstOpenSet b k, g u ∂(noiseLayerMeasure ε₀ ε₁ h)) ∧
    ∫ u, g u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      (∫ u in firstOpenSet b 0, g u ∂(noiseLayerMeasure ε₀ ε₁ h)) +
      ((∫ u in firstOpenSet b 1, g u ∂(noiseLayerMeasure ε₀ ε₁ h)) +
      ((∫ u in firstOpenSet b 2, g u ∂(noiseLayerMeasure ε₀ ε₁ h)) +
      ((∫ u in firstOpenSet b 3, g u ∂(noiseLayerMeasure ε₀ ε₁ h)) +
      ∑' m : ℕ, ∫ u in firstOpenSet b (m + 4), g u ∂(noiseLayerMeasure ε₀ ε₁ h)))) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  have hcompl : (⋃ k : ℕ, firstOpenSet b k) =ᵐ[P] Set.univ := by
    rw [iUnion_firstOpenSet_eq_compl_noOpenSet, Filter.eventuallyEqSet_univ,
      MeasureTheory.mem_ae_iff, compl_compl]
    exact noiseLayerMeasure_noOpenSet_eq_zero h hr b
  have hdecomp : ∫ u, g u ∂P = ∑' k : ℕ, ∫ u in firstOpenSet b k, g u ∂P := by
    rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm,
      integral_iUnion (measurableSet_firstOpenSet b) (pairwise_disjoint_firstOpenSet b)
        hg.integrableOn]
  have hsum : Summable (fun k : ℕ ↦ ∫ u in firstOpenSet b k, g u ∂P) :=
    summable_firstOpen_of_bound h hr b hg 4 C (by norm_num) hC hbound
  refine ⟨hsum, ?_⟩
  rw [hdecomp, Summable.tsum_eq_zero_add hsum,
    Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mpr hsum),
    Summable.tsum_eq_zero_add ((summable_nat_add_iff 2).mpr hsum),
    Summable.tsum_eq_zero_add ((summable_nat_add_iff 3).mpr hsum)]

theorem tailLinearGeomN3_summable {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (c1 c0 : ℝ) :
    Summable (fun m : ℕ ↦
      ((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * c1 +
        ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * c0) := by
  obtain ⟨hε0, hε1, _⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hq : 1 - rParam ε₀ ε₁ = ε₀ + ε₁ := by rw [rParam_eq]; ring
  have hq0 : 0 ≤ ε₀ + ε₁ := add_nonneg hε0 hε1
  have hq1 : ε₀ + ε₁ < 1 := by rw [← hq]; linarith
  have hnorm : ‖ε₀ + ε₁‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  exact (((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_right _).mul_right _).add
    (((summable_geometric_of_lt_one hq0 hq1).mul_right _).mul_right _)

theorem tailLinearGeomN3_tsum {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (c1 c0 : ℝ) :
    ∑' m : ℕ, (((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * c1 +
        ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * c0) =
      ((ε₀ + ε₁) / rParam ε₀ ε₁) * c1 + c0 := by
  obtain ⟨hε0, hε1, _⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hq : 1 - rParam ε₀ ε₁ = ε₀ + ε₁ := by rw [rParam_eq]; ring
  have hq0 : 0 ≤ ε₀ + ε₁ := add_nonneg hε0 hε1
  have hq1 : ε₀ + ε₁ < 1 := by rw [← hq]; linarith
  have hnorm : ‖ε₀ + ε₁‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hgeom0 := tsum_geom_mul_r h hr
  have hgeom1 := tsum_nat_mul_geom_mul_r h hr
  rw [hq] at hgeom0 hgeom1
  have h1s : (∑' m : ℕ, ((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * c1) =
      ((ε₀ + ε₁) / rParam ε₀ ε₁) * c1 := by rw [tsum_mul_right, hgeom1]
  have h0s : (∑' m : ℕ, ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * c0) = 1 * c0 := by
    rw [tsum_mul_right, hgeom0]
  rw [Summable.tsum_add
    (((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_right _).mul_right _)
    (((summable_geometric_of_lt_one hq0 hq1).mul_right _).mul_right _), h1s, h0s, one_mul]

private lemma driftN3_1000_sum_id {ε₀ ε₁ : ℝ} (hr : rParam ε₀ ε₁ ≠ 0) (dS1 d1000 d0000 : ℝ) :
    let c1 : ℝ := (ε₀ + ε₁) ^ 3 * ε₁ + (ε₀ + ε₁) ^ 2 * ε₁ * ε₀ +
      (ε₀ + ε₁) * ε₁ * ε₀ ^ 2 + ε₁ * ε₀ ^ 3 + ε₀ ^ 4
    let c0 : ℝ := (3 + dS1) * ((ε₀ + ε₁) ^ 3 * ε₁) + (2 + dS1) * ((ε₀ + ε₁) ^ 2 * ε₁ * ε₀) +
      (1 + dS1) * ((ε₀ + ε₁) * ε₁ * ε₀ ^ 2) + (2 + d1000) * (ε₁ * ε₀ ^ 3) +
      (2 + d0000) * ε₀ ^ 4
    driftN3_1000 ε₀ ε₁ +
      probN3_1000_S1 ε₀ ε₁ * dS1 +
      probN3_1000_1000 ε₀ ε₁ * d1000 +
      probN3_1000_0000 ε₀ ε₁ * d0000 =
    rParam ε₀ ε₁ *
        ((-1 + dS1) * (1 - ε₀) + (-2 + dS1) * (ε₀ * ε₁) + (-3 + dS1) * (ε₀ * (1 - ε₁) * ε₁) +
         (-2 + d1000) * (ε₀ * (1 - ε₁) ^ 2 * ε₁) + (-2 + d0000) * (ε₀ * (1 - ε₁) ^ 3)) +
      rParam ε₀ ε₁ *
        ((0 + dS1) * ε₁ + (-1 + dS1) * (ε₀ * (1 - ε₀)) + (-2 + dS1) * (ε₀ ^ 2 * ε₁) +
         (-1 + d1000) * (ε₀ ^ 2 * (1 - ε₁) * ε₁) + (-1 + d0000) * (ε₀ ^ 2 * (1 - ε₁) ^ 2)) +
      rParam ε₀ ε₁ *
        ((1 + dS1) * ((ε₀ + ε₁) * ε₁) + (0 + dS1) * (ε₀ * ε₁) +
         (-1 + dS1) * (ε₀ ^ 2 * (1 - ε₀)) + (0 + d1000) * (ε₀ ^ 3 * ε₁) +
         (0 + d0000) * (ε₀ ^ 3 * (1 - ε₁))) +
      rParam ε₀ ε₁ *
        ((2 + dS1) * ((ε₀ + ε₁) ^ 2 * ε₁) + (1 + dS1) * ((ε₀ + ε₁) * ε₀ * ε₁) +
         (0 + dS1) * (ε₀ ^ 2 * ε₁) + (1 + d1000) * (ε₀ ^ 3 * (1 - ε₀)) +
         (1 + d0000) * ε₀ ^ 4) +
      (((ε₀ + ε₁) / rParam ε₀ ε₁) * c1 + c0) := by
  dsimp only
  have hr' : 1 - ε₀ - ε₁ ≠ 0 := by simpa [rParam_eq] using hr
  rw [driftN3_1000_def, probN3_1000_S1_def, probN3_1000_1000_def, probN3_1000_0000_def, rParam_eq]
  field_simp [hr']
  ring

private lemma tailTerm1000_eq (ε₀ ε₁ dS1 d1000 d0000 : ℝ) (m : ℕ) :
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

/-- General one-step partition lower bound from `f_t = (1, 0, 0, 0)` for `n = 3`. -/
theorem integral_n3_1000_general_le {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool}
    (hz3 : z 3 = true) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false)
    {g : NoiseLayer → ℝ} (hg : Integrable g (noiseLayerMeasure ε₀ ε₁ h))
    (dS1 d1000 d0000 C : ℝ) (hC : 0 ≤ C)
    (hstep : ∀ u : NoiseLayer,
      let z' := nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u)
      n3StepInc z 0 u + n3EvalCost z' dS1 d1000 d0000 ≤ g u)
    (hbound : ∀ k : ℕ, ∀ u ∈ firstOpenSet (-2) k, |g u| ≤ ((k : ℝ) + 4) ^ 2 + C) :
    driftN3_1000 ε₀ ε₁ +
      probN3_1000_S1 ε₀ ε₁ * dS1 +
      probN3_1000_1000 ε₀ ε₁ * d1000 +
      probN3_1000_0000 ε₀ ε₁ * d0000 ≤
      ∫ u, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  obtain ⟨hsum, hdec⟩ := integral_firstOpen_decomp4 h hr (-2) hg C hC hbound
  have hb : rightBaseN3 z = -2 := rightBaseN3_of_1000 hz1 hz0
  have hold := modOffset3_of_x000 hz2 hz1 hz0
  have hk0 := setIntegral_firstOpen_1000_le h hz3 hz2 hz1 hz0 0 (by omega)
    hg.integrableOn dS1 d1000 d0000 (fun u _ ↦ hstep u)
  have hk1 := setIntegral_firstOpen_1000_le h hz3 hz2 hz1 hz0 1 (by omega)
    hg.integrableOn dS1 d1000 d0000 (fun u _ ↦ hstep u)
  have hk2 := setIntegral_firstOpen_1000_le h hz3 hz2 hz1 hz0 2 (by omega)
    hg.integrableOn dS1 d1000 d0000 (fun u _ ↦ hstep u)
  have hk3 := setIntegral_firstOpen_1000_le h hz3 hz2 hz1 hz0 3 (by omega)
    hg.integrableOn dS1 d1000 d0000 (fun u _ ↦ hstep u)
  rw [pieces1000_sum_eq h 0 (by omega)] at hk0
  rw [pieces1000_sum_eq h 1 (by omega)] at hk1
  rw [pieces1000_sum_eq h 2 (by omega)] at hk2
  rw [pieces1000_sum_eq h 3 (by omega)] at hk3
  norm_num at hk0 hk1 hk2 hk3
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
    simpa only [← tailTerm1000_eq ε₀ ε₁ dS1 d1000 d0000 m] using hle
  have hid := driftN3_1000_sum_id hr.ne' dS1 d1000 d0000
  dsimp only at hid
  linarith

/-- Exact one-step drift `E[Δj̃ | f_t = (1, 0, 0, 0)] = driftN3_1000 ε₀ ε₁`
(`eq:1step1000`, `Ergodicity.tex:642`). -/
theorem integral_n3StepInc_eq_driftN3_1000 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool}
    (hz3 : z 3 = true) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false) (a : ℤ) :
    ∫ u, n3StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) = driftN3_1000 ε₀ ε₁ := by
  rw [integral_n3StepInc_eq_zero h hr z a]
  let P := noiseLayerMeasure ε₀ ε₁ h
  have hb : rightBaseN3 z = -2 := rightBaseN3_of_1000 hz1 hz0
  have hold := modOffset3_of_x000 hz2 hz1 hz0
  have hint := integrable_n3StepInc h hr z 0
  have hbound : ∀ k : ℕ, ∀ u ∈ firstOpenSet (-2) k, |n3StepInc z 0 u| ≤ ((k : ℝ) + 4) ^ 2 + 0 :=
    fun k u hu ↦ by
      have habs := n3StepInc_abs_le_of_firstOpen_rightBase (hb ▸ hu)
      nlinarith [sq_nonneg (|n3StepInc z 0 u| - 1), sq_abs (n3StepInc z 0 u)]
  obtain ⟨_, hdec⟩ := integral_firstOpen_decomp4 h hr (-2) hint 0 le_rfl hbound
  have hk_eq : ∀ k : ℕ, k ≤ 3 →
      ∫ u in firstOpenSet (-2) k, n3StepInc z 0 u ∂P =
        ((pieces1000 k 0 0 0).map fun p ↦ p.2 * P.real (cylOfList p.1)).sum := fun k hk ↦
    eq_setIntegral_of_cylPartition hint.integrableOn (pieces1000 k 0 0 0)
      (pieces1000_disj 0 0 0) (pieces1000_cov hk 0 0 0) fun p hp u hu ↦ by
        have hev := pieces1000_eval hz3 hz2 hz1 hz0 hk 0 0 0 p hp u hu
        simp only [n3EvalCost_eq, ite_self, add_zero] at hev
        exact hev
  have hk0 := hk_eq 0 (by omega); rw [pieces1000_sum_eq h 0 (by omega)] at hk0
  have hk1 := hk_eq 1 (by omega); rw [pieces1000_sum_eq h 1 (by omega)] at hk1
  have hk2 := hk_eq 2 (by omega); rw [pieces1000_sum_eq h 2 (by omega)] at hk2
  have hk3 := hk_eq 3 (by omega); rw [pieces1000_sum_eq h 3 (by omega)] at hk3
  norm_num at hk0 hk1 hk2 hk3
  have hq : 1 - rParam ε₀ ε₁ = ε₀ + ε₁ := by rw [rParam_eq]; ring
  let c1 : ℝ := (ε₀ + ε₁) ^ 3 * ε₁ + (ε₀ + ε₁) ^ 2 * ε₁ * ε₀ +
    (ε₀ + ε₁) * ε₁ * ε₀ ^ 2 + ε₁ * ε₀ ^ 3 + ε₀ ^ 4
  let c0 : ℝ := 3 * ((ε₀ + ε₁) ^ 3 * ε₁) + 2 * ((ε₀ + ε₁) ^ 2 * ε₁ * ε₀) +
    1 * ((ε₀ + ε₁) * ε₁ * ε₀ ^ 2) + 2 * (ε₁ * ε₀ ^ 3) + 2 * ε₀ ^ 4
  have htail_eq : ∑' m : ℕ, ∫ u in firstOpenSet (-2) (m + 4), n3StepInc z 0 u ∂P =
      ((ε₀ + ε₁) / rParam ε₀ ε₁) * c1 + c0 := by
    rw [← tailLinearGeomN3_tsum h hr c1 c0]
    refine tsum_congr fun m ↦ ?_
    have hev := integral_firstOpen_add_four_n3StepInc h z m
      (hint.integrableOn (s := firstOpenSet (rightBaseN3 z) (m + 4)))
    dsimp only at hev
    rw [hb, hold, hq] at hev
    have htail_id := tailTerm1000_eq ε₀ ε₁ 0 0 0 m
    dsimp only at htail_id
    simp only [add_zero] at htail_id
    dsimp only [c1, c0]
    rw [hev, ← htail_id]
  have hid := driftN3_1000_sum_id hr.ne' 0 0 0
  dsimp only at hid
  simp only [mul_zero, add_zero] at hid
  linarith

end OneStep1000N3

end Papers.arxiv_2506_18632

