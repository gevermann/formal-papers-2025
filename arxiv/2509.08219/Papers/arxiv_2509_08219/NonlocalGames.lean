module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Jiyoung
   Yun, Ashutosh Rai, Si-Hyeon Lee, Joonwoo Bae, "Enhancing Sum Capacity via Quantum and
   No-Signaling Cooperation Between Transmitters", arXiv:2509.08219v3,
   https://arxiv.org/abs/2509.08219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08219.Cooperation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Promise-Free $K$-Party Nonlocal Games and Pseudo-Telepathy

Promise-free $K$-party nonlocal games from Section II-C of Nam, Park, Yun, Rai, Lee, and Bae
(`arXiv:2509.08219v3`):

1. **Nonlocal games and winning probability**: `NonlocalGame`, uniform-question winning
   probability `gameWinProb`, maximum winning probability `maxGameWinProb`, attainment of
   `maxGameWinProb .classical` by deterministic product strategies, winning strategies
   `IsWinningStrategy`, and `r`-pseudo-telepathy games `IsPseudoTelepathyGame`.
2. **Losing-input witness under classical suboptimality**:
   `exists_notMem_winningSet_of_maxGameWinProb_classical_lt_one` showing that whenever
   $p_w^{\mathrm{C}}(G) < 1$, any full-support product question distribution paired with a
   classical cooperation assigns strictly positive probability to at least one losing
   question-answer tuple.

## Main declarations

- `Papers.arxiv_2509_08219.NonlocalGame`,
  `Papers.arxiv_2509_08219.gameWinProb`,
  `Papers.arxiv_2509_08219.gameWinProb_eq_one_iff`,
  `Papers.arxiv_2509_08219.gameWinProb_eq_one_iff_support`,
  `Papers.arxiv_2509_08219.maxGameWinProb`,
  `Papers.arxiv_2509_08219.isGreatest_gameWinProb_classical`,
  `Papers.arxiv_2509_08219.maxGameWinProb_classical_eq_max_deterministic`,
  `Papers.arxiv_2509_08219.IsWinningStrategy`,
  `Papers.arxiv_2509_08219.IsPseudoTelepathyGame`,
  `Papers.arxiv_2509_08219.exists_notMem_winningSet_of_maxGameWinProb_classical_lt_one`.

## Source correspondence

In `2608_final.tex` (`arXiv:2509.08219v3`):
- Section II-C (promise-free $K$-party nonlocal games, maximum winning probability $p_w^r(G)$,
  winning strategies, and $r$-pseudo-telepathy games): `NonlocalGame`, `gameWinProb`,
  `maxGameWinProb`, `IsWinningStrategy`, `IsPseudoTelepathyGame`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset Function InformationTheory Set

namespace Papers.arxiv_2509_08219

/-! ### Promise-free $K$-party non-local games and winning probabilities -/

/-- A promise-free multipartite non-local game with party index type `ι`, question alphabets `Q i`,
answer alphabets `A i`, and winning predicate `winningSet ⊆ (∀ i, Q i) × (∀ i, A i)`. -/
@[ext]
structure NonlocalGame (ι : Type*) (Q A : ι → Type*) where
  /-- Set of winning question-answer pairs `(q, a)`. -/
  winningSet : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))

section GameWinProb

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q A : ι → Type*}

/-- Winning probability of a cooperation strategy `P : DiscreteChannel (∀ i, Q i) (∀ i, A i)` in a
promise-free non-local game `G` under a uniform question distribution:
$\frac{1}{|\mathcal{Q}_{[K]}|} \sum_{(q, a) \in \mathcal{W}} P(a \mid q)$. -/
def gameWinProb [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (G : NonlocalGame ι Q A) (P : DiscreteChannel (∀ i, Q i) (∀ i, A i)) : ℝ :=
  (∑ q : ∀ i, Q i, ∑ a : ∀ i, A i,
    @ite ℝ ((q, a) ∈ G.winningSet) (Classical.propDecidable _) (P q a).toReal 0) /
    (Fintype.card (∀ i, Q i) : ℝ)

/-- Definitional expansion of `gameWinProb`. -/
theorem gameWinProb_def [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (G : NonlocalGame ι Q A) (P : DiscreteChannel (∀ i, Q i) (∀ i, A i)) :
    gameWinProb G P =
      (∑ q : ∀ i, Q i, ∑ a : ∀ i, A i,
        @ite ℝ ((q, a) ∈ G.winningSet) (Classical.propDecidable _) (P q a).toReal 0) /
        (Fintype.card (∀ i, Q i) : ℝ) := rfl

/-- Variant of `gameWinProb_def` using any decidable membership predicate on `G.winningSet`. -/
theorem gameWinProb_eq_of_decidable [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (G : NonlocalGame ι Q A) (P : DiscreteChannel (∀ i, Q i) (∀ i, A i))
    [DecidablePred (· ∈ G.winningSet)] :
    gameWinProb G P = (∑ q : ∀ i, Q i, ∑ a : ∀ i, A i,
      if (q, a) ∈ G.winningSet then (P q a).toReal else 0) /
      (Fintype.card (∀ i, Q i) : ℝ) := by
  rw [gameWinProb_def]; congr 1
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl

/-- The winning probability `gameWinProb G P` is always nonnegative. -/
theorem gameWinProb_nonneg [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (G : NonlocalGame ι Q A) (P : DiscreteChannel (∀ i, Q i) (∀ i, A i)) :
    0 ≤ gameWinProb G P := by
  classical rw [gameWinProb_eq_of_decidable]
  exact div_nonneg (Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun a _ ↦ by
    split_ifs <;> positivity) (Nat.cast_nonneg _)

/-- The winning probability `gameWinProb G P` is at most `1`. -/
theorem gameWinProb_le_one [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (G : NonlocalGame ι Q A) (P : DiscreteChannel (∀ i, Q i) (∀ i, A i)) :
    gameWinProb G P ≤ 1 := by
  classical
  rw [gameWinProb_eq_of_decidable]
  rcases Nat.eq_zero_or_pos (Fintype.card (∀ i, Q i)) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    calc (∑ q : ∀ i, Q i, ∑ a : ∀ i, A i,
          if (q, a) ∈ G.winningSet then (P q a).toReal else 0)
        ≤ ∑ q : ∀ i, Q i, ∑ a : ∀ i, A i, (P q a).toReal :=
          Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun a _ ↦ by
            split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
      _ = Fintype.card (∀ i, Q i) := by simp [PMF.sum_toReal_eq_one]

/-- On nonempty question alphabets, `gameWinProb G P = 1` if and only if `P q a = 0` for all
losing question-answer pairs `(q, a) ∉ G.winningSet`. -/
theorem gameWinProb_eq_one_iff [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Fintype (A i)]
    {G : NonlocalGame ι Q A} {P : DiscreteChannel (∀ i, Q i) (∀ i, A i)} :
    gameWinProb G P = 1 ↔ ∀ q a, (q, a) ∉ G.winningSet → P q a = 0 := by
  classical
  have hcard_pos : 0 < (Fintype.card (∀ i, Q i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [gameWinProb_eq_of_decidable, div_eq_iff hcard_pos.ne', one_mul]
  have htotal : (Fintype.card (∀ i, Q i) : ℝ) =
      ∑ q : ∀ i, Q i, ∑ a : ∀ i, A i, (P q a).toReal := by simp [PMF.sum_toReal_eq_one]
  have hle : ∀ (q : ∀ i, Q i) (a : ∀ i, A i),
      (if (q, a) ∈ G.winningSet then (P q a).toReal else 0) ≤ (P q a).toReal := fun q a ↦ by
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  refine ⟨fun heq q a hnot ↦ ?_, fun hzero ↦ ?_⟩
  · have hsum_eq : ∑ q' : ∀ i, Q i, (∑ a' : ∀ i, A i, (P q' a').toReal -
        ∑ a' : ∀ i, A i, if (q', a') ∈ G.winningSet then (P q' a').toReal else 0) = 0 := by
      rw [Finset.sum_sub_distrib, ← htotal, heq, sub_self]
    have hq_eq : (∑ a' : ∀ i, A i, ((P q a').toReal -
        if (q, a') ∈ G.winningSet then (P q a').toReal else 0)) = 0 := by
      rw [Finset.sum_sub_distrib]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦
        sub_nonneg.mpr (Finset.sum_le_sum fun a' _ ↦ hle q' a')).mp hsum_eq q (Finset.mem_univ q)
    have ha_eq : (P q a).toReal -
        (if (q, a) ∈ G.winningSet then (P q a).toReal else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ sub_nonneg.mpr (hle q a')).mp
        hq_eq a (Finset.mem_univ a)
    simp only [hnot, ↓reduceIte, sub_zero] at ha_eq
    exact (ENNReal.toReal_eq_zero_iff (P q a)).mp ha_eq |>.resolve_right ((P q).apply_ne_top a)
  · rw [htotal]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : (q, a) ∈ G.winningSet <;> simp [h, hzero q a]

/-- On nonempty question alphabets, `gameWinProb G P = 1` if and only if the support of `P q` is
contained in the winning answers for every question `q`. -/
theorem gameWinProb_eq_one_iff_support [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] {G : NonlocalGame ι Q A} {P : DiscreteChannel (∀ i, Q i) (∀ i, A i)} :
    gameWinProb G P = 1 ↔ ∀ q a, a ∈ (P q).support → (q, a) ∈ G.winningSet := by
  rw [gameWinProb_eq_one_iff]
  refine ⟨fun h q a ha ↦ by_contra fun hnot ↦ ((P q).mem_support_iff a).mp ha (h q a hnot),
    fun h q a hnot ↦ by_contra fun hne ↦ hnot (h q a (((P q).mem_support_iff a).mpr hne))⟩

/-- Winning probability of a deterministic product strategy `deterministicStrategy f` in game `G`.
-/
theorem gameWinProb_deterministicStrategy [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (G : NonlocalGame ι Q A) (f : ∀ i, Q i → A i) [DecidablePred (· ∈ G.winningSet)] :
    gameWinProb G (deterministicStrategy f) = (∑ q : ∀ i, Q i,
      if (q, fun i ↦ f i (q i)) ∈ G.winningSet then (1 : ℝ) else 0) /
      (Fintype.card (∀ i, Q i) : ℝ) := by
  rw [gameWinProb_eq_of_decidable]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  classical
  rw [Finset.sum_eq_single (fun i ↦ f i (q i))]
  · simp [deterministicStrategy_apply]
  · intro a _ hne; simp [deterministicStrategy_apply, PMF.pure_apply, hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Maximum winning probability $p_w^r(G) = \sup_{P \in \mathcal{E}^r} \mathrm{gameWinProb}\,G\,P$
achievable in non-local game `G` using cooperation resource `r : CooperationType`. -/
def maxGameWinProb [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (r : CooperationType) (G : NonlocalGame ι Q A) : ℝ :=
  sSup (gameWinProb G '' cooperationSet r)

/-- Definitional expansion of `maxGameWinProb`. -/
theorem maxGameWinProb_def [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (r : CooperationType) (G : NonlocalGame ι Q A) :
    maxGameWinProb r G = sSup (gameWinProb G '' cooperationSet r) := rfl

/-- The image `gameWinProb G '' cooperationSet r` is bounded above by `1`. -/
theorem bddAbove_image_gameWinProb [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (r : CooperationType) (G : NonlocalGame ι Q A) :
    BddAbove (gameWinProb G '' cooperationSet r) :=
  ⟨1, by rintro _ ⟨P, -, rfl⟩; exact gameWinProb_le_one G P⟩

/-- Every cooperation strategy `P ∈ cooperationSet r` achieves at most `maxGameWinProb r G`. -/
theorem le_maxGameWinProb [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    {r : CooperationType} {G : NonlocalGame ι Q A}
    {P : DiscreteChannel (∀ i, Q i) (∀ i, A i)} (hP : P ∈ cooperationSet r) :
    gameWinProb G P ≤ maxGameWinProb r G :=
  le_csSup (bddAbove_image_gameWinProb r G) ⟨P, hP, rfl⟩

/-- `maxGameWinProb r G` is always nonnegative. -/
theorem maxGameWinProb_nonneg [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (r : CooperationType) (G : NonlocalGame ι Q A) : 0 ≤ maxGameWinProb r G := by
  rw [maxGameWinProb_def]
  rcases Set.eq_empty_or_nonempty (gameWinProb G '' cooperationSet r) with hemp | ⟨_, P, hP, rfl⟩
  · rw [hemp, Real.sSup_empty]
  · exact (gameWinProb_nonneg G P).trans (le_maxGameWinProb hP)

/-- `maxGameWinProb r G` is at most `1`. -/
theorem maxGameWinProb_le_one [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (r : CooperationType) (G : NonlocalGame ι Q A) : maxGameWinProb r G ≤ 1 := by
  rw [maxGameWinProb_def]
  rcases Set.eq_empty_or_nonempty (gameWinProb G '' cooperationSet r) with hemp | hne
  · rw [hemp, Real.sSup_empty]; norm_num
  · exact csSup_le hne fun _ ⟨P, _, hP⟩ ↦ hP ▸ gameWinProb_le_one G P

/-- On nonempty answer alphabets, `cooperationSet r` is nonempty for every `r : CooperationType`. -/
theorem cooperationSet_nonempty [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (r : CooperationType) : (cooperationSet (ι := ι) (Q := Q) (A := A) r).Nonempty := by
  let f₀ : ∀ i : ι, Q i → A i := fun i _ ↦ Classical.arbitrary (A i)
  have hC : deterministicStrategy f₀ ∈ cooperationSet .classical :=
    isClassicalCooperation_of_deterministic f₀
  cases r with
  | classical => exact ⟨deterministicStrategy f₀, hC⟩
  | quantum => exact ⟨deterministicStrategy f₀, cooperationSet_classical_subset_quantum hC⟩
  | noSignaling =>
    exact ⟨deterministicStrategy f₀,
      cooperationSet_quantum_subset_noSignaling (cooperationSet_classical_subset_quantum hC)⟩

/-- Monotonicity of `maxGameWinProb` from `.classical` to `.quantum`:
$p_w^{\mathrm{C}}(G) \le p_w^{\mathrm{Q}}(G)$. -/
theorem maxGameWinProb_classical_le_quantum
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] (G : NonlocalGame ι Q A) :
    maxGameWinProb .classical G ≤ maxGameWinProb .quantum G := by
  rw [maxGameWinProb_def, maxGameWinProb_def]
  rcases Set.eq_empty_or_nonempty (gameWinProb G '' cooperationSet .classical) with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact maxGameWinProb_nonneg .quantum G
  · exact csSup_le_csSup (bddAbove_image_gameWinProb .quantum G) hne
      (Set.image_mono cooperationSet_classical_subset_quantum)

/-- Monotonicity of `maxGameWinProb` from `.quantum` to `.noSignaling`:
$p_w^{\mathrm{Q}}(G) \le p_w^{\mathrm{NS}}(G)$. -/
theorem maxGameWinProb_quantum_le_noSignaling
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] (G : NonlocalGame ι Q A) :
    maxGameWinProb .quantum G ≤ maxGameWinProb .noSignaling G := by
  rw [maxGameWinProb_def, maxGameWinProb_def]
  rcases Set.eq_empty_or_nonempty (gameWinProb G '' cooperationSet .quantum) with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact maxGameWinProb_nonneg .noSignaling G
  · exact csSup_le_csSup (bddAbove_image_gameWinProb .noSignaling G) hne
      (Set.image_mono cooperationSet_quantum_subset_noSignaling)

/-- For any classical cooperation `P`, there exists a deterministic product strategy `f` achieving
at least `gameWinProb G P`. -/
theorem exists_deterministic_ge_gameWinProb_of_isClassicalCooperation
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (G : NonlocalGame ι Q A) {P : DiscreteChannel (∀ i, Q i) (∀ i, A i)}
    (hP : IsClassicalCooperation P) :
    ∃ f : ∀ i, Q i → A i, gameWinProb G P ≤ gameWinProb G (deterministicStrategy f) := by
  classical
  let c : (∀ i, Q i) → (∀ i, A i) → ℝ := fun q a ↦
    (if (q, a) ∈ G.winningSet then (1 : ℝ) else 0) / (Fintype.card (∀ i, Q i) : ℝ)
  obtain ⟨f, hf⟩ := exists_deterministic_ge_of_isClassicalCooperation hP c
  refine ⟨f, ?_⟩
  have hlhs : (∑ q, ∑ a, (P q a).toReal * c q a) = gameWinProb G P := by
    rw [gameWinProb_eq_of_decidable, Finset.sum_div]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ ↦ by dsimp [c]; split_ifs <;> ring
  have hrhs : (∑ q, c q (fun i ↦ f i (q i))) = gameWinProb G (deterministicStrategy f) := by
    rw [gameWinProb_deterministicStrategy, Finset.sum_div]
  rw [← hlhs, ← hrhs]
  convert hf

/-- **Attainment of classical maximum winning probability**: on nonempty finite answer alphabets,
`maxGameWinProb .classical G` equals the finite maximum over deterministic product strategies
`f : ∀ i, Q i → A i`. -/
theorem maxGameWinProb_classical_eq_max_deterministic
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : NonlocalGame ι Q A) :
    maxGameWinProb .classical G =
      by classical exact (Finset.univ.image fun f : ∀ i, Q i → A i ↦
        gameWinProb G (deterministicStrategy f)).max' (Finset.univ_nonempty.image _) := by
  classical
  set S : Finset ℝ := Finset.univ.image fun f : ∀ i, Q i → A i ↦
    gameWinProb G (deterministicStrategy f)
  obtain ⟨f₀, -, hf₀⟩ := Finset.mem_image.mp (Finset.max'_mem S (Finset.univ_nonempty.image _))
  refine le_antisymm ?_ ?_
  · rw [maxGameWinProb_def]
    refine csSup_le ⟨gameWinProb G (deterministicStrategy f₀),
      ⟨deterministicStrategy f₀, isClassicalCooperation_of_deterministic f₀, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨f, hf⟩ := exists_deterministic_ge_gameWinProb_of_isClassicalCooperation G hP
    exact hf.trans (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)))
  · rw [← hf₀]; exact le_maxGameWinProb (isClassicalCooperation_of_deterministic f₀)

/-- On nonempty finite answer alphabets, `maxGameWinProb .classical G` is attained by a
deterministic product strategy `f : ∀ i, Q i → A i`. -/
theorem exists_deterministic_eq_maxGameWinProb_classical
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : NonlocalGame ι Q A) :
    ∃ f : ∀ i, Q i → A i,
      gameWinProb G (deterministicStrategy f) = maxGameWinProb .classical G := by
  classical
  rw [maxGameWinProb_classical_eq_max_deterministic G]
  obtain ⟨f, -, hf⟩ := Finset.mem_image.mp
    (Finset.max'_mem (Finset.univ.image fun f : ∀ i, Q i → A i ↦
      gameWinProb G (deterministicStrategy f)) (Finset.univ_nonempty.image _))
  exact ⟨f, hf⟩

/-- On nonempty finite answer alphabets, `maxGameWinProb .classical G` is the greatest element of
`gameWinProb G '' cooperationSet .classical`. -/
theorem isGreatest_gameWinProb_classical
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : NonlocalGame ι Q A) :
    IsGreatest (gameWinProb G '' cooperationSet .classical) (maxGameWinProb .classical G) := by
  obtain ⟨f, hf⟩ := exists_deterministic_eq_maxGameWinProb_classical G
  refine ⟨⟨deterministicStrategy f, isClassicalCooperation_of_deterministic f, hf⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩; exact le_maxGameWinProb hP

/-- Upper-bound characterization of `maxGameWinProb .classical G` via deterministic product
strategies. -/
theorem maxGameWinProb_classical_le_iff
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {G : NonlocalGame ι Q A} {b : ℝ} :
    maxGameWinProb .classical G ≤ b ↔
      ∀ f : ∀ i, Q i → A i, gameWinProb G (deterministicStrategy f) ≤ b := by
  refine ⟨fun hb f ↦ (le_maxGameWinProb (isClassicalCooperation_of_deterministic f)).trans hb,
    fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_deterministic_eq_maxGameWinProb_classical G
  rw [← hf]; exact h f

/-- A cooperation strategy `P` is a *winning strategy* of type `r` for non-local game `G` if
`P ∈ cooperationSet r` and `gameWinProb G P = 1`. -/
def IsWinningStrategy [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (r : CooperationType) (G : NonlocalGame ι Q A)
    (P : DiscreteChannel (∀ i, Q i) (∀ i, A i)) : Prop :=
  P ∈ cooperationSet r ∧ gameWinProb G P = 1

/-- Definitional expansion of `IsWinningStrategy`. -/
theorem isWinningStrategy_def [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (r : CooperationType) (G : NonlocalGame ι Q A)
    (P : DiscreteChannel (∀ i, Q i) (∀ i, A i)) :
    IsWinningStrategy r G P = (P ∈ cooperationSet r ∧ gameWinProb G P = 1) := rfl

/-- Equivalence characterization of `IsWinningStrategy`. -/
@[simp, grind =] theorem isWinningStrategy_iff [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    {r : CooperationType} {G : NonlocalGame ι Q A}
    {P : DiscreteChannel (∀ i, Q i) (∀ i, A i)} :
    IsWinningStrategy r G P ↔ P ∈ cooperationSet r ∧ gameWinProb G P = 1 := Iff.rfl

/-- If `P` is a winning strategy of type `r` for game `G`, then `maxGameWinProb r G = 1`. -/
theorem IsWinningStrategy.maxGameWinProb_eq_one [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    {r : CooperationType} {G : NonlocalGame ι Q A}
    {P : DiscreteChannel (∀ i, Q i) (∀ i, A i)} (h : IsWinningStrategy r G P) :
    maxGameWinProb r G = 1 := le_antisymm (maxGameWinProb_le_one r G) (h.2 ▸ le_maxGameWinProb h.1)

/-- A non-local game `G` is an *`r`-pseudo-telepathy game* if there exists a winning strategy
`P ∈ cooperationSet r` with `gameWinProb G P = 1` whereas classical cooperation has
$p_w^{\mathrm{C}}(G) < 1$. -/
def IsPseudoTelepathyGame [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (r : CooperationType) (G : NonlocalGame ι Q A) : Prop :=
  (∃ P, IsWinningStrategy r G P) ∧ maxGameWinProb .classical G < 1

/-- Definitional expansion of `IsPseudoTelepathyGame`. -/
theorem isPseudoTelepathyGame_def [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    (r : CooperationType) (G : NonlocalGame ι Q A) :
    IsPseudoTelepathyGame r G =
      ((∃ P, IsWinningStrategy r G P) ∧ maxGameWinProb .classical G < 1) := rfl

/-- Equivalence characterization of `IsPseudoTelepathyGame`. -/
@[simp, grind =] theorem isPseudoTelepathyGame_iff [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    {r : CooperationType} {G : NonlocalGame ι Q A} :
    IsPseudoTelepathyGame r G ↔
      (∃ P, IsWinningStrategy r G P) ∧ maxGameWinProb .classical G < 1 := Iff.rfl

/-- Every `r`-pseudo-telepathy game satisfies `maxGameWinProb r G = 1`. -/
theorem IsPseudoTelepathyGame.maxGameWinProb_eq_one [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    {r : CooperationType} {G : NonlocalGame ι Q A} (h : IsPseudoTelepathyGame r G) :
    maxGameWinProb r G = 1 :=
  let ⟨_, hP⟩ := h.1
  hP.maxGameWinProb_eq_one

/-- On nonempty finite answer alphabets, `maxGameWinProb .classical G < 1` if and only if no
classical winning strategy exists for `G`. -/
theorem maxGameWinProb_classical_lt_one_iff
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : NonlocalGame ι Q A) :
    maxGameWinProb .classical G < 1 ↔ ¬ ∃ P, IsWinningStrategy .classical G P := by
  refine ⟨fun hlt ⟨P, hP⟩ ↦ hlt.ne hP.maxGameWinProb_eq_one, fun hno ↦ ?_⟩
  refine lt_of_le_of_ne (maxGameWinProb_le_one .classical G) fun heq ↦ hno ?_
  obtain ⟨f, hf⟩ := exists_deterministic_eq_maxGameWinProb_classical G
  exact ⟨deterministicStrategy f, isClassicalCooperation_of_deterministic f, hf.trans heq⟩

/-- If `maxGameWinProb .classical G < 1`, then under any full-support product question distribution
`PMF.pi pQ` and any classical cooperation `P`, there exists a losing question-answer pair
`(q, a) ∉ G.winningSet` occurring with nonzero joint probability `PMF.pi pQ q * P q a ≠ 0`. -/
theorem exists_notMem_winningSet_of_maxGameWinProb_classical_lt_one
    [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Fintype (A i)]
    {G : NonlocalGame ι Q A} (hG : maxGameWinProb .classical G < 1)
    {pQ : ∀ i, PMF (Q i)} (hpQ : ∀ i, (pQ i).support = Set.univ)
    {P : DiscreteChannel (∀ i, Q i) (∀ i, A i)} (hP : P ∈ cooperationSet .classical) :
    ∃ q a, (q, a) ∉ G.winningSet ∧ PMF.pi pQ q * P q a ≠ 0 := by
  by_contra hnot; push Not at hnot
  have hq_ne : ∀ q : ∀ i, Q i, PMF.pi pQ q ≠ 0 :=
    PMF.pi_apply_ne_zero fun i q_i ↦ ((pQ i).mem_support_iff q_i).mp (by rw [hpQ i]; trivial)
  exact hG.not_ge ((gameWinProb_eq_one_iff.mpr fun q a hlos ↦
    (mul_eq_zero.mp (hnot q a hlos)).resolve_left (hq_ne q)) ▸ le_maxGameWinProb hP)

end GameWinProb

end Papers.arxiv_2509_08219

end
