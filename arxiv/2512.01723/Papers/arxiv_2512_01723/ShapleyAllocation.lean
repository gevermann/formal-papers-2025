module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Kublashvili, "Probabilistic
   Neuro-Symbolic Reasoning for Sparse Historical Data: A Framework Integrating Bayesian
   Inference, Causal Models, and Game-Theoretic Allocation", arXiv:2512.01723 (v1),
   https://arxiv.org/abs/2512.01723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Cooperative
public import PaperLib.Optimization.GameTheory.CooperativeGame
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cooperative Game-Theoretic Allocation and Shapley Value Analysis

This module formalizes the cooperative game-theoretic allocation framework of Kublashvili
(arXiv:2512.01723v1, §§3.5, 4.5, 7.2, and Appendix B.2) on top of the canonical cooperative-game
carriers `GameTheory.CooperativeGame` and `GameTheory.shapleyValue`, using only standard Lean
axioms.

## Source correspondence

- **Definition 3.7** (Cooperative Game): reuses `GameTheory.CooperativeGame ι`.
- **Definition 3.8** (Historical Allocation Game) & **§4.5** (Share Computation):
  `historicalAllocationGame`, `shapleyValue_historicalAllocationGame`, `allocationShare`,
  `sum_allocationShare_eq_hundred`.
- **Theorem 3.9** (Shapley Uniqueness under strict Additivity, without assuming real scalar
  homogeneity): `SatisfiesShapleyAxioms`, `satisfiesShapleyAxioms_shapleyValue`,
  `eq_shapleyValue_of_satisfiesShapleyAxioms`, `shapley_uniqueness`.
- **Corollary 3.10** (Fairness Guarantee vs. Regression-Based Allocation, Appendix B.2):
  `fairness_guarantee_shapley`, `no_singleton_regression_satisfies_efficiency_and_nullPlayer`,
  `individual_feature_regression_constant_of_efficiency`.
- **Theorem 7.2** (Computational Complexity of Exact Shapley) & **Corollary 7.3** (`n = 7`):
  `shapleyMarginalEvalCount`, `shapleyCharFuncEvalCount`, `shapleyMarginalEvalCount_eq`,
  `shapleyCharFuncEvalCount_eq`, `shapleyMarginalEvalCount_isBigO`,
  `shapleyCharFuncEvalCount_isBigO`, `shapleyMarginalEvalCount_isTheta`,
  `shapley_eval_count_seven`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2512_01723

/-! ### Internal helpers for cooperative-game sums and unanimity decomposition -/

private def sumGames {ι κ : Type*} (s : Finset κ)
    (f : κ → GameTheory.CooperativeGame ι) : GameTheory.CooperativeGame ι where
  val S := ∑ x ∈ s, f x S
  val_empty := by simp

private lemma sumGames_apply {ι κ : Type*} (s : Finset κ)
    (f : κ → GameTheory.CooperativeGame ι) (S : Finset ι) :
    sumGames s f S = ∑ x ∈ s, f x S := rfl

private lemma sumGames_empty {ι κ : Type*} (f : κ → GameTheory.CooperativeGame ι) :
    sumGames (∅ : Finset κ) f = 0 := by
  ext S
  simp [sumGames_apply]

private lemma sumGames_insert {ι κ : Type*} [DecidableEq κ] {a : κ} {s : Finset κ}
    (ha : a ∉ s) (f : κ → GameTheory.CooperativeGame ι) :
    sumGames (insert a s) f = f a + sumGames s f := by
  ext S
  simp [sumGames_apply, Finset.sum_insert ha]

private lemma map_zero_of_additive {ι : Type*} {Φ : GameTheory.CooperativeGame ι → (ι → ℝ)}
    (hAdd : ∀ v w i, Φ (v + w) i = Φ v i + Φ w i) (i : ι) :
    Φ 0 i = 0 := by
  have h0 : (0 : GameTheory.CooperativeGame ι) + 0 = 0 := by
    ext S
    simp
  have h := hAdd 0 0 i
  rw [h0] at h
  linarith

private lemma map_sumGames_of_additive {ι κ : Type*}
    {Φ : GameTheory.CooperativeGame ι → (ι → ℝ)}
    (hAdd : ∀ v w i, Φ (v + w) i = Φ v i + Φ w i)
    (s : Finset κ) (f : κ → GameTheory.CooperativeGame ι) (i : ι) :
    Φ (sumGames s f) i = ∑ x ∈ s, Φ (f x) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sumGames_empty, Finset.sum_empty]
    exact map_zero_of_additive hAdd i
  | @insert a s ha ih =>
    rw [sumGames_insert ha, hAdd, Finset.sum_insert ha, ih]

private lemma allocation_smul_unanimityGame_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ι} (hT : T.Nonempty) (c : ℝ) {φ : ι → ℝ}
    (hEff : ∑ k : ι, φ k = (c • GameTheory.CooperativeGame.unanimityGame T hT) Finset.univ)
    (hSym : GameTheory.IsSymmetricAllocation
      (c • GameTheory.CooperativeGame.unanimityGame T hT) φ)
    (hNull : GameTheory.IsDummyAllocation
      (c • GameTheory.CooperativeGame.unanimityGame T hT) φ) (i : ι) :
    φ i = if i ∈ T then c / (T.card : ℝ) else 0 := by
  have hout : ∀ k : ι, k ∉ T → φ k = 0 := by
    intro k hkT
    refine (GameTheory.isDummyAllocation_iff.mp hNull) k fun S hkS ↦ ?_
    by_cases hTS : T ⊆ S
    · have hTins : T ⊆ insert k S := hTS.trans (Finset.subset_insert k S)
      simp [hTS, hTins]
    · have hTins : ¬ T ⊆ insert k S := by
        intro hsub
        exact hTS fun x hxT ↦ (Finset.mem_insert.mp (hsub hxT)).resolve_left
          fun hxk ↦ hkT (hxk ▸ hxT)
      simp [hTS, hTins]
  by_cases hiT : i ∈ T
  · simp only [hiT, ↓reduceIte]
    have hsym_T : ∀ j ∈ T, φ j = φ i := by
      intro j hjT
      refine (GameTheory.isSymmetricAllocation_iff.mp hSym) j i fun S hjS hiS ↦ ?_
      by_cases hji : j = i
      · subst hji
        rfl
      · have hnj : ¬ T ⊆ insert j S := fun hsub ↦
          (Finset.mem_insert.mp (hsub hiT)).elim (fun hij ↦ hji hij.symm) hiS
        have hni : ¬ T ⊆ insert i S := fun hsub ↦
          (Finset.mem_insert.mp (hsub hjT)).elim hji hjS
        simp [hnj, hni]
    have hsum_eff : ∑ k : ι, φ k = c := by
      simpa [Finset.subset_univ, hT] using hEff
    have hsum_split : (∑ k : ι, φ k) = (T.card : ℝ) * φ i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : ι ↦ k ∈ T)]
      have h1 : Finset.univ.filter (fun k : ι ↦ k ∈ T) = T := by
        ext k
        simp
      have h2 : (∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∉ T), φ k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hout k (Finset.mem_filter.mp hk).2
      rw [h1, h2, add_zero, Finset.sum_congr rfl hsym_T, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
    rw [hsum_split, mul_comm] at hsum_eff
    exact eq_div_of_mul_eq hcard_ne hsum_eff
  · simp only [hiT, ↓reduceIte]
    exact hout i hiT

private noncomputable def harsanyiTerm {ι : Type*} (v : GameTheory.CooperativeGame ι)
    (T : Finset ι) : GameTheory.CooperativeGame ι :=
  if hT : T.Nonempty then
    GameTheory.harsanyiDividend v T • GameTheory.CooperativeGame.unanimityGame T hT
  else 0

private lemma harsanyiTerm_apply {ι : Type*} [DecidableEq ι]
    (v : GameTheory.CooperativeGame ι) (T S : Finset ι) :
    harsanyiTerm v T S = if T ⊆ S then GameTheory.harsanyiDividend v T else 0 := by
  by_cases hT : T.Nonempty
  · simp only [harsanyiTerm, hT, ↓reduceDIte, GameTheory.CooperativeGame.smul_apply]
    by_cases hTS : T ⊆ S
    · simp [hTS]
    · simp [hTS]
  · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst hTe
    simp [harsanyiTerm, GameTheory.harsanyiDividend_empty]

private lemma sum_harsanyiDividend_eq {ι : Type*}
    (v : GameTheory.CooperativeGame ι) (S : Finset ι) :
    ∑ T ∈ S.powerset, GameTheory.harsanyiDividend v T = v S := by
  classical
  simp_rw [GameTheory.harsanyiDividend_def]
  have hpow_sub : ∀ T ∈ S.powerset,
      (∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * v R) =
      ∑ R ∈ S.powerset, if R ⊆ T then (-1 : ℝ) ^ (T.card - R.card) * v R else 0 := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    rw [← Finset.sum_filter]
    congr 1
    ext R
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hRT ↦ ⟨hRT.trans hT, hRT⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl hpow_sub, Finset.sum_comm]
  simp_rw [← Finset.sum_filter]
  have hinner : ∀ R ∈ S.powerset,
      (∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card) * v R) =
      if R = S then v S else 0 := by
    intro R hR
    rw [Finset.mem_powerset] at hR
    rw [← Finset.sum_mul]
    have hbij :
        (∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card)) =
        ∑ D ∈ (S \ R).powerset, (-1 : ℝ) ^ D.card := by
      refine Finset.sum_bij (fun T _ ↦ T \ R) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact Finset.sdiff_subset_sdiff hT.1 Finset.Subset.rfl
      · intro T₁ hT₁ T₂ hT₂ h12
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
        have h := congrArg (R ∪ ·) h12
        simpa [Finset.union_sdiff_of_subset hT₁.2, Finset.union_sdiff_of_subset hT₂.2] using h
      · intro D hD
        rw [Finset.mem_powerset] at hD
        refine ⟨R ∪ D, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset hR (hD.trans Finset.sdiff_subset),
            Finset.subset_union_left⟩
        · exact Finset.union_sdiff_cancel_left
            (Finset.disjoint_of_subset_right hD disjoint_sdiff_self_right)
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.card_sdiff_of_subset hT.2]
    have hpow_int :
        (∑ D ∈ (S \ R).powerset, (-1 : ℤ) ^ D.card) = if S \ R = ∅ then 1 else 0 :=
      Finset.sum_powerset_neg_one_pow_card
    have hpow_real :
        (∑ D ∈ (S \ R).powerset, (-1 : ℝ) ^ D.card) = if S \ R = ∅ then 1 else 0 := by
      exact_mod_cast hpow_int
    rw [hbij, hpow_real]
    by_cases hRS : R = S
    · subst hRS
      simp
    · have hne : S \ R ≠ ∅ := by
        intro h0
        rw [Finset.sdiff_eq_empty_iff_subset] at h0
        exact hRS (Finset.Subset.antisymm hR h0)
      simp [hne, hRS]
  rw [Finset.sum_congr rfl hinner]
  simp

private lemma eq_sumGames_harsanyiTerm {ι : Type*} [Fintype ι]
    (v : GameTheory.CooperativeGame ι) :
    v = sumGames Finset.univ.powerset (harsanyiTerm v) := by
  classical
  ext S
  rw [sumGames_apply]
  have hite :
      (∑ T ∈ Finset.univ.powerset, harsanyiTerm v T S) =
      ∑ T ∈ S.powerset, GameTheory.harsanyiDividend v T := by
    have h1 :
        (∑ T ∈ Finset.univ.powerset, harsanyiTerm v T S) =
        ∑ T ∈ Finset.univ.powerset,
          if T ⊆ S then GameTheory.harsanyiDividend v T else 0 :=
      Finset.sum_congr rfl fun T _ ↦ harsanyiTerm_apply v T S
    rw [h1, ← Finset.sum_filter]
    congr 1
    ext T
    simp
  rw [hite, sum_harsanyiDividend_eq]

private lemma shapleyValue_add_game {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : GameTheory.CooperativeGame ι) (i : ι) :
    GameTheory.shapleyValue (v + w) i =
      GameTheory.shapleyValue v i + GameTheory.shapleyValue w i := by
  have hfun : (⇑(v + w) : Finset ι → ℝ) = fun S ↦ v S + w S := by
    funext S
    exact GameTheory.CooperativeGame.add_apply v w S
  rw [hfun]
  exact GameTheory.shapleyValue_add v w i

/-! ### Historical Allocation Game and Percentage Allocation Shares -/

/-- The additive historical allocation cooperative game induced by entity power indices `P`,
assigning worth `∑ i ∈ S, P i` to each coalition `S`. -/
def historicalAllocationGame {ι : Type*} (P : ι → ℝ) : GameTheory.CooperativeGame ι :=
  ⟨fun S ↦ ∑ i ∈ S, P i, Finset.sum_empty⟩

/-- Definitional characterization of `historicalAllocationGame`. -/
theorem historicalAllocationGame_def {ι : Type*} (P : ι → ℝ) :
    historicalAllocationGame P = ⟨fun S ↦ ∑ i ∈ S, P i, Finset.sum_empty⟩ := by
  rfl

/-- Evaluation of `historicalAllocationGame` on a coalition `S`. -/
@[simp]
theorem historicalAllocationGame_apply {ι : Type*} (P : ι → ℝ) (S : Finset ι) :
    historicalAllocationGame P S = ∑ i ∈ S, P i := by
  rfl

/-- In the additive historical allocation game `v(S) = ∑ i ∈ S, P i`, each player's Shapley
value equals its individual power index `P i`. -/
theorem shapleyValue_historicalAllocationGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → ℝ) (i : ι) :
    GameTheory.shapleyValue (historicalAllocationGame P) i = P i := by
  have hdecomp : historicalAllocationGame P =
      sumGames Finset.univ
        (fun j : ι ↦ P j • GameTheory.CooperativeGame.unanimityGame {j}
          (Finset.singleton_nonempty j)) := by
    ext S
    rw [historicalAllocationGame_apply, sumGames_apply]
    have hterm : ∀ j : ι,
        (P j • GameTheory.CooperativeGame.unanimityGame {j} (Finset.singleton_nonempty j)) S =
        if j ∈ S then P j else 0 := by
      intro j
      rw [GameTheory.CooperativeGame.smul_apply]
      by_cases hj : j ∈ S
      · have hsub : ({j} : Finset ι) ⊆ S := Finset.singleton_subset_iff.mpr hj
        simp [hj, hsub]
      · have hnsub : ¬ ({j} : Finset ι) ⊆ S := by
          rwa [Finset.singleton_subset_iff]
        simp [hj, hnsub]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [hdecomp,
    map_sumGames_of_additive (Φ := fun v ↦ GameTheory.shapleyValue v) shapleyValue_add_game]
  have hsingle : ∀ j : ι,
      GameTheory.shapleyValue
        (P j • GameTheory.CooperativeGame.unanimityGame {j} (Finset.singleton_nonempty j)) i =
      if i = j then P j else 0 := by
    intro j
    have hEff :
        ∑ k : ι, GameTheory.shapleyValue
          (P j • GameTheory.CooperativeGame.unanimityGame {j} (Finset.singleton_nonempty j)) k =
        (P j • GameTheory.CooperativeGame.unanimityGame {j}
          (Finset.singleton_nonempty j)) Finset.univ := by
      have h := GameTheory.isEfficientAllocation_iff.mp
        (GameTheory.isEfficientAllocation_shapleyValue
          (P j • GameTheory.CooperativeGame.unanimityGame {j} (Finset.singleton_nonempty j)))
      simpa using h
    have hEq := allocation_smul_unanimityGame_eq (Finset.singleton_nonempty j) (P j) hEff
      (GameTheory.isSymmetricAllocation_shapleyValue _)
      (GameTheory.isDummyAllocation_shapleyValue _) i
    simpa using hEq
  simp_rw [hsingle]
  simp

/-- Percentage allocation share `φ i / (∑ j, φ j) * 100` of player `i` under allocation `φ`. -/
noncomputable def allocationShare {ι : Type*} [Fintype ι] (φ : ι → ℝ) (i : ι) : ℝ :=
  φ i / (∑ j : ι, φ j) * 100

/-- Definitional equality for `allocationShare`. -/
theorem allocationShare_def {ι : Type*} [Fintype ι] (φ : ι → ℝ) :
    allocationShare φ = fun i ↦ φ i / (∑ j : ι, φ j) * 100 := by
  rfl

/-- Pointwise evaluation of `allocationShare`. -/
@[simp]
theorem allocationShare_apply {ι : Type*} [Fintype ι] (φ : ι → ℝ) (i : ι) :
    allocationShare φ i = φ i / (∑ j : ι, φ j) * 100 := by
  rfl

/-- Whenever the total allocated value is nonzero, the percentage allocation shares sum to
`100`. -/
theorem sum_allocationShare_eq_hundred {ι : Type*} [Fintype ι] {φ : ι → ℝ}
    (hsum : ∑ j : ι, φ j ≠ 0) :
    ∑ i : ι, allocationShare φ i = 100 := by
  simp_rw [allocationShare_apply]
  rw [← Finset.sum_mul, ← Finset.sum_div, div_self hsum, one_mul]

/-! ### Shapley Uniqueness under Strict Additivity -/

/-- The four classical Shapley axioms on a cooperative-game allocation rule: Efficiency,
Symmetry, Null Player, and strict Additivity (without scalar homogeneity). -/
def SatisfiesShapleyAxioms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : GameTheory.CooperativeGame ι → (ι → ℝ)) : Prop :=
  (∀ v : GameTheory.CooperativeGame ι, ∑ i : ι, Φ v i = v Finset.univ) ∧
  (∀ v : GameTheory.CooperativeGame ι, GameTheory.IsSymmetricAllocation v (Φ v)) ∧
  (∀ v : GameTheory.CooperativeGame ι, GameTheory.IsDummyAllocation v (Φ v)) ∧
  (∀ v w : GameTheory.CooperativeGame ι, ∀ i : ι, Φ (v + w) i = Φ v i + Φ w i)

/-- Definitional equality for `SatisfiesShapleyAxioms`. -/
theorem satisfiesShapleyAxioms_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : GameTheory.CooperativeGame ι → (ι → ℝ)) :
    SatisfiesShapleyAxioms Φ =
      ((∀ v : GameTheory.CooperativeGame ι, ∑ i : ι, Φ v i = v Finset.univ) ∧
       (∀ v : GameTheory.CooperativeGame ι, GameTheory.IsSymmetricAllocation v (Φ v)) ∧
       (∀ v : GameTheory.CooperativeGame ι, GameTheory.IsDummyAllocation v (Φ v)) ∧
       (∀ v w : GameTheory.CooperativeGame ι, ∀ i : ι, Φ (v + w) i = Φ v i + Φ w i)) := by
  rfl

/-- Logical equivalence unfolding `SatisfiesShapleyAxioms`. -/
@[simp]
theorem satisfiesShapleyAxioms_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : GameTheory.CooperativeGame ι → (ι → ℝ)} :
    SatisfiesShapleyAxioms Φ ↔
      (∀ v : GameTheory.CooperativeGame ι, ∑ i : ι, Φ v i = v Finset.univ) ∧
      (∀ v : GameTheory.CooperativeGame ι, GameTheory.IsSymmetricAllocation v (Φ v)) ∧
      (∀ v : GameTheory.CooperativeGame ι, GameTheory.IsDummyAllocation v (Φ v)) ∧
      (∀ v w : GameTheory.CooperativeGame ι, ∀ i : ι, Φ (v + w) i = Φ v i + Φ w i) := by
  rfl

/-- The Shapley value satisfies Efficiency, Symmetry, Null Player, and strict Additivity on
all transferable-utility cooperative games. -/
theorem satisfiesShapleyAxioms_shapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι] :
    SatisfiesShapleyAxioms
      (fun v : GameTheory.CooperativeGame ι ↦ GameTheory.shapleyValue v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    have h := GameTheory.isEfficientAllocation_iff.mp
      (GameTheory.isEfficientAllocation_shapleyValue v)
    simpa using h
  · intro v
    exact GameTheory.isSymmetricAllocation_shapleyValue v
  · intro v
    exact GameTheory.isDummyAllocation_shapleyValue v
  · intro v w i
    exact shapleyValue_add_game v w i

/-- Every allocation rule satisfying Efficiency, Symmetry, Null Player, and strict Additivity
agrees identically with the Shapley value. -/
theorem eq_shapleyValue_of_satisfiesShapleyAxioms {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : GameTheory.CooperativeGame ι → (ι → ℝ)} (hΦ : SatisfiesShapleyAxioms Φ)
    (v : GameTheory.CooperativeGame ι) (i : ι) :
    Φ v i = GameTheory.shapleyValue v i := by
  rcases hΦ with ⟨hEff, hSym, hNull, hAdd⟩
  rcases satisfiesShapleyAxioms_shapleyValue (ι := ι) with ⟨hEffS, hSymS, hNullS, hAddS⟩
  have hdecomp := eq_sumGames_harsanyiTerm v
  nth_rw 1 [hdecomp]
  nth_rw 2 [hdecomp]
  rw [map_sumGames_of_additive hAdd,
    map_sumGames_of_additive (Φ := fun v ↦ GameTheory.shapleyValue v) hAddS]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hT : T.Nonempty
  · simp only [harsanyiTerm, hT, ↓reduceDIte]
    have h1 := allocation_smul_unanimityGame_eq hT (GameTheory.harsanyiDividend v T)
      (hEff _) (hSym _) (hNull _) i
    have h2 := allocation_smul_unanimityGame_eq hT (GameTheory.harsanyiDividend v T)
      (hEffS _) (hSymS _) (hNullS _) i
    exact h1.trans h2.symm
  · simp only [harsanyiTerm, hT, ↓reduceDIte]
    rw [map_zero_of_additive hAdd i,
      map_zero_of_additive (Φ := fun v ↦ GameTheory.shapleyValue v) hAddS i]

/-- The Shapley value is the unique cooperative-game allocation rule satisfying Efficiency,
Symmetry, Null Player, and strict Additivity. -/
theorem shapley_uniqueness {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃! Φ : GameTheory.CooperativeGame ι → (ι → ℝ), SatisfiesShapleyAxioms Φ := by
  refine ⟨fun v ↦ GameTheory.shapleyValue v, satisfiesShapleyAxioms_shapleyValue, ?_⟩
  intro Φ hΦ
  funext v i
  exact eq_shapleyValue_of_satisfiesShapleyAxioms hΦ v i

/-! ### Fairness Guarantee and Impossibility for Regression-Based Allocations -/

/-- For every cooperative game `v`, its Shapley value satisfies Efficiency, Symmetry, Null
Player, and Additivity with respect to any other cooperative game `w`. -/
theorem fairness_guarantee_shapley {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : GameTheory.CooperativeGame ι) :
    (∑ i : ι, GameTheory.shapleyValue v i = v Finset.univ) ∧
    GameTheory.IsSymmetricAllocation v (GameTheory.shapleyValue v) ∧
    GameTheory.IsDummyAllocation v (GameTheory.shapleyValue v) ∧
    (∀ w : GameTheory.CooperativeGame ι, ∀ i : ι,
      GameTheory.shapleyValue (v + w) i =
        GameTheory.shapleyValue v i + GameTheory.shapleyValue w i) := by
  rcases satisfiesShapleyAxioms_shapleyValue (ι := ι) with ⟨hEff, hSym, hNull, hAdd⟩
  exact ⟨hEff v, hSym v, hNull v, fun w i ↦ hAdd v w i⟩

/-- On any player set with at least two players, no singleton-only regression rule
`Φ v i = f (v {i})` can satisfy both Efficiency and the Null Player axiom on all cooperative
games. -/
theorem no_singleton_regression_satisfies_efficiency_and_nullPlayer
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι) :
    ¬ ∃ f : ℝ → ℝ,
      (∀ v : GameTheory.CooperativeGame ι, ∑ i : ι, f (v {i}) = v Finset.univ) ∧
      (∀ v : GameTheory.CooperativeGame ι,
        GameTheory.IsDummyAllocation v (fun i ↦ f (v {i}))) := by
  rintro ⟨f, hEff, hNull⟩
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  have hf0 : f 0 = 0 := by
    have h0 := (GameTheory.isDummyAllocation_iff.mp (hNull 0)) a fun S _ ↦ by simp
    simpa using h0
  let T : Finset ι := {a, b}
  have hTne : T.Nonempty := ⟨a, by simp [T]⟩
  let u : GameTheory.CooperativeGame ι := GameTheory.CooperativeGame.unanimityGame T hTne
  have hu_single : ∀ i : ι, u {i} = 0 := by
    intro i
    have hnsub : ¬ T ⊆ {i} := by
      intro hsub
      have ha : a = i := Finset.mem_singleton.mp (hsub (by simp [T]))
      have hb : b = i := Finset.mem_singleton.mp (hsub (by simp [T]))
      exact hab (ha.trans hb.symm)
    exact GameTheory.CooperativeGame.unanimityGame_of_not_subset hTne hnsub
  have hu_univ : u Finset.univ = 1 :=
    GameTheory.CooperativeGame.unanimityGame_of_subset hTne (Finset.subset_univ T)
  have hcontra := hEff u
  simp [hu_single, hf0, hu_univ] at hcontra

/-- On a player set of cardinality at least two, any individual-feature regression rule
`s i = f (x i)` satisfying a constant-sum efficiency constraint `∑ i, f (x i) = C` across all
feature profiles `x : ι → α` must be constant, and thus cannot distinguish entities with
different features. -/
theorem individual_feature_regression_constant_of_efficiency
    {ι α : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {f : α → ℝ} {C : ℝ} (hEff : ∀ x : ι → α, ∑ i : ι, f (x i) = C) :
    ∀ a b : α, f a = f b := by
  classical
  intro a b
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := hne
  let x₁ : ι → α := fun _ ↦ a
  let x₂ : ι → α := Function.update x₁ i₀ b
  have h1 : f a + ∑ i ∈ Finset.univ.erase i₀, f a = C := by
    have h := hEff x₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h
    exact h
  have h2 : f b + ∑ i ∈ Finset.univ.erase i₀, f a = C := by
    have h := hEff x₂
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h
    have hhead : f (x₂ i₀) = f b := by simp [x₂]
    have htail :
        (∑ i ∈ Finset.univ.erase i₀, f (x₂ i)) = ∑ i ∈ Finset.univ.erase i₀, f a := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne' : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [x₂, x₁, hne']
    rw [hhead, htail] at h
    exact h
  linarith

/-! ### Computational Complexity of Exact Shapley Evaluation -/

/-- Exact number of marginal-contribution evaluations `v(S ∪ {i}) - v(S)` performed by the
direct Shapley summation algorithm over `n` players. -/
def shapleyMarginalEvalCount (n : ℕ) : ℕ :=
  ∑ i : Fin n, ((Finset.univ.erase i).powerset).card

/-- Definitional equality for `shapleyMarginalEvalCount`. -/
theorem shapleyMarginalEvalCount_def (n : ℕ) :
    shapleyMarginalEvalCount n = ∑ i : Fin n, ((Finset.univ.erase i).powerset).card := by
  rfl

/-- Exact number of characteristic-function evaluations `v(S ∪ {i})` and `v(S)` performed by
the direct Shapley summation algorithm over `n` players. -/
def shapleyCharFuncEvalCount (n : ℕ) : ℕ :=
  2 * shapleyMarginalEvalCount n

/-- Definitional equality for `shapleyCharFuncEvalCount`. -/
theorem shapleyCharFuncEvalCount_def (n : ℕ) :
    shapleyCharFuncEvalCount n = 2 * shapleyMarginalEvalCount n := by
  rfl

/-- Closed form for the number of marginal-contribution evaluations for `n ≥ 1` players:
`n · 2^(n - 1)`. -/
theorem shapleyMarginalEvalCount_eq {n : ℕ} (hn : 1 ≤ n) :
    shapleyMarginalEvalCount n = n * 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [shapleyMarginalEvalCount_def]
  have hcard : ∀ i : Fin (m + 1), ((Finset.univ.erase i).powerset).card = 2 ^ m := by
    intro i
    rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    simp
  simp_rw [hcard]
  simp

/-- Closed form for the number of characteristic-function evaluations for `n ≥ 1` players:
`n · 2^n`. -/
theorem shapleyCharFuncEvalCount_eq {n : ℕ} (hn : 1 ≤ n) :
    shapleyCharFuncEvalCount n = n * 2 ^ n := by
  rw [shapleyCharFuncEvalCount_def, shapleyMarginalEvalCount_eq hn]
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  calc
    2 * (n * 2 ^ (n - 1)) = n * (2 * 2 ^ (n - 1)) := by ring
    _ = n * 2 ^ n := by rw [hpow]

/-- Exact Shapley marginal-contribution evaluation count is `O(n · 2^n)`. -/
theorem shapleyMarginalEvalCount_isBigO :
    (fun n : ℕ ↦ (shapleyMarginalEvalCount n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / 2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hreal : (shapleyMarginalEvalCount n : ℝ) = (1 / 2) * ((n : ℝ) * (2 : ℝ) ^ n) := by
    have hnat : 2 * shapleyMarginalEvalCount n = n * 2 ^ n :=
      shapleyCharFuncEvalCount_eq hn
    have hcast : (2 : ℝ) * (shapleyMarginalEvalCount n : ℝ) = (n : ℝ) * (2 : ℝ) ^ n := by
      exact_mod_cast hnat
    linarith
  rw [hreal, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- Exact Shapley characteristic-function evaluation count is `O(n · 2^n)`. -/
theorem shapleyCharFuncEvalCount_isBigO :
    (fun n : ℕ ↦ (shapleyCharFuncEvalCount n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hcast : (shapleyCharFuncEvalCount n : ℝ) = (n : ℝ) * (2 : ℝ) ^ n := by
    exact_mod_cast shapleyCharFuncEvalCount_eq hn
  rw [hcast, one_mul]

/-- Exact Shapley marginal-contribution evaluation count is `Θ(n · 2^n)`. -/
theorem shapleyMarginalEvalCount_isTheta :
    (fun n : ℕ ↦ (shapleyMarginalEvalCount n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ n) := by
  refine ⟨shapleyMarginalEvalCount_isBigO, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hcast : (n : ℝ) * (2 : ℝ) ^ n = 2 * (shapleyMarginalEvalCount n : ℝ) := by
    have hnat : 2 * shapleyMarginalEvalCount n = n * 2 ^ n :=
      shapleyCharFuncEvalCount_eq hn
    exact_mod_cast hnat.symm
  rw [hcast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- For seven players, exact Shapley computation requires `448` marginal-contribution
evaluations and `896` characteristic-function evaluations. -/
theorem shapley_eval_count_seven :
    shapleyMarginalEvalCount 7 = 448 ∧ shapleyCharFuncEvalCount 7 = 896 := by
  refine ⟨?_, ?_⟩
  · rw [shapleyMarginalEvalCount_eq (by omega)]
    norm_num
  · rw [shapleyCharFuncEvalCount_eq (by omega)]
    norm_num

end Papers.arxiv_2512_01723
