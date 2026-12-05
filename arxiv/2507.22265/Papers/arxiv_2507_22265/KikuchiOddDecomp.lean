module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Arity Hypergraph Peeling Decomposition and Cauchy–Schwarz Reduction

Formalizes the HKM23 greedy peeling decomposition for odd-arity `k`-uniform multi-hypergraphs
referenced in Section 4.2 (`main.tex:565-599`):

- Greedy peeling of a `k`-uniform multi-hypergraph `H` in decreasing core sizes
  `t = k - 1, k - 2, ..., 1` into pairwise disjoint uniform buckets `(U_j, B_j)` of exact size
  `#B_j = τ t` sharing a `t`-vertex core `U_j`, plus a sparse leftover `R_0` of size
  `#R_0 ≤ n * τ 1`.
- Post-peeling regularity invariant: every bucket `(U_j, B_j)` at level `t` has at most
  `τ (t + #W₀)` clauses containing any disjoint subset `W₀` with `#W₀ ≤ (k - t) / 2`.
- Canonical threshold schedule `τ w = max 1 ⌈τ_base * (n / r) ^ max(0, k / 2 - w)⌉₊` and
  exact cancellation `(τ (t + a)) * (r / n) ^ ((k - t) / 2 - a) ≤ 2 * τ_base`.
- Exact Cauchy–Schwarz reduction bounding the squared level-`t` value by the diagonal
  contribution plus the sum over distinct ordered pairs `(c, c')` within each bucket, with the
  shared core `U_j` cancelled out of `chi ℝ (H.edges c) x * chi ℝ (H.edges c') x`.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib.BitString
open scoped BigOperators

/-! ### Greedy Peeling at a Single Core Size `t` -/

/-- A peeled bucket at core size `t`: a `t`-subset `core ⊆ Fin n` shared by all clauses in
`clauses ⊆ Fin m`. -/
@[ext]
structure PeelBucket (n m : ℕ) where
  /-- The shared `t`-vertex core contained in every clause of the bucket. -/
  core : Finset (Fin n)
  /-- The set of clause indices assigned to this bucket. -/
  clauses : Finset (Fin m)

/-- Predicate that a list of buckets and a remainder form a valid level-`t` peeling of `R`
with exact bucket size `τ`. -/
structure IsLevelPeeling {k n m : ℕ} (H : UniformMultiHypergraph k n m)
    (t τ : ℕ) (R : Finset (Fin m)) (buckets : List (PeelBucket n m))
    (rem : Finset (Fin m)) : Prop where
  /-- Every bucket has core size `t`. -/
  core_card : ∀ b ∈ buckets, #b.core = t
  /-- Every bucket has exact clause count `τ`. -/
  clauses_card : ∀ b ∈ buckets, #b.clauses = τ
  /-- Every clause in a bucket contains the bucket's core. -/
  core_subset : ∀ b ∈ buckets, ∀ c ∈ b.clauses, b.core ⊆ H.edges c
  /-- Bucket clause sets are pairwise disjoint across indices. -/
  buckets_disjoint :
    ∀ i j : Fin buckets.length, i ≠ j → Disjoint (buckets.get i).clauses (buckets.get j).clauses
  /-- Every bucket is disjoint from the remainder `rem`. -/
  disjoint_rem : ∀ b ∈ buckets, Disjoint b.clauses rem
  /-- The buckets together with `rem` partition `R`. -/
  union_eq : (buckets.foldr (fun b acc ↦ b.clauses ∪ acc) ∅) ∪ rem = R
  /-- Every `t`-subset has strictly fewer than `τ` incident clauses left in `rem`. -/
  rem_regular : ∀ U : Finset (Fin n), #U = t → #(rem.filter (fun c ↦ U ⊆ H.edges c)) < τ

/-- Existence of a valid level-`t` greedy peeling for any `τ ≥ 1` and any starting edge set `R`. -/
theorem exists_isLevelPeeling {k n m : ℕ} (H : UniformMultiHypergraph k n m)
    (t τ : ℕ) (hτ : 1 ≤ τ) :
    ∀ R : Finset (Fin m), ∃ buckets rem, IsLevelPeeling H t τ R buckets rem := by
  classical
  intro R
  induction hcard : #R using Nat.strong_induction_on generalizing R with
  | ind N ih =>
    by_cases hex : ∃ U : Finset (Fin n), #U = t ∧ τ ≤ #(R.filter (fun c ↦ U ⊆ H.edges c))
    · obtain ⟨U, hUcard, hUdeg⟩ := hex
      obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hUdeg
      have hBR : B ⊆ R := hBsub.trans (filter_subset _ _)
      have hBcore : ∀ c ∈ B, U ⊆ H.edges c := fun c hc ↦ (mem_filter.mp (hBsub hc)).2
      have hsdiff_lt : #(R \ B) < N := by
        rw [card_sdiff_of_subset hBR, hcard, hBcard]
        have hτN : τ ≤ N := by
          have := card_le_card hBR
          omega
        omega
      obtain ⟨bs, rem, hrec⟩ := ih #(R \ B) hsdiff_lt (R \ B) rfl
      let b₀ : PeelBucket n m := ⟨U, B⟩
      have hsub_sdiff : ∀ b ∈ bs, b.clauses ⊆ R \ B := by
        intro b hb
        have h1 : b.clauses ⊆ bs.foldr (fun x acc ↦ x.clauses ∪ acc) ∅ := by
          clear hrec
          induction bs with
          | nil => exact absurd hb List.not_mem_nil
          | cons hd tl ihb =>
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hb'
            · exact subset_union_left
            · exact (ihb hb').trans subset_union_right
        exact h1.trans (subset_union_left.trans hrec.union_eq.subset)
      have hrem_sub : rem ⊆ R \ B := subset_union_right.trans hrec.union_eq.subset
      refine ⟨b₀ :: bs, rem, ?_⟩
      refine
        { core_card := fun b hb ↦ by
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hUcard
            · exact hrec.core_card b hb'
          clauses_card := fun b hb ↦ by
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hBcard
            · exact hrec.clauses_card b hb'
          core_subset := fun b hb c hc ↦ by
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hBcore c hc
            · exact hrec.core_subset b hb' c hc
          buckets_disjoint := fun i j ↦ by
            refine Fin.cases ?_ (fun i' ↦ ?_) i
            · refine Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
              exact disjoint_sdiff_self_right.mono_right (hsub_sdiff _ (List.get_mem bs j'))
            · refine Fin.cases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
              · exact (disjoint_sdiff_self_right.mono_right
                  (hsub_sdiff _ (List.get_mem bs i'))).symm
              · exact hrec.buckets_disjoint i' j' (fun h ↦ hij' (congrArg Fin.succ h))
          disjoint_rem := fun b hb ↦ by
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact disjoint_sdiff_self_right.mono_right hrem_sub
            · exact hrec.disjoint_rem b hb'
          union_eq := by
            simp only [List.foldr_cons]
            rw [union_assoc, hrec.union_eq, union_sdiff_of_subset hBR]
          rem_regular := hrec.rem_regular }
    · push Not at hex
      refine ⟨[], R, ?_⟩
      exact
        { core_card := fun _ h ↦ absurd h List.not_mem_nil
          clauses_card := fun _ h ↦ absurd h List.not_mem_nil
          core_subset := fun _ h ↦ absurd h List.not_mem_nil
          buckets_disjoint := fun i ↦ Fin.elim0 i
          disjoint_rem := fun _ h ↦ absurd h List.not_mem_nil
          union_eq := by simp
          rem_regular := hex }

/-- Helper: union of all clause sets in a list of buckets. -/
def bucketsUnion {n m : ℕ} (bs : List (PeelBucket n m)) : Finset (Fin m) :=
  bs.foldr (fun b acc ↦ b.clauses ∪ acc) ∅

/-- Membership in `bucketsUnion` corresponds to membership in some bucket `i : Fin bs.length`. -/
theorem mem_bucketsUnion_iff {n m : ℕ} (bs : List (PeelBucket n m)) (c : Fin m) :
    c ∈ bucketsUnion bs ↔ ∃ i : Fin bs.length, c ∈ (bs.get i).clauses := by
  induction bs with
  | nil =>
    simp [bucketsUnion]
  | cons hd tl ih =>
    simp only [bucketsUnion, List.foldr_cons, mem_union]
    rw [show tl.foldr (fun b acc ↦ b.clauses ∪ acc) ∅ = bucketsUnion tl from rfl, ih]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases ?_ ?_ i hi
      · intro h0; exact Or.inl h0
      · intro i' hi'; exact Or.inr ⟨i', hi'⟩

/-- Sum over `bucketsUnion` of pairwise disjoint buckets splits as the sum over bucket indices. -/
theorem sum_bucketsUnion {n m : ℕ} {β : Type*} [AddCommMonoid β]
    (bs : List (PeelBucket n m))
    (hdisj : ∀ i j : Fin bs.length, i ≠ j → Disjoint (bs.get i).clauses (bs.get j).clauses)
    (f : Fin m → β) :
    ∑ c ∈ bucketsUnion bs, f c = ∑ i : Fin bs.length, ∑ c ∈ (bs.get i).clauses, f c := by
  induction bs with
  | nil => simp [bucketsUnion]
  | cons hd tl ih =>
    simp only [bucketsUnion, List.foldr_cons]
    have hdisj_hd : Disjoint hd.clauses (bucketsUnion tl) := by
      rw [disjoint_left]
      intro c hc htl
      obtain ⟨j, hj⟩ := (mem_bucketsUnion_iff tl c).mp htl
      have hd0 := hdisj 0 j.succ (Fin.succ_ne_zero j).symm
      exact (disjoint_left.mp hd0 hc) hj
    have hdisj_tl : ∀ i j : Fin tl.length, i ≠ j →
        Disjoint (tl.get i).clauses (tl.get j).clauses :=
      fun i j hij ↦ hdisj i.succ j.succ (fun h ↦ hij (Fin.succ_injective _ h))
    rw [show tl.foldr (fun b acc ↦ b.clauses ∪ acc) ∅ = bucketsUnion tl from rfl,
      sum_union hdisj_hd, ih hdisj_tl]
    simp only [List.length_cons, Fin.sum_univ_succ]
    rfl

/-- Cardinality of `bucketsUnion` when buckets are pairwise disjoint and each has size `τ`. -/
theorem card_bucketsUnion {n m : ℕ} (bs : List (PeelBucket n m)) (τ : ℕ)
    (hcard : ∀ b ∈ bs, #b.clauses = τ)
    (hdisj : ∀ i j : Fin bs.length, i ≠ j → Disjoint (bs.get i).clauses (bs.get j).clauses) :
    #(bucketsUnion bs) = bs.length * τ := by
  have hsum := sum_bucketsUnion bs hdisj (fun _ ↦ (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  rw [hsum]
  calc ∑ i : Fin bs.length, #(bs.get i).clauses
      = ∑ _i : Fin bs.length, τ := sum_congr rfl fun i _ ↦ hcard _ (List.get_mem bs i)
    _ = bs.length * τ := by simp

/-! ### Full Multi-Level Odd-Arity Peeling Decomposition (`t = k - 1, ..., 1`) -/

/-- Complete multi-level peeling decomposition of a `k`-uniform multi-hypergraph `H` across
core sizes `t ∈ {1, ..., k - 1}` with thresholds `τ : ℕ → ℕ`. -/
structure OddPeelDecomp {k n m : ℕ} (H : UniformMultiHypergraph k n m) (τ : ℕ → ℕ) where
  /-- List of peeled buckets at each core size `t` (`[]` outside `1 ≤ t ≤ k - 1`). -/
  buckets : ℕ → List (PeelBucket n m)
  /-- Final leftover clauses after peeling levels `k - 1` down to `1`. -/
  leftover : Finset (Fin m)
  /-- Every bucket at level `t ∈ [1, k - 1]` has core size `t`. -/
  core_card : ∀ t, 1 ≤ t → t ≤ k - 1 → ∀ b ∈ buckets t, #b.core = t
  /-- Every bucket at level `t ∈ [1, k - 1]` has exact clause count `τ t`. -/
  clauses_card : ∀ t, 1 ≤ t → t ≤ k - 1 → ∀ b ∈ buckets t, #b.clauses = τ t
  /-- Every clause in a bucket contains the bucket's core. -/
  core_subset : ∀ t, 1 ≤ t → t ≤ k - 1 → ∀ b ∈ buckets t, ∀ c ∈ b.clauses, b.core ⊆ H.edges c
  /-- Within each level, buckets have pairwise disjoint clause sets. -/
  buckets_disjoint : ∀ t, ∀ i j : Fin (buckets t).length, i ≠ j →
    Disjoint ((buckets t).get i).clauses ((buckets t).get j).clauses
  /-- Across distinct levels in `[1, k - 1]`, level clause sets are pairwise disjoint. -/
  levels_disjoint : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ k - 1 → 1 ≤ t₂ → t₂ ≤ k - 1 → t₁ ≠ t₂ →
    Disjoint (bucketsUnion (buckets t₁)) (bucketsUnion (buckets t₂))
  /-- Every level is disjoint from the final leftover. -/
  disjoint_leftover : ∀ t, 1 ≤ t → t ≤ k - 1 →
    Disjoint (bucketsUnion (buckets t)) leftover
  /-- Every clause in `Fin m` lies in `leftover` or some level `t ∈ [1, k - 1]`. -/
  cover_univ : leftover ∪ (Icc 1 (k - 1)).biUnion (fun t ↦ bucketsUnion (buckets t)) = univ
  /-- Regularity of every bucket at level `t` against larger subsets `W` of size `t < #W < k`. -/
  bucket_regular : ∀ t, 1 ≤ t → t ≤ k - 1 → ∀ b ∈ buckets t,
    ∀ W : Finset (Fin n), t < #W → #W ≤ k - 1 →
      #(b.clauses.filter (fun c ↦ W ⊆ H.edges c)) < τ #W
  /-- Every single vertex has strictly fewer than `τ 1` incident clauses in `leftover`
  (when `2 ≤ k`). -/
  leftover_regular : 2 ≤ k → ∀ v : Fin n, #(leftover.filter (fun c ↦ v ∈ H.edges c)) < τ 1

/-- Recursive peeling down from level `L` to level `1` starting with remaining clauses `R`. -/
private theorem exists_peelDown {k n m : ℕ} (H : UniformMultiHypergraph k n m)
    (τ : ℕ → ℕ) (hτ : ∀ t, 1 ≤ τ t) :
    ∀ (L : ℕ) (R : Finset (Fin m)),
      (∀ W : Finset (Fin n), L < #W → #W ≤ k - 1 →
        #(R.filter (fun c ↦ W ⊆ H.edges c)) < τ #W) →
      ∃ (buckets : ℕ → List (PeelBucket n m)) (rem : Finset (Fin m)),
        (∀ t, 1 ≤ t → t ≤ L → ∀ b ∈ buckets t, #b.core = t ∧ #b.clauses = τ t ∧
          ∀ c ∈ b.clauses, b.core ⊆ H.edges c) ∧
        (∀ t, ∀ i j : Fin (buckets t).length, i ≠ j →
          Disjoint ((buckets t).get i).clauses ((buckets t).get j).clauses) ∧
        (∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ L → 1 ≤ t₂ → t₂ ≤ L → t₁ ≠ t₂ →
          Disjoint (bucketsUnion (buckets t₁)) (bucketsUnion (buckets t₂))) ∧
        (∀ t, 1 ≤ t → t ≤ L → Disjoint (bucketsUnion (buckets t)) rem) ∧
        rem ∪ (Icc 1 L).biUnion (fun t ↦ bucketsUnion (buckets t)) = R ∧
        (∀ t, 1 ≤ t → t ≤ L → ∀ b ∈ buckets t,
          ∀ W : Finset (Fin n), t < #W → #W ≤ k - 1 →
            #(b.clauses.filter (fun c ↦ W ⊆ H.edges c)) < τ #W) ∧
        (∀ W : Finset (Fin n), 1 ≤ #W → #W ≤ L →
          #(rem.filter (fun c ↦ W ⊆ H.edges c)) < τ #W) := by
  intro L
  induction L with
  | zero =>
    intro R _
    refine ⟨fun _ ↦ [], R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht1 ht0; omega
    · intro _ i; exact Fin.elim0 i
    · intro t₁ _ ht1 ht0; omega
    · intro t ht1 ht0; omega
    · simp
    · intro t ht1 ht0; omega
    · intro W h1 h0; omega
  | succ L ih =>
    intro R hRreg
    obtain ⟨bsTop, R', htop⟩ := exists_isLevelPeeling H (L + 1) (τ (L + 1)) (hτ (L + 1)) R
    have hR'sub : R' ⊆ R := subset_union_right.trans htop.union_eq.subset
    have hTopSub : bucketsUnion bsTop ⊆ R := subset_union_left.trans htop.union_eq.subset
    have hR'reg : ∀ W : Finset (Fin n), L < #W → #W ≤ k - 1 →
        #(R'.filter (fun c ↦ W ⊆ H.edges c)) < τ #W := by
      intro W hWlo hWhi
      by_cases hWeq : #W = L + 1
      · rw [hWeq]
        exact htop.rem_regular W hWeq
      · have hWgt : L + 1 < #W := by omega
        exact (card_le_card (filter_subset_filter _ hR'sub)).trans_lt (hRreg W hWgt hWhi)
    obtain ⟨bsLow, rem, hspec, hdisj, hlev, hdisjRem, hcov, hbreg, hremReg⟩ := ih R' hR'reg
    have hLowSub : ∀ t, 1 ≤ t → t ≤ L → bucketsUnion (bsLow t) ⊆ R' := by
      intro t ht1 htL
      have h1 : bucketsUnion (bsLow t) ⊆ (Icc 1 L).biUnion (fun s ↦ bucketsUnion (bsLow s)) :=
        subset_biUnion_of_mem (u := fun s ↦ bucketsUnion (bsLow s)) (mem_Icc.mpr ⟨ht1, htL⟩)
      exact h1.trans (subset_union_right.trans hcov.subset)
    have hremSub : rem ⊆ R' := subset_union_left.trans hcov.subset
    have hTopDisjR' : Disjoint (bucketsUnion bsTop) R' := by
      rw [disjoint_left]
      intro c hc hR'c
      obtain ⟨i, hi⟩ := (mem_bucketsUnion_iff bsTop c).mp hc
      exact (disjoint_left.mp (htop.disjoint_rem _ (List.get_mem bsTop i)) hi) hR'c
    let bs : ℕ → List (PeelBucket n m) := fun t ↦ if t = L + 1 then bsTop else bsLow t
    refine ⟨bs, rem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht1 htL b hb
      by_cases ht : t = L + 1
      · subst ht
        simp only [bs, ↓reduceIte] at hb
        exact ⟨htop.core_card b hb, htop.clauses_card b hb, htop.core_subset b hb⟩
      · simp only [bs, ht, ↓reduceIte] at hb
        exact hspec t ht1 (by omega) b hb
    · intro t
      have h : ∀ (l : List (PeelBucket n m)),
          (∀ i j : Fin l.length, i ≠ j → Disjoint (l.get i).clauses (l.get j).clauses) →
          l = bs t →
          ∀ i j : Fin (bs t).length, i ≠ j →
            Disjoint ((bs t).get i).clauses ((bs t).get j).clauses := by
        rintro l hl rfl
        exact hl
      by_cases ht : t = L + 1
      · exact h bsTop htop.buckets_disjoint (by simp [bs, ht])
      · exact h (bsLow t) (hdisj t) (by simp [bs, ht])
    · intro t₁ t₂ h1a h1b h2a h2b hne
      by_cases ht1 : t₁ = L + 1
      · subst ht1
        have ht2 : t₂ ≠ L + 1 := Ne.symm hne
        simp only [bs, ↓reduceIte, ht2]
        exact hTopDisjR'.mono_right (hLowSub t₂ h2a (by omega))
      · by_cases ht2 : t₂ = L + 1
        · subst ht2
          simp only [bs, ht1, ↓reduceIte]
          exact (hTopDisjR'.mono_right (hLowSub t₁ h1a (by omega))).symm
        · simp only [bs, ht1, ht2, ↓reduceIte]
          exact hlev t₁ t₂ h1a (by omega) h2a (by omega) hne
    · intro t ht1 htL
      by_cases ht : t = L + 1
      · subst ht
        simp only [bs, ↓reduceIte]
        exact hTopDisjR'.mono_right hremSub
      · simp only [bs, ht, ↓reduceIte]
        exact hdisjRem t ht1 (by omega)
    · have hIcc : Icc 1 (L + 1) = insert (L + 1) (Icc 1 L) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, biUnion_insert]
      have hbi : (Icc 1 L).biUnion (fun t ↦ bucketsUnion (bs t)) =
          (Icc 1 L).biUnion (fun t ↦ bucketsUnion (bsLow t)) := by
        refine biUnion_congr rfl fun t ht ↦ ?_
        have hne : t ≠ L + 1 := by have := (mem_Icc.mp ht).2; omega
        simp [bs, hne]
      rw [hbi]
      simp only [bs, ↓reduceIte]
      calc rem ∪ (bucketsUnion bsTop ∪ (Icc 1 L).biUnion (fun t ↦ bucketsUnion (bsLow t)))
          = bucketsUnion bsTop ∪ (rem ∪ (Icc 1 L).biUnion (fun t ↦ bucketsUnion (bsLow t))) := by
              rw [union_left_comm]
        _ = bucketsUnion bsTop ∪ R' := by rw [hcov]
        _ = R := htop.union_eq
    · intro t ht1 htL b hb W hWlo hWhi
      by_cases ht : t = L + 1
      · subst ht
        simp only [bs, ↓reduceIte] at hb
        have hbSub : b.clauses ⊆ R := by
          intro c hc
          have hmem : c ∈ bucketsUnion bsTop := by
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
            exact (mem_bucketsUnion_iff bsTop c).mpr ⟨i, hc⟩
          exact hTopSub hmem
        exact (card_le_card (filter_subset_filter _ hbSub)).trans_lt (hRreg W hWlo hWhi)
      · simp only [bs, ht, ↓reduceIte] at hb
        exact hbreg t ht1 (by omega) b hb W hWlo hWhi
    · intro W hW1 hWL
      by_cases hWeq : #W = L + 1
      · rw [hWeq]
        exact (card_le_card (filter_subset_filter _ hremSub)).trans_lt (htop.rem_regular W hWeq)
      · exact hremReg W hW1 (by omega)

/-- Existence of a complete multi-level peeling decomposition for any `k`-uniform multi-hypergraph
`H` and positive threshold schedule `τ`. -/
theorem exists_oddPeelDecomp {k n m : ℕ} (H : UniformMultiHypergraph k n m)
    (τ : ℕ → ℕ) (hτ : ∀ t, 1 ≤ τ t) : Nonempty (OddPeelDecomp H τ) := by
  obtain ⟨bs, rem, hspec, hdisj, hlev, hdisjRem, hcov, hbreg, hremReg⟩ :=
    exists_peelDown H τ hτ (k - 1) univ (fun _ hlo hhi ↦ by omega)
  refine ⟨⟨bs, rem,
    fun t h1 h2 b hb ↦ (hspec t h1 h2 b hb).1,
    fun t h1 h2 b hb ↦ (hspec t h1 h2 b hb).2.1,
    fun t h1 h2 b hb ↦ (hspec t h1 h2 b hb).2.2,
    hdisj, hlev, hdisjRem, hcov, hbreg, ?_⟩⟩
  intro hk v
  have h1 : #{v} = 1 := card_singleton v
  have hreg := hremReg {v} (by omega) (by omega)
  rw [h1] at hreg
  have hfilt : rem.filter (fun c ↦ v ∈ H.edges c) = rem.filter (fun c ↦ {v} ⊆ H.edges c) := by
    ext c
    simp
  rwa [hfilt]

/-! ### Derived Properties of `OddPeelDecomp` -/

/-- Level-`t` edge set of a peeling decomposition. -/
def OddPeelDecomp.levelEdges {k n m : ℕ} {H : UniformMultiHypergraph k n m} {τ : ℕ → ℕ}
    (P : OddPeelDecomp H τ) (t : ℕ) : Finset (Fin m) :=
  bucketsUnion (P.buckets t)

/-- Exact size of level `t`: `#(P.levelEdges t) = (P.buckets t).length * τ t`. -/
theorem OddPeelDecomp.card_levelEdges {k n m : ℕ} {H : UniformMultiHypergraph k n m} {τ : ℕ → ℕ}
    (P : OddPeelDecomp H τ) {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k - 1) :
    #(P.levelEdges t) = (P.buckets t).length * τ t :=
  card_bucketsUnion (P.buckets t) (τ t) (P.clauses_card t ht1 htk) (P.buckets_disjoint t)

/-- Partition cardinality identity: `#P.leftover + ∑ t ∈ Icc 1 (k - 1), #(P.levelEdges t) = m`. -/
theorem OddPeelDecomp.card_leftover_add_sum_levelEdges {k n m : ℕ}
    {H : UniformMultiHypergraph k n m} {τ : ℕ → ℕ} (P : OddPeelDecomp H τ) :
    #P.leftover + ∑ t ∈ Icc 1 (k - 1), #(P.levelEdges t) = m := by
  have hdisj_union : Disjoint P.leftover ((Icc 1 (k - 1)).biUnion (fun t ↦ P.levelEdges t)) := by
    rw [disjoint_biUnion_right]
    intro t ht
    exact (P.disjoint_leftover t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2).symm
  have hpw : ((Icc 1 (k - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun t ↦ P.levelEdges t) := by
    intro t₁ ht₁ t₂ ht₂ hne
    exact P.levels_disjoint t₁ t₂ (mem_Icc.mp ht₁).1 (mem_Icc.mp ht₁).2
      (mem_Icc.mp ht₂).1 (mem_Icc.mp ht₂).2 hne
  have hcard : #(P.leftover ∪ (Icc 1 (k - 1)).biUnion (fun t ↦ P.levelEdges t)) = m := by
    rw [show (Icc 1 (k - 1)).biUnion (fun t ↦ P.levelEdges t) =
      (Icc 1 (k - 1)).biUnion (fun t ↦ bucketsUnion (P.buckets t)) from rfl, P.cover_univ]
    simp
  rw [← card_biUnion hpw, ← card_union_of_disjoint hdisj_union]
  exact hcard

/-- Every level has size at most `m`. -/
theorem OddPeelDecomp.card_levelEdges_le {k n m : ℕ}
    {H : UniformMultiHypergraph k n m} {τ : ℕ → ℕ} (P : OddPeelDecomp H τ) (t : ℕ) :
    #(P.levelEdges t) ≤ m :=
  (card_le_univ _).trans_eq (by simp)

/-- **Leftover bound**: when `2 ≤ k`, the leftover has at most `n * τ 1` clauses. -/
theorem OddPeelDecomp.card_leftover_le {k n m : ℕ}
    {H : UniformMultiHypergraph k n m} {τ : ℕ → ℕ} (P : OddPeelDecomp H τ) (hk : 2 ≤ k) :
    #P.leftover ≤ n * τ 1 := by
  have hsub : P.leftover ⊆ (univ : Finset (Fin n)).biUnion
      (fun v ↦ P.leftover.filter (fun c ↦ v ∈ H.edges c)) := by
    intro c hc
    have hne : (H.edges c).Nonempty := card_pos.mp (by rw [H.card_eq c]; omega)
    obtain ⟨v, hv⟩ := hne
    exact mem_biUnion.mpr ⟨v, mem_univ v, mem_filter.mpr ⟨hc, hv⟩⟩
  calc #P.leftover
      ≤ #((univ : Finset (Fin n)).biUnion
          (fun v ↦ P.leftover.filter (fun c ↦ v ∈ H.edges c))) := card_le_card hsub
    _ ≤ ∑ v : Fin n, #(P.leftover.filter (fun c ↦ v ∈ H.edges c)) := card_biUnion_le
    _ ≤ ∑ _v : Fin n, τ 1 := sum_le_sum fun v _ ↦ (P.leftover_regular hk v).le
    _ = n * τ 1 := by simp

/-- **Trimmed bucket regularity**: for any bucket `b` at level `t ∈ [1, k - 1]` and any subset
`W₀ ⊆ Fin n` disjoint from `b.core` with `#W₀ ≤ (k - t) / 2` (so `t + #W₀ ≤ k - 1`), at most
`τ (t + #W₀)` clauses in `b` have `W₀ ⊆ H.edges c \ b.core`. -/
theorem OddPeelDecomp.bucket_trimmed_regular {k n m : ℕ}
    {H : UniformMultiHypergraph k n m} {τ : ℕ → ℕ} (P : OddPeelDecomp H τ)
    {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k - 1) {b : PeelBucket n m} (hb : b ∈ P.buckets t)
    {W₀ : Finset (Fin n)} (hdisj : Disjoint b.core W₀) (hW₀ : #W₀ ≤ (k - t) / 2) :
    #(b.clauses.filter (fun c ↦ W₀ ⊆ H.edges c \ b.core)) ≤ τ (t + #W₀) := by
  by_cases h0 : #W₀ = 0
  · rw [h0, add_zero]
    exact (card_filter_le _ _).trans_eq (P.clauses_card t ht1 htk b hb)
  · have hcard : #(b.core ∪ W₀) = t + #W₀ := by
      rw [card_union_of_disjoint hdisj, P.core_card t ht1 htk b hb]
    have hlo : t < #(b.core ∪ W₀) := by omega
    have hhi : #(b.core ∪ W₀) ≤ k - 1 := by omega
    have hfilt_eq : b.clauses.filter (fun c ↦ W₀ ⊆ H.edges c \ b.core) =
        b.clauses.filter (fun c ↦ b.core ∪ W₀ ⊆ H.edges c) := by
      ext c
      simp only [mem_filter]
      refine and_congr_right fun hc ↦ ?_
      have hcore : b.core ⊆ H.edges c := P.core_subset t ht1 htk b hb c hc
      constructor
      · intro hW
        exact union_subset hcore (hW.trans sdiff_subset)
      · intro hUW x hx
        exact mem_sdiff.mpr ⟨hUW (mem_union_right _ hx),
          fun hxc ↦ disjoint_left.mp hdisj hxc hx⟩
    rw [hfilt_eq, ← hcard]
    exact (P.bucket_regular t ht1 htk b hb (b.core ∪ W₀) hlo hhi).le

/-! ### Canonical HKM23 Threshold Schedule and Exact Exponent Cancellation -/

/-- Canonical HKM23 peeling threshold `τ_w = max 1 ⌈τ_base * (n / r) ^ max(0, k / 2 - w)⌉₊`
for odd-arity `k`-XOR at Kikuchi level `r` and base bucket size `τ_base`. -/
noncomputable def oddPeelThreshold (k n r τ_base w : ℕ) : ℕ :=
  max 1 ⌈(τ_base : ℝ) * ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - w)⌉₊

/-- Every HKM23 peeling threshold is at least `1`. -/
theorem one_le_oddPeelThreshold (k n r τ_base w : ℕ) :
    1 ≤ oddPeelThreshold k n r τ_base w :=
  le_max_left _ _

/-- When `1 ≤ r ≤ n`, every HKM23 peeling threshold is at least `τ_base`. -/
theorem base_le_oddPeelThreshold {k n r τ_base w : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    τ_base ≤ oddPeelThreshold k n r τ_base w := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hnr_ge : (1 : ℝ) ≤ (n : ℝ) / r := (one_le_div hr_pos).mpr (by exact_mod_cast hrn)
  have hpow_ge : (1 : ℝ) ≤ ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - w) :=
    Real.one_le_rpow hnr_ge (le_max_left _ _)
  have hle : (τ_base : ℝ) ≤ (τ_base : ℝ) * ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - w) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) τ_base]
  exact (Nat.le_ceil _).trans (le_max_right _ _) |>.trans' (by
    exact_mod_cast (Nat.cast_le.mpr (by exact_mod_cast le_rfl : τ_base ≤ τ_base)).trans
      (hle.trans (Nat.le_ceil _)))

/-- Upper bound `oddPeelThreshold k n r τ_base w ≤ 2 * τ_base * (n / r) ^ max(0, k/2 - w)`
whenever `1 ≤ τ_base` and `1 ≤ r ≤ n`. -/
theorem oddPeelThreshold_le {k n r τ_base w : ℕ} (hτb : 1 ≤ τ_base) (hr : 1 ≤ r) (hrn : r ≤ n) :
    (oddPeelThreshold k n r τ_base w : ℝ) ≤
      2 * (τ_base : ℝ) * ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - w) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hnr_ge : (1 : ℝ) ≤ (n : ℝ) / r := (one_le_div hr_pos).mpr (by exact_mod_cast hrn)
  have hpow_ge : (1 : ℝ) ≤ ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - w) :=
    Real.one_le_rpow hnr_ge (le_max_left _ _)
  have hτbR : (1 : ℝ) ≤ τ_base := by exact_mod_cast hτb
  have hval_ge : (1 : ℝ) ≤ (τ_base : ℝ) * ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - w) := by
    nlinarith
  have hceil : (⌈(τ_base : ℝ) * ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - w)⌉₊ : ℝ) ≤
      (τ_base : ℝ) * ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - w) + 1 :=
    (Nat.ceil_lt_add_one (by linarith)).le
  unfold oddPeelThreshold
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- Lower bound `τ_base * (n / r) ^ max(0, k/2 - w) ≤ oddPeelThreshold k n r τ_base w`. -/
theorem le_oddPeelThreshold_real (k n r τ_base w : ℕ) :
    (τ_base : ℝ) * ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - w) ≤
      (oddPeelThreshold k n r τ_base w : ℝ) := by
  unfold oddPeelThreshold
  rw [Nat.cast_max, Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

/-- **Exact HKM23 Exponent Cancellation**: for all `1 ≤ t ≤ k - 1`, `0 ≤ a ≤ (k - t) / 2`,
`1 ≤ τ_base`, and `1 ≤ r ≤ n`:
`(oddPeelThreshold k n r τ_base (t + a) : ℝ) * (r / n) ^ ((k - t) / 2 - a) ≤ 2 * τ_base`. -/
theorem oddPeelThreshold_mul_ratio_pow_le {k n r τ_base t a : ℕ}
    (hτb : 1 ≤ τ_base) (hr : 1 ≤ r) (hrn : r ≤ n) (ht1 : 1 ≤ t) (_htk : t ≤ k - 1)
    (ha : a ≤ (k - t) / 2) :
    (oddPeelThreshold k n r τ_base (t + a) : ℝ) * ((r : ℝ) / n) ^ ((k - t) / 2 - a) ≤
      2 * (τ_base : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hr.trans hrn)
  have hnr_ge : (1 : ℝ) ≤ (n : ℝ) / r := (one_le_div hr_pos).mpr (by exact_mod_cast hrn)
  have hnr_pos : (0 : ℝ) < (n : ℝ) / r := by positivity
  have hrn_inv : (r : ℝ) / n = ((n : ℝ) / r)⁻¹ := by field_simp
  -- Show `max 0 (k / 2 - (t + a)) ≤ ((k - t) / 2 - a : ℕ)`
  have hexp_le : max (0 : ℝ) ((k : ℝ) / 2 - ((t + a : ℕ) : ℝ)) ≤ (((k - t) / 2 - a : ℕ) : ℝ) := by
    refine max_le (Nat.cast_nonneg _) ?_
    have hnat : k ≤ 2 * ((k - t) / 2) + 2 * t := by omega
    have hnatR : (k : ℝ) ≤ 2 * (((k - t) / 2 : ℕ) : ℝ) + 2 * (t : ℝ) := by exact_mod_cast hnat
    have hsub : (((k - t) / 2 - a : ℕ) : ℝ) = (((k - t) / 2 : ℕ) : ℝ) - (a : ℝ) :=
      Nat.cast_sub ha
    rw [hsub, Nat.cast_add]
    linarith
  have hpow_le : ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - ((t + a : ℕ) : ℝ)) *
      ((r : ℝ) / n) ^ ((k - t) / 2 - a) ≤ 1 := by
    rw [hrn_inv, inv_pow, ← Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos hnr_pos _)]
    exact Real.rpow_le_rpow_of_exponent_le hnr_ge hexp_le
  have hth := oddPeelThreshold_le (k := k) (w := t + a) hτb hr hrn
  calc (oddPeelThreshold k n r τ_base (t + a) : ℝ) * ((r : ℝ) / n) ^ ((k - t) / 2 - a)
      ≤ (2 * (τ_base : ℝ) * ((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - ((t + a : ℕ) : ℝ))) *
          ((r : ℝ) / n) ^ ((k - t) / 2 - a) := by gcongr
    _ = 2 * (τ_base : ℝ) *
          (((n : ℝ) / r) ^ max (0 : ℝ) ((k : ℝ) / 2 - ((t + a : ℕ) : ℝ)) *
            ((r : ℝ) / n) ^ ((k - t) / 2 - a)) := by ring
    _ ≤ 2 * (τ_base : ℝ) * 1 := by gcongr
    _ = 2 * (τ_base : ℝ) := mul_one _

/-! ### Decomposition of `ψ.eval b x` and Cauchy–Schwarz Reduction per Level -/

/-- Exact decomposition of `ψ.eval b x` into the leftover sum and the `k - 1` peeled level sums. -/
theorem OddPeelDecomp.eval_eq_leftover_add_levels {k n m : ℕ}
    {ψ : WeightedKXORScheme k n m} {τ : ℕ → ℕ} (P : OddPeelDecomp ψ.hypergraph τ)
    (b : Fin m → Bool) (x : Fin n → Bool) :
    ψ.eval b x =
      (∑ c ∈ P.leftover, ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m +
      ∑ t ∈ Icc 1 (k - 1),
        (∑ c ∈ P.levelEdges t,
          ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m := by
  rw [WeightedKXORScheme.eval_eq_sum_div]
  have hdisj_union : Disjoint P.leftover ((Icc 1 (k - 1)).biUnion (fun t ↦ P.levelEdges t)) := by
    rw [disjoint_biUnion_right]
    intro t ht
    exact (P.disjoint_leftover t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2).symm
  have hpw : ((Icc 1 (k - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun t ↦ P.levelEdges t) := by
    intro t₁ ht₁ t₂ ht₂ hne
    exact P.levels_disjoint t₁ t₂ (mem_Icc.mp ht₁).1 (mem_Icc.mp ht₁).2
      (mem_Icc.mp ht₂).1 (mem_Icc.mp ht₂).2 hne
  have hcov : P.leftover ∪ (Icc 1 (k - 1)).biUnion (fun t ↦ P.levelEdges t) = univ :=
    P.cover_univ
  rw [← hcov, sum_union hdisj_union, sum_biUnion hpw, add_div]
  congr 1
  exact sum_div _ _ _

/-- Triangle inequality bound splitting `|ψ.eval b x|` into `#P.leftover / m` plus the sum of
level magnitudes. -/
theorem OddPeelDecomp.abs_eval_le_leftover_add_levels {k n m : ℕ} (hm : 0 < m)
    {ψ : WeightedKXORScheme k n m} {τ : ℕ → ℕ} (P : OddPeelDecomp ψ.hypergraph τ)
    (b : Fin m → Bool) (x : Fin n → Bool) :
    |ψ.eval b x| ≤
      (#P.leftover : ℝ) / m +
      ∑ t ∈ Icc 1 (k - 1),
        |(∑ c ∈ P.levelEdges t,
          ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m| := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [P.eval_eq_leftover_add_levels b x]
  have hleft :
      |(∑ c ∈ P.leftover, ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m| ≤
        (#P.leftover : ℝ) / m := by
    rw [abs_div, abs_of_pos hmR]
    gcongr
    calc |∑ c ∈ P.leftover, ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x|
        ≤ ∑ c ∈ P.leftover, |ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ P.leftover, (1 : ℝ) := by
          refine sum_le_sum fun c _ ↦ ?_
          rw [abs_mul, abs_mul, abs_signVal, abs_chi, mul_one, mul_one]
          exact ψ.abs_weight_le_one c
      _ = #P.leftover := by simp
  calc _ ≤ |(∑ c ∈ P.leftover, ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m| +
          |∑ t ∈ Icc 1 (k - 1),
            (∑ c ∈ P.levelEdges t,
              ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m| := abs_add_le _ _
    _ ≤ (#P.leftover : ℝ) / m +
          ∑ t ∈ Icc 1 (k - 1),
            |(∑ c ∈ P.levelEdges t,
              ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m| :=
        add_le_add hleft (abs_sum_le_sum_abs _ _)

/-- Cancelling the shared core `U` from `chi ℝ (H.edges c) x * chi ℝ (H.edges c') x`. -/
theorem chi_mul_chi_eq_sdiff {n : ℕ} {U e₁ e₂ : Finset (Fin n)}
    (h₁ : U ⊆ e₁) (h₂ : U ⊆ e₂) (x : Fin n → Bool) :
    chi ℝ e₁ x * chi ℝ e₂ x = chi ℝ (e₁ \ U) x * chi ℝ (e₂ \ U) x := by
  have he₁ : e₁ = (e₁ \ U) ∪ U := (sdiff_union_of_subset h₁).symm
  have he₂ : e₂ = (e₂ \ U) ∪ U := (sdiff_union_of_subset h₂).symm
  have hd₁ : Disjoint (e₁ \ U) U := sdiff_disjoint
  have hd₂ : Disjoint (e₂ \ U) U := sdiff_disjoint
  have hchi₁ : chi ℝ e₁ x = chi ℝ (e₁ \ U) x * chi ℝ U x := by
    conv_lhs => rw [he₁]
    simp only [chi_eq_prod_signVal, prod_union hd₁]
  have hchi₂ : chi ℝ e₂ x = chi ℝ (e₂ \ U) x * chi ℝ U x := by
    conv_lhs => rw [he₂]
    simp only [chi_eq_prod_signVal, prod_union hd₂]
  have hsq : chi ℝ U x * chi ℝ U x = 1 := by
    rw [← sq, ← sq_abs, abs_chi, one_pow]
  rw [hchi₁, hchi₂]
  calc chi ℝ (e₁ \ U) x * chi ℝ U x * (chi ℝ (e₂ \ U) x * chi ℝ U x)
      = chi ℝ (e₁ \ U) x * chi ℝ (e₂ \ U) x * (chi ℝ U x * chi ℝ U x) := by ring
    _ = chi ℝ (e₁ \ U) x * chi ℝ (e₂ \ U) x := by rw [hsq, mul_one]

/-- **Cauchy–Schwarz squared level bound**: for any level `t ∈ [1, k - 1]` with `1 ≤ τ t`,
`((∑_{c ∈ H_t} w_c b_c x_{e_c}) / m) ^ 2` is bounded by the diagonal term
`(#H_t / m) ^ 2 / τ t` plus `(L_t / m ^ 2)` times the off-diagonal sum over ordered distinct
within-bucket pairs `(c, c')` with the shared core `U_j` cancelled out. -/
theorem OddPeelDecomp.sq_levelSum_div_le {k n m : ℕ} (hm : 0 < m)
    {ψ : WeightedKXORScheme k n m} {τ : ℕ → ℕ} (hτ : ∀ t, 1 ≤ τ t)
    (P : OddPeelDecomp ψ.hypergraph τ) {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k - 1)
    (b : Fin m → Bool) (x : Fin n → Bool) :
    ((∑ c ∈ P.levelEdges t,
        ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) / m) ^ 2 ≤
      (#(P.levelEdges t) : ℝ) ^ 2 / (m : ℝ) ^ 2 * ((τ t : ℝ))⁻¹ +
      ((P.buckets t).length : ℝ) / (m : ℝ) ^ 2 *
        ∑ j : Fin (P.buckets t).length,
          let bkt := (P.buckets t).get j
          ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
            (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
              (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hτR : (0 : ℝ) < τ t := by exact_mod_cast hτ t
  let f : Fin m → ℝ := fun c ↦ ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x
  have hsplit : ∑ c ∈ P.levelEdges t, f c =
      ∑ j : Fin (P.buckets t).length, ∑ c ∈ ((P.buckets t).get j).clauses, f c :=
    sum_bucketsUnion (P.buckets t) (P.buckets_disjoint t) f
  -- Cauchy–Schwarz across the `L = (P.buckets t).length` buckets
  have hcs : (∑ j : Fin (P.buckets t).length, ∑ c ∈ ((P.buckets t).get j).clauses, f c) ^ 2 ≤
      ((P.buckets t).length : ℝ) *
        ∑ j : Fin (P.buckets t).length, (∑ c ∈ ((P.buckets t).get j).clauses, f c) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (P.buckets t).length))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ ∑ c ∈ ((P.buckets t).get j).clauses, f c)
    simpa [Fintype.card_fin] using h
  -- Expand each bucket square into diagonal `≤ τ t` plus off-diagonal distinct pairs
  have hbucket_sq : ∀ j : Fin (P.buckets t).length,
      let bkt := (P.buckets t).get j
      (∑ c ∈ bkt.clauses, f c) ^ 2 ≤
        (τ t : ℝ) +
        ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
          (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
            (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
              chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x) := by
    intro j
    let bkt := (P.buckets t).get j
    have hbkt_mem : bkt ∈ P.buckets t := List.get_mem (P.buckets t) j
    have hexpand : (∑ c ∈ bkt.clauses, f c) ^ 2 =
        (∑ c ∈ bkt.clauses, f c ^ 2) +
        ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c, f c * f c' := by
      rw [sq, sum_mul]
      simp_rw [mul_sum]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun c hc ↦ ?_
      rw [← add_sum_erase bkt.clauses (fun c' ↦ f c * f c') hc, sq]
    have hdiag : ∑ c ∈ bkt.clauses, f c ^ 2 ≤ (τ t : ℝ) := by
      calc ∑ c ∈ bkt.clauses, f c ^ 2
          ≤ ∑ _c ∈ bkt.clauses, (1 : ℝ) := by
            refine sum_le_sum fun c _ ↦ ?_
            have habs : |f c| ≤ 1 := by
              simp only [f, abs_mul, abs_signVal, abs_chi, mul_one]
              exact ψ.abs_weight_le_one c
            exact (sq_le_one_iff_abs_le_one (f c)).mpr habs
        _ = (#bkt.clauses : ℝ) := by simp
        _ = (τ t : ℝ) := by exact_mod_cast P.clauses_card t ht1 htk bkt hbkt_mem
    have hoff : ∀ c ∈ bkt.clauses, ∀ c' ∈ bkt.clauses.erase c,
        f c * f c' =
          (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
            (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
              chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x) := by
      intro c hc c' hc'
      have hc'_mem : c' ∈ bkt.clauses := mem_of_mem_erase hc'
      have hcore1 := P.core_subset t ht1 htk bkt hbkt_mem c hc
      have hcore2 := P.core_subset t ht1 htk bkt hbkt_mem c' hc'_mem
      simp only [f]
      calc (ψ.weights c * signVal (b c) * chi ℝ (ψ.hypergraph.edges c) x) *
            (ψ.weights c' * signVal (b c') * chi ℝ (ψ.hypergraph.edges c') x)
          = (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
              (chi ℝ (ψ.hypergraph.edges c) x * chi ℝ (ψ.hypergraph.edges c') x) := by ring
        _ = (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
              (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x) := by
            rw [chi_mul_chi_eq_sdiff hcore1 hcore2 x]
    dsimp only
    rw [hexpand]
    have hoff_sum :
        (∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c, f c * f c') =
          ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
            (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
              (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x) :=
      sum_congr rfl fun c hc ↦ sum_congr rfl fun c' hc' ↦ hoff c hc c' hc'
    linarith
  have hsum_sq :
      (∑ j : Fin (P.buckets t).length, (∑ c ∈ ((P.buckets t).get j).clauses, f c) ^ 2) ≤
        ((P.buckets t).length : ℝ) * (τ t : ℝ) +
        ∑ j : Fin (P.buckets t).length,
          let bkt := (P.buckets t).get j
          ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
            (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
              (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x) := by
    calc _ ≤ ∑ j : Fin (P.buckets t).length,
              ((τ t : ℝ) +
                let bkt := (P.buckets t).get j
                ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
                  (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
                    (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                      chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x)) :=
            sum_le_sum fun j _ ↦ hbucket_sq j
      _ = _ := by rw [sum_add_distrib]; simp
  have hM : (#(P.levelEdges t) : ℝ) = ((P.buckets t).length : ℝ) * (τ t : ℝ) := by
    exact_mod_cast P.card_levelEdges ht1 htk
  have hdiag_eq : ((P.buckets t).length : ℝ) * (((P.buckets t).length : ℝ) * (τ t : ℝ)) /
      (m : ℝ) ^ 2 = (#(P.levelEdges t) : ℝ) ^ 2 / (m : ℝ) ^ 2 * ((τ t : ℝ))⁻¹ := by
    rw [hM]
    field_simp
  rw [div_pow, hsplit]
  calc (∑ j : Fin (P.buckets t).length, ∑ c ∈ ((P.buckets t).get j).clauses, f c) ^ 2 / (m : ℝ) ^ 2
      ≤ ((P.buckets t).length : ℝ) *
          (∑ j : Fin (P.buckets t).length, (∑ c ∈ ((P.buckets t).get j).clauses, f c) ^ 2) /
            (m : ℝ) ^ 2 := by gcongr
    _ ≤ ((P.buckets t).length : ℝ) *
          (((P.buckets t).length : ℝ) * (τ t : ℝ) +
            ∑ j : Fin (P.buckets t).length,
              let bkt := (P.buckets t).get j
              ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
                (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
                  (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                    chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x)) / (m : ℝ) ^ 2 := by gcongr
    _ = ((P.buckets t).length : ℝ) * (((P.buckets t).length : ℝ) * (τ t : ℝ)) / (m : ℝ) ^ 2 +
          ((P.buckets t).length : ℝ) / (m : ℝ) ^ 2 *
            ∑ j : Fin (P.buckets t).length,
              let bkt := (P.buckets t).get j
              ∑ c ∈ bkt.clauses, ∑ c' ∈ bkt.clauses.erase c,
                (ψ.weights c * ψ.weights c') * (signVal (b c) * signVal (b c')) *
                  (chi ℝ (ψ.hypergraph.edges c \ bkt.core) x *
                    chi ℝ (ψ.hypergraph.edges c' \ bkt.core) x) := by ring
    _ = _ := by rw [hdiag_eq]

end Papers.arxiv_2507_22265
