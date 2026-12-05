module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.ClusterRounding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Degree-`d` Local Pseudodistributions (`main.tex:861, 881-893`)

This module defines degree-`d` inclusion-exclusion consistent local pseudodistributions and proves
their Möbius inversion, marginal consistency, functorial reindexing, and atom-constancy
properties for Dahoon Lee, Chenglin Fan, and Euiwoong Lee, *1.64-Approximation for Chromatic
Correlation Clustering via Chromatic Cluster LP* (`arXiv:2507.15417`):

- `LocalPseudoDist V d`: degree-`d` inclusion-exclusion consistent pseudodistribution on `V`.
- `localMass`, `localMass_nonneg`, `sum_localMass_of_subset`: Möbius inversion and upper-set sum
  identity `∑_{R ⊆ A ⊆ W} localMass y W A = y.val R`.
- `localDistSet` and `localDistSet_map_inter`: marginal-consistent local `PMF`s on `Finset V`
  for every subset `W` of size `≤ d`.
- `localDistTuple`, `localDistTuple_map`, `localDistTuple_prob_coord`, `localDistTuple_prob_pair`:
  functorial local `PMF`s on `Fin m → Bool` (`m ≤ d`).
- `LocalPseudoDist.AtomConstant` and `localDistTuple_congr_atom`: atom invariance of local tuple
  distributions.
-/

public section

namespace Papers.arxiv_2507_15417

open scoped ENNReal NNReal

/-! ### Degree-`d` local pseudodistributions and Möbius inversion -/

/-- A degree-`d` local pseudodistribution on `V`: assigns nonnegative inclusion-exclusion masses
to all disjoint pairs `(S, T)` with `|S ∪ T| ≤ d`, normalized by `val ∅ = 1`. -/
structure LocalPseudoDist (V : Type*) [DecidableEq V] (d : ℕ) where
  /-- Pseudomoment `y'(S)` for subsets `S : Finset V`. -/
  val : Finset V → ℝ
  /-- Empty-set normalization `y'(∅) = 1`. -/
  val_empty : val ∅ = 1
  /-- Inclusion-exclusion nonnegativity on all disjoint `(S, T)` with `|S ∪ T| ≤ d`. -/
  incl_excl : ∀ S T : Finset V, Disjoint S T → (S ∪ T).card ≤ d →
    0 ≤ ∑ T' ∈ T.powerset, (-1 : ℝ) ^ T'.card * val (S ∪ T')

section Mobius

variable {V : Type*} [DecidableEq V]

/-- Alternating powerset sum `∑_{C ⊆ S} (-1)^|C| = if S = ∅ then 1 else 0`. -/
private theorem sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ C ∈ S.powerset, (-1 : ℝ) ^ C.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [Finset.powerset_insert, Finset.sum_union, ite_eq_right hne]
    · rw [Finset.sum_image (by
        intro x hx y hy heq
        have hxa : a ∉ x := fun h ↦ ha (Finset.mem_powerset.1 hx h)
        have hya : a ∉ y := fun h ↦ ha (Finset.mem_powerset.1 hy h)
        have h1 := congrArg (fun t ↦ Finset.erase t a) heq
        rwa [Finset.erase_insert hxa, Finset.erase_insert hya] at h1)]
      have hterm : ∀ x ∈ s.powerset, (-1 : ℝ) ^ (insert a x).card = -((-1 : ℝ) ^ x.card) := by
        intro x hx
        have hxa : a ∉ x := fun h ↦ ha (Finset.mem_powerset.1 hx h)
        rw [Finset.card_insert_of_notMem hxa, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.1 hx2 with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hx1 (Finset.mem_insert_self a y))

/-- Atom mass `w_W(A)` on subsets `A ⊆ W` via inclusion-exclusion. -/
def localMass {d : ℕ} (y : LocalPseudoDist V d) (W A : Finset V) : ℝ :=
  if A ⊆ W then ∑ T' ∈ (W \ A).powerset, (-1 : ℝ) ^ T'.card * y.val (A ∪ T') else 0

/-- `localMass` is nonnegative whenever `W.card ≤ d`. -/
theorem localMass_nonneg {d : ℕ} (y : LocalPseudoDist V d) {W : Finset V} (hW : W.card ≤ d)
    (A : Finset V) : 0 ≤ localMass y W A := by
  unfold localMass
  split_ifs with hAW
  · refine y.incl_excl A (W \ A) Finset.disjoint_sdiff ?_
    rwa [Finset.union_sdiff_of_subset hAW]
  · exact le_rfl

/-- Möbius upper-set identity: for every `R ⊆ W`,
`∑_{A ⊆ W, R ⊆ A} localMass y W A = y.val R`. -/
theorem sum_localMass_of_subset {d : ℕ} (y : LocalPseudoDist V d) {W R : Finset V}
    (hRW : R ⊆ W) :
    ∑ A ∈ W.powerset, (if R ⊆ A then localMass y W A else 0) = y.val R := by
  have h1 : (∑ A ∈ W.powerset, if R ⊆ A then localMass y W A else 0) =
      ∑ A ∈ W.powerset, if R ⊆ A then
        ∑ B ∈ W.powerset, if A ⊆ B then (-1 : ℝ) ^ (B \ A).card * y.val B else 0
      else 0 := by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAW : A ⊆ W := Finset.mem_powerset.1 hA
    by_cases hRA : R ⊆ A
    · rw [ite_eq_left hRA, ite_eq_left hRA, localMass, ite_eq_left hAW]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun T' _ ↦ A ∪ T') ?_ ?_ ?_ ?_
      · intro T' hT'
        have hT'sub : T' ⊆ W \ A := Finset.mem_powerset.1 hT'
        exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          (Finset.union_subset hAW (hT'sub.trans Finset.sdiff_subset)), Finset.subset_union_left⟩
      · intro T₁ h₁ T₂ h₂ heq
        have hd1 : Disjoint A T₁ :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.1 h₁)
        have hd2 : Disjoint A T₂ :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.1 h₂)
        have h1' := congrArg (fun t ↦ t \ A) heq
        rwa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] at h1'
      · intro B hB
        rcases Finset.mem_filter.1 hB with ⟨hBW, hAB⟩
        refine ⟨B \ A, Finset.mem_powerset.2
          (Finset.sdiff_subset_sdiff (Finset.mem_powerset.1 hBW) Finset.Subset.rfl), ?_⟩
        exact Finset.union_sdiff_of_subset hAB
      · intro T' hT'
        have hd : Disjoint A T' :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.1 hT')
        rw [Finset.union_sdiff_cancel_left hd]
    · rw [ite_eq_right hRA, ite_eq_right hRA]
  rw [h1]
  have h2 : (∑ A ∈ W.powerset, if R ⊆ A then
        ∑ B ∈ W.powerset, if A ⊆ B then (-1 : ℝ) ^ (B \ A).card * y.val B else 0
      else 0) =
      ∑ B ∈ W.powerset, y.val B *
        ∑ A ∈ W.powerset, if R ⊆ A ∧ A ⊆ B then (-1 : ℝ) ^ (B \ A).card else 0 := by
    have hite : ∀ A : Finset V, (if R ⊆ A then
        ∑ B ∈ W.powerset, if A ⊆ B then (-1 : ℝ) ^ (B \ A).card * y.val B else 0
      else 0) =
      ∑ B ∈ W.powerset, if R ⊆ A ∧ A ⊆ B then (-1 : ℝ) ^ (B \ A).card * y.val B else 0 := by
      intro A
      by_cases hRA : R ⊆ A <;> simp [hRA]
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs <;> ring
  rw [h2]
  have hinner : ∀ B ∈ W.powerset,
      (∑ A ∈ W.powerset, if R ⊆ A ∧ A ⊆ B then (-1 : ℝ) ^ (B \ A).card else 0) =
      if B = R then 1 else 0 := by
    intro B hB
    have hBW : B ⊆ W := Finset.mem_powerset.1 hB
    by_cases hRB : R ⊆ B
    · rw [← Finset.sum_filter]
      have hbij : (∑ A ∈ W.powerset.filter (fun A ↦ R ⊆ A ∧ A ⊆ B), (-1 : ℝ) ^ (B \ A).card) =
          ∑ C ∈ (B \ R).powerset, (-1 : ℝ) ^ C.card := by
        refine Finset.sum_bij (fun A _ ↦ B \ A) ?_ ?_ ?_ ?_
        · intro A hA
          rcases (Finset.mem_filter.1 hA).2 with ⟨hRA, _⟩
          exact Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff Finset.Subset.rfl hRA)
        · intro A₁ h₁ A₂ h₂ heq
          have h1B : A₁ ⊆ B := (Finset.mem_filter.1 h₁).2.2
          have h2B : A₂ ⊆ B := (Finset.mem_filter.1 h₂).2.2
          have := congrArg (fun t ↦ B \ t) heq
          rwa [Finset.sdiff_sdiff_eq_self h1B, Finset.sdiff_sdiff_eq_self h2B] at this
        · intro C hC
          have hCsub : C ⊆ B \ R := Finset.mem_powerset.1 hC
          have hCB : C ⊆ B := hCsub.trans Finset.sdiff_subset
          refine ⟨B \ C, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.sdiff_subset.trans hBW),
            ?_, Finset.sdiff_subset⟩, Finset.sdiff_sdiff_eq_self hCB⟩
          intro x hxR
          exact Finset.mem_sdiff.2 ⟨hRB hxR, fun hxC ↦ (Finset.mem_sdiff.1 (hCsub hxC)).2 hxR⟩
        · intro _ _; rfl
      rw [hbij, sum_powerset_neg_one_pow_card]
      by_cases hBR : B = R
      · subst hBR; simp
      · have hne : B \ R ≠ ∅ := by
          intro hemp
          exact hBR (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hemp) hRB)
        simp [hBR, hne]
    · have hBR : B ≠ R := fun heq ↦ hRB (heq ▸ Finset.Subset.rfl)
      rw [ite_eq_right hBR]
      refine Finset.sum_eq_zero fun A _ ↦ ite_eq_right fun h ↦ hRB (h.1.trans h.2)
  rw [Finset.sum_congr rfl fun B hB ↦ by rw [hinner B hB]]
  rw [Finset.sum_eq_single R]
  · simp
  · intro B _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_powerset.2 hRW) hnot

end Mobius

section LocalDist

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total mass of `localMass y W` over `Finset V` is `1`. -/
theorem sum_localMass_eq_one {d : ℕ} (y : LocalPseudoDist V d) (W : Finset V) :
    ∑ A : Finset V, localMass y W A = 1 := by
  have hsub : ∑ A : Finset V, localMass y W A = ∑ A ∈ W.powerset, localMass y W A := by
    rw [← Finset.sum_subset (Finset.subset_univ W.powerset)]
    intro A _ hnot
    unfold localMass
    rw [ite_eq_right (fun h ↦ hnot (Finset.mem_powerset.2 h))]
  rw [hsub]
  have h := sum_localMass_of_subset y (Finset.empty_subset W)
  simp only [Finset.empty_subset, ↓reduceIte, y.val_empty] at h
  exact h

/-- Local `PMF` on `Finset V` supported on subsets of `W` (`|W| ≤ d`). -/
noncomputable def localDistSet {d : ℕ} (y : LocalPseudoDist V d) (W : Finset V)
    (hW : W.card ≤ d) : PMF (Finset V) :=
  PMF.ofFintype (fun A ↦ ENNReal.ofReal (localMass y W A)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ ↦ localMass_nonneg y hW A),
      sum_localMass_eq_one, ENNReal.ofReal_one])

/-- Real-valued probability mass of `localDistSet`. -/
theorem localDistSet_toReal {d : ℕ} (y : LocalPseudoDist V d) {W : Finset V} (hW : W.card ≤ d)
    (A : Finset V) : (localDistSet y W hW A).toReal = localMass y W A := by
  unfold localDistSet
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (localMass_nonneg y hW A)]

/-- Upper-set probability under `localDistSet`: `Pr[R ⊆ A] = y.val R` for `R ⊆ W`. -/
theorem localDistSet_prob_subset {d : ℕ} (y : LocalPseudoDist V d) {W R : Finset V}
    (hW : W.card ≤ d) (hRW : R ⊆ W) :
    pmfExpect (localDistSet y W hW) (fun A ↦ if R ⊆ A then (1 : ℝ) else 0) = y.val R := by
  rw [pmfExpect_eq_sum]
  have h1 : (∑ A : Finset V, (localDistSet y W hW A).toReal * (if R ⊆ A then (1 : ℝ) else 0)) =
      ∑ A ∈ W.powerset, if R ⊆ A then localMass y W A else 0 := by
    have hpt : ∀ A : Finset V, (localDistSet y W hW A).toReal * (if R ⊆ A then (1 : ℝ) else 0) =
        if R ⊆ A then localMass y W A else 0 := fun A ↦ by
      rw [localDistSet_toReal]; split_ifs <;> ring
    simp_rw [hpt]
    rw [← Finset.sum_subset (Finset.subset_univ W.powerset)]
    intro A _ hnot
    by_cases hRA : R ⊆ A
    · rw [ite_eq_left hRA, localMass, ite_eq_right (fun h ↦ hnot (Finset.mem_powerset.2 h))]
    · rw [ite_eq_right hRA]
  rw [h1, sum_localMass_of_subset y hRW]

/-- Marginal consistency of `localDistSet`: restricting `W₂` to `W₁ ⊆ W₂` via `A ↦ A ∩ W₁` yields
`localDistSet y W₁`. -/
theorem localDistSet_map_inter {d : ℕ} (y : LocalPseudoDist V d) {W₁ W₂ : Finset V}
    (hsub : W₁ ⊆ W₂) (hW₂ : W₂.card ≤ d) :
    (localDistSet y W₂ hW₂).map (fun A ↦ A ∩ W₁) =
      localDistSet y W₁ ((Finset.card_le_card hsub).trans hW₂) := by
  ext A
  have hW₁ : W₁.card ≤ d := (Finset.card_le_card hsub).trans hW₂
  have hlt1 : ((localDistSet y W₂ hW₂).map (fun A ↦ A ∩ W₁)) A ≠ ⊤ := (PMF.apply_lt_top _ _).ne
  have hlt2 : (localDistSet y W₁ hW₁) A ≠ ⊤ := (PMF.apply_lt_top _ _).ne
  rw [← ENNReal.ofReal_toReal hlt1, ← ENNReal.ofReal_toReal hlt2]
  congr 1
  rw [localDistSet_toReal, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum
      (fun B _ ↦ by split_ifs <;> [exact (PMF.apply_lt_top _ _).ne; exact ENNReal.zero_ne_top])]
  trans (∑ B : Finset V, if B ∩ W₁ = A then localMass y W₂ B else 0)
  · refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases h : B ∩ W₁ = A
    · rw [ite_eq_left h.symm, ite_eq_left h, localDistSet_toReal]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]
  by_cases hAW₁ : A ⊆ W₁
  · rw [localMass, ite_eq_left hAW₁]
    have hind : ∀ B : Finset V, (if B ∩ W₁ = A then (1 : ℝ) else 0) =
        ∑ T' ∈ (W₁ \ A).powerset, (-1 : ℝ) ^ T'.card * (if A ∪ T' ⊆ B then (1 : ℝ) else 0) := by
      intro B
      have h1 : (∑ T' ∈ (W₁ \ A).powerset,
          (-1 : ℝ) ^ T'.card * (if A ∪ T' ⊆ B then (1 : ℝ) else 0)) =
          if A ⊆ B then ∑ T' ∈ (B ∩ (W₁ \ A)).powerset, (-1 : ℝ) ^ T'.card else 0 := by
        by_cases hAB : A ⊆ B
        · rw [ite_eq_left hAB]
          have hsub_pow : (B ∩ (W₁ \ A)).powerset ⊆ (W₁ \ A).powerset :=
            Finset.powerset_mono.2 Finset.inter_subset_right
          rw [← Finset.sum_subset hsub_pow]
          · refine Finset.sum_congr rfl fun T' hT' ↦ ?_
            have hT'B : T' ⊆ B := (Finset.mem_powerset.1 hT').trans Finset.inter_subset_left
            rw [ite_eq_left (Finset.union_subset hAB hT'B), mul_one]
          · intro T' hT' hnot
            have hnotB : ¬ A ∪ T' ⊆ B := fun h ↦ hnot (Finset.mem_powerset.2
              (Finset.subset_inter (Finset.subset_union_right.trans h)
                (Finset.mem_powerset.1 hT')))
            rw [ite_eq_right hnotB, mul_zero]
        · rw [ite_eq_right hAB]
          refine Finset.sum_eq_zero fun T' _ ↦ ?_
          have hnotB : ¬ A ∪ T' ⊆ B := fun h ↦ hAB (Finset.subset_union_left.trans h)
          rw [ite_eq_right hnotB, mul_zero]
      rw [h1, sum_powerset_neg_one_pow_card]
      by_cases hAB : A ⊆ B
      · rw [ite_eq_left hAB]
        have hiff : B ∩ W₁ = A ↔ B ∩ (W₁ \ A) = ∅ := by
          constructor
          · intro heq; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty,
              iff_false, not_and]
            intro hxB hxW1 hxA
            exact hxA (heq ▸ Finset.mem_inter.2 ⟨hxB, hxW1⟩)
          · intro hemp; ext x; simp only [Finset.mem_inter]
            constructor
            · rintro ⟨hxB, hxW1⟩
              by_contra hxA
              have : x ∈ B ∩ (W₁ \ A) := Finset.mem_inter.2 ⟨hxB, Finset.mem_sdiff.2 ⟨hxW1, hxA⟩⟩
              rw [hemp] at this; exact Finset.notMem_empty x this
            · intro hxA; exact ⟨hAB hxA, hAW₁ hxA⟩
        by_cases heq : B ∩ W₁ = A
        · rw [ite_eq_left heq, ite_eq_left (hiff.1 heq)]
        · rw [ite_eq_right heq, ite_eq_right (mt hiff.2 heq)]
      · have hne : B ∩ W₁ ≠ A := fun heq ↦ hAB (heq ▸ Finset.inter_subset_left)
        rw [ite_eq_right hne, ite_eq_right hAB]
    calc (∑ B : Finset V, if B ∩ W₁ = A then localMass y W₂ B else 0)
        = ∑ B : Finset V, localMass y W₂ B * (if B ∩ W₁ = A then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> ring
      _ = ∑ B : Finset V, ∑ T' ∈ (W₁ \ A).powerset,
            (-1 : ℝ) ^ T'.card * (localMass y W₂ B * (if A ∪ T' ⊆ B then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [hind B, Finset.mul_sum]
          exact Finset.sum_congr rfl fun T' _ ↦ by ring
      _ = ∑ T' ∈ (W₁ \ A).powerset, (-1 : ℝ) ^ T'.card *
            ∑ B : Finset V, localMass y W₂ B * (if A ∪ T' ⊆ B then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T' _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ T' ∈ (W₁ \ A).powerset, (-1 : ℝ) ^ T'.card * y.val (A ∪ T') := by
          refine Finset.sum_congr rfl fun T' hT' ↦ ?_
          congr 1
          have hRsub : A ∪ T' ⊆ W₂ :=
            (Finset.union_subset hAW₁
              ((Finset.mem_powerset.1 hT').trans Finset.sdiff_subset)).trans hsub
          have hprob := localDistSet_prob_subset y hW₂ hRsub
          rw [pmfExpect_eq_sum] at hprob
          simp_rw [localDistSet_toReal] at hprob
          exact hprob
  · rw [localMass, ite_eq_right hAW₁]
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    have hne : B ∩ W₁ ≠ A := fun heq ↦ hAW₁ (heq ▸ Finset.inter_subset_right)
    exact ite_eq_right hne

/-- Local joint `PMF` on `Fin m → Bool` for any `m`-tuple `f : Fin m → V` (`m ≤ d`). -/
noncomputable def localDistTuple {d m : ℕ} (y : LocalPseudoDist V d) (f : Fin m → V)
    (hm : m ≤ d) : PMF (Fin m → Bool) :=
  (localDistSet y (Finset.univ.image f)
    ((Finset.card_image_le).trans (by simpa using hm))).map
      (fun A i ↦ decide (f i ∈ A))

/-- Functoriality of `localDistTuple` under arbitrary reindexing `g : Fin m₁ → Fin m₂`. -/
theorem localDistTuple_map {d m₁ m₂ : ℕ} (y : LocalPseudoDist V d) (f : Fin m₂ → V)
    (hm₂ : m₂ ≤ d) (g : Fin m₁ → Fin m₂) (hm₁ : m₁ ≤ d) :
    (localDistTuple y f hm₂).map (fun α i ↦ α (g i)) = localDistTuple y (f ∘ g) hm₁ := by
  unfold localDistTuple
  rw [PMF.map_comp]
  have hsub : Finset.univ.image (f ∘ g) ⊆ Finset.univ.image f := by
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨i, _, rfl⟩
    exact Finset.mem_image.2 ⟨g i, Finset.mem_univ _, rfl⟩
  have hmarg := localDistSet_map_inter y hsub
    ((Finset.card_image_le).trans (by simpa using hm₂))
  have hfun : ((fun α : Fin m₂ → Bool ↦ fun i : Fin m₁ ↦ α (g i)) ∘
      (fun A : Finset V ↦ fun j : Fin m₂ ↦ decide (f j ∈ A))) =
      (fun A : Finset V ↦ fun i : Fin m₁ ↦ decide ((f ∘ g) i ∈ A)) ∘
      (fun A : Finset V ↦ A ∩ Finset.univ.image (f ∘ g)) := by
    funext A i
    simp only [Function.comp_apply, Finset.mem_inter]
    have hmem : f (g i) ∈ Finset.univ.image (f ∘ g) :=
      Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    simp [hmem]
  rw [hfun, ← PMF.map_comp, hmarg]

/-- Pointwise mass formula for `localDistTuple` by inclusion-exclusion on `false` coordinates. -/
private theorem localDistTuple_apply_toReal {d m : ℕ} (y : LocalPseudoDist V d) (f : Fin m → V)
    (hm : m ≤ d) (α : Fin m → Bool) :
    ((localDistTuple y f hm) α).toReal =
      ∑ T' ∈ (Finset.univ.filter fun i : Fin m ↦ α i = false).powerset,
        (-1 : ℝ) ^ T'.card *
          y.val (((Finset.univ.filter fun i : Fin m ↦ α i = true) ∪ T').image f) := by
  set A := Finset.univ.filter fun i : Fin m ↦ α i = true
  set B := Finset.univ.filter fun i : Fin m ↦ α i = false
  have hprob : ((localDistTuple y f hm) α).toReal =
      pmfExpect (localDistTuple y f hm) (fun β ↦ if β = α then (1 : ℝ) else 0) := by
    rw [pmfExpect_eq_sum, Finset.sum_eq_single α]
    · simp
    · intro β _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ α) hnot
  have hind : ∀ β : Fin m → Bool, (if β = α then (1 : ℝ) else 0) =
      ∑ T' ∈ B.powerset, (-1 : ℝ) ^ T'.card *
        (if ∀ i ∈ A ∪ T', β i = true then (1 : ℝ) else 0) := by
    intro β
    have h1 : (∑ T' ∈ B.powerset, (-1 : ℝ) ^ T'.card *
        (if ∀ i ∈ A ∪ T', β i = true then (1 : ℝ) else 0)) =
        if ∀ i ∈ A, β i = true then
          ∑ T' ∈ (B.filter fun i ↦ β i = true).powerset, (-1 : ℝ) ^ T'.card
        else 0 := by
      by_cases hA : ∀ i ∈ A, β i = true
      · rw [ite_eq_left hA]
        have hsub : (B.filter fun i ↦ β i = true).powerset ⊆ B.powerset :=
          Finset.powerset_mono.2 (Finset.filter_subset _ _)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun T' hT' ↦ ?_
          have hT't : ∀ i ∈ T', β i = true := fun i hi ↦
            (Finset.mem_filter.1 (Finset.mem_powerset.1 hT' hi)).2
          have hall : ∀ i ∈ A ∪ T', β i = true := by
            intro i hi; rcases Finset.mem_union.1 hi with h | h
            · exact hA i h
            · exact hT't i h
          rw [ite_eq_left hall, mul_one]
        · intro T' hT' hnot
          have hnot_all : ¬ ∀ i ∈ A ∪ T', β i = true := fun hall ↦ hnot (Finset.mem_powerset.2
            fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hT' hi,
              hall i (Finset.mem_union_right A hi)⟩)
          rw [ite_eq_right hnot_all, mul_zero]
      · rw [ite_eq_right hA]
        refine Finset.sum_eq_zero fun T' _ ↦ ?_
        have hnot_all : ¬ ∀ i ∈ A ∪ T', β i = true := fun hall ↦
          hA fun i hi ↦ hall i (Finset.mem_union_left T' hi)
        rw [ite_eq_right hnot_all, mul_zero]
    rw [h1, sum_powerset_neg_one_pow_card]
    by_cases hA : ∀ i ∈ A, β i = true
    · rw [ite_eq_left hA]
      have hiff : β = α ↔ B.filter (fun i ↦ β i = true) = ∅ := by
        constructor
        · intro heq; subst heq; rw [Finset.filter_eq_empty_iff]
          intro i hi; simp [(Finset.mem_filter.1 hi).2]
        · intro hemp; funext i
          cases hα : α i with
          | true => exact hA i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hα⟩)
          | false =>
            have hnot : β i ≠ true := fun ht ↦ by
              have : i ∈ B.filter (fun i ↦ β i = true) :=
                Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ i, hα⟩, ht⟩
              rw [hemp] at this; exact Finset.notMem_empty i this
            cases hβ : β i with
            | true => exact absurd hβ hnot
            | false => rfl
      by_cases hβα : β = α
      · rw [ite_eq_left hβα, ite_eq_left (hiff.1 hβα)]
      · rw [ite_eq_right hβα, ite_eq_right (mt hiff.2 hβα)]
    · have hne : β ≠ α := fun heq ↦ hA fun i hi ↦ heq ▸ (Finset.mem_filter.1 hi).2
      rw [ite_eq_right hne, ite_eq_right hA]
  rw [hprob]
  simp_rw [hind]
  rw [pmfExpect_finset_sum]
  refine Finset.sum_congr rfl fun T' _ ↦ ?_
  rw [pmfExpect_const_mul]
  congr 1
  unfold localDistTuple
  rw [pmfExpect_map]
  have hfn : ∀ S : Finset V, (if ∀ i ∈ A ∪ T', decide (f i ∈ S) = true then (1 : ℝ) else 0) =
      if (A ∪ T').image f ⊆ S then (1 : ℝ) else 0 := fun S ↦ by
    simp [Finset.image_subset_iff]
  simp_rw [hfn]
  exact localDistSet_prob_subset y _ (Finset.image_subset_image (Finset.subset_univ _))

/-- Marginal probability that coordinate `i` is `true` in `localDistTuple y f` equals
`y.val {f i}`. -/
theorem localDistTuple_prob_coord {d m : ℕ} (y : LocalPseudoDist V d) (f : Fin m → V)
    (hm : m ≤ d) (i : Fin m) :
    ((localDistTuple y f hm).map (fun α ↦ α i) true).toReal = y.val {f i} := by
  have h1 : ((localDistTuple y f hm).map (fun α ↦ α i) true).toReal =
      pmfExpect (localDistTuple y f hm) (fun α ↦ if α i = true then (1 : ℝ) else 0) := by
    have hmap : pmfExpect ((localDistTuple y f hm).map (fun α ↦ α i))
        (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) =
        ((localDistTuple y f hm).map (fun α ↦ α i) true).toReal := by
      rw [pmfExpect_eq_sum]; simp
    rw [← hmap, pmfExpect_map]
  rw [h1, localDistTuple, pmfExpect_map]
  have hfn : ∀ A : Finset V, (if decide (f i ∈ A) = true then (1 : ℝ) else 0) =
      if ({f i} : Finset V) ⊆ A then (1 : ℝ) else 0 := fun A ↦ by
    simp [Finset.singleton_subset_iff]
  simp_rw [hfn]
  exact localDistSet_prob_subset y _ (Finset.singleton_subset_iff.2
    (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))

/-- Joint probability that coordinates `i, j` are both `true` in `localDistTuple y f` equals
`y.val {f i, f j}`. -/
theorem localDistTuple_prob_pair {d m : ℕ} (y : LocalPseudoDist V d) (f : Fin m → V)
    (hm : m ≤ d) (i j : Fin m) :
    ((localDistTuple y f hm).map (fun α ↦ (α i, α j)) (true, true)).toReal = y.val {f i, f j} := by
  have h1 : ((localDistTuple y f hm).map (fun α ↦ (α i, α j)) (true, true)).toReal =
      pmfExpect (localDistTuple y f hm)
        (fun α ↦ if α i = true ∧ α j = true then (1 : ℝ) else 0) := by
    have hmap : pmfExpect ((localDistTuple y f hm).map (fun α ↦ (α i, α j)))
        (fun p : Bool × Bool ↦ if p = (true, true) then (1 : ℝ) else 0) =
        ((localDistTuple y f hm).map (fun α ↦ (α i, α j)) (true, true)).toReal := by
      rw [pmfExpect_eq_sum, Finset.sum_eq_single (true, true)]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [← hmap, pmfExpect_map]
    congr 1; funext a; simp [Prod.mk.injEq]
  rw [h1, localDistTuple, pmfExpect_map]
  have hfn : ∀ A : Finset V,
      (if decide (f i ∈ A) = true ∧ decide (f j ∈ A) = true then (1 : ℝ) else 0) =
      if ({f i, f j} : Finset V) ⊆ A then (1 : ℝ) else 0 := fun A ↦ by
    simp [Finset.insert_subset_iff]
  simp_rw [hfn]
  refine localDistSet_prob_subset y _ ?_
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩

end LocalDist

/-! ### Atom constancy for `LocalPseudoDist` -/

/-- A degree-`d` local pseudodistribution `y` is atom-constant with respect to `Φp` if replacing any
member `a ∈ S` (`|S| ≤ d`) by another vertex `b` in the same atom `Φp.clusterOf a` preserves
`y.val S`. -/
@[expose] def LocalPseudoDist.AtomConstant {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {d : ℕ} (y : LocalPseudoDist V d) (Φp : ChromaticClustering V L) : Prop :=
  ∀ S : Finset V, S.card ≤ d → ∀ a ∈ S, ∀ b : V, Φp.clusterOf a = Φp.clusterOf b →
    y.val S = y.val (insert b (S.erase a))

/-- Canonical representative of the atom `Φp.clusterOf v`. -/
private noncomputable def atomRep {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (Φp : ChromaticClustering V L) (v : V) : V :=
  (Φp.nonempty_of_mem_clusters ((Φp.mem_clusters_iff _).2 ⟨v, rfl⟩)).choose

private theorem atomRep_clusterOf {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (Φp : ChromaticClustering V L) (v : V) :
    Φp.clusterOf (atomRep Φp v) = Φp.clusterOf v :=
  Φp.clusterOf_eq_of_mem
    (Φp.nonempty_of_mem_clusters ((Φp.mem_clusters_iff _).2 ⟨v, rfl⟩)).choose_spec

private theorem atomRep_congr {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (Φp : ChromaticClustering V L) {a b : V} (h : Φp.clusterOf a = Φp.clusterOf b) :
    atomRep Φp a = atomRep Φp b := by
  unfold atomRep
  simp only [h]

private theorem atomRep_idem {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (Φp : ChromaticClustering V L) (v : V) :
    atomRep Φp (atomRep Φp v) = atomRep Φp v :=
  atomRep_congr Φp (atomRep_clusterOf Φp v)

/-- Under `AtomConstant`, `y.val S = y.val (S.image (atomRep Φp))` for all `|S| ≤ d`. -/
private theorem atomConstant_val_eq_image_rep {V L : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq L] {d : ℕ} {y : LocalPseudoDist V d}
    {Φp : ChromaticClustering V L} (hy : y.AtomConstant Φp) {S : Finset V} (hS : S.card ≤ d) :
    y.val S = y.val (S.image (atomRep Φp)) := by
  induction hn : (S.filter fun x ↦ x ≠ atomRep Φp x).card using Nat.strong_induction_on
    generalizing S with
  | ind n ih =>
    by_cases hne : (S.filter fun x ↦ x ≠ atomRep Φp x).Nonempty
    · rcases hne with ⟨a, ha⟩
      rcases Finset.mem_filter.1 ha with ⟨haS, ha_ne⟩
      set S' := insert (atomRep Φp a) (S.erase a)
      have hcard : S'.card ≤ d := by
        have h1 : S'.card ≤ (S.erase a).card + 1 := Finset.card_insert_le _ _
        have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one haS
        omega
      have hval_step : y.val S = y.val S' :=
        hy S hS a haS (atomRep Φp a) (atomRep_clusterOf Φp a).symm
      have himg : S'.image (atomRep Φp) = S.image (atomRep Φp) := by
        ext x
        simp only [Finset.mem_image, S', Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨z, rfl | ⟨_, hzS⟩, rfl⟩
          · exact ⟨a, haS, (atomRep_idem Φp a).symm⟩
          · exact ⟨z, hzS, rfl⟩
        · rintro ⟨z, hzS, rfl⟩
          by_cases hza : z = a
          · subst hza; exact ⟨atomRep Φp z, Or.inl rfl, atomRep_idem Φp z⟩
          · exact ⟨z, Or.inr ⟨hza, hzS⟩, rfl⟩
      have hlt : (S'.filter fun x ↦ x ≠ atomRep Φp x).card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
        · intro x hx
          rcases Finset.mem_filter.1 hx with ⟨hxS', hxne⟩
          rcases Finset.mem_insert.1 hxS' with rfl | hx_er
          · exact absurd (atomRep_idem Φp a).symm hxne
          · exact Finset.mem_filter.2 ⟨(Finset.mem_erase.1 hx_er).2, hxne⟩
        · intro heq
          have ha_in : a ∈ S'.filter fun x ↦ x ≠ atomRep Φp x := heq ▸ ha
          rcases Finset.mem_insert.1 (Finset.mem_filter.1 ha_in).1 with h1 | h2
          · exact ha_ne h1
          · exact (Finset.mem_erase.1 h2).1 rfl
      rw [hval_step, ih _ hlt hcard rfl, himg]
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have himg : S.image (atomRep Φp) = S := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨z, hzS, rfl⟩
          have hz : z = atomRep Φp z := by by_contra h; exact hne hzS h
          exact hz ▸ hzS
        · intro hxS
          have hx : x = atomRep Φp x := by by_contra h; exact hne hxS h
          exact ⟨x, hxS, hx.symm⟩
      rw [himg]

/-- Under `AtomConstant`, replacing coordinates of `f : Fin m → V` within the same atoms preserves
`localDistTuple y f hm`. -/
theorem localDistTuple_congr_atom {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {d m : ℕ} {y : LocalPseudoDist V d} {Φp : ChromaticClustering V L} (hy : y.AtomConstant Φp)
    {f g : Fin m → V} (hm : m ≤ d) (hfg : ∀ i : Fin m, Φp.clusterOf (f i) = Φp.clusterOf (g i)) :
    localDistTuple y f hm = localDistTuple y g hm := by
  ext α
  have hlt1 : (localDistTuple y f hm) α ≠ ⊤ := (PMF.apply_lt_top _ _).ne
  have hlt2 : (localDistTuple y g hm) α ≠ ⊤ := (PMF.apply_lt_top _ _).ne
  rw [← ENNReal.ofReal_toReal hlt1, ← ENNReal.ofReal_toReal hlt2]
  congr 1
  rw [localDistTuple_apply_toReal, localDistTuple_apply_toReal]
  refine Finset.sum_congr rfl fun T' _ ↦ ?_
  congr 1
  set I := (Finset.univ.filter fun i : Fin m ↦ α i = true) ∪ T'
  have hIcard : I.card ≤ d :=
    (Finset.card_le_univ I).trans (by simpa using hm)
  rw [atomConstant_val_eq_image_rep hy (Finset.card_image_le.trans hIcard),
    atomConstant_val_eq_image_rep hy (Finset.card_image_le.trans hIcard)]
  congr 1
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun i _ ↦ atomRep_congr Φp (hfg i)

end Papers.arxiv_2507_15417
