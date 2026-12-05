module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Skottova, Raphael Steiner, "Critical
   edge sets in vertex-critical graphs", arXiv:2508.08703, https://arxiv.org/abs/2508.08703.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2508_08703.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Local Periodicity of `(k - 1)`-Colorings on Unaffected Intervals

This module formalizes the basic graph-coloring definitions, figure `H`, Claim
`local-periodicity-claim`, expected coloring `φ_e`, Remark `local-periodicity-rem`, and the
general equivalence-class adjacency lemma (`distance-edge-subclaim`, extended to all `k ≥ 5`)
from Section 4 and Appendix B of Skottova and Steiner (*Critical edge sets in vertex-critical
graphs*, `arXiv:2508.08703`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_08703.IsUnaffected`, `Papers.arxiv_2508_08703.IsConsecutiveVerts`,
  `Papers.arxiv_2508_08703.IsPeriodicColoring`: unaffected vertices, consecutive vertex sets,
  and `n`-periodic colorings in `ZMod N`, together with canonical shift/reversal alignment
  lemmas (`IsConsecutiveVerts.exists_shift_neg_eq_Icc`,
  `IsConsecutiveVerts.shift_neg_subinterval`).
- `Papers.arxiv_2508_08703.graphH`, `Papers.arxiv_2508_08703.graphH_adj_iff`,
  `Papers.arxiv_2508_08703.graphH_indep_card_le_two`: the 10-vertex gadget `C_5 ⊠ K_2` and its
  independence number bound `α(H) ≤ 2`.
- `Papers.arxiv_2508_08703.localPeriodicity_count`,
  `Papers.arxiv_2508_08703.localPeriodicity_eq_add_periodLen`,
  `Papers.arxiv_2508_08703.localPeriodicity_periodic`: Claim `local-periodicity-claim`.
- `Papers.arxiv_2508_08703.expectedColor`,
  `Papers.arxiv_2508_08703.expectedColor_periodic_int`,
  `Papers.arxiv_2508_08703.expectedColor_eq_of_mem_Icc`,
  `Papers.arxiv_2508_08703.expectedColor_count_Ico`,
  `Papers.arxiv_2508_08703.expectedColor_ne_of_dist`: expected coloring `φ_e`, Remark
  `local-periodicity-rem`, and the equivalence-class adjacency lemma (`distance-edge-subclaim`).
- `Papers.arxiv_2508_08703.localPeriodicity_joint_witness`: non-degenerate joint witness for
  `IsConsecutiveVerts`, `IsUnaffected`, and `IsPeriodicColoring`.

## Source correspondence

Corresponds to `main.tex` lines 385–390, 471–580, and 1078–1089.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph Finset

/-! ### 1. Unaffected Vertices, Consecutive Sets, and Periodic Colorings -/

section Definitions

/-- A vertex `v` is **unaffected** between `G` and `G'` if it has the same neighbors in both
graphs. -/
def IsUnaffected {V : Type*} (G G' : SimpleGraph V) (v : V) : Prop :=
  ∀ w, G.Adj v w ↔ G'.Adj v w

/-- Definitional expansion of `IsUnaffected`. -/
lemma isUnaffected_def {V : Type*} (G G' : SimpleGraph V) (v : V) :
    IsUnaffected G G' v = (∀ w, G.Adj v w ↔ G'.Adj v w) :=
  rfl

/-- Logical characterization of `IsUnaffected`. -/
@[grind =]
theorem isUnaffected_iff {V : Type*} {G G' : SimpleGraph V} {v : V} :
    IsUnaffected G G' v ↔ ∀ w, G.Adj v w ↔ G'.Adj v w :=
  Iff.rfl

/-- Adjacency characterization at an unaffected vertex `v`. -/
theorem IsUnaffected.adj_iff {V : Type*} {G G' : SimpleGraph V} {v : V}
    (h : IsUnaffected G G' v) (w : V) : G.Adj v w ↔ G'.Adj v w :=
  h w

/-- Neighborhood equality at an unaffected vertex `v`. -/
theorem IsUnaffected.neighborSet_eq {V : Type*} {G G' : SimpleGraph V} {v : V}
    (h : IsUnaffected G G' v) : G.neighborSet v = G'.neighborSet v := by
  ext w
  exact h w

/-- A set `S ⊆ ZMod N` of `l` vertices is **consecutive** if its elements can be ordered as
`idx 0, ..., idx (l - 1)` with `ZMod.cyclicDist (idx j) (idx (j + 1)) = 1` for all `j`. -/
def IsConsecutiveVerts (N : ℕ) (S : Set (ZMod N)) (l : ℕ) : Prop :=
  ∃ idx : Fin l → ZMod N, Function.Injective idx ∧ S = Set.range idx ∧
    ∀ j : ℕ, (hj : j + 1 < l) →
      ZMod.cyclicDist (idx ⟨j, by omega⟩) (idx ⟨j + 1, hj⟩) = 1

/-- Definitional expansion of `IsConsecutiveVerts`. -/
lemma isConsecutiveVerts_def (N : ℕ) (S : Set (ZMod N)) (l : ℕ) :
    IsConsecutiveVerts N S l =
      (∃ idx : Fin l → ZMod N, Function.Injective idx ∧ S = Set.range idx ∧
        ∀ j : ℕ, (hj : j + 1 < l) →
          ZMod.cyclicDist (idx ⟨j, by omega⟩) (idx ⟨j + 1, hj⟩) = 1) :=
  rfl

/-- Logical characterization of `IsConsecutiveVerts`. -/
@[grind =]
theorem isConsecutiveVerts_iff {N : ℕ} {S : Set (ZMod N)} {l : ℕ} :
    IsConsecutiveVerts N S l ↔
      ∃ idx : Fin l → ZMod N, Function.Injective idx ∧ S = Set.range idx ∧
        ∀ j : ℕ, (hj : j + 1 < l) →
          ZMod.cyclicDist (idx ⟨j, by omega⟩) (idx ⟨j + 1, hj⟩) = 1 :=
  Iff.rfl

/-- Shifts and reversals `x ↦ ±x + c` preserve `ZMod.cyclicDist` on `ZMod N`. -/
theorem cyclicDist_shift_neg {N : ℕ} (c : ZMod N) (rev : Bool) (x y : ZMod N) :
    ZMod.cyclicDist (if rev then -x + c else x + c)
      (if rev then -y + c else y + c) = ZMod.cyclicDist x y := by
  cases rev <;> simp [ZMod.cyclicDist_add_right, ZMod.cyclicDist_neg_neg]

/-- Shifts and reversals preserve `IsConsecutiveVerts`. -/
theorem IsConsecutiveVerts.image_shift_neg {N l : ℕ} {S : Set (ZMod N)}
    (hS : IsConsecutiveVerts N S l) (c : ZMod N) (rev : Bool) :
    IsConsecutiveVerts N ((fun x ↦ if rev then -x + c else x + c) '' S) l := by
  let f : ZMod N → ZMod N := fun x ↦ if rev then -x + c else x + c
  have hfinj : Function.Injective f := by
    intro x y hxy
    cases rev
    · exact add_right_cancel hxy
    · exact neg_inj.mp (add_right_cancel hxy)
  obtain ⟨idx, hinj, rfl, hstep⟩ := hS
  refine ⟨f ∘ idx, hfinj.comp hinj, (Set.range_comp f idx).symm, fun j hj ↦ ?_⟩
  simp only [Function.comp_apply, f]
  rw [cyclicDist_shift_neg]
  exact hstep j hj

private lemma zmod_consecutive_progression {N l : ℕ} (hN : 3 ≤ N) (hl1 : 1 ≤ l)
    {idx : Fin l → ZMod N} (hinj : Function.Injective idx)
    (hstep : ∀ j : ℕ, (hj : j + 1 < l) →
      ZMod.cyclicDist (idx ⟨j, by omega⟩) (idx ⟨j + 1, hj⟩) = 1) :
    ∃ s : ZMod N, (s = 1 ∨ s = -1) ∧
      ∀ j : ℕ, (hj : j < l) → idx ⟨j, hj⟩ = idx ⟨0, hl1⟩ + (j : ZMod N) * s := by
  have : NeZero N := ⟨by omega⟩
  have h12 : 1 ≤ N / 2 := by omega
  have hstep_pm : ∀ j : ℕ, (hj : j + 1 < l) →
      idx ⟨j + 1, hj⟩ - idx ⟨j, by omega⟩ = 1 ∨
        idx ⟨j + 1, hj⟩ - idx ⟨j, by omega⟩ = -1 := by
    intro j hj
    have hc := (cyclicDist_eq_iff_sub (N := N) h12).mp (hstep j hj)
    rw [Nat.cast_one] at hc
    rcases hc with h | h
    · right; rw [← neg_sub, h]
    · left; exact h
  by_cases hl2 : 2 ≤ l
  · set s : ZMod N := idx ⟨1, hl2⟩ - idx ⟨0, hl1⟩
    have hs : s = 1 ∨ s = -1 := hstep_pm 0 hl2
    have hdiff_const : ∀ j : ℕ, (hj : j + 1 < l) →
        idx ⟨j + 1, hj⟩ - idx ⟨j, by omega⟩ = s := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hprev := ih (by omega)
        have hstepj := hstep_pm (j + 1) hj
        have hneq_neg : idx ⟨j + 2, hj⟩ - idx ⟨j + 1, by omega⟩ ≠ -s := by
          intro hneg
          have heq : idx ⟨j + 2, hj⟩ = idx ⟨j, by omega⟩ := by
            have := congrArg (· + idx ⟨j + 1, by omega⟩) hneg
            rw [sub_add_cancel] at this
            rw [this, ← hprev]; ring
          have : j + 2 = j := congrArg Fin.val (hinj heq)
          omega
        rcases hs with hs1 | hs1 <;> rcases hstepj with h | h
        · rw [hs1, h]
        · rw [hs1] at hneq_neg; exact absurd h hneq_neg
        · rw [hs1, neg_neg] at hneq_neg; exact absurd h hneq_neg
        · rw [hs1, h]
    refine ⟨s, hs, fun j hj ↦ ?_⟩
    induction j with
    | zero => simp
    | succ j ih =>
      have hprev := ih (by omega)
      have hd := hdiff_const j hj
      calc idx ⟨j + 1, hj⟩ = idx ⟨j, by omega⟩ + s := by rw [← hd]; ring
        _ = idx ⟨0, hl1⟩ + (j : ZMod N) * s + s := by rw [hprev]
        _ = idx ⟨0, hl1⟩ + ((j + 1 : ℕ) : ZMod N) * s := by push_cast; ring
  · refine ⟨1, Or.inl rfl, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    simp

/-- Every consecutive vertex set of size `l ≥ 1` (`3 ≤ N`) can be mapped onto `[1, l]` by a
cyclic shift, possibly preceded by a reversal. -/
theorem IsConsecutiveVerts.exists_shift_neg_eq_Icc {N l : ℕ} (hN : 3 ≤ N) (hl1 : 1 ≤ l)
    {S : Set (ZMod N)} (hS : IsConsecutiveVerts N S l) :
    ∃ (c : ZMod N) (rev : Bool),
      (fun x ↦ if rev then -x + c else x + c) '' S =
        {y : ZMod N | ∃ j : ℤ, (1 ≤ j ∧ j ≤ (l : ℤ)) ∧ (j : ZMod N) = y} := by
  obtain ⟨idx, hinj, rfl, hstep⟩ := hS
  obtain ⟨s, hs, hprog⟩ := zmod_consecutive_progression hN hl1 hinj hstep
  have hrange : ∀ (c : ZMod N) (rev : Bool),
      (fun x ↦ if rev then -x + c else x + c) '' Set.range idx =
        Set.range (fun i : Fin l ↦ if rev then -(idx i) + c else idx i + c) := by
    intro c rev; ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  have hIcc : Set.range (fun i : Fin l ↦ (((i.val + 1 : ℕ) : ℤ) : ZMod N)) =
      {y : ZMod N | ∃ j : ℤ, (1 ≤ j ∧ j ≤ (l : ℤ)) ∧ (j : ZMod N) = y} := by
    ext y
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨(i.val : ℤ) + 1, ⟨by omega, by omega⟩, by simpa using hi⟩
    · rintro ⟨j, ⟨hj1, hjl⟩, hj⟩
      refine ⟨⟨(j - 1).toNat, by omega⟩, ?_⟩
      rw [← hj]
      dsimp only
      rw [show (((j - 1).toNat + 1 : ℕ) : ℤ) = j by omega]
  rcases hs with rfl | rfl
  · refine ⟨1 - idx ⟨0, hl1⟩, false, ?_⟩
    rw [hrange, ← hIcc]; congr 1; ext i
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hprog i.val i.isLt]; push_cast; ring
  · refine ⟨1 + idx ⟨0, hl1⟩, true, ?_⟩
    rw [hrange, ← hIcc]; congr 1; ext i
    simp only [↓reduceIte]
    rw [hprog i.val i.isLt]; push_cast; ring

/-- If `S ⊆ S'` is a consecutive set of size `l ≥ 1` and a shift/reversal maps `S'` onto
`[1, l']` with `l' < N / 2`, then it maps `S` onto a contiguous subinterval
`[a, a + l - 1] ⊆ [1, l']`. -/
theorem IsConsecutiveVerts.shift_neg_subinterval {N l l' : ℕ} (hN : 3 ≤ N) (hl1 : 1 ≤ l)
    (hl'N : l' < N / 2) {S S' : Set (ZMod N)} (hS : IsConsecutiveVerts N S l) (hsub : S ⊆ S')
    {c : ZMod N} {rev : Bool}
    (hf : (fun x ↦ if rev then -x + c else x + c) '' S' =
      {y : ZMod N | ∃ j : ℤ, (1 ≤ j ∧ j ≤ (l' : ℤ)) ∧ (j : ZMod N) = y}) :
    ∃ a : ℤ, 1 ≤ a ∧ a + (l : ℤ) - 1 ≤ (l' : ℤ) ∧
      (fun x ↦ if rev then -x + c else x + c) '' S =
        {y : ZMod N | ∃ j : ℤ, (a ≤ j ∧ j ≤ a + (l : ℤ) - 1) ∧ (j : ZMod N) = y} := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hSimg : IsConsecutiveVerts N ((fun x ↦ if rev then -x + c else x + c) '' S) l :=
    hS.image_shift_neg c rev
  have hsubImg : (fun x ↦ if rev then -x + c else x + c) '' S ⊆
      {y : ZMod N | ∃ j : ℤ, (1 ≤ j ∧ j ≤ (l' : ℤ)) ∧ (j : ZMod N) = y} := by
    rw [← hf]; exact Set.image_mono hsub
  obtain ⟨idx, hinj, hrange, hstep⟩ := hSimg
  have hex : ∀ i : Fin l, ∃ a : ℤ, 1 ≤ a ∧ a ≤ (l' : ℤ) ∧ (a : ZMod N) = idx i := fun i ↦ by
    have hi : idx i ∈ {y : ZMod N | ∃ j : ℤ, (1 ≤ j ∧ j ≤ (l' : ℤ)) ∧ (j : ZMod N) = y} :=
      hsubImg (hrange ▸ Set.mem_range_self i)
    simpa only [Set.mem_ofPred_eq, and_assoc] using hi
  let a : Fin l → ℤ := fun i ↦ Classical.choose (hex i)
  have ha_lo : ∀ i : Fin l, 1 ≤ a i := fun i ↦ (Classical.choose_spec (hex i)).1
  have ha_hi : ∀ i : Fin l, a i ≤ (l' : ℤ) := fun i ↦ (Classical.choose_spec (hex i)).2.1
  have ha_cast : ∀ i : Fin l, (a i : ZMod N) = idx i :=
    fun i ↦ (Classical.choose_spec (hex i)).2.2
  have ha_inj : Function.Injective a := fun i₁ i₂ hEq ↦
    hinj (by rw [← ha_cast i₁, ← ha_cast i₂, hEq])
  have ha_step : ∀ j : ℕ, (hj : j + 1 < l) →
      (a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩).natAbs = 1 := by
    intro j hj
    have hdiff_le : (a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩).natAbs ≤ N / 2 := by
      have := ha_lo ⟨j + 1, hj⟩; have := ha_hi ⟨j + 1, hj⟩
      have := ha_lo ⟨j, by omega⟩; have := ha_hi ⟨j, by omega⟩
      omega
    have hcd := cyclicDist_int_eq (N := N) hdiff_le
    rw [ha_cast, ha_cast] at hcd
    rw [← hcd, ZMod.cyclicDist_comm]
    exact hstep j hj
  have ha_prog : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ j : ℕ, (hj : j < l) → a ⟨j, hj⟩ = a ⟨0, hl1⟩ + (j : ℤ) * s := by
    by_cases hl2 : 2 ≤ l
    · set s : ℤ := a ⟨1, hl2⟩ - a ⟨0, hl1⟩
      have hs : s = 1 ∨ s = -1 := by
        have := ha_step 0 hl2; simp only [Nat.zero_add] at this; omega
      have hdiff_const : ∀ j : ℕ, (hj : j + 1 < l) → a ⟨j + 1, hj⟩ - a ⟨j, by omega⟩ = s := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
          have hprev := ih (by omega)
          have hstepj := ha_step (j + 1) hj
          have hneq : a ⟨j + 1 + 1, hj⟩ ≠ a ⟨j, by omega⟩ := fun heq ↦ by
            have : j + 1 + 1 = j := congrArg Fin.val (ha_inj heq); omega
          omega
      refine ⟨s, hs, fun j hj ↦ ?_⟩
      induction j with
      | zero => simp
      | succ j ih =>
        have hprev := ih (by omega); have hd := hdiff_const j hj; push_cast; linarith
    · refine ⟨1, Or.inl rfl, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      simp
  obtain ⟨s, hs, hprog⟩ := ha_prog
  rcases hs with rfl | rfl
  · refine ⟨a ⟨0, hl1⟩, ha_lo ⟨0, hl1⟩, ?_, ?_⟩
    · have := ha_hi ⟨l - 1, by omega⟩; rw [hprog (l - 1) (by omega)] at this; omega
    · rw [hrange]; ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨a i, ⟨by rw [hprog i.val i.isLt]; omega, by rw [hprog i.val i.isLt]; omega⟩,
          ha_cast i⟩
      · rintro ⟨x, ⟨hxlo, hxhi⟩, hx⟩
        refine ⟨⟨(x - a ⟨0, hl1⟩).toNat, by omega⟩, ?_⟩
        rw [← hx, ← ha_cast, hprog _ _]; congr 1; omega
  · refine ⟨a ⟨0, hl1⟩ - ((l : ℤ) - 1), ?_, ?_, ?_⟩
    · have := ha_lo ⟨l - 1, by omega⟩; rw [hprog (l - 1) (by omega)] at this; omega
    · have := ha_hi ⟨0, hl1⟩; omega
    · rw [hrange]; ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨a i, ⟨by rw [hprog i.val i.isLt]; omega, by rw [hprog i.val i.isLt]; omega⟩,
          ha_cast i⟩
      · rintro ⟨x, ⟨hxlo, hxhi⟩, hx⟩
        refine ⟨⟨(a ⟨0, hl1⟩ - x).toNat, by omega⟩, ?_⟩
        rw [← hx, ← ha_cast, hprog _ _]; congr 1; omega

/-- A coloring `φ : ZMod N → Fin C` is **`n`-periodic** on `S` if any two vertices in `S` at
cyclic distance `n` receive the same color. -/
def IsPeriodicColoring {N C : ℕ} (n : ℕ) (S : Set (ZMod N)) (φ : ZMod N → Fin C) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ZMod.cyclicDist x y = n → φ x = φ y

/-- Definitional expansion of `IsPeriodicColoring`. -/
lemma isPeriodicColoring_def {N C : ℕ} (n : ℕ) (S : Set (ZMod N)) (φ : ZMod N → Fin C) :
    IsPeriodicColoring n S φ =
      (∀ x ∈ S, ∀ y ∈ S, ZMod.cyclicDist x y = n → φ x = φ y) :=
  rfl

/-- Logical characterization of `IsPeriodicColoring`. -/
@[grind =]
theorem isPeriodicColoring_iff {N C : ℕ} {n : ℕ} {S : Set (ZMod N)} {φ : ZMod N → Fin C} :
    IsPeriodicColoring n S φ ↔
      ∀ x ∈ S, ∀ y ∈ S, ZMod.cyclicDist x y = n → φ x = φ y :=
  Iff.rfl

/-- Restriction of a periodic coloring to a subset remains periodic. -/
theorem IsPeriodicColoring.mono {N C : ℕ} {n : ℕ} {S₁ S₂ : Set (ZMod N)} {φ : ZMod N → Fin C}
    (h : IsPeriodicColoring n S₂ φ) (hsub : S₁ ⊆ S₂) : IsPeriodicColoring n S₁ φ :=
  fun x hx y hy hd ↦ h x (hsub hx) y (hsub hy) hd

/-- Pulling back a periodic coloring along a shift/reversal preserves periodicity. -/
theorem IsPeriodicColoring.comp_shift_neg {N C : ℕ} {n : ℕ} {S : Set (ZMod N)}
    {φ : ZMod N → Fin C} (c : ZMod N) (rev : Bool)
    (h : IsPeriodicColoring n ((fun x ↦ if rev then -x + c else x + c) '' S) φ) :
    IsPeriodicColoring n S (fun x ↦ φ (if rev then -x + c else x + c)) := by
  intro x hx y hy hd
  apply h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  simpa [cyclicDist_shift_neg] using hd

end Definitions

/-! ### 2. Figure `fig:H` (`graphH`) and Independence Number Bound -/

section GraphH

/-- The 10-vertex gadget graph `H := C_5 ⊠ K_2`. -/
abbrev graphH : SimpleGraph (Fin 5 × Fin 2) :=
  cycleGraph 5 ⊠ (⊤ : SimpleGraph (Fin 2))

/-- Adjacency characterization for `graphH`. -/
theorem graphH_adj_iff (x y : Fin 5 × Fin 2) :
    graphH.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ (cycleGraph 5).Adj x.1 y.1) := by
  rw [strongProd_adj]
  have h2 : x.2 = y.2 ∨ (⊤ : SimpleGraph (Fin 2)).Adj x.2 y.2 := by
    rw [top_adj]
    exact eq_or_ne x.2 y.2
  tauto

/-- Every independent set of `graphH` has cardinality at most `2` (`α(H) ≤ 2`). -/
theorem graphH_indep_card_le_two (I : Finset (Fin 5 × Fin 2))
    (hI : graphH.IsIndepSet (I : Set (Fin 5 × Fin 2))) : I.card ≤ 2 := by
  by_cases hne : I = ∅
  · simp [hne]
  · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hinj : Set.InjOn Prod.fst (I : Set (Fin 5 × Fin 2)) := by
      intro x hx y hy hxy
      by_contra hne_xy
      exact hI hx hy hne_xy ((graphH_adj_iff x y).mpr ⟨hne_xy, Or.inl hxy⟩)
    rw [← Finset.card_image_of_injOn hinj]
    have hcycle_nonadj : ∀ u v : Fin 5, u ≠ v → ¬ (cycleGraph 5).Adj u v →
        v = u + 2 ∨ v = u + 3 := by decide
    have hcycle_23 : ∀ u : Fin 5, (cycleGraph 5).Adj (u + 2) (u + 3) := by decide
    have h2_ne_3 : ∀ u : Fin 5, u + 2 ≠ u + 3 := by decide
    have hmem : ∀ a ∈ I.image Prod.fst, a = x₀.1 ∨ a = x₀.1 + 2 ∨ a = x₀.1 + 3 := by
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      by_cases hx1 : x.1 = x₀.1
      · exact Or.inl hx1
      · right
        have hne_x : x₀ ≠ x := fun h ↦ hx1 (congrArg Prod.fst h).symm
        have hnotadj : ¬ (cycleGraph 5).Adj x₀.1 x.1 := fun hadj ↦
          hI hx₀ hx hne_x ((graphH_adj_iff x₀ x).mpr ⟨hne_x, Or.inr hadj⟩)
        exact hcycle_nonadj x₀.1 x.1 (Ne.symm hx1) hnotadj
    by_cases h2 : x₀.1 + 2 ∈ I.image Prod.fst
    · have h3 : x₀.1 + 3 ∉ I.image Prod.fst := by
        intro h3
        rw [Finset.mem_image] at h2 h3
        obtain ⟨x, hx, hx2⟩ := h2; obtain ⟨y, hy, hy3⟩ := h3
        have hxy_ne : x ≠ y := fun h ↦ h2_ne_3 x₀.1 (by rw [← hx2, ← hy3, h])
        exact hI hx hy hxy_ne ((graphH_adj_iff x y).mpr
          ⟨hxy_ne, Or.inr (hx2.symm ▸ hy3.symm ▸ hcycle_23 x₀.1)⟩)
      have hsub : I.image Prod.fst ⊆ {x₀.1, x₀.1 + 2} := fun a ha ↦ by
        rcases hmem a ha with rfl | rfl | rfl <;> [simp; simp; exact absurd ha h3]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : I.image Prod.fst ⊆ {x₀.1, x₀.1 + 3} := fun a ha ↦ by
        rcases hmem a ha with rfl | rfl | rfl <;> [simp; exact absurd ha h2; simp]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two

end GraphH

/-! ### 3. Claim `local-periodicity-claim` -/

section LocalPeriodicityClaim

private lemma three_mul_periodLen_le_half_orderN {k m q : ℕ} (hq : 6 ≤ q) (hq_even : Even q) :
    3 * periodLen k m ≤ orderN k m q / 2 := by
  obtain ⟨t, rfl⟩ := hq_even
  have ht : 3 ≤ t := by omega
  have hN_half : orderN k m (t + t) / 2 = t * periodLen k m := by
    rw [orderN_def, show t + t = 2 * t by ring, Nat.mul_assoc,
      show 2 * (t * periodLen k m) + 1 = 1 + 2 * (t * periodLen k m) by ring,
      Nat.add_mul_div_left _ _ (by decide)]
    simp
  rw [hN_half]
  exact Nat.mul_le_mul_right _ ht

private lemma adj_of_nat_mem_distSet {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {x y : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 3 * periodLen k m)
    (hd : ((x : ℤ) - (y : ℤ)).natAbs ∈ distSet k m q) :
    φ (x : ZMod (orderN k m q)) ≠ φ (y : ZMod (orderN k m q)) := by
  have hadjG : (critCirculant k m q).Adj (x : ZMod (orderN k m q)) (y : ZMod (orderN k m q)) := by
    simpa using critCirculant_adj_of_int (by omega) hm (by omega) hq_even hd
  have hadjG' : G'.Adj (x : ZMod (orderN k m q)) (y : ZMod (orderN k m q)) :=
    (hunaffected x hx1 hx2).adj_iff _ |>.mp hadjG
  exact φ.valid hadjG'

private lemma card_filter_eq_of_forall_le {k m q : ℕ}
    (φ : ZMod (orderN k m q) → Fin (k - 1)) {i : ℕ}
    (hle : ∀ c : Fin (k - 1),
      ((Finset.Ico i (i + periodLen k m)).filter
        (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)).card ≤ periodLen k m / (k - 1)) :
    ∀ c : Fin (k - 1),
      ((Finset.Ico i (i + periodLen k m)).filter
        (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)).card = periodLen k m / (k - 1) := by
  have hsum : ∑ c : Fin (k - 1),
      ((Finset.Ico i (i + periodLen k m)).filter
        (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)).card =
      ∑ c : Fin (k - 1), (fun _ ↦ periodLen k m / (k - 1)) c := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (Finset.Ico i (i + periodLen k m))
      Finset.univ (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)))]
    simp only [Finset.mem_univ, Finset.filter_true, Nat.card_Ico, Nat.add_sub_cancel_left,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_div_cancel' (sub_one_dvd_periodLen k m)).symm
  have hiff := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun c : Fin (k - 1) ↦ ((Finset.Ico i (i + periodLen k m)).filter
      (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)).card)
    (g := fun _ : Fin (k - 1) ↦ periodLen k m / (k - 1)) (fun c _ ↦ hle c)
  intro c
  exact hiff.mp hsum c (Finset.mem_univ c)

private lemma odd_pair_mem_distSet {k m q t a₁ a₂ b₁ b₂ : ℕ} (hodd : Odd k) (hm : 1 ≤ m)
    (hq : 6 ≤ q) (ht : k = 2 * t + 1) (ha12 : a₁ ≤ a₂) (ha2 : a₂ < t)
    (hb1 : b₁ < 2) (hb2 : b₂ < 2) (hne : a₁ = a₂ → b₁ ≠ b₂) :
    ((2 * (m : ℤ) * a₂ + b₂) - (2 * (m : ℤ) * a₁ + b₁)).natAbs ∈ distSet k m q := by
  rcases eq_or_lt_of_le ha12 with rfl | halt
  · have hne_b := hne rfl
    have hd1 : ((2 * (m : ℤ) * a₁ + b₂) - (2 * (m : ℤ) * a₁ + b₁)).natAbs = 1 := by omega
    rw [hd1]
    exact mem_distSet_iff.mpr (Or.inl ⟨by decide, by omega⟩)
  · set da := a₂ - a₁
    have hda1 : 1 ≤ da := by omega
    have hda_hi : da ≤ t - 1 := by omega
    have ha2_eq : (a₂ : ℤ) = (a₁ : ℤ) + (da : ℤ) := by omega
    have hrew : (2 * (m : ℤ) * a₂ + b₂) - (2 * (m : ℤ) * a₁ + b₁) =
        2 * (m : ℤ) * da + ((b₂ : ℤ) - b₁) := by rw [ha2_eq]; ring
    rw [hrew]
    by_cases hcase : da = 1 ∧ b₁ = 1 ∧ b₂ = 0
    · rcases hcase with ⟨hda1', rfl, rfl⟩
      rw [hda1', show 2 * (m : ℤ) * ((1 : ℕ) : ℤ) + (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) =
          2 * (m : ℤ) - 1 by norm_num; ring]
      rw [show (2 * (m : ℤ) - 1).natAbs = 2 * m - 1 by omega]
      exact mem_distSet_iff.mpr (Or.inl ⟨⟨m - 1, by omega⟩, by omega⟩)
    · have h2m_da : 2 * m ≤ 2 * m * da := by
        simpa using Nat.mul_le_mul_left (2 * m) hda1
      have hdiff_nn : 0 ≤ 2 * (m : ℤ) * da + ((b₂ : ℤ) - b₁) := by
        have : 2 * (m : ℤ) ≤ 2 * (m : ℤ) * da := by exact_mod_cast h2m_da
        omega
      have hlo : 2 * m ≤ (2 * (m : ℤ) * da + ((b₂ : ℤ) - b₁)).natAbs := by
        by_cases hda_eq : da = 1
        · rw [hda_eq]
          have : 2 * (m : ℤ) * ((1 : ℕ) : ℤ) + ((b₂ : ℤ) - b₁) =
              2 * (m : ℤ) + ((b₂ : ℤ) - b₁) := by norm_num
          omega
        · have hda2 : 2 ≤ da := by omega
          have h4m : 4 * m ≤ 2 * m * da := by
            calc 4 * m = 2 * m * 2 := by ring
              _ ≤ 2 * m * da := Nat.mul_le_mul_left (2 * m) hda2
          have : 4 * (m : ℤ) ≤ 2 * (m : ℤ) * da := by exact_mod_cast h4m
          omega
      have hhi : (2 * (m : ℤ) * da + ((b₂ : ℤ) - b₁)).natAbs ≤ (k - 3) * m + 1 := by
        have hk3 : k - 3 = 2 * (t - 1) := by omega
        have hda_mul : 2 * m * da ≤ 2 * m * (t - 1) := Nat.mul_le_mul_left (2 * m) hda_hi
        have hda_z : 2 * (m : ℤ) * da ≤ ((k - 3 : ℕ) : ℤ) * m := by
          exact_mod_cast (show 2 * m * da ≤ (k - 3) * m by rw [hk3]; linarith)
        omega
      refine mem_distSet_iff.mpr (Or.inr (Or.inl ?_))
      rw [mem_distSet2_iff]
      refine ⟨0, by omega, ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
      simp [hlo, hhi]

private lemma localPeriodicity_count_odd {k m q : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (hm : 1 ≤ m)
    (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * periodLen k m + 1) (c : Fin (k - 1)) :
    ((Finset.Ico i (i + periodLen k m)).filter
      (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)).card ≤ m := by
  let S_c : Finset ℕ := (Finset.Ico i (i + periodLen k m)).filter
    (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)
  let bucket : ℕ → Fin m := fun x ↦ ⟨((x - i) % (2 * m)) / 2, by
    have : (x - i) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
    omega⟩
  have hinj : Set.InjOn bucket (S_c : Set ℕ) := by
    intro x hx y hy hxy
    by_contra hne
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx hy
    have hn : periodLen k m = (k - 1) * m := periodLen_of_odd hodd
    have hx_le : x ≤ 3 * periodLen k m := by omega
    have hx1 : 1 ≤ x := by omega
    let dx := x - i; let dy := y - i
    let ax := dx / (2 * m); let ay := dy / (2 * m)
    let bx := (dx % (2 * m)) % 2; let by_ := (dy % (2 * m)) % 2
    have hjb : ((dx % (2 * m)) / 2) = ((dy % (2 * m)) / 2) := congrArg Fin.val hxy
    have hdecomp : ∀ z : ℕ, i ≤ z →
        z = i + 2 * m * ((z - i) / (2 * m)) + 2 * (((z - i) % (2 * m)) / 2) +
          ((z - i) % (2 * m)) % 2 := fun z hz ↦ by
      have h1 := (Nat.div_add_mod (z - i) (2 * m)).symm
      have h2 := (Nat.div_add_mod ((z - i) % (2 * m)) 2).symm
      omega
    have hx_eq : x = i + 2 * m * ax + 2 * ((dx % (2 * m)) / 2) + bx := hdecomp x hx.1.1
    have hy_eq : y = i + 2 * m * ay + 2 * ((dy % (2 * m)) / 2) + by_ := hdecomp y hy.1.1
    have hxz : (x : ℤ) = (i : ℤ) + 2 * (m : ℤ) * ax + 2 * (((dx % (2 * m)) / 2 : ℕ) : ℤ) + bx := by
      exact_mod_cast hx_eq
    have hyz : (y : ℤ) = (i : ℤ) + 2 * (m : ℤ) * ay + 2 * (((dy % (2 * m)) / 2 : ℕ) : ℤ) + by_ := by
      exact_mod_cast hy_eq
    have hjbz : (((dx % (2 * m)) / 2 : ℕ) : ℤ) = (((dy % (2 * m)) / 2 : ℕ) : ℤ) :=
      congrArg Nat.cast hjb
    have ⟨t, ht⟩ := hodd
    have hn2mt : periodLen k m = (2 * m) * t := by
      rw [hn, show k - 1 = 2 * t by omega]; ring
    have hax_lt : ax < t := Nat.div_lt_of_lt_mul (by omega)
    have hay_lt : ay < t := Nat.div_lt_of_lt_mul (by omega)
    have hbx_lt : bx < 2 := Nat.mod_lt _ (by decide)
    have hby_lt : by_ < 2 := Nat.mod_lt _ (by decide)
    have hmem_dist : ((x : ℤ) - (y : ℤ)).natAbs ∈ distSet k m q := by
      rcases le_total ax ay with hxy_a | hyx_a
      · rw [show (x : ℤ) - (y : ℤ) = -((2 * (m : ℤ) * ay + by_) - (2 * (m : ℤ) * ax + bx)) by
              linarith [hxz, hyz, hjbz], Int.natAbs_neg]
        apply odd_pair_mem_distSet hodd hm hq ht hxy_a hay_lt hbx_lt hby_lt
        intro heq hbeq; apply hne; rw [hx_eq, hy_eq, hjb, heq, hbeq]
      · rw [show (x : ℤ) - (y : ℤ) = (2 * (m : ℤ) * ax + bx) - (2 * (m : ℤ) * ay + by_) by
              linarith [hxz, hyz, hjbz]]
        apply odd_pair_mem_distSet hodd hm hq ht hyx_a hax_lt hby_lt hbx_lt
        intro heq hbeq; apply hne; rw [hx_eq, hy_eq, hjb, heq, hbeq]
    exact adj_of_nat_mem_distSet hk hm hq hq_even φ hunaffected hx1 hx_le hmem_dist
      (hx.2.trans hy.2.symm)
  calc S_c.card = (S_c.image bucket).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
    _ = m := Fintype.card_fin m

private def evenBase (k m : ℕ) : Fin 5 → ℕ
  | 0 => 0
  | 1 => (k - 4) * m
  | 2 => (k - 2) * m
  | 3 => k * m
  | 4 => (2 * k - 4) * m

private lemma evenBase_diff_mem_distSet {k m q : ℕ} (hk : 6 ≤ k) (heven : Even k) (hm : 1 ≤ m)
    (hq : 6 ≤ q) {p₁ p₂ : Fin 5 × Fin 2} (hadj : graphH.Adj p₁ p₂) :
    ((evenBase k m p₁.1 : ℤ) + p₁.2.val - ((evenBase k m p₂.1 : ℤ) + p₂.2.val)).natAbs ∈
      distSet k m q := by
  have hhelper : ∀ a₁ a₂ : Fin 5, ∀ b₁ b₂ : Fin 2, a₁ ≤ a₂ →
      (a₁ = a₂ ∨ (cycleGraph 5).Adj a₁ a₂) → (a₁ = a₂ → b₁ ≠ b₂) →
      ((evenBase k m a₂ : ℤ) + b₂.val - ((evenBase k m a₁ : ℤ) + b₁.val)).natAbs ∈
        distSet k m q := by
    intro a₁ a₂ b₁ b₂ ha12 hgraph hne_b
    have hD2_mem : ∀ d : ℕ, 2 * m ≤ d → d ≤ (k - 4) * m + 2 → d ∈ distSet k m q := by
      intro d hlo hhi
      refine mem_distSet_iff.mpr (Or.inr (Or.inl ?_))
      rw [mem_distSet2_iff]
      refine ⟨0, by omega, ?_⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr heven)]
      simp [hlo, hhi]
    have hD3_mem : ∀ d : ℕ, (k + 2) * m - 1 ≤ d → d ≤ (2 * k - 4) * m + 1 →
        d ∈ distSet k m q := by
      intro d hlo hhi
      refine mem_distSet_iff.mpr (Or.inr (Or.inr ?_))
      rw [mem_distSet3_iff]
      exact ⟨heven, 0, by omega, by simpa using hlo, by simpa using hhi⟩
    have h1_case : ∀ base : ℕ, b₁ ≠ b₂ →
        ((base : ℤ) + b₂.val - ((base : ℤ) + b₁.val)).natAbs ∈ distSet k m q := by
      intro base hb
      rw [show ((base : ℤ) + b₂.val - ((base : ℤ) + b₁.val)).natAbs = 1 by omega]
      exact mem_distSet_iff.mpr (Or.inl ⟨by decide, by omega⟩)
    have h_gap_small : ∀ s : ℕ, 2 * m ≤ s → s ≤ (k - 4) * m → (s = 2 * m ∨ 4 * m ≤ s) →
        ∀ x₁ x₂ : Fin 2, ((s : ℤ) + x₂.val - x₁.val).natAbs ∈ distSet k m q := by
      intro s hs_lo hs_hi hs_or x₁ x₂
      by_cases hcase : s = 2 * m ∧ x₁ = 1 ∧ x₂ = 0
      · rcases hcase with ⟨rfl, rfl, rfl⟩
        rw [show (((2 * m : ℕ) : ℤ) + (0 : Fin 2).val - (1 : Fin 2).val).natAbs = 2 * m - 1 by
          push_cast; simp; omega]
        exact mem_distSet_iff.mpr (Or.inl ⟨⟨m - 1, by omega⟩, by omega⟩)
      · rcases hs_or with rfl | hs4
        · fin_cases x₁ <;> fin_cases x₂
          · apply hD2_mem <;> omega
          · apply hD2_mem <;> omega
          · exact absurd ⟨rfl, rfl, rfl⟩ hcase
          · apply hD2_mem <;> omega
        · fin_cases x₁ <;> fin_cases x₂ <;> apply hD2_mem <;> omega
    have h_gap2k4 : ∀ x₁ x₂ : Fin 2,
        ((((2 * k - 4) * m : ℕ) : ℤ) + x₂.val - x₁.val).natAbs ∈ distSet k m q := by
      intro x₁ x₂
      have hk24_le : (k + 2) * m ≤ (2 * k - 4) * m := Nat.mul_le_mul_right m (by omega)
      have hk2_pos : 8 * m ≤ (k + 2) * m := Nat.mul_le_mul_right m (by omega)
      fin_cases x₁ <;> fin_cases x₂ <;> apply hD3_mem <;> omega
    have hk4_ge2 : 2 * m ≤ (k - 4) * m := Nat.mul_le_mul_right m (by omega)
    have hk4_or : (k - 4) * m = 2 * m ∨ 4 * m ≤ (k - 4) * m := by
      rcases eq_or_lt_of_le hk with rfl | hgt
      · left; norm_num
      · obtain ⟨r, rfl⟩ := heven
        right; exact Nat.mul_le_mul_right m (by omega)
    fin_cases a₁ <;> fin_cases a₂ <;> dsimp [evenBase]
    all_goals
      try (exfalso; revert ha12; decide)
      try (exfalso; revert hgraph; decide)
    · exact h1_case 0 (hne_b rfl)
    · simpa using h_gap_small ((k - 4) * m) hk4_ge2 le_rfl hk4_or b₁ b₂
    · simpa using h_gap2k4 b₁ b₂
    · exact h1_case _ (hne_b rfl)
    · have hk24 : ((k - 2 : ℕ) : ℤ) * (m : ℤ) + b₂.val -
          (((k - 4 : ℕ) : ℤ) * (m : ℤ) + b₁.val) = ((2 * m : ℕ) : ℤ) + b₂.val - b₁.val := by
        push_cast
        rw [show ((k - 2 : ℕ) : ℤ) = k - 2 by omega, show ((k - 4 : ℕ) : ℤ) = k - 4 by omega]
        ring
      rw [hk24]
      exact h_gap_small (2 * m) le_rfl hk4_ge2 (Or.inl rfl) b₁ b₂
    · exact h1_case _ (hne_b rfl)
    · have hk2 : (k : ℤ) * (m : ℤ) + b₂.val - (((k - 2 : ℕ) : ℤ) * (m : ℤ) + b₁.val) =
          ((2 * m : ℕ) : ℤ) + b₂.val - b₁.val := by
        push_cast; rw [show ((k - 2 : ℕ) : ℤ) = k - 2 by omega]; ring
      rw [hk2]
      exact h_gap_small (2 * m) le_rfl hk4_ge2 (Or.inl rfl) b₁ b₂
    · exact h1_case _ (hne_b rfl)
    · have h43 : ((2 * k - 4 : ℕ) : ℤ) * (m : ℤ) + b₂.val - ((k : ℤ) * (m : ℤ) + b₁.val) =
          (((k - 4) * m : ℕ) : ℤ) + b₂.val - b₁.val := by
        push_cast
        rw [show ((2 * k - 4 : ℕ) : ℤ) = 2 * k - 4 by omega,
          show ((k - 4 : ℕ) : ℤ) = k - 4 by omega]
        ring
      rw [h43]
      exact h_gap_small ((k - 4) * m) hk4_ge2 le_rfl hk4_or b₁ b₂
    · exact h1_case _ (hne_b rfl)
  rw [graphH_adj_iff] at hadj
  rcases hadj with ⟨hne, h1⟩
  rcases le_total p₁.1 p₂.1 with hle | hle
  · rw [← Int.natAbs_neg, neg_sub]
    refine hhelper p₁.1 p₂.1 p₁.2 p₂.2 hle h1 fun heq hbeq ↦ hne (Prod.ext heq hbeq)
  · refine hhelper p₂.1 p₁.1 p₂.2 p₁.2 hle ?_ fun heq hbeq ↦ hne (Prod.ext heq.symm hbeq.symm)
    rcases h1 with heq | hc
    · exact Or.inl heq.symm
    · exact Or.inr hc.symm

private lemma localPeriodicity_count_even_of_min_le {k m q : ℕ} (hk : 5 ≤ k) (heven : Even k)
    (hm : 1 ≤ m) (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i j : ℕ} (hi1 : 1 ≤ i) (hj_mem : j ∈ Finset.Ico i (i + periodLen k m))
    (hj_le : j ≤ 2 * periodLen k m + 1) (c : Fin (k - 1))
    (hjc : φ (j : ZMod (orderN k m q)) = c)
    (hj_min : ∀ x ∈ Finset.Ico i (i + periodLen k m),
      φ (x : ZMod (orderN k m q)) = c → j ≤ x) :
    ((Finset.Ico i (i + periodLen k m)).filter
      (fun x : ℕ ↦ φ (x : ZMod (orderN k m q)) = c)).card ≤ 2 * m := by
  have hk6 : 6 ≤ k := by
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact absurd heven (by decide)
    · exact hgt
  have hn : periodLen k m = 2 * (k - 1) * m := periodLen_of_even heven
  have hn_pos : 1 ≤ periodLen k m := periodLen_pos (by omega) hm
  let v : Fin m → Fin 5 × Fin 2 → ℕ :=
    fun l p ↦ j + evenBase k m p.1 + 2 * l.val + p.2.val
  have hv_mem : ∀ (l : Fin m) (p : Fin 5 × Fin 2), 1 ≤ v l p ∧ v l p ≤ 3 * periodLen k m := by
    intro l p
    have hj1 : 1 ≤ j := hi1.trans (Finset.mem_Ico.mp hj_mem).1
    have hbase : evenBase k m p.1 ≤ (2 * k - 4) * m := by
      rcases p with ⟨a, b⟩
      fin_cases a <;> dsimp [evenBase]
      · exact Nat.zero_le _
      · exact Nat.mul_le_mul_right m (by omega)
      · exact Nat.mul_le_mul_right m (by omega)
      · exact Nat.mul_le_mul_right m (by omega)
      · exact le_rfl
    have h2l : 2 * l.val + p.2.val ≤ 2 * m - 1 := by omega
    have hsum : evenBase k m p.1 + 2 * l.val + p.2.val ≤ periodLen k m - 1 := by
      rw [hn]
      have h2k2 : 2 * (k - 1) * m = (2 * k - 4) * m + 2 * m := by
        rw [← Nat.add_mul, show (2 * k - 4) + 2 = 2 * (k - 1) by omega]
      omega
    dsimp [v]; omega
  have hindep : ∀ l : Fin m,
      graphH.IsIndepSet
        ((Finset.univ.filter (fun p ↦ φ (v l p : ZMod (orderN k m q)) = c) :
          Finset (Fin 5 × Fin 2)) : Set (Fin 5 × Fin 2)) := by
    intro l p₁ hp₁ p₂ hp₂ _hne hadj
    rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
    have hmem_dist : ((v l p₁ : ℤ) - (v l p₂ : ℤ)).natAbs ∈ distSet k m q := by
      rw [show (v l p₁ : ℤ) - (v l p₂ : ℤ) =
          (evenBase k m p₁.1 : ℤ) + p₁.2.val - ((evenBase k m p₂.1 : ℤ) + p₂.2.val) by
        simp only [v, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring]
      exact evenBase_diff_mem_distSet hk6 heven hm hq hadj
    exact adj_of_nat_mem_distSet hk hm hq hq_even φ hunaffected
      (hv_mem l p₁).1 (hv_mem l p₁).2 hmem_dist (hp₁.2.trans hp₂.2.symm)
  have hcover : ∀ x ∈ (Finset.Ico i (i + periodLen k m)).filter
      (fun x : ℕ ↦ φ (x : ZMod (orderN k m q)) = c),
      ∃ l : Fin m, ∃ p : Fin 5 × Fin 2, v l p = x := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx
    have hjx : j ≤ x := hj_min x (Finset.mem_Ico.mpr hx.1) hx.2
    have hxj_lt : x - j < periodLen k m := by rw [Finset.mem_Ico] at hj_mem; omega
    have hj1 : 1 ≤ j := hi1.trans (Finset.mem_Ico.mp hj_mem).1
    have hj_le3 : j ≤ 3 * periodLen k m := by omega
    have hnotD : x - j ∉ distSet k m q := by
      intro hd
      have hdiff : ((x : ℤ) - (j : ℤ)).natAbs = x - j := by omega
      have hneq := adj_of_nat_mem_distSet hk hm hq hq_even φ hunaffected hj1 hj_le3
        (by rw [← Int.natAbs_neg, neg_sub, hdiff]; exact hd)
      exact hneq (hjc.trans hx.2.symm)
    have hnot_gap1 : ¬ (2 * m ≤ x - j ∧ x - j < (k - 4) * m) := by
      rintro ⟨hlo, hhi⟩
      apply hnotD
      refine mem_distSet_iff.mpr (Or.inr (Or.inl ?_))
      rw [mem_distSet2_iff]
      refine ⟨0, by omega, ?_⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr heven)]
      simp [hlo, show x - j ≤ (k - 4) * m + 2 by omega]
    have hnot_gap2 : ¬ ((k + 2) * m ≤ x - j ∧ x - j < (2 * k - 4) * m) := by
      rintro ⟨hlo, hhi⟩
      apply hnotD
      exact mem_distSet_iff.mpr (Or.inr (Or.inr (mem_distSet3_iff.mpr
        ⟨heven, 0, by omega, by omega, by omega⟩)))
    have hk42 : (k - 4) * m + 2 * m = (k - 2) * m := by
      rw [← Nat.add_mul, show (k - 4) + 2 = k - 2 by omega]
    have hk20 : (k - 2) * m + 2 * m = k * m := by
      rw [← Nat.add_mul, show (k - 2) + 2 = k by omega]
    have hk02 : k * m + 2 * m = (k + 2) * m := by ring
    have h2k42 : (2 * k - 4) * m + 2 * m = (2 * k - 2) * m := by
      rw [← Nat.add_mul, show (2 * k - 4) + 2 = 2 * k - 2 by omega]
    have hlt : x - j < (2 * k - 2) * m := by
      rw [hn] at hxj_lt; rwa [← show 2 * (k - 1) = 2 * k - 2 by omega]
    have hintervals : x - j < 2 * m ∨
        ((k - 4) * m ≤ x - j ∧ x - j < (k - 2) * m) ∨
        ((k - 2) * m ≤ x - j ∧ x - j < k * m) ∨
        (k * m ≤ x - j ∧ x - j < (k + 2) * m) ∨
        ((2 * k - 4) * m ≤ x - j ∧ x - j < (2 * k - 2) * m) := by omega
    have hsplit : ∀ a : Fin 5, evenBase k m a ≤ x - j → x - j < evenBase k m a + 2 * m →
        ∃ l : Fin m, ∃ b : Fin 2, j + evenBase k m a + 2 * l.val + b.val = x := by
      intro a hlo hhi
      let r := (x - j) - evenBase k m a
      have hr : r < 2 * m := by omega
      refine ⟨⟨r / 2, Nat.div_lt_of_lt_mul hr⟩, ⟨r % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
      have hdiv : 2 * (r / 2) + r % 2 = r := Nat.div_add_mod r 2
      dsimp; omega
    rcases hintervals with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩ | ⟨h4a, h4b⟩
    · obtain ⟨l, b, hlb⟩ := hsplit 0 (by simp [evenBase]) (by simpa [evenBase] using h0)
      exact ⟨l, (0, b), hlb⟩
    · obtain ⟨l, b, hlb⟩ := hsplit 1 h1a (by dsimp [evenBase]; omega); exact ⟨l, (1, b), hlb⟩
    · obtain ⟨l, b, hlb⟩ := hsplit 2 h2a (by dsimp [evenBase]; omega); exact ⟨l, (2, b), hlb⟩
    · obtain ⟨l, b, hlb⟩ := hsplit 3 h3a (by dsimp [evenBase]; omega); exact ⟨l, (3, b), hlb⟩
    · obtain ⟨l, b, hlb⟩ := hsplit 4 h4a (by dsimp [evenBase]; omega); exact ⟨l, (4, b), hlb⟩
  let S_c : Finset ℕ := (Finset.Ico i (i + periodLen k m)).filter
    (fun x : ℕ ↦ φ (x : ZMod (orderN k m q)) = c)
  let I_l : Fin m → Finset (Fin 5 × Fin 2) :=
    fun l ↦ Finset.univ.filter (fun p ↦ φ (v l p : ZMod (orderN k m q)) = c)
  have hsub : S_c ⊆ (Finset.univ : Finset (Fin m)).biUnion fun l ↦ (I_l l).image (v l) := by
    intro x hx
    obtain ⟨l, p, hvp⟩ := hcover x hx
    rw [Finset.mem_biUnion]
    refine ⟨l, Finset.mem_univ l, Finset.mem_image.mpr ⟨p, ?_, hvp⟩⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ p, hvp.symm ▸ (Finset.mem_filter.mp hx).2⟩
  calc S_c.card ≤ ((Finset.univ : Finset (Fin m)).biUnion fun l ↦ (I_l l).image (v l)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ l : Fin m, ((I_l l).image (v l)).card := Finset.card_biUnion_le
    _ ≤ ∑ l : Fin m, (I_l l).card := Finset.sum_le_sum fun l _ ↦ Finset.card_image_le
    _ ≤ ∑ l : Fin m, (fun _ ↦ 2) l :=
        Finset.sum_le_sum fun l _ ↦ graphH_indep_card_le_two (I_l l) (hindep l)
    _ = 2 * m := by simp [Nat.mul_comm]

private lemma localPeriodicity_count_even {k m q : ℕ} (hk : 5 ≤ k) (heven : Even k) (hm : 1 ≤ m)
    (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * periodLen k m + 1) (c : Fin (k - 1)) :
    ((Finset.Ico i (i + periodLen k m)).filter
      (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)).card ≤ 2 * m := by
  let S_c : Finset ℕ := (Finset.Ico i (i + periodLen k m)).filter
    (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)
  by_cases hempty : S_c = ∅
  · simp [S_c, hempty]
  · have hne : S_c.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    let j_min := S_c.min' hne
    have hj_mem_sc : j_min ∈ S_c := Finset.min'_mem S_c hne
    have hj_mem : j_min ∈ Finset.Ico i (i + periodLen k m) := (Finset.mem_filter.mp hj_mem_sc).1
    have hjc : φ (j_min : ZMod (orderN k m q)) = c := (Finset.mem_filter.mp hj_mem_sc).2
    have hj_min_le : ∀ x ∈ Finset.Ico i (i + periodLen k m),
        φ (x : ZMod (orderN k m q)) = c → j_min ≤ x := fun x hx hxc ↦
      Finset.min'_le S_c x (Finset.mem_filter.mpr ⟨hx, hxc⟩)
    by_cases hj_le : j_min ≤ 2 * periodLen k m + 1
    · exact localPeriodicity_count_even_of_min_le hk heven hm hq hq_even φ hunaffected
        hi1 hj_mem hj_le c hjc hj_min_le
    · let n := periodLen k m
      let N := orderN k m q
      let e : critCirculant k m q ≃g critCirculant k m q :=
        (critCirculantNegIso k m q).trans (critCirculantShiftIso k m q ((3 * n + 1 : ℕ) : ZMod N))
      have he_apply : ∀ z : ZMod N, e z = ((3 * n + 1 : ℕ) : ZMod N) - z := fun z ↦ by
        simp [e, sub_eq_neg_add]
      have he_cast : ∀ a : ℕ, a ≤ 3 * n + 1 →
          e (a : ZMod N) = ((3 * n + 1 - a : ℕ) : ZMod N) := fun a ha ↦ by
        rw [he_apply, Nat.cast_sub ha]
      let G'' : SimpleGraph (ZMod N) := G'.comap e
      let φ'' : G''.Coloring (Fin (k - 1)) :=
        Coloring.mk (fun z ↦ φ (e z)) (fun hadj ↦ φ.valid hadj)
      have hunaffected'' : ∀ a : ℕ, 1 ≤ a → a ≤ 3 * n →
          IsUnaffected (critCirculant k m q) G'' (a : ZMod N) := by
        intro a ha1 ha2 w
        have hb1 : 1 ≤ 3 * n + 1 - a := by omega
        have hb2 : 3 * n + 1 - a ≤ 3 * n := by omega
        have h1 : (critCirculant k m q).Adj (a : ZMod N) w ↔
            (critCirculant k m q).Adj (e (a : ZMod N)) (e w) := e.map_rel_iff.symm
        have h2 : (critCirculant k m q).Adj (e (a : ZMod N)) (e w) ↔
            G'.Adj (e (a : ZMod N)) (e w) := by
          rw [he_cast a (by omega)]
          exact (hunaffected (3 * n + 1 - a) hb1 hb2).adj_iff (e w)
        exact h1.trans h2
      let i' := 2 * n + 2 - i
      have hi'1 : 1 ≤ i' := by omega
      have hi'2 : i' ≤ 2 * n + 1 := by omega
      let S_c' : Finset ℕ := (Finset.Ico i' (i' + n)).filter (fun y : ℕ ↦ φ'' (y : ZMod N) = c)
      have hcard_eq : S_c.card = S_c'.card := by
        refine Finset.card_bij (fun x _ ↦ 3 * n + 1 - x) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          dsimp [φ'', Coloring.mk]
          rw [he_cast (3 * n + 1 - x) (by omega), show 3 * n + 1 - (3 * n + 1 - x) = x by omega]
          exact hx.2
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
          omega
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_Ico] at hy
          refine ⟨3 * n + 1 - y, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have heq := hy.2
          dsimp [φ'', Coloring.mk] at heq
          rwa [he_cast y (by omega)] at heq
      have hne' : S_c'.Nonempty := by
        rw [← Finset.card_pos, ← hcard_eq, Finset.card_pos]
        exact hne
      let j_min' := S_c'.min' hne'
      have hj_mem_sc' : j_min' ∈ S_c' := Finset.min'_mem S_c' hne'
      have hj_mem' : j_min' ∈ Finset.Ico i' (i' + n) := (Finset.mem_filter.mp hj_mem_sc').1
      have hjc' : φ'' (j_min' : ZMod N) = c := (Finset.mem_filter.mp hj_mem_sc').2
      have hj_min_le' : ∀ y ∈ Finset.Ico i' (i' + n),
          φ'' (y : ZMod N) = c → j_min' ≤ y := fun y hy hyc ↦
        Finset.min'_le S_c' y (Finset.mem_filter.mpr ⟨hy, hyc⟩)
      have hy0_mem : 3 * n + 1 - j_min ∈ S_c' := by
        rw [Finset.mem_filter, Finset.mem_Ico]
        rw [Finset.mem_Ico] at hj_mem
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        dsimp [φ'', Coloring.mk]
        rw [he_cast (3 * n + 1 - j_min) (by omega),
          show 3 * n + 1 - (3 * n + 1 - j_min) = j_min by omega]
        exact hjc
      have hj'_le : j_min' ≤ 2 * n + 1 := by
        have hle := Finset.min'_le S_c' (3 * n + 1 - j_min) hy0_mem
        change j_min' ≤ 3 * n + 1 - j_min at hle
        omega
      rw [hcard_eq]
      exact localPeriodicity_count_even_of_min_le hk heven hm hq hq_even φ'' hunaffected''
        hi'1 hj_mem' hj'_le c hjc' hj_min_le'

/-- Every interval of `periodLen k m` consecutive unaffected vertices inside
`[1, 3 * periodLen k m]` contains exactly `periodLen k m / (k - 1)` vertices of each color. -/
theorem localPeriodicity_count {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * periodLen k m + 1) (c : Fin (k - 1)) :
    ((Finset.Ico i (i + periodLen k m)).filter
      (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)).card = periodLen k m / (k - 1) := by
  refine card_filter_eq_of_forall_le φ (fun c' ↦ ?_) c
  rcases Nat.even_or_odd k with heven | hodd
  · have hdiv : periodLen k m / (k - 1) = 2 * m := by
      rw [periodLen_of_even heven, show 2 * (k - 1) * m = (k - 1) * (2 * m) by ring,
        Nat.mul_div_right _ (by omega)]
    rw [hdiv]
    exact localPeriodicity_count_even hk heven hm hq hq_even φ hunaffected hi1 hi2 c'
  · have hdiv : periodLen k m / (k - 1) = m := by
      rw [periodLen_of_odd hodd, Nat.mul_div_right _ (by omega)]
    rw [hdiv]
    exact localPeriodicity_count_odd hk hodd hm hq hq_even φ hunaffected hi1 hi2 c'

/-- On `[1, 3 * periodLen k m]`, any proper `(k - 1)`-coloring `φ` of an unaffected segment
agrees on indices differing by `periodLen k m`. -/
theorem localPeriodicity_eq_add_periodLen {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * periodLen k m) :
    φ (i : ZMod (orderN k m q)) = φ ((i + periodLen k m : ℕ) : ZMod (orderN k m q)) := by
  let n := periodLen k m
  let c := φ (i : ZMod (orderN k m q))
  have hn_pos : 0 < n := periodLen_pos (by omega) hm
  have h1 := localPeriodicity_count hk hm hq hq_even φ hunaffected hi1 (by omega) c
  have h2 := localPeriodicity_count hk hm hq hq_even φ hunaffected (i := i + 1)
    (by omega) (by omega) c
  let M : Finset ℕ :=
    (Finset.Ico (i + 1) (i + n)).filter (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)
  have hA : (Finset.Ico i (i + n)).filter (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c) =
      insert i M := by
    ext j
    simp only [M, Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hjc⟩
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hlt, hj2⟩, hjc⟩
    · rintro (rfl | ⟨⟨hj1, hj2⟩, hjc⟩)
      · exact ⟨⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨⟨by omega, hj2⟩, hjc⟩
  have hi_nmem : i ∉ M := by
    simp only [M, Finset.mem_filter, Finset.mem_Ico]; omega
  have hA_card : ((Finset.Ico i (i + n)).filter
      (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)).card = M.card + 1 := by
    rw [hA, Finset.card_insert_of_notMem hi_nmem]
  by_contra hne
  have hB : (Finset.Ico (i + 1) (i + 1 + n)).filter
      (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c) = M := by
    ext j
    simp only [M, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hjc⟩
      refine ⟨⟨hj1, ?_⟩, hjc⟩
      by_contra hge
      have hjeq : j = i + n := by omega
      subst hjeq; exact hne hjc.symm
    · rintro ⟨⟨hj1, hj2⟩, hjc⟩
      exact ⟨⟨hj1, by omega⟩, hjc⟩
  have hB_card : ((Finset.Ico (i + 1) (i + 1 + n)).filter
      (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)).card = M.card := by rw [hB]
  have hcard_eq : M.card + 1 = M.card := hA_card.symm.trans (h1.trans (h2.symm.trans hB_card))
  omega

/-- `φ` is `periodLen k m`-periodic on the unaffected segment `{v_1, ..., v_{3 * periodLen k m}}`.
-/
theorem localPeriodicity_periodic {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q))) :
    IsPeriodicColoring (periodLen k m)
      {x : ZMod (orderN k m q) | ∃ j : ℕ, (1 ≤ j ∧ j ≤ 3 * periodLen k m) ∧
        (j : ZMod (orderN k m q)) = x} φ := by
  rintro x ⟨a, ⟨ha1, ha2⟩, hx⟩ y ⟨b, ⟨hb1, hb2⟩, hy⟩ hdist
  subst hx hy
  have hhalf : ((a : ℤ) - (b : ℤ)).natAbs ≤ orderN k m q / 2 := by
    have := three_mul_periodLen_le_half_orderN (k := k) (m := m) hq hq_even
    omega
  have hcd := cyclicDist_int_eq (N := orderN k m q) (a := (a : ℤ)) (b := (b : ℤ)) hhalf
  simp only [Int.cast_natCast] at hcd
  rw [hdist] at hcd
  rcases le_total a b with hab | hba
  · obtain rfl : b = a + periodLen k m := by omega
    exact localPeriodicity_eq_add_periodLen hk hm hq hq_even φ hunaffected ha1 (by omega)
  · obtain rfl : a = b + periodLen k m := by omega
    exact (localPeriodicity_eq_add_periodLen hk hm hq hq_even φ hunaffected hb1 (by omega)).symm

end LocalPeriodicityClaim

/-! ### 4. Expected Coloring, Remark `local-periodicity-rem`, and Class Adjacency -/

section ExpectedColor

/-- The **expected color** `φ_e(v_x)` obtained by extending `φ` from `[1, periodLen k m]`
periodically with period `periodLen k m` across `ℤ`. -/
def expectedColor (k m q : ℕ) (φ : ZMod (orderN k m q) → Fin (k - 1)) (x : ℤ) : Fin (k - 1) :=
  φ ((((x - 1).emod (periodLen k m) + 1 : ℤ)) : ZMod (orderN k m q))

/-- Definitional expansion of `expectedColor`. -/
lemma expectedColor_def (k m q : ℕ) (φ : ZMod (orderN k m q) → Fin (k - 1)) (x : ℤ) :
    expectedColor k m q φ x =
      φ ((((x - 1).emod (periodLen k m) + 1 : ℤ)) : ZMod (orderN k m q)) :=
  rfl

/-- `expectedColor` is invariant under shifting by `periodLen k m`. -/
@[simp]
theorem expectedColor_add_periodLen (k m q : ℕ) (φ : ZMod (orderN k m q) → Fin (k - 1))
    (x : ℤ) :
    expectedColor k m q φ (x + periodLen k m) = expectedColor k m q φ x := by
  change φ ((((x + (periodLen k m : ℤ) - 1) % (periodLen k m : ℤ) + 1 : ℤ)) :
    ZMod (orderN k m q)) =
    φ ((((x - 1) % (periodLen k m : ℤ) + 1 : ℤ)) : ZMod (orderN k m q))
  rw [show x + (periodLen k m : ℤ) - 1 = (x - 1) + (periodLen k m : ℤ) by ring,
    Int.add_emod_right]

/-- `expectedColor` is invariant under subtracting `periodLen k m`. -/
@[simp]
theorem expectedColor_sub_periodLen (k m q : ℕ) (φ : ZMod (orderN k m q) → Fin (k - 1))
    (x : ℤ) :
    expectedColor k m q φ (x - periodLen k m) = expectedColor k m q φ x := by
  have h := expectedColor_add_periodLen k m q φ (x - periodLen k m)
  simpa [sub_add_cancel] using h.symm

/-- `expectedColor` depends only on the residue of `x` modulo `periodLen k m`. -/
theorem expectedColor_periodic_int {k m q : ℕ} {φ : ZMod (orderN k m q) → Fin (k - 1)}
    {x y : ℤ} (h : x ≡ y [ZMOD periodLen k m]) :
    expectedColor k m q φ x = expectedColor k m q φ y := by
  have hsub : (x - 1).emod (periodLen k m) = (y - 1).emod (periodLen k m) := (h.sub_right 1).eq
  simp only [expectedColor, hsub]

/-- On `[1, periodLen k m]`, `expectedColor` agrees directly with `φ`. -/
theorem expectedColor_eq_of_mem_Icc_one {k m q : ℕ} (φ : ZMod (orderN k m q) → Fin (k - 1))
    {x : ℤ} (hx1 : 1 ≤ x) (hx2 : x ≤ (periodLen k m : ℤ)) :
    expectedColor k m q φ x = φ (x : ZMod (orderN k m q)) := by
  have heq : (x - 1).emod (periodLen k m) = x - 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [expectedColor_def, heq, sub_add_cancel]

/-- On `[1, 3 * periodLen k m]`, `expectedColor` agrees with `φ` under `localPeriodicity`. -/
theorem expectedColor_eq_of_mem_Icc {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {x : ℤ} (hx1 : 1 ≤ x) (hx2 : x ≤ 3 * (periodLen k m : ℤ)) :
    expectedColor k m q φ x = φ (x : ZMod (orderN k m q)) := by
  set n := periodLen k m
  have hstep_z : ∀ a : ℤ, 1 ≤ a → a ≤ 2 * (n : ℤ) →
      φ (a : ZMod (orderN k m q)) = φ ((a + n : ℤ) : ZMod (orderN k m q)) := by
    intro a ha1 ha2
    have hnat : (a.toNat : ℤ) = a := by omega
    have h1 := localPeriodicity_eq_add_periodLen hk hm hq hq_even φ hunaffected
      (i := a.toNat) (by omega) (by omega)
    rw [show (a : ZMod (orderN k m q)) = (a.toNat : ZMod (orderN k m q)) by
          rw [← Int.cast_natCast, hnat],
        show ((a + n : ℤ) : ZMod (orderN k m q)) =
          ((a.toNat + n : ℕ) : ZMod (orderN k m q)) by
          rw [← hnat]; push_cast; rfl]
    exact h1
  rcases le_or_gt x (n : ℤ) with h1 | hgt1
  · exact expectedColor_eq_of_mem_Icc_one φ hx1 h1
  · rcases le_or_gt x (2 * (n : ℤ)) with h2 | hgt2
    · rw [← expectedColor_sub_periodLen,
        expectedColor_eq_of_mem_Icc_one φ (by omega) (by omega),
        hstep_z (x - n) (by omega) (by omega), sub_add_cancel]
    · rw [← expectedColor_sub_periodLen, ← expectedColor_sub_periodLen,
        show x - n - n = x - 2 * (n : ℤ) by ring,
        expectedColor_eq_of_mem_Icc_one φ (by omega) (by omega),
        hstep_z (x - 2 * n) (by omega) (by omega), hstep_z (x - 2 * n + n) (by omega) (by omega),
        show x - 2 * (n : ℤ) + n + n = x by ring]

/-- Every `periodLen k m` consecutive integers contain exactly `periodLen k m / (k - 1)` elements
of each expected color. -/
theorem expectedColor_count_Ico {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (a : ℤ) (c : Fin (k - 1)) :
    ((Finset.Ico a (a + periodLen k m)).filter
      (fun x ↦ expectedColor k m q φ x = c)).card = periodLen k m / (k - 1) := by
  set n := periodLen k m
  have hn_pos : 0 < n := periodLen_pos (by omega) hm
  have hbij : ((Finset.Ico a (a + n)).filter (fun x ↦ expectedColor k m q φ x = c)).card =
      ((Finset.Ico 1 (1 + n)).filter (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) = c)).card := by
    refine Finset.card_bij (fun x _ ↦ ((x - 1) % (n : ℤ) + 1).toNat) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      have hmod_lo : 0 ≤ (x - 1) % (n : ℤ) := Int.emod_nonneg _ (by omega)
      have hmod_hi : (x - 1) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hcast : ((((x - 1) % (n : ℤ) + 1).toNat : ℕ) : ZMod (orderN k m q)) =
          (((x - 1) % (n : ℤ) + 1 : ℤ) : ZMod (orderN k m q)) := by
        rw [← Int.cast_natCast]; congr 1; omega
      rw [hcast]
      exact hx.2
    · intro x hx y hy heq
      rw [Finset.mem_filter, Finset.mem_Ico] at hx hy
      have hmod_lo_x : 0 ≤ (x - 1) % (n : ℤ) := Int.emod_nonneg _ (by omega)
      have hmod_lo_y : 0 ≤ (y - 1) % (n : ℤ) := Int.emod_nonneg _ (by omega)
      have hmod_eq : (x - 1) % (n : ℤ) = (y - 1) % (n : ℤ) := by omega
      have hdvd : (n : ℤ) ∣ (x - y) := by
        rw [show x - y = (x - 1) - (y - 1) by ring]
        exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq)
      obtain ⟨t, ht⟩ := hdvd
      have : t = 0 := by nlinarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
      subst this; omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      have hj_pos : 1 ≤ j := hj.1.1
      have hj_lt : j < 1 + n := hj.1.2
      have hceil : ∃ x : ℤ, a ≤ x ∧ x < a + n ∧ (x - 1) % (n : ℤ) = (j - 1 : ℤ) := by
        let r : ℤ := (j - 1 : ℤ)
        have hr : 0 ≤ r ∧ r < n := ⟨by omega, by omega⟩
        let d : ℤ := a - 1 - r
        let k0 : ℤ := (d + n - 1) / n
        have hk0_pos : (0 : ℤ) < n := by omega
        have hdiv := Int.mul_ediv_add_emod (d + n - 1) n
        have hm1 : 0 ≤ (d + n - 1) % n := Int.emod_nonneg _ (by omega)
        have hm2 : (d + n - 1) % n < n := Int.emod_lt_of_pos _ hk0_pos
        have hk0_ge : a - 1 - ((j : ℤ) - 1) ≤ k0 * n := by dsimp [d, r] at hdiv; nlinarith
        have hk0_lt : k0 * n < a - 1 - ((j : ℤ) - 1) + n := by dsimp [d, r] at hdiv; nlinarith
        refine ⟨k0 * n + j, by omega, by omega, ?_⟩
        rw [show k0 * (n : ℤ) + j - 1 = (j - 1 : ℤ) + (n : ℤ) * k0 by ring,
          Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hr.1 hr.2
      obtain ⟨x, hx1, hx2, hxmod⟩ := hceil
      have hmod_lo : 0 ≤ (x - 1) % (n : ℤ) := Int.emod_nonneg _ (by omega)
      refine ⟨x, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hx1, hx2⟩, ?_⟩
      change φ ((((x - 1) % (n : ℤ) + 1 : ℤ)) : ZMod (orderN k m q)) = c
      rw [hxmod, show (j : ℤ) - 1 + 1 = (j : ℤ) by ring, Int.cast_natCast]
      exact hj.2
  rw [hbij]
  exact localPeriodicity_count hk hm hq hq_even φ hunaffected le_rfl (by omega) c

/-- Every distance in `distSet k m q` is congruent modulo `periodLen k m` to an element of
`distSet k m q ∩ [1, periodLen k m]`. -/
theorem exists_mem_distSet_Icc {k m q d : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 2 ≤ q)
    (hd : d ∈ distSet k m q) :
    ∃ d' : ℕ, 1 ≤ d' ∧ d' ≤ periodLen k m ∧ d' ∈ distSet k m q ∧
      (d : ℤ) ≡ (d' : ℤ) [ZMOD periodLen k m] := by
  rcases mem_distSet_iff.mp hd with h1 | h2 | h3
  · rw [mem_distSet1_iff] at h1
    refine ⟨d, h1.1.pos, ?_, hd, Int.ModEq.rfl⟩
    rw [periodLen_def]
    split_ifs with hodd
    · have : 4 * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega); omega
    · have : 4 * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega)
      have : 2 * ((k - 1) * m) = 2 * (k - 1) * m := by ring
      omega
  · rw [mem_distSet2_iff] at h2
    obtain ⟨q', hq', hbounds⟩ := h2
    have hq_pos : 0 < q / 2 := by omega
    split_ifs at hbounds with hodd
    · rw [periodLen_of_odd hodd] at hbounds ⊢
      refine ⟨d - q' * ((k - 1) * m), by omega, ?_, ?_, ?_⟩
      · have : (k - 3) * m + 1 ≤ (k - 1) * m := by
          rw [show k - 1 = (k - 3) + 2 by omega, Nat.add_mul]; omega
        omega
      · refine mem_distSet_iff.mpr (Or.inr (Or.inl (mem_distSet2_iff.mpr ⟨0, hq_pos, ?_⟩)))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h, periodLen_of_odd hodd]; omega
      · rw [Int.modEq_iff_dvd]
        refine ⟨-(q' : ℤ), ?_⟩
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    · have hev : Even k := Nat.not_odd_iff_even.mp hodd
      have hk6 : 6 ≤ k := by
        rcases eq_or_lt_of_le hk with rfl | hgt
        · exact absurd hev (by decide)
        · exact hgt
      rw [periodLen_of_even hev] at hbounds ⊢
      refine ⟨d - q' * (2 * (k - 1) * m), by omega, ?_, ?_, ?_⟩
      · have : (k - 4) * m + 2 ≤ 2 * (k - 1) * m := by
          rw [show 2 * (k - 1) = (k - 4) + (k + 2) by omega, Nat.add_mul]
          have : 2 ≤ (k + 2) * m := by nlinarith
          omega
        omega
      · refine mem_distSet_iff.mpr (Or.inr (Or.inl (mem_distSet2_iff.mpr ⟨0, hq_pos, ?_⟩)))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, periodLen_of_even hev]; omega
      · rw [Int.modEq_iff_dvd]
        refine ⟨-(q' : ℤ), ?_⟩
        rw [Nat.cast_sub (by omega)]; push_cast; ring
  · rw [mem_distSet3_iff] at h3
    obtain ⟨hev, q', hq', hlo, hhi⟩ := h3
    have hk6 : 6 ≤ k := by
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exact absurd hev (by decide)
      · exact hgt
    have hq_pos : 0 < q / 2 := by omega
    have h6 : 8 * m ≤ (k + 2) * m := Nat.mul_le_mul_right m (by omega)
    rw [periodLen_of_even hev] at hlo hhi ⊢
    refine ⟨d - q' * (2 * (k - 1) * m), by omega, ?_, ?_, ?_⟩
    · have : (2 * k - 4) * m + 1 ≤ 2 * (k - 1) * m := by
        rw [show 2 * (k - 1) = (2 * k - 4) + 2 by omega, Nat.add_mul]; omega
      omega
    · refine mem_distSet_iff.mpr (Or.inr (Or.inr (mem_distSet3_iff.mpr ?_)))
      rw [periodLen_of_even hev]
      exact ⟨hev, 0, hq_pos, by omega, by omega⟩
    · rw [Int.modEq_iff_dvd]
      refine ⟨-(q' : ℤ), ?_⟩
      rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- Distance coloring lemma (for all `k ≥ 5`): if `d ∈ distSet k m q` and
`x - y ≡ ±d [ZMOD periodLen k m]`, then `expectedColor k m q φ x ≠ expectedColor k m q φ y`.
-/
theorem expectedColor_ne_of_dist {k m q d : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (hd : d ∈ distSet k m q) {x y : ℤ}
    (hmod : x - y ≡ (d : ℤ) [ZMOD periodLen k m] ∨
      x - y ≡ -(d : ℤ) [ZMOD periodLen k m]) :
    expectedColor k m q φ x ≠ expectedColor k m q φ y := by
  obtain ⟨d', hd'1, hd'2, hd'mem, hdd'⟩ := exists_mem_distSet_Icc hk hm (by omega) hd
  set n := periodLen k m
  have hn_pos : 0 < n := periodLen_pos (by omega) hm
  let i₀ : ℤ := (x - 1) % (n : ℤ) + 1 + n
  have hmod_lo : 0 ≤ (x - 1) % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have hmod_hi : (x - 1) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hi₀_lo : (n : ℤ) + 1 ≤ i₀ := by omega
  have hi₀_hi : i₀ ≤ 2 * (n : ℤ) := by omega
  have hi₀_mod : i₀ ≡ x [ZMOD n] := by
    have h1 : (x - 1) % (n : ℤ) + 1 ≡ (x - 1) + 1 [ZMOD n] :=
      (Int.mod_modEq (x - 1) n).add_right 1
    rw [sub_add_cancel] at h1
    have h2 : ((x - 1) % (n : ℤ) + 1) + (n : ℤ) ≡ (x - 1) % (n : ℤ) + 1 [ZMOD n] := by
      change (((x - 1) % (n : ℤ) + 1) + (n : ℤ)) % n = ((x - 1) % (n : ℤ) + 1) % n
      rw [Int.add_emod_right]
    exact h2.trans h1
  have hx_eq : expectedColor k m q φ x = φ (i₀ : ZMod (orderN k m q)) := by
    rw [expectedColor_periodic_int hi₀_mod.symm,
      expectedColor_eq_of_mem_Icc hk hm hq hq_even φ hunaffected (by omega) (by omega)]
  have hi₀_nat : (i₀.toNat : ℤ) = i₀ := by omega
  have hfin : ∀ j₀ : ℤ, 1 ≤ j₀ → j₀ ≤ 3 * (n : ℤ) → j₀ ≡ y [ZMOD n] →
      (i₀ - j₀).natAbs = d' → expectedColor k m q φ x ≠ expectedColor k m q φ y := by
    intro j₀ hj₀_lo hj₀_hi hj₀_mod hdist
    have hy_eq : expectedColor k m q φ y = φ (j₀ : ZMod (orderN k m q)) := by
      rw [expectedColor_periodic_int hj₀_mod.symm,
        expectedColor_eq_of_mem_Icc hk hm hq hq_even φ hunaffected hj₀_lo hj₀_hi]
    rw [hx_eq, hy_eq, ← hi₀_nat, Int.cast_natCast,
      show (j₀ : ZMod (orderN k m q)) = (j₀.toNat : ZMod (orderN k m q)) by
        rw [← Int.cast_natCast]; congr 1; omega]
    apply adj_of_nat_mem_distSet hk hm hq hq_even φ hunaffected (by omega) (by omega)
    have : ((i₀.toNat : ℤ) - (j₀.toNat : ℤ)).natAbs = d' := by omega
    rwa [this]
  rcases hmod with hpos | hneg
  · refine hfin (i₀ - d') (by omega) (by omega) ?_ (by omega)
    have h2 : x - d ≡ y [ZMOD n] := by
      simpa [sub_add_cancel, add_sub_cancel_right] using (hpos.add_right y).sub_right (d : ℤ)
    exact (hi₀_mod.sub hdd'.symm).trans h2
  · refine hfin (i₀ + d') (by omega) (by omega) ?_ (by omega)
    have h2 : x + d ≡ y [ZMOD n] := by
      simpa [sub_add_cancel, neg_add_cancel, add_zero] using (hneg.add_right y).add_right (d : ℤ)
    exact (hi₀_mod.add hdd'.symm).trans h2

end ExpectedColor

/-! ### 5. Non-Vacuity and Intended-Domain Witness -/

section Witnesses

/-- Intended-domain joint-hypothesis witness: on `ZMod (orderN 5 1 2)` (`N = 9`,
`periodLen 5 1 = 4`), the five consecutive vertices `{0, 1, 2, 3, 4}` are simultaneously
consecutive, unaffected between `critCirculant 5 1 2` and itself, and carry a non-constant
`periodLen 5 1`-periodic `4`-coloring witnessing an actual distance-`periodLen 5 1` pair. -/
theorem localPeriodicity_joint_witness :
    ∃ (S : Set (ZMod (orderN 5 1 2))) (φ : ZMod (orderN 5 1 2) → Fin (5 - 1)),
      IsConsecutiveVerts (orderN 5 1 2) S 5 ∧
      (∀ v ∈ S, IsUnaffected (critCirculant 5 1 2) (critCirculant 5 1 2) v) ∧
      IsPeriodicColoring (periodLen 5 1) S φ ∧
      φ 0 ≠ φ 1 ∧
      ∃ x ∈ S, ∃ y ∈ S, ZMod.cyclicDist x y = periodLen 5 1 := by
  let idx : Fin 5 → ZMod (orderN 5 1 2) := fun i ↦ (i.val : ZMod (orderN 5 1 2))
  let S : Set (ZMod (orderN 5 1 2)) := Set.range idx
  let φ : ZMod (orderN 5 1 2) → Fin (5 - 1) := fun x ↦ ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
  have hN : orderN 5 1 2 = 9 := by decide
  have hn : periodLen 5 1 = 4 := by decide
  refine ⟨S, φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨idx, ?_, rfl, ?_⟩
    · intro i j hij
      apply Fin.ext
      have hi : (idx i).val = i.val := by
        dsimp [idx]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hj : (idx j).val = j.val := by
        dsimp [idx]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [← hi, ← hj, hij]
    · intro j hj
      dsimp [idx]
      have hdiff : ((j : ℤ) - ((j + 1 : ℕ) : ℤ)).natAbs ≤ orderN 5 1 2 / 2 := by omega
      have hcd := cyclicDist_int_eq (N := orderN 5 1 2) hdiff
      simp only [Int.cast_natCast] at hcd
      rw [hcd]
      omega
  · intro v _ w
    exact Iff.rfl
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hdist
    have hdiff : ((i.val : ℤ) - (j.val : ℤ)).natAbs ≤ orderN 5 1 2 / 2 := by omega
    have hcd := cyclicDist_int_eq (N := orderN 5 1 2) hdiff
    simp only [Int.cast_natCast] at hcd
    dsimp [idx] at hdist
    rw [hcd, hn] at hdist
    have hi : (idx i).val = i.val := by
      dsimp [idx]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hj : (idx j).val = j.val := by
      dsimp [idx]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    apply Fin.ext
    dsimp [φ]
    rw [hi, hj]
    omega
  · intro h
    have hv := congrArg Fin.val h
    dsimp [φ] at hv
    have h0 : (0 : ZMod (orderN 5 1 2)).val = 0 := ZMod.val_zero
    have h1 : (1 : ZMod (orderN 5 1 2)).val = 1 := by
      rw [ZMod.val_one'' (by omega)]
    omega
  · refine ⟨idx 0, ⟨0, rfl⟩, idx 4, ⟨4, rfl⟩, ?_⟩
    dsimp [idx]
    have hdiff : ((0 : ℤ) - (4 : ℤ)).natAbs ≤ orderN 5 1 2 / 2 := by omega
    have hcd := cyclicDist_int_eq (N := orderN 5 1 2) hdiff
    simp only [Int.cast_zero, Int.cast_ofNat] at hcd
    rw [Nat.cast_zero, hcd, hn]
    decide

end Witnesses

end Papers.arxiv_2508_08703
