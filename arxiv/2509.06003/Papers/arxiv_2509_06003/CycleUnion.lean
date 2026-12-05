module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Siddharth
   Gupta, Ravindra Pawar, Tarkeshwar Singh, "Neighborhood Balanced k-Coloring of Graphs",
   arXiv:2509.06003 (v2), https://arxiv.org/abs/2509.06003v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06003.Operations
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Nondisjoint Copy Unions of Cycles Over Dependent Sets

Formalizes the cycle copy-union theory (`main_results.tex:216-302` and `segments.tikz`) of
Almeida, Gupta, Pawar, and Singh, *Neighborhood Balanced $k$-Coloring of Graphs*
(`arXiv:2509.06003v2`):

- **$2$-NBC of $C_m$ ($4 \mid m$)**: explicit periodic coloring `cycleGraphTwoNBC`,
  `isKNBC_cycleGraphTwoNBC`, and `admitsKNBC_cycleGraph_of_four_dvd`.
- **Dependent and ideal dependent sets**: `IsDependentSet`, `HasOddCycleGaps`,
  `IsIdealDependentSet`, and the `segments.tikz` example `isIdealDependentSet_segments_example`.
- **Even induced edge count**: `even_card_edgeFinset_induce_of_oddGaps` and
  `even_card_edgeFinset_induce_of_ideal` (`main_results.tex:249-256`).
- **Formalization notes on `\label{th: unionoverdepsetcycle}` (`main_results.tex:259-261`)**:
  1. At $n = 1$, $1(C_4)_{\{0,1\}} \cong C_4$ admits a $2$-NBC even though $\{0,1\}$ is not ideal
     (`cycle_union_n_one_counterexample`).
  2. Even for odd $n > 1$, condition (i) (no isolated vertices in $C_m\langle S \rangle$) is
     unnecessary: at $n = 3$, $m = 8$, $S = \{0,1,2,4\}$ has isolated vertex $4$ in
     $C_8\langle S \rangle$, yet $3(C_8)_S$ admits a $2$-NBC (`cycle_union_cond_i_counterexample`).
- **Sharp repaired characterization**: for odd $n > 1$, $4 \mid m$, and any nonempty
  dependent set $S \subseteq V(C_m)$, `copyUnion (cycleGraph m) S n` admits a $2$-NBC if and only
  if `HasOddCycleGaps m S` (`admitsKNBC_copyUnion_cycleGraph_iff`), with the sufficiency corollary
  for ideal dependent sets at all odd $n \ge 1$ (`admitsKNBC_copyUnion_cycleGraph_of_ideal`).
-/

public section

namespace Papers.arxiv_2509_06003

open SimpleGraph

/-! ### Section 1: Arithmetic and Adjacency Helpers on `cycleGraph m` -/

section CycleHelpers

open scoped Fin.CommRing

private lemma fin_val_one_of_two_le {m : ℕ} (hm : 2 ≤ m) [NeZero m] :
    ((1 : Fin m) : ℕ) = 1 := by
  change 1 % m = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_add_one_val {m : ℕ} (hm : 2 ≤ m) [NeZero m] (v : Fin m) :
    ((v + 1 : Fin m) : ℕ) = (v.1 + 1) % m := by
  change (v.1 + ((1 : Fin m) : ℕ)) % m = (v.1 + 1) % m
  rw [fin_val_one_of_two_le hm]

private lemma fin_sub_one_val {m : ℕ} (hm : 2 ≤ m) [NeZero m] (v : Fin m) :
    ((v - 1 : Fin m) : ℕ) = (v.1 + (m - 1)) % m := by
  let w : Fin m := ⟨(v.1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
  have hw : w + 1 = v := by
    apply Fin.ext
    change ((v.1 + (m - 1)) % m + (1 : Fin m).1) % m = v.1
    rw [fin_val_one_of_two_le hm, Nat.mod_add_mod]
    have hadd : v.1 + (m - 1) + 1 = v.1 + m := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
  have hvw : v - 1 = w := by rw [← hw, add_sub_cancel_right]
  rw [hvw]

private lemma fin_sub_one_ne_add_one {m : ℕ} (hm : 3 ≤ m) [NeZero m] (v : Fin m) :
    v - 1 ≠ v + 1 := by
  intro h
  have h2 : (2 : Fin m) = 0 := by
    have hsub := congrArg (fun x : Fin m ↦ x - (v - 1)) h.symm
    have hl : v + 1 - (v - 1) = (2 : Fin m) := by ring
    rw [hl, sub_self] at hsub
    exact hsub
  have hv : ((2 : Fin m) : ℕ) = 0 := congrArg Fin.val h2
  change 2 % m = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma cycleGraph_adj_iff {m : ℕ} (hm : 2 ≤ m) [NeZero m] (u v : Fin m) :
    (cycleGraph m).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : ∀ x : Fin m, x.1 = 1 ↔ x = 1 := fun x ↦ by
    rw [Fin.ext_iff, fin_val_one_of_two_le hm]
  rw [h1, h1]
  constructor
  · rintro (h | h)
    · left
      rw [sub_eq_iff_eq_add.mp h]
      ring
    · right
      exact eq_add_of_sub_eq' h
  · rintro (rfl | rfl)
    · left; exact sub_sub_cancel u 1
    · right; exact add_sub_cancel_left u 1

private lemma cycleGraph_neighborFinset_eq {m : ℕ} (hm : 2 ≤ m) [NeZero m] (v : Fin m) :
    (cycleGraph m).neighborFinset v = {v - 1, v + 1} := by
  ext u
  rw [SimpleGraph.mem_neighborFinset, cycleGraph_adj_iff hm, Finset.mem_insert,
    Finset.mem_singleton]

private lemma fin2_ne_iff_eq_sub {a b : Fin 2} : a ≠ b ↔ a = 1 - b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_eq_or_eq_sub (a b : Fin 2) : a = b ∨ a = 1 - b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_sub_ne_self (a : Fin 2) : 1 - a ≠ a := by
  fin_cases a <;> decide

private lemma fin2_sub_sub (a : Fin 2) : 1 - (1 - a) = a := by
  fin_cases a <;> decide

private lemma card_filter_pair_fin2_eq_iff {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (c : α → Fin 2) :
    (∀ i j : Fin 2, (({x, y} : Finset α).filter (fun u ↦ c u = i)).card =
      (({x, y} : Finset α).filter (fun u ↦ c u = j)).card) ↔ c x ≠ c y := by
  have hval : ∀ i : Fin 2, (({x, y} : Finset α).filter (fun u ↦ c u = i)).card =
      (if c x = i then 1 else 0) + (if c y = i then 1 else 0) := by
    intro i
    rw [Finset.filter_insert, Finset.filter_singleton]
    split_ifs with hx hy
    · rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
    · simp
    · simp
    · simp
  constructor
  · intro h
    have h01 := h 0 1
    rw [hval 0, hval 1] at h01
    generalize ha : c x = a at h01
    generalize hb : c y = b at h01
    fin_cases a <;> fin_cases b <;> simp_all
  · intro hne i j
    rw [hval i, hval j]
    generalize ha : c x = a at hne
    generalize hb : c y = b at hne
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp_all

private lemma fin_add_nat_val {m : ℕ} [NeZero m] (a : Fin m) (k : ℕ) :
    (a + (↑k : Fin m)).val = (a.1 + k) % m := by
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]

private lemma fin_mk_add_mod {m : ℕ} (hm : 0 < m) [NeZero m] (a : Fin m) (k : ℕ) :
    (⟨(a.1 + k) % m, Nat.mod_lt _ hm⟩ : Fin m) = a + (↑k : Fin m) := by
  apply Fin.ext
  exact (fin_add_nat_val a k).symm

end CycleHelpers

/-! ### Section 2: $2$-NBC of $C_m$ for $4 \mid m$ -/

section CycleTwoNBC

/-- Periodic $2$-coloring `0, 0, 1, 1, ...` of the cycle graph `cycleGraph m`
(`main_results.tex:216`). -/
def cycleGraphTwoNBC (m : ℕ) (v : Fin m) : Fin 2 :=
  if v.1 % 4 < 2 then 0 else 1

/-- Definitional unfolding of `cycleGraphTwoNBC`. -/
lemma cycleGraphTwoNBC_def (m : ℕ) :
    cycleGraphTwoNBC m = fun v ↦ if v.1 % 4 < 2 then 0 else 1 := by
  rfl

/-- Pointwise evaluation of `cycleGraphTwoNBC`. -/
@[simp]
lemma cycleGraphTwoNBC_apply (m : ℕ) (v : Fin m) :
    cycleGraphTwoNBC m v = if v.1 % 4 < 2 then 0 else 1 := by
  rfl

private lemma cycleGraphTwoNBC_sub_one_ne_add_one {m : ℕ} (hm4 : 4 ≤ m) (h4m : 4 ∣ m)
    [NeZero m] (v : Fin m) :
    cycleGraphTwoNBC m (v - 1) ≠ cycleGraphTwoNBC m (v + 1) := by
  have hm2 : 2 ≤ m := by omega
  have hp : ((v + 1 : Fin m) : ℕ) % 4 = (v.1 + 1) % 4 := by
    rw [fin_add_one_val hm2, Nat.mod_mod_of_dvd _ h4m]
  have hm1 : ((v - 1 : Fin m) : ℕ) % 4 = (v.1 + 3) % 4 := by
    rw [fin_sub_one_val hm2, Nat.mod_mod_of_dvd _ h4m]
    obtain ⟨q, rfl⟩ := h4m
    have hq : 1 ≤ q := by omega
    have hsub : v.1 + (4 * q - 1) = (v.1 + 3) + 4 * (q - 1) := by omega
    rw [hsub, Nat.add_mul_mod_self_left]
  simp only [cycleGraphTwoNBC_apply, hp, hm1]
  have hr : v.1 % 4 = 0 ∨ v.1 % 4 = 1 ∨ v.1 % 4 = 2 ∨ v.1 % 4 = 3 := by omega
  rcases hr with h | h | h | h <;>
    simp [Nat.add_mod, h]

/-- For `4 ≤ m` and `4 ∣ m`, `cycleGraphTwoNBC m` is a neighborhood-balanced $2$-coloring of
`cycleGraph m` (`main_results.tex:216`). -/
theorem isKNBC_cycleGraphTwoNBC {m : ℕ} (hm4 : 4 ≤ m) (h4m : 4 ∣ m) :
    IsKNBC (SimpleGraph.cycleGraph m) (cycleGraphTwoNBC m) := by
  have : NeZero m := ⟨by omega⟩
  rw [isKNBC_iff]
  intro v i j
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter,
    cycleGraph_neighborFinset_eq (by omega)]
  exact (card_filter_pair_fin2_eq_iff (fin_sub_one_ne_add_one (by omega) v)
    (cycleGraphTwoNBC m)).mpr (cycleGraphTwoNBC_sub_one_ne_add_one hm4 h4m v) i j

/-- For `4 ≤ m` and `4 ∣ m`, `cycleGraph m` admits a neighborhood-balanced $2$-coloring
(`main_results.tex:216`). -/
theorem admitsKNBC_cycleGraph_of_four_dvd {m : ℕ} (hm4 : 4 ≤ m) (h4m : 4 ∣ m) :
    AdmitsKNBC (SimpleGraph.cycleGraph m) 2 :=
  (admitsKNBC_iff _ _).mpr ⟨cycleGraphTwoNBC m, isKNBC_cycleGraphTwoNBC hm4 h4m⟩

end CycleTwoNBC

/-! ### Section 3: Dependent Sets, Odd Cycle Gaps, and Ideal Dependent Sets -/

section DependentAndIdealSets

/-- A vertex subset `S` of `G` is *dependent* if some two vertices of `S` are adjacent in `G`
(`main_results.tex:150`). -/
def IsDependentSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, G.Adj u v

/-- Definitional unfolding of `IsDependentSet`. -/
lemma isDependentSet_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    IsDependentSet G S = (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) := by
  rfl

/-- Equivalence characterization of `IsDependentSet`. -/
@[simp, grind =]
lemma isDependentSet_iff {V : Type*} {G : SimpleGraph V} {S : Finset V} :
    IsDependentSet G S ↔ ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
  rfl

/-- `HasOddCycleGaps m S` asserts that every maximal contiguous arc of `Fin m \ S` between two
elements of `S` has odd cardinality (`main_results.tex:234-236`). -/
def HasOddCycleGaps (m : ℕ) (S : Finset (Fin m)) : Prop :=
  ∀ a : Fin m, ∀ t : ℕ, a ∈ S → 1 ≤ t → t < m →
    (∀ r : ℕ, 1 ≤ r → r ≤ t → (⟨(a.1 + r) % m, Nat.mod_lt _ a.pos⟩ : Fin m) ∉ S) →
    (⟨(a.1 + t + 1) % m, Nat.mod_lt _ a.pos⟩ : Fin m) ∈ S →
    Odd t

/-- Definitional unfolding of `HasOddCycleGaps`. -/
lemma hasOddCycleGaps_def (m : ℕ) (S : Finset (Fin m)) :
    HasOddCycleGaps m S =
      (∀ a : Fin m, ∀ t : ℕ, a ∈ S → 1 ≤ t → t < m →
        (∀ r : ℕ, 1 ≤ r → r ≤ t → (⟨(a.1 + r) % m, Nat.mod_lt _ a.pos⟩ : Fin m) ∉ S) →
        (⟨(a.1 + t + 1) % m, Nat.mod_lt _ a.pos⟩ : Fin m) ∈ S →
        Odd t) := by
  rfl

/-- Equivalence characterization of `HasOddCycleGaps`. -/
@[simp, grind =]
lemma hasOddCycleGaps_iff {m : ℕ} {S : Finset (Fin m)} :
    HasOddCycleGaps m S ↔
      ∀ a : Fin m, ∀ t : ℕ, a ∈ S → 1 ≤ t → t < m →
        (∀ r : ℕ, 1 ≤ r → r ≤ t → (⟨(a.1 + r) % m, Nat.mod_lt _ a.pos⟩ : Fin m) ∉ S) →
        (⟨(a.1 + t + 1) % m, Nat.mod_lt _ a.pos⟩ : Fin m) ∈ S →
        Odd t := by
  rfl

/-- A nonempty proper dependent set `S ⊂neq Fin m` in `cycleGraph m` is *ideal*
(`main_results.tex:230-236`) if `cycleGraph m` induced on `S` has no isolated vertices and every
maximal gap outside `S` has odd cardinality. -/
def IsIdealDependentSet (m : ℕ) (S : Finset (Fin m)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧ IsDependentSet (SimpleGraph.cycleGraph m) S ∧
    (∀ v : S, ¬ ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).IsIsolated v) ∧
    HasOddCycleGaps m S

/-- Definitional unfolding of `IsIdealDependentSet`. -/
lemma isIdealDependentSet_def (m : ℕ) (S : Finset (Fin m)) :
    IsIdealDependentSet m S =
      (S.Nonempty ∧ S ≠ Finset.univ ∧ IsDependentSet (SimpleGraph.cycleGraph m) S ∧
        (∀ v : S, ¬ ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).IsIsolated v) ∧
        HasOddCycleGaps m S) := by
  rfl

/-- Equivalence characterization of `IsIdealDependentSet`. -/
@[simp, grind =]
lemma isIdealDependentSet_iff {m : ℕ} {S : Finset (Fin m)} :
    IsIdealDependentSet m S ↔
      S.Nonempty ∧ S ≠ Finset.univ ∧ IsDependentSet (SimpleGraph.cycleGraph m) S ∧
        (∀ v : S, ¬ ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).IsIsolated v) ∧
        HasOddCycleGaps m S := by
  rfl

/-- Example from `segments.tikz` (`main_results.tex:240-246`): `{0, 1, 2, 6, 7, 8}` is an ideal
dependent set in `cycleGraph 10`. -/
theorem isIdealDependentSet_segments_example :
    IsIdealDependentSet 10 ({0, 1, 2, 6, 7, 8} : Finset (Fin 10)) := by
  rw [isIdealDependentSet_iff]
  refine ⟨⟨0, by decide⟩, by decide, ⟨0, by decide, 1, by decide, by decide⟩, ?_, ?_⟩
  · intro ⟨v, hv⟩ hiso
    have hmem : v ∈ ({0, 1, 2, 6, 7, 8} : Finset (Fin 10)) := hv
    fin_cases v <;> simp at hmem
    · exact hiso ⟨1, by decide⟩ (by simp only [SimpleGraph.induce_adj]; decide)
    · exact hiso ⟨0, by decide⟩ (by simp only [SimpleGraph.induce_adj]; decide)
    · exact hiso ⟨1, by decide⟩ (by simp only [SimpleGraph.induce_adj]; decide)
    · exact hiso ⟨7, by decide⟩ (by simp only [SimpleGraph.induce_adj]; decide)
    · exact hiso ⟨6, by decide⟩ (by simp only [SimpleGraph.induce_adj]; decide)
    · exact hiso ⟨7, by decide⟩ (by simp only [SimpleGraph.induce_adj]; decide)
  · rw [hasOddCycleGaps_iff]
    intro a t ha ht1 htm hout hin
    fin_cases a <;> simp at ha
    · exact absurd (by decide : (1 : Fin 10) ∈ ({0, 1, 2, 6, 7, 8} : Finset (Fin 10)))
        (by simpa using hout 1 le_rfl ht1)
    · exact absurd (by decide : (2 : Fin 10) ∈ ({0, 1, 2, 6, 7, 8} : Finset (Fin 10)))
        (by simpa using hout 1 le_rfl ht1)
    · interval_cases t
      · exact absurd hin (by decide)
      · exact absurd hin (by decide)
      · exact ⟨1, by omega⟩
      all_goals
        exact absurd (by decide : (6 : Fin 10) ∈ ({0, 1, 2, 6, 7, 8} : Finset (Fin 10)))
          (by simpa using hout 4 (by omega) (by omega))
    · exact absurd (by decide : (7 : Fin 10) ∈ ({0, 1, 2, 6, 7, 8} : Finset (Fin 10)))
        (by simpa using hout 1 le_rfl ht1)
    · exact absurd (by decide : (8 : Fin 10) ∈ ({0, 1, 2, 6, 7, 8} : Finset (Fin 10)))
        (by simpa using hout 1 le_rfl ht1)
    · interval_cases t
      · exact ⟨0, by omega⟩
      all_goals
        exact absurd (by decide : (0 : Fin 10) ∈ ({0, 1, 2, 6, 7, 8} : Finset (Fin 10)))
          (by simpa using hout 2 (by omega) (by omega))

end DependentAndIdealSets

/-! ### Section 4: Backward Distance to `S` and Even Induced Edge Count -/

section BackwardDistanceAndEvenEdges

open scoped Fin.CommRing

private lemma exists_back_mem {m : ℕ} [NeZero m] (S : Finset (Fin m)) (hne : S.Nonempty)
    (u : Fin m) : ∃ k : ℕ, u - (↑k : Fin m) ∈ S := by
  obtain ⟨s, hs⟩ := hne
  refine ⟨(u - s).1, ?_⟩
  have hcast : ((↑(u - s).1 : ℕ) : Fin m) = u - s := Fin.cast_val_eq_self (u - s)
  rw [hcast, sub_sub_cancel]
  exact hs

private def backDist {m : ℕ} [NeZero m] (S : Finset (Fin m)) (hne : S.Nonempty)
    (u : Fin m) : ℕ :=
  Nat.find (exists_back_mem S hne u)

private lemma backDist_spec {m : ℕ} [NeZero m] (S : Finset (Fin m)) (hne : S.Nonempty)
    (u : Fin m) : u - (↑(backDist S hne u) : Fin m) ∈ S :=
  Nat.find_spec (exists_back_mem S hne u)

private lemma backDist_min {m : ℕ} [NeZero m] (S : Finset (Fin m)) (hne : S.Nonempty)
    (u : Fin m) {r : ℕ} (hr : r < backDist S hne u) : u - (↑r : Fin m) ∉ S :=
  Nat.find_min (exists_back_mem S hne u) hr

private lemma backDist_lt {m : ℕ} [NeZero m] (S : Finset (Fin m)) (hne : S.Nonempty)
    (u : Fin m) : backDist S hne u < m := by
  have ⟨s, hs⟩ := hne
  have hle : backDist S hne u ≤ (u - s).1 := by
    refine Nat.find_min' (exists_back_mem S hne u) ?_
    have hcast : ((↑(u - s).1 : ℕ) : Fin m) = u - s := Fin.cast_val_eq_self (u - s)
    rw [hcast, sub_sub_cancel]
    exact hs
  exact lt_of_le_of_lt hle (u - s).2

private lemma backDist_eq_zero_of_mem {m : ℕ} [NeZero m] (S : Finset (Fin m)) (hne : S.Nonempty)
    {u : Fin m} (hu : u ∈ S) : backDist S hne u = 0 := by
  have hle : backDist S hne u ≤ 0 := Nat.find_min' (exists_back_mem S hne u) (by simpa using hu)
  omega

private lemma backDist_pos_of_notMem {m : ℕ} [NeZero m] (S : Finset (Fin m)) (hne : S.Nonempty)
    {u : Fin m} (hu : u ∉ S) : 1 ≤ backDist S hne u := by
  by_contra h
  have h0 : backDist S hne u = 0 := by omega
  have hmem := backDist_spec S hne u
  rw [h0] at hmem
  exact hu (by simpa using hmem)

private lemma backDist_eq_succ_sub_one {m : ℕ} [NeZero m] (S : Finset (Fin m)) (hne : S.Nonempty)
    {u : Fin m} (hu : u ∉ S) : backDist S hne u = backDist S hne (u - 1) + 1 := by
  have hle : backDist S hne u ≤ backDist S hne (u - 1) + 1 := by
    refine Nat.find_min' (exists_back_mem S hne u) ?_
    have hsub : u - (↑(backDist S hne (u - 1) + 1) : Fin m) =
        (u - 1) - (↑(backDist S hne (u - 1)) : Fin m) := by
      push_cast
      ring
    rw [hsub]
    exact backDist_spec S hne (u - 1)
  have hge : backDist S hne (u - 1) + 1 ≤ backDist S hne u := by
    by_contra hlt
    push Not at hlt
    have hpos : 1 ≤ backDist S hne u := backDist_pos_of_notMem S hne hu
    have hr : backDist S hne u - 1 < backDist S hne (u - 1) := by omega
    have hnot := backDist_min S hne (u - 1) hr
    have hsub : (u - 1) - (↑(backDist S hne u - 1) : Fin m) =
        u - (↑(backDist S hne u) : Fin m) := by
      have heq : (↑(backDist S hne u) : Fin m) =
          (↑(backDist S hne u - 1) : Fin m) + 1 := by
        have h1 : backDist S hne u = (backDist S hne u - 1) + 1 := by omega
        conv_lhs => rw [h1]
        push_cast
        rfl
      rw [heq]
      ring
    rw [hsub] at hnot
    exact hnot (backDist_spec S hne u)
  omega

private lemma odd_backDist_of_add_one_mem {m : ℕ} [NeZero m] (S : Finset (Fin m))
    (hne : S.Nonempty) (hgaps : HasOddCycleGaps m S) {u : Fin m} (hu : u ∉ S)
    (hu1 : u + 1 ∈ S) : Odd (backDist S hne u) := by
  let s := backDist S hne u
  let a : Fin m := u - (↑s : Fin m)
  have ha : a ∈ S := backDist_spec S hne u
  have hs1 : 1 ≤ s := backDist_pos_of_notMem S hne hu
  have hsm : s < m := backDist_lt S hne u
  have hout : ∀ r : ℕ, 1 ≤ r → r ≤ s → (⟨(a.1 + r) % m, Nat.mod_lt _ a.pos⟩ : Fin m) ∉ S := by
    intro r hr1 hrs
    rw [fin_mk_add_mod a.pos a r]
    have heq : a + (↑r : Fin m) = u - (↑(s - r) : Fin m) := by
      dsimp only [a]
      have hsr : (↑s : Fin m) = (↑(s - r) : Fin m) + (↑r : Fin m) := by
        have h1 : s = (s - r) + r := (Nat.sub_add_cancel hrs).symm
        conv_lhs => rw [h1]
        push_cast
        rfl
      rw [hsr]
      ring
    rw [heq]
    exact backDist_min S hne u (by omega)
  have hin : (⟨(a.1 + s + 1) % m, Nat.mod_lt _ a.pos⟩ : Fin m) ∈ S := by
    have heq : (⟨(a.1 + s + 1) % m, Nat.mod_lt _ a.pos⟩ : Fin m) = u + 1 := by
      have h1 : a.1 + s + 1 = a.1 + (s + 1) := by omega
      simp_rw [h1]
      rw [fin_mk_add_mod a.pos a (s + 1)]
      dsimp only [a]
      push_cast
      ring
    rw [heq]
    exact hu1
  exact (hasOddCycleGaps_iff.mp hgaps) a s ha hs1 hsm hout hin

private lemma card_edgeFinset_induce_cycleGraph {m : ℕ} (hm3 : 3 ≤ m) [NeZero m]
    (S : Finset (Fin m)) :
    ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).edgeFinset.card =
      (Finset.univ.filter fun v : Fin m ↦ v ∈ S ∧ v + 1 ∈ S).card := by
  classical
  have hm2 : 2 ≤ m := by omega
  symm
  refine Finset.card_bij
    (fun (v : Fin m) (hv : v ∈ Finset.univ.filter fun v : Fin m ↦ v ∈ S ∧ v + 1 ∈ S) ↦
      s(⟨v, (Finset.mem_filter.mp hv).2.1⟩, ⟨v + 1, (Finset.mem_filter.mp hv).2.2⟩))
    ?_ ?_ ?_
  · intro v hv
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
    exact (cycleGraph_adj_iff hm2 v (v + 1)).mpr (Or.inr rfl)
  · intro v₁ _ v₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact congrArg Subtype.val h1
    · have hv1 : v₁ = v₂ + 1 := congrArg Subtype.val h1
      have hv2 : v₁ + 1 = v₂ := congrArg Subtype.val h2
      have hstep : v₂ + 1 + 1 = v₂ := by rw [← hv1, hv2]
      have hcontra : v₂ - 1 = v₂ + 1 := (eq_sub_iff_add_eq.mpr hstep).symm
      exact False.elim (fin_sub_one_ne_add_one hm3 v₂ hcontra)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.induce_adj] at he
      rcases (cycleGraph_adj_iff hm2 x.1 y.1).mp he with hy | hy
      · have hx : y.1 + 1 = x.1 := by rw [hy, sub_add_cancel]
        refine ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, hx ▸ x.2⟩, ?_⟩
        rw [Sym2.eq_iff]
        right
        exact ⟨Subtype.ext rfl, Subtype.ext hx⟩
      · refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hy ▸ y.2⟩, ?_⟩
        rw [Sym2.eq_iff]
        left
        exact ⟨Subtype.ext rfl, Subtype.ext hy.symm⟩

/-- Lemma (`main_results.tex:249-256`): if `4 ≤ m`, `4 ∣ m`, and every gap outside a nonempty
subset `S ⊆ Fin m` has odd cardinality, then `cycleGraph m` induced on `S` has an even number
of edges. -/
theorem even_card_edgeFinset_induce_of_oddGaps {m : ℕ} {S : Finset (Fin m)}
    (hm4 : 4 ≤ m) (h4m : 4 ∣ m) (hne : S.Nonempty)
    (hgaps : HasOddCycleGaps m S) :
    Even ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).edgeFinset.card := by
  classical
  have : NeZero m := ⟨by omega⟩
  rw [card_edgeFinset_induce_cycleGraph (by omega)]
  let E := Finset.univ.filter fun v : Fin m ↦ v ∈ S ∧ v + 1 ∈ S
  let B := Finset.univ.filter fun v : Fin m ↦ v ∈ S ∧ v + 1 ∉ S
  let Ae := Finset.univ.filter fun v : Fin m ↦ v ∉ S ∧ Even (backDist S hne v)
  let Ao := Finset.univ.filter fun v : Fin m ↦ v ∉ S ∧ Odd (backDist S hne v)
  have hBAe_disj : Disjoint B Ae := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_filter.mp hv2).2.1 (Finset.mem_filter.mp hv1).2.1
  have hbij : (B ∪ Ae).card = Ao.card := by
    refine Finset.card_bij (fun v _ ↦ v + 1) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro v hv
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B, Ae, Ao] at hv ⊢
      rcases hv with ⟨hvS, hv1⟩ | ⟨hvS, heven⟩
      · refine ⟨hv1, ?_⟩
        rw [backDist_eq_succ_sub_one S hne hv1, add_sub_cancel_right,
          backDist_eq_zero_of_mem S hne hvS]
        exact ⟨0, by omega⟩
      · have hv1 : v + 1 ∉ S := fun h1 ↦
          Nat.not_even_iff_odd.mpr (odd_backDist_of_add_one_mem S hne hgaps hvS h1) heven
        refine ⟨hv1, ?_⟩
        rw [backDist_eq_succ_sub_one S hne hv1, add_sub_cancel_right]
        obtain ⟨k, hk⟩ := heven
        exact ⟨k, by omega⟩
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ao] at hw
      refine ⟨w - 1, ?_, sub_add_cancel w 1⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B, Ae]
      by_cases hw1 : w - 1 ∈ S
      · left
        exact ⟨hw1, by simpa [sub_add_cancel] using hw.1⟩
      · right
        refine ⟨hw1, ?_⟩
        have hstep := backDist_eq_succ_sub_one S hne hw.1
        obtain ⟨k, hk⟩ := hw.2
        exact ⟨k, by omega⟩
  have hpart_disj1 : Disjoint E (B ∪ Ae) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, E] at hv1
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B, Ae] at hv2
    rcases hv2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h hv1.2
    · exact h hv1.1
  have hpart_disj2 : Disjoint (E ∪ (B ∪ Ae)) Ao := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ao] at hv2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E, B, Ae] at hv1
    rcases hv1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hev⟩
    · exact hv2.1 h
    · exact hv2.1 h
    · exact Nat.not_even_iff_odd.mpr hv2.2 hev
  have hunion : E ∪ (B ∪ Ae) ∪ Ao = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      E, B, Ae, Ao]
    by_cases hv : v ∈ S
    · by_cases hv1 : v + 1 ∈ S
      · exact Or.inl (Or.inl ⟨hv, hv1⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨hv, hv1⟩))
    · rcases Nat.even_or_odd (backDist S hne v) with hev | hod
      · exact Or.inl (Or.inr (Or.inr ⟨hv, hev⟩))
      · exact Or.inr ⟨hv, hod⟩
  have hsum : E.card + (B ∪ Ae).card + Ao.card = m := by
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hpart_disj2, Finset.card_union_of_disjoint hpart_disj1,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  obtain ⟨q, rfl⟩ := h4m
  rw [hbij] at hsum
  have hle : Ao.card ≤ 2 * q := by omega
  have hE : E.card = (2 * q - Ao.card) + (2 * q - Ao.card) := by omega
  exact ⟨2 * q - Ao.card, by simpa [E] using hE⟩

/-- Lemma (`main_results.tex:249-256`): if `S` is an ideal dependent set in `cycleGraph m` for
`4 ≤ m` and `4 ∣ m`, then `cycleGraph m` induced on `S` has an even number of edges. -/
theorem even_card_edgeFinset_induce_of_ideal {m : ℕ} {S : Finset (Fin m)}
    (hm4 : 4 ≤ m) (h4m : 4 ∣ m) (hideal : IsIdealDependentSet m S) :
    Even ((SimpleGraph.cycleGraph m).induce (S : Set (Fin m))).edgeFinset.card :=
  even_card_edgeFinset_induce_of_oddGaps hm4 h4m hideal.1 hideal.2.2.2.2

end BackwardDistanceAndEvenEdges

/-! ### Section 5: Sharp Characterization of `copyUnion (cycleGraph m) S n` -/

section CycleCopyUnion

private def liftVert {m n : ℕ} (S : Finset (Fin m)) (j : Fin n) (v : Fin m) :
    {x : Fin m // x ∈ S} ⊕ (Fin n × {x : Fin m // x ∉ S}) :=
  if hv : v ∈ S then .inl ⟨v, hv⟩ else .inr (j, ⟨v, hv⟩)

private lemma liftVert_injective_of_ne {m n : ℕ} (S : Finset (Fin m)) (j : Fin n) {u v : Fin m}
    (huv : u ≠ v) : liftVert S j u ≠ liftVert S j v := by
  intro h
  unfold liftVert at h
  split_ifs at h with hu hv
  · exact huv (congrArg Subtype.val (Sum.inl.inj h))
  · exact huv (congrArg (fun p : Fin n × {x : Fin m // x ∉ S} ↦ p.2.1) (Sum.inr.inj h))

private lemma copyUnion_cycleGraph_neighborFinset_inr {m n : ℕ} (hm2 : 2 ≤ m) [NeZero m]
    (S : Finset (Fin m)) (j : Fin n) (u : {x : Fin m // x ∉ S}) :
    (copyUnion (SimpleGraph.cycleGraph m) S n).neighborFinset (.inr (j, u)) =
      {liftVert S j (u.1 - 1), liftVert S j (u.1 + 1)} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases x with w | ⟨j', w⟩
  · rw [copyUnion_adj_inr_inl, cycleGraph_adj_iff hm2]
    unfold liftVert
    constructor
    · rintro (h | h)
      · left
        have hmem : u.1 - 1 ∈ S := h ▸ w.2
        simp only [hmem, ↓reduceDIte]
        exact congrArg Sum.inl (Subtype.ext h)
      · right
        have hmem : u.1 + 1 ∈ S := h ▸ w.2
        simp only [hmem, ↓reduceDIte]
        exact congrArg Sum.inl (Subtype.ext h)
    · rintro (h | h)
      · split_ifs at h with hmem
        · left; exact congrArg Subtype.val (Sum.inl.inj h)
      · split_ifs at h with hmem
        · right; exact congrArg Subtype.val (Sum.inl.inj h)
  · rw [copyUnion_adj_inr_inr, cycleGraph_adj_iff hm2]
    unfold liftVert
    constructor
    · rintro ⟨rfl, h | h⟩
      · left
        have hmem : u.1 - 1 ∉ S := h ▸ w.2
        simp only [hmem, ↓reduceDIte]
        exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext h))
      · right
        have hmem : u.1 + 1 ∉ S := h ▸ w.2
        simp only [hmem, ↓reduceDIte]
        exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext h))
    · rintro (h | h)
      · split_ifs at h with hmem
        have hp := Sum.inr.inj h
        exact ⟨(Prod.ext_iff.mp hp).1.symm, Or.inl (congrArg Subtype.val (Prod.ext_iff.mp hp).2)⟩
      · split_ifs at h with hmem
        have hp := Sum.inr.inj h
        exact ⟨(Prod.ext_iff.mp hp).1.symm, Or.inr (congrArg Subtype.val (Prod.ext_iff.mp hp).2)⟩

private def branchFinset {m n : ℕ} (S : Finset (Fin m)) (w : Fin m) :
    Finset ({x : Fin m // x ∈ S} ⊕ (Fin n × {x : Fin m // x ∉ S})) :=
  if hw : w ∈ S then {.inl ⟨w, hw⟩}
  else Finset.univ.image fun j : Fin n ↦ .inr (j, ⟨w, hw⟩)

private lemma mem_branchFinset {m n : ℕ} (S : Finset (Fin m)) (w : Fin m)
    (x : {x : Fin m // x ∈ S} ⊕ (Fin n × {x : Fin m // x ∉ S})) :
    x ∈ branchFinset S w ↔
      (∃ hw : w ∈ S, x = .inl ⟨w, hw⟩) ∨ (∃ (j : Fin n) (hw : w ∉ S), x = .inr (j, ⟨w, hw⟩)) := by
  unfold branchFinset
  split_ifs with hw
  · simp only [Finset.mem_singleton]
    constructor
    · intro h; exact Or.inl ⟨hw, h⟩
    · rintro (⟨_, h⟩ | ⟨_, hnot, _⟩)
      · exact h
      · exact False.elim (hnot hw)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact Or.inr ⟨j, hw, rfl⟩
    · rintro (⟨hmem, _⟩ | ⟨j, _, rfl⟩)
      · exact False.elim (hw hmem)
      · exact ⟨j, rfl⟩

private lemma disjoint_branchFinset_of_ne {m n : ℕ} (S : Finset (Fin m)) {w₁ w₂ : Fin m}
    (hne : w₁ ≠ w₂) : Disjoint (branchFinset (n := n) S w₁) (branchFinset S w₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_branchFinset] at hx1 hx2
  rcases hx1 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hx2 with ⟨_, h⟩ | ⟨_, _, h⟩
  · exact hne (congrArg Subtype.val (Sum.inl.inj h))
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl h
  · exact hne (congrArg (fun p : Fin n × {x : Fin m // x ∉ S} ↦ p.2.1) (Sum.inr.inj h))

private lemma copyUnion_cycleGraph_neighborFinset_inl {m n : ℕ} (hm3 : 3 ≤ m) [NeZero m]
    (S : Finset (Fin m)) (v : {x : Fin m // x ∈ S}) :
    (copyUnion (SimpleGraph.cycleGraph m) S n).neighborFinset (.inl v) =
      (branchFinset S (v.1 - 1)).disjUnion (branchFinset S (v.1 + 1))
        (disjoint_branchFinset_of_ne S (fin_sub_one_ne_add_one hm3 v.1)) := by
  have hm2 : 2 ≤ m := by omega
  ext x
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_disjUnion, mem_branchFinset, mem_branchFinset]
  rcases x with u | ⟨j, u⟩
  · rw [copyUnion_adj_inl_inl, cycleGraph_adj_iff hm2]
    constructor
    · rintro (h | h)
      · left; left; exact ⟨h ▸ u.2, congrArg Sum.inl (Subtype.ext h)⟩
      · right; left; exact ⟨h ▸ u.2, congrArg Sum.inl (Subtype.ext h)⟩
    · rintro ((⟨_, h⟩ | ⟨_, _, h⟩) | (⟨_, h⟩ | ⟨_, _, h⟩))
      · left; exact congrArg Subtype.val (Sum.inl.inj h)
      · exact False.elim (Sum.inl_ne_inr h)
      · right; exact congrArg Subtype.val (Sum.inl.inj h)
      · exact False.elim (Sum.inl_ne_inr h)
  · rw [copyUnion_adj_inl_inr, cycleGraph_adj_iff hm2]
    constructor
    · rintro (h | h)
      · left; right; exact ⟨j, h ▸ u.2, congrArg Sum.inr (Prod.ext rfl (Subtype.ext h))⟩
      · right; right; exact ⟨j, h ▸ u.2, congrArg Sum.inr (Prod.ext rfl (Subtype.ext h))⟩
    · rintro ((⟨_, h⟩ | ⟨_, _, h⟩) | (⟨_, h⟩ | ⟨_, _, h⟩))
      · exact False.elim (Sum.inr_ne_inl h)
      · left
        exact congrArg (fun p : Fin n × {x : Fin m // x ∉ S} ↦ p.2.1) (Sum.inr.inj h)
      · exact False.elim (Sum.inr_ne_inl h)
      · right
        exact congrArg (fun p : Fin n × {x : Fin m // x ∉ S} ↦ p.2.1) (Sum.inr.inj h)

private lemma card_filter_fin_lt (n k : ℕ) (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ j.1 < k).card = k := by
  have hbij : ((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ j.1 < k).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) ?_
    intro r hr
    have hrk : r < k := Finset.mem_range.mp hr
    exact ⟨⟨r, lt_of_lt_of_le hrk hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma card_filter_fin_not_lt (n k : ℕ) (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun j : Fin n ↦ ¬ j.1 < k).card = n - k := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j : Fin n ↦ j.1 < k)
  rw [card_filter_fin_lt n k hk, Finset.card_univ, Fintype.card_fin] at hsum
  omega

private lemma cycle_inl_balance_arith (hl hr : Prop) [Decidable hl] [Decidable hr]
    {a b i₁ i₂ : Fin 2} (hne : a ≠ b) (q : ℕ) :
    (if hl then (if a = i₁ then 1 else 0) else (if a = i₁ then q + 1 else q)) +
    (if hr then (if b = i₁ then 1 else 0) else (if b = i₁ then q + 1 else q)) =
    (if hl then (if a = i₂ then 1 else 0) else (if a = i₂ then q + 1 else q)) +
    (if hr then (if b = i₂ then 1 else 0) else (if b = i₂ then q + 1 else q)) := by
  by_cases h1 : hl <;> by_cases h2 : hr <;>
    simp only [h1, h2, ↓reduceIte] <;>
    fin_cases a <;> fin_cases b <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all <;> omega

/-- Sufficient direction (`main_results.tex:262-287`): for odd `n`, `4 ≤ m`, `4 ∣ m`, and any
nonempty `S ⊆ Fin m` satisfying `HasOddCycleGaps m S`, `copyUnion (cycleGraph m) S n` admits a
neighborhood-balanced $2$-coloring. -/
private theorem admitsKNBC_copyUnion_cycleGraph_of_oddGaps {n m : ℕ} {S : Finset (Fin m)}
    (hodd : Odd n) (hm4 : 4 ≤ m) (h4m : 4 ∣ m) (hne : S.Nonempty)
    (hgaps : HasOddCycleGaps m S) :
    AdmitsKNBC (copyUnion (SimpleGraph.cycleGraph m) S n) 2 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨q, rfl⟩ := hodd
  let c : Fin m → Fin 2 := cycleGraphTwoNBC m
  let f : {x : Fin m // x ∈ S} ⊕ (Fin (2 * q + 1) × {x : Fin m // x ∉ S}) → Fin 2 :=
    Sum.elim (fun v ↦ c v.1) (fun p ↦
      if p.1.1 < q + 1 ∨ backDist S hne p.2.1 % 2 = 0 then c p.2.1 else 1 - c p.2.1)
  have hc_ne : ∀ v : Fin m, c (v - 1) ≠ c (v + 1) :=
    fun v ↦ cycleGraphTwoNBC_sub_one_ne_add_one hm4 h4m v
  have hf_lift_lt : ∀ (j : Fin (2 * q + 1)) (w : Fin m), j.1 < q + 1 →
      f (liftVert S j w) = c w := by
    intro j w hj
    unfold liftVert
    split_ifs with hw
    · rfl
    · dsimp only [f, Sum.elim_inr]
      split_ifs with h
      · rfl
      · exact False.elim (h (Or.inl hj))
  have hf_lift_even : ∀ (j : Fin (2 * q + 1)) (w : Fin m),
      (w ∉ S → backDist S hne w % 2 = 0) → f (liftVert S j w) = c w := by
    intro j w hev
    unfold liftVert
    split_ifs with hw
    · rfl
    · dsimp only [f, Sum.elim_inr]
      split_ifs with h
      · rfl
      · exact False.elim (h (Or.inr (hev hw)))
  have hf_lift_odd : ∀ (j : Fin (2 * q + 1)) (w : Fin m), ¬ j.1 < q + 1 →
      w ∉ S → backDist S hne w % 2 = 1 → f (liftVert S j w) = 1 - c w := by
    intro j w hj hw hoddw
    unfold liftVert
    simp only [hw, ↓reduceDIte, f, Sum.elim_inr]
    split_ifs with h
    · rcases h with h | h <;> omega
    · rfl
  refine (admitsKNBC_iff _ _).mpr ⟨f, (isKNBC_iff _).mpr ?_⟩
  intro x i₁ i₂
  rcases x with v | ⟨j, u⟩
  · have hbranch : ∀ (w : Fin m) (hoddw : w ∉ S → Odd (backDist S hne w)) (i : Fin 2),
        ((branchFinset (n := 2 * q + 1) S w).filter fun y ↦ f y = i).card =
          if w ∈ S then (if c w = i then 1 else 0)
          else (if c w = i then q + 1 else q) := by
      intro w hoddw i
      unfold branchFinset
      by_cases hw : w ∈ S
      · simp only [hw, ↓reduceDIte, ↓reduceIte, Finset.filter_singleton]
        by_cases hci : c w = i
        · have hf1 : f (.inl ⟨w, hw⟩) = i := hci
          simp [hf1, hci]
        · have hf1 : f (.inl ⟨w, hw⟩) ≠ i := hci
          simp [hf1, hci]
      · simp only [hw, ↓reduceDIte, ↓reduceIte]
        have hmod1 : backDist S hne w % 2 ≠ 0 := by
          obtain ⟨k, hk⟩ := hoddw hw
          omega
        have hinj : Function.Injective
            (fun j : Fin (2 * q + 1) ↦
              (Sum.inr (j, ⟨w, hw⟩) :
                {x : Fin m // x ∈ S} ⊕ (Fin (2 * q + 1) × {x : Fin m // x ∉ S}))) := by
          intro a b hab
          exact (Prod.ext_iff.mp (Sum.inr.inj hab)).1
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
        by_cases hci : c w = i
        · simp only [hci, ↓reduceIte]
          have hfilt : (Finset.univ.filter fun j : Fin (2 * q + 1) ↦
              f (.inr (j, ⟨w, hw⟩)) = i) =
              Finset.univ.filter fun j : Fin (2 * q + 1) ↦ j.1 < q + 1 := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Sum.elim_inr, hmod1,
              or_false, hci]
            split_ifs with hj
            · simp [hj]
            · simp [hj, fin2_sub_ne_self]
          rw [hfilt, card_filter_fin_lt (2 * q + 1) (q + 1) (by omega)]
        · simp only [hci, ↓reduceIte]
          have hci' : 1 - c w = i := by
            have := fin2_ne_iff_eq_sub.mp (Ne.symm hci)
            exact this.symm
          have hfilt : (Finset.univ.filter fun j : Fin (2 * q + 1) ↦
              f (.inr (j, ⟨w, hw⟩)) = i) =
              Finset.univ.filter fun j : Fin (2 * q + 1) ↦ ¬ j.1 < q + 1 := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Sum.elim_inr, hmod1,
              or_false]
            split_ifs with hj
            · simp [hj, hci]
            · simp [hj, hci']
          rw [hfilt, card_filter_fin_not_lt (2 * q + 1) (q + 1) (by omega)]
          omega
    have hodd_l : v.1 - 1 ∉ S → Odd (backDist S hne (v.1 - 1)) := fun h ↦
      odd_backDist_of_add_one_mem S hne hgaps h (by simp)
    have hodd_r : v.1 + 1 ∉ S → Odd (backDist S hne (v.1 + 1)) := fun h ↦ by
      rw [backDist_eq_succ_sub_one S hne h, add_sub_cancel_right,
        backDist_eq_zero_of_mem S hne v.2]
      exact ⟨0, by omega⟩
    have hcount : ∀ i : Fin 2, colorNeighborCount (copyUnion (cycleGraph m) S (2 * q + 1)) f i
        (.inl v) =
        (if v.1 - 1 ∈ S then (if c (v.1 - 1) = i then 1 else 0)
          else (if c (v.1 - 1) = i then q + 1 else q)) +
        (if v.1 + 1 ∈ S then (if c (v.1 + 1) = i then 1 else 0)
          else (if c (v.1 + 1) = i then q + 1 else q)) := by
      intro i
      rw [colorNeighborCount_eq_card_filter,
        copyUnion_cycleGraph_neighborFinset_inl (by omega) S v,
        Finset.filter_disjUnion, Finset.card_disjUnion,
        hbranch (v.1 - 1) hodd_l i, hbranch (v.1 + 1) hodd_r i]
    rw [hcount i₁, hcount i₂]
    exact cycle_inl_balance_arith (v.1 - 1 ∈ S) (v.1 + 1 ∈ S) (hc_ne v.1) q
  · rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter,
      copyUnion_cycleGraph_neighborFinset_inr (by omega) S j u]
    have hpair_ne : liftVert S j (u.1 - 1) ≠ liftVert S j (u.1 + 1) :=
      liftVert_injective_of_ne S j (fin_sub_one_ne_add_one (by omega) u.1)
    refine (card_filter_pair_fin2_eq_iff hpair_ne f).mpr ?_ i₁ i₂
    by_cases hj : j.1 < q + 1
    · rw [hf_lift_lt j (u.1 - 1) hj, hf_lift_lt j (u.1 + 1) hj]
      exact hc_ne u.1
    · rcases Nat.mod_two_eq_zero_or_one (backDist S hne u.1) with hev | hodd_u
      · have hl_not : u.1 - 1 ∉ S := fun hmem ↦ by
          have h1 := backDist_eq_succ_sub_one S hne u.2
          rw [backDist_eq_zero_of_mem S hne hmem] at h1
          omega
        have hr_not : u.1 + 1 ∉ S := fun hmem ↦ by
          obtain ⟨k, hk⟩ := odd_backDist_of_add_one_mem S hne hgaps u.2 hmem
          omega
        have hl_odd : backDist S hne (u.1 - 1) % 2 = 1 := by
          have h1 := backDist_eq_succ_sub_one S hne u.2
          omega
        have hr_odd : backDist S hne (u.1 + 1) % 2 = 1 := by
          have h1 := backDist_eq_succ_sub_one S hne hr_not
          rw [add_sub_cancel_right] at h1
          omega
        rw [hf_lift_odd j (u.1 - 1) hj hl_not hl_odd,
          hf_lift_odd j (u.1 + 1) hj hr_not hr_odd]
        intro heq
        have := congrArg (fun a : Fin 2 ↦ 1 - a) heq
        rw [fin2_sub_sub, fin2_sub_sub] at this
        exact hc_ne u.1 this
      · have hl_ev : u.1 - 1 ∉ S → backDist S hne (u.1 - 1) % 2 = 0 := fun _ ↦ by
          have h1 := backDist_eq_succ_sub_one S hne u.2
          omega
        have hr_ev : u.1 + 1 ∉ S → backDist S hne (u.1 + 1) % 2 = 0 := fun hnot ↦ by
          have h1 := backDist_eq_succ_sub_one S hne hnot
          rw [add_sub_cancel_right] at h1
          omega
        rw [hf_lift_even j (u.1 - 1) hl_ev, hf_lift_even j (u.1 + 1) hr_ev]
        exact hc_ne u.1

private lemma inr_opposite_colors {n m : ℕ} (hm3 : 3 ≤ m) [NeZero m] {S : Finset (Fin m)}
    {f : {x : Fin m // x ∈ S} ⊕ (Fin n × {x : Fin m // x ∉ S}) → Fin 2}
    (hf : IsKNBC (copyUnion (SimpleGraph.cycleGraph m) S n) f)
    (j : Fin n) {u : Fin m} (hu : u ∉ S) :
    f (liftVert S j (u + 1)) = 1 - f (liftVert S j (u - 1)) := by
  have hne : liftVert S j (u - 1) ≠ liftVert S j (u + 1) :=
    liftVert_injective_of_ne S j (fin_sub_one_ne_add_one hm3 u)
  have hbal : ∀ i₁ i₂ : Fin 2,
      (({liftVert S j (u - 1), liftVert S j (u + 1)} : Finset _).filter
        (fun y ↦ f y = i₁)).card =
      (({liftVert S j (u - 1), liftVert S j (u + 1)} : Finset _).filter
        (fun y ↦ f y = i₂)).card := by
    intro i₁ i₂
    have h := (isKNBC_iff _).mp hf (.inr (j, ⟨u, hu⟩)) i₁ i₂
    rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter,
      copyUnion_cycleGraph_neighborFinset_inr (by omega) S j ⟨u, hu⟩] at h
    exact h
  have hdiff : f (liftVert S j (u - 1)) ≠ f (liftVert S j (u + 1)) :=
    (card_filter_pair_fin2_eq_iff hne f).mp hbal
  exact (fin2_ne_iff_eq_sub.mp hdiff.symm)

private lemma branchFinset_card_filter_of_mono {n m : ℕ} (S : Finset (Fin m))
    (f : {x : Fin m // x ∈ S} ⊕ (Fin n × {x : Fin m // x ∉ S}) → Fin 2)
    {w : Fin m} (hw : w ∉ S) {c₀ : Fin 2}
    (hmono : ∀ j : Fin n, f (liftVert S j w) = c₀) (i : Fin 2) :
    ((branchFinset (n := n) S w).filter fun y ↦ f y = i).card = if c₀ = i then n else 0 := by
  unfold branchFinset
  simp only [hw, ↓reduceDIte]
  have hinj : Function.Injective
      (fun j : Fin n ↦
        (Sum.inr (j, ⟨w, hw⟩) : {x : Fin m // x ∈ S} ⊕ (Fin n × {x : Fin m // x ∉ S}))) := by
    intro a b hab
    exact (Prod.ext_iff.mp (Sum.inr.inj hab)).1
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  have hval : ∀ j : Fin n, f (.inr (j, ⟨w, hw⟩)) = c₀ := fun j ↦ by
    have h := hmono j
    unfold liftVert at h
    simpa only [hw, ↓reduceDIte] using h
  simp_rw [hval]
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma mono_endpoint_contradiction {n m : ℕ} (hn : 1 < n) (hm3 : 3 ≤ m) [NeZero m]
    {S : Finset (Fin m)}
    {f : {x : Fin m // x ∈ S} ⊕ (Fin n × {x : Fin m // x ∉ S}) → Fin 2}
    (hf : IsKNBC (copyUnion (SimpleGraph.cycleGraph m) S n) f)
    {u : Fin m} (hu : u ∈ S) (hu1 : u + 1 ∈ S) (hum1 : u - 1 ∉ S)
    (hmono : ∀ j₁ j₂ : Fin n, f (liftVert S j₁ (u - 1)) = f (liftVert S j₂ (u - 1))) :
    False := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let c₀ : Fin 2 := f (liftVert S j₀ (u - 1))
  have hmc : ∀ j : Fin n, f (liftVert S j (u - 1)) = c₀ := fun j ↦ hmono j j₀
  have heq := (isKNBC_iff _).mp hf (.inl ⟨u, hu⟩) c₀ (1 - c₀)
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter,
    copyUnion_cycleGraph_neighborFinset_inl hm3 S ⟨u, hu⟩,
    Finset.filter_disjUnion, Finset.filter_disjUnion,
    Finset.card_disjUnion, Finset.card_disjUnion,
    branchFinset_card_filter_of_mono S f hum1 hmc c₀,
    branchFinset_card_filter_of_mono S f hum1 hmc (1 - c₀)] at heq
  simp only [↓reduceIte, (fin2_sub_ne_self c₀).symm] at heq
  have hr_le : ((branchFinset (n := n) S (u + 1)).filter fun y ↦ f y = 1 - c₀).card ≤ 1 := by
    unfold branchFinset
    simp only [hu1, ↓reduceDIte]
    exact (Finset.card_filter_le _ _).trans (by simp)
  omega

private lemma mono_isolated_step {n m : ℕ} (hn : 0 < n) (hm3 : 3 ≤ m) [NeZero m]
    {S : Finset (Fin m)}
    {f : {x : Fin m // x ∈ S} ⊕ (Fin n × {x : Fin m // x ∉ S}) → Fin 2}
    (hf : IsKNBC (copyUnion (SimpleGraph.cycleGraph m) S n) f)
    {u : Fin m} (hu : u ∈ S) (hu1 : u + 1 ∉ S) (hum1 : u - 1 ∉ S)
    (hmono : ∀ j₁ j₂ : Fin n, f (liftVert S j₁ (u - 1)) = f (liftVert S j₂ (u - 1))) :
    ∀ j₁ j₂ : Fin n, f (liftVert S j₁ (u + 1)) = f (liftVert S j₂ (u + 1)) := by
  let j₀ : Fin n := ⟨0, hn⟩
  let c₀ : Fin 2 := f (liftVert S j₀ (u - 1))
  have hmc : ∀ j : Fin n, f (liftVert S j (u - 1)) = c₀ := fun j ↦ hmono j j₀
  have heq := (isKNBC_iff _).mp hf (.inl ⟨u, hu⟩) c₀ (1 - c₀)
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter,
    copyUnion_cycleGraph_neighborFinset_inl hm3 S ⟨u, hu⟩,
    Finset.filter_disjUnion, Finset.filter_disjUnion,
    Finset.card_disjUnion, Finset.card_disjUnion,
    branchFinset_card_filter_of_mono S f hum1 hmc c₀,
    branchFinset_card_filter_of_mono S f hum1 hmc (1 - c₀)] at heq
  simp only [↓reduceIte, (fin2_sub_ne_self c₀).symm] at heq
  have hcard_r : (branchFinset (n := n) S (u + 1)).card = n := by
    unfold branchFinset
    simp only [hu1, ↓reduceDIte]
    have hinj : Function.Injective
        (fun j : Fin n ↦
          (Sum.inr (j, ⟨u + 1, hu1⟩) : {x : Fin m // x ∈ S} ⊕ (Fin n × {x : Fin m // x ∉ S}))) :=
      fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle : ((branchFinset (n := n) S (u + 1)).filter fun y ↦ f y = 1 - c₀).card ≤ n :=
    (Finset.card_filter_le _ _).trans_eq hcard_r
  have hzero : ((branchFinset (n := n) S (u + 1)).filter fun y ↦ f y = c₀).card = 0 := by omega
  have hall : ∀ j : Fin n, f (liftVert S j (u + 1)) = 1 - c₀ := by
    intro j
    have hnot : f (.inr (j, ⟨u + 1, hu1⟩)) ≠ c₀ := by
      intro hc
      have hmem : (Sum.inr (j, ⟨u + 1, hu1⟩) :
          {x : Fin m // x ∈ S} ⊕ (Fin n × {x : Fin m // x ∉ S})) ∈
          (branchFinset (n := n) S (u + 1)).filter fun y ↦ f y = c₀ := by
        rw [Finset.mem_filter, mem_branchFinset]
        exact ⟨Or.inr ⟨j, hu1, rfl⟩, hc⟩
      have hpos : 0 < ((branchFinset (n := n) S (u + 1)).filter fun y ↦ f y = c₀).card :=
        Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    unfold liftVert
    simp only [hu1, ↓reduceDIte]
    exact fin2_ne_iff_eq_sub.mp hnot
  intro j₁ j₂
  rw [hall j₁, hall j₂]

section

open scoped Fin.CommRing

/-- Necessary direction (`main_results.tex:289-302`, generalized without condition (i)):
for `1 < n`, `3 ≤ m`, and a dependent set `S` in `cycleGraph m`, if `copyUnion (cycleGraph m) S n`
admits a $2$-NBC, then `HasOddCycleGaps m S`. -/
private theorem hasOddCycleGaps_of_admitsKNBC {n m : ℕ} {S : Finset (Fin m)}
    (hn : 1 < n) (hm3 : 3 ≤ m) (hdep : IsDependentSet (SimpleGraph.cycleGraph m) S)
    (hU : AdmitsKNBC (copyUnion (SimpleGraph.cycleGraph m) S n) 2) :
    HasOddCycleGaps m S := by
  have : NeZero m := ⟨by omega⟩
  rw [admitsKNBC_iff] at hU
  obtain ⟨f, hf⟩ := hU
  let Mono : Fin m → Prop :=
    fun v ↦ ∀ j₁ j₂ : Fin n, f (liftVert S j₁ v) = f (liftVert S j₂ v)
  have hmono_mem : ∀ v : Fin m, v ∈ S → Mono v := by
    intro v hv j₁ j₂
    unfold liftVert
    simp only [hv, ↓reduceDIte]
  rw [hasOddCycleGaps_iff]
  intro a t ha ht1 htm hout hin
  by_contra hnot_odd
  have heven : Even t := Nat.even_iff.mpr (by
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · exact h0
    · exact False.elim (hnot_odd ⟨t / 2, by omega⟩))
  obtain ⟨d, hd⟩ := heven
  have hout' : ∀ r : ℕ, 1 ≤ r → r ≤ t → a + (↑r : Fin m) ∉ S := fun r hr1 hrt ↦ by
    rw [← fin_mk_add_mod a.pos a r]
    exact hout r hr1 hrt
  have hmono_even : ∀ i : ℕ, i ≤ d → Mono (a + (↑(2 * i) : Fin m)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using hmono_mem a ha
    | succ i ih =>
      intro hid
      have hmid : a + (↑(2 * i + 1) : Fin m) ∉ S := hout' (2 * i + 1) (by omega) (by omega)
      have hprev : Mono (a + (↑(2 * i) : Fin m)) := ih (by omega)
      intro j₁ j₂
      have heq1 : a + (↑(2 * (i + 1)) : Fin m) = (a + (↑(2 * i + 1) : Fin m)) + 1 := by
        push_cast; ring
      have heq2 : (a + (↑(2 * i + 1) : Fin m)) - 1 = a + (↑(2 * i) : Fin m) := by
        push_cast; ring
      rw [heq1, inr_opposite_colors hm3 hf j₁ hmid, inr_opposite_colors hm3 hf j₂ hmid, heq2,
        hprev j₁ j₂]
  let w₀ : Fin m := a + (↑(t + 1) : Fin m)
  have hw₀ : w₀ ∈ S := by
    have hmk : (⟨(a.1 + t + 1) % m, Nat.mod_lt _ a.pos⟩ : Fin m) = w₀ := by
      have h1 : a.1 + t + 1 = a.1 + (t + 1) := by omega
      simp_rw [h1]
      exact fin_mk_add_mod a.pos a (t + 1)
    rwa [← hmk]
  have hw₀_m1_not : w₀ - 1 ∉ S := by
    have hsub : w₀ - 1 = a + (↑t : Fin m) := by
      dsimp only [w₀]; push_cast; ring
    rw [hsub]
    exact hout' t ht1 le_rfl
  have hw₀_m1_mono : Mono (w₀ - 1) := by
    have hsub : w₀ - 1 = a + (↑(2 * d) : Fin m) := by
      dsimp only [w₀]
      have ht2 : t = 2 * d := by omega
      rw [ht2]; push_cast; ring
    rw [hsub]
    exact hmono_even d le_rfl
  have hex_adj_pair : ∃ k : ℕ, w₀ + (↑k : Fin m) ∈ S ∧ w₀ + (↑(k + 1) : Fin m) ∈ S := by
    obtain ⟨u, hu, v, hv, huv⟩ := (isDependentSet_iff).mp hdep
    have hpair : ∃ x : Fin m, x ∈ S ∧ x + 1 ∈ S := by
      rcases (cycleGraph_adj_iff (by omega) u v).mp huv with rfl | rfl
      · exact ⟨u - 1, hv, by simpa using hu⟩
      · exact ⟨u, hu, hv⟩
    obtain ⟨x, hx, hx1⟩ := hpair
    refine ⟨(x - w₀).1, ?_, ?_⟩
    · have hcast : ((↑(x - w₀).1 : ℕ) : Fin m) = x - w₀ := Fin.cast_val_eq_self (x - w₀)
      rw [hcast, add_sub_cancel]
      exact hx
    · push_cast
      rw [← add_assoc, add_sub_cancel]
      exact hx1
  classical
  let k := Nat.find hex_adj_pair
  have hk_spec : w₀ + (↑k : Fin m) ∈ S ∧ w₀ + (↑(k + 1) : Fin m) ∈ S :=
    Nat.find_spec hex_adj_pair
  have hk_min : ∀ r < k, ¬ (w₀ + (↑r : Fin m) ∈ S ∧ w₀ + (↑(r + 1) : Fin m) ∈ S) :=
    fun r hr ↦ Nat.find_min hex_adj_pair hr
  have hinv : ∀ r ≤ k,
      Mono (w₀ + (↑r : Fin m) - 1) ∧ Mono (w₀ + (↑r : Fin m)) ∧
        (w₀ + (↑r : Fin m) ∈ S → w₀ + (↑r : Fin m) - 1 ∉ S) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simpa using hw₀_m1_mono, by simpa using hmono_mem w₀ hw₀, fun _ ↦ ?_⟩
      simpa using hw₀_m1_not
    | succ r ih =>
      intro hrk
      have hlt : r < k := by omega
      obtain ⟨hml, hmu, hnot⟩ := ih (by omega)
      let u : Fin m := w₀ + (↑r : Fin m)
      have hstep_eq : w₀ + (↑(r + 1) : Fin m) = u + 1 := by
        dsimp only [u]; push_cast; ring
      have hsub_eq : w₀ + (↑(r + 1) : Fin m) - 1 = u := by
        rw [hstep_eq, add_sub_cancel_right]
      rw [hsub_eq, hstep_eq]
      refine ⟨hmu, ?_, fun hu1 hu ↦ hk_min r hlt ⟨hu, by rwa [hstep_eq]⟩⟩
      by_cases hu : u ∈ S
      · have hu1 : u + 1 ∉ S := fun h1 ↦ hk_min r hlt ⟨hu, by rwa [hstep_eq]⟩
        exact mono_isolated_step (by omega) hm3 hf hu hu1 (hnot hu) hml
      · intro j₁ j₂
        rw [inr_opposite_colors hm3 hf j₁ hu, inr_opposite_colors hm3 hf j₂ hu, hml j₁ j₂]
  obtain ⟨hml_k, _, hnot_k⟩ := hinv k le_rfl
  have hk1 : w₀ + (↑k : Fin m) + 1 ∈ S := by
    have : w₀ + (↑k : Fin m) + 1 = w₀ + (↑(k + 1) : Fin m) := by push_cast; ring
    rw [this]
    exact hk_spec.2
  exact mono_endpoint_contradiction hn hm3 hf hk_spec.1 hk1 (hnot_k hk_spec.1) hml_k

end

/-- Sharp repaired Theorem (`\label{th: unionoverdepsetcycle}`, `main_results.tex:259-261`):
for odd `n > 1`, `4 ≤ m` with `4 ∣ m`, and any nonempty dependent set `S ⊆ Fin m`,
`copyUnion (cycleGraph m) S n` admits a $2$-NBC if and only if `HasOddCycleGaps m S`. -/
theorem admitsKNBC_copyUnion_cycleGraph_iff {n m : ℕ} {S : Finset (Fin m)}
    (hn : 1 < n) (hodd : Odd n) (hm4 : 4 ≤ m) (h4m : 4 ∣ m)
    (hne : S.Nonempty)
    (hdep : IsDependentSet (SimpleGraph.cycleGraph m) S) :
    AdmitsKNBC (copyUnion (SimpleGraph.cycleGraph m) S n) 2 ↔ HasOddCycleGaps m S :=
  ⟨hasOddCycleGaps_of_admitsKNBC hn (by omega) hdep,
   admitsKNBC_copyUnion_cycleGraph_of_oddGaps hodd hm4 h4m hne⟩

/-- Sufficiency corollary for ideal dependent sets:
for any odd `n`, `4 ≤ m`, `4 ∣ m`, and any ideal dependent set `S` in `cycleGraph m`,
`copyUnion (cycleGraph m) S n` admits a $2$-NBC. -/
theorem admitsKNBC_copyUnion_cycleGraph_of_ideal {n m : ℕ} {S : Finset (Fin m)}
    (hodd : Odd n) (hm4 : 4 ≤ m) (h4m : 4 ∣ m)
    (hideal : IsIdealDependentSet m S) :
    AdmitsKNBC (copyUnion (SimpleGraph.cycleGraph m) S n) 2 :=
  admitsKNBC_copyUnion_cycleGraph_of_oddGaps hodd hm4 h4m hideal.1 hideal.2.2.2.2

end CycleCopyUnion

/-! ### Section 6: Counterexamples for `\label{th: unionoverdepsetcycle}` -/

section ErrataCounterexamples

/-- Isomorphism `copyUnion G S 1 ≃g G`: taking `1` copy of `G` identified along `S` recovers
`G`. -/
def copyUnion_one_iso {V : Type*} (G : SimpleGraph V) (S : Finset V) [DecidablePred (· ∈ S)] :
    copyUnion G S 1 ≃g G where
  toFun := Sum.elim (fun u ↦ u.1) (fun p ↦ p.2.1)
  invFun v := if hv : v ∈ S then .inl ⟨v, hv⟩ else .inr (0, ⟨v, hv⟩)
  left_inv x := by
    rcases x with u | ⟨i, u⟩
    · simp [u.2]
    · simp only [Sum.elim_inr, u.2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, and_true]
      exact Subsingleton.elim 0 i
  right_inv v := by
    by_cases hv : v ∈ S <;> simp [hv]
  map_rel_iff' := by
    intro x y
    rcases x with u | ⟨i, u⟩ <;> rcases y with v | ⟨j, v⟩
    · exact copyUnion_adj_inl_inl.symm
    · exact copyUnion_adj_inl_inr.symm
    · exact copyUnion_adj_inr_inl.symm
    · dsimp only [Equiv.coe_fn_mk, Sum.elim_inr]
      rw [copyUnion_adj_inr_inr]
      simp [Subsingleton.elim i j]

/-- Formalization note 1 on `\label{th: unionoverdepsetcycle}` (`main_results.tex:259-261`): at
`n = 1` (which is odd), `S = {0, 1}` in `cycleGraph 4` is a nonempty proper dependent set that is
not ideal, yet `copyUnion (cycleGraph 4) S 1 ≃g cycleGraph 4` admits a $2$-NBC. -/
theorem cycle_union_n_one_counterexample :
    let S : Finset (Fin 4) := {0, 1}
    S.Nonempty ∧ S ≠ Finset.univ ∧ IsDependentSet (SimpleGraph.cycleGraph 4) S ∧
      Odd 1 ∧ 4 ∣ 4 ∧ ¬ IsIdealDependentSet 4 S ∧
      AdmitsKNBC (copyUnion (SimpleGraph.cycleGraph 4) S 1) 2 := by
  dsimp only
  refine ⟨⟨0, by decide⟩, by decide, ⟨0, by decide, 1, by decide, by decide⟩,
    ⟨0, by omega⟩, dvd_refl 4, ?_, ?_⟩
  · intro hideal
    have hgaps := (hasOddCycleGaps_iff).mp hideal.2.2.2.2
    have hodd2 : Odd 2 := hgaps 1 2 (by decide) (by omega) (by omega)
      (fun r hr1 hr2 ↦ by interval_cases r <;> decide) (by decide)
    obtain ⟨k, hk⟩ := hodd2
    omega
  · exact (admitsKNBC_iso_iff (copyUnion_one_iso (SimpleGraph.cycleGraph 4) {0, 1}) 2).mpr
      (admitsKNBC_cycleGraph_of_four_dvd le_rfl (dvd_refl 4))

/-- Formalization note 2 on `\label{th: unionoverdepsetcycle}` (`main_results.tex:259-261`): even
for odd `n > 1`, condition (i) (no isolated vertices in `C_m<S>`) is unnecessary. At `n = 3`,
`m = 8`, and `S = {0, 1, 2, 4}`, vertex `4` is isolated in `C_8<S>` (so
`¬ IsIdealDependentSet 8 S`), yet `copyUnion (cycleGraph 8) S 3` admits a $2$-NBC. -/
theorem cycle_union_cond_i_counterexample :
    let S : Finset (Fin 8) := {0, 1, 2, 4}
    1 < 3 ∧ Odd 3 ∧ 4 ∣ 8 ∧ S.Nonempty ∧ S ≠ Finset.univ ∧
      IsDependentSet (SimpleGraph.cycleGraph 8) S ∧ ¬ IsIdealDependentSet 8 S ∧
      AdmitsKNBC (copyUnion (SimpleGraph.cycleGraph 8) S 3) 2 := by
  dsimp only
  have hne : ({0, 1, 2, 4} : Finset (Fin 8)).Nonempty := ⟨0, by decide⟩
  have hproper : ({0, 1, 2, 4} : Finset (Fin 8)) ≠ Finset.univ := by decide
  have hdep : IsDependentSet (SimpleGraph.cycleGraph 8) ({0, 1, 2, 4} : Finset (Fin 8)) :=
    ⟨0, by decide, 1, by decide, by decide⟩
  have hnot_ideal : ¬ IsIdealDependentSet 8 ({0, 1, 2, 4} : Finset (Fin 8)) := by
    intro hideal
    have h4not := hideal.2.2.2.1 ⟨4, by decide⟩
    apply h4not
    intro ⟨w, hw⟩ hadj
    simp only [SimpleGraph.induce_adj] at hadj
    have hmem : w ∈ ({0, 1, 2, 4} : Finset (Fin 8)) := hw
    fin_cases w <;> simp at hmem <;> exact absurd hadj (by decide)
  have hodd_gaps : HasOddCycleGaps 8 ({0, 1, 2, 4} : Finset (Fin 8)) := by
    rw [hasOddCycleGaps_iff]
    intro a t ha ht1 htm hout hin
    fin_cases a <;> simp at ha
    · exact absurd (by decide : (1 : Fin 8) ∈ ({0, 1, 2, 4} : Finset (Fin 8)))
        (by simpa using hout 1 le_rfl ht1)
    · exact absurd (by decide : (2 : Fin 8) ∈ ({0, 1, 2, 4} : Finset (Fin 8)))
        (by simpa using hout 1 le_rfl ht1)
    · interval_cases t
      · exact ⟨0, by omega⟩
      all_goals
        exact absurd (by decide : (4 : Fin 8) ∈ ({0, 1, 2, 4} : Finset (Fin 8)))
          (by simpa using hout 2 (by omega) (by omega))
    · interval_cases t
      · exact absurd hin (by decide)
      · exact absurd hin (by decide)
      · exact ⟨1, by omega⟩
      all_goals
        exact absurd (by decide : (0 : Fin 8) ∈ ({0, 1, 2, 4} : Finset (Fin 8)))
          (by simpa using hout 4 (by omega) (by omega))
  exact ⟨by omega, ⟨1, by omega⟩, ⟨2, by omega⟩, hne, hproper, hdep, hnot_ideal,
    (admitsKNBC_copyUnion_cycleGraph_iff (by omega) ⟨1, by omega⟩ (by omega) ⟨2, by omega⟩
      hne hdep).mpr hodd_gaps⟩

end ErrataCounterexamples

end Papers.arxiv_2509_06003
