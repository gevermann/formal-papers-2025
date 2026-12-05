module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek, "From Dynamic
   Programs to Greedy Algorithms", arXiv:2508.00776, https://arxiv.org/abs/2508.00776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 2: Interval Scheduling — From Dynamic Programming to Greedy

This file formalizes Sections 2.1 and 2.2 of Dieter van Melkebeek, *From Dynamic Programs to
Greedy Algorithms* (`arXiv:2508.00776`, `main.tex`, Section 2):

- The value version of **Interval Scheduling** (`main.tex:162-168`) and the argument version
  of **Unit-Value Interval Scheduling** (`main.tex:256-262`) on nonempty half-open intervals
  $I_i = [s_i, f_i) \subseteq \mathbb{R}$.
- Equations `\eqref{eq:is:OPT}`, `\eqref{eq:is:bellman}`, and `\eqref{eq:is:next}`, together
  with bottom-up Algorithm 1 (`alg:is`, `main.tex:219-229`) and solution-retrieval Algorithm 2
  (`alg:is:retrieval`, `main.tex:236-249`).
- Derivation of the unit-value greedy strategy from the Bellman equations: equations
  `\eqref{eq:is:bellman:rewritten}` through `\eqref{eq:is:star}` (`main.tex:265-292`) and
  correctness of Algorithm 3 (`alg:uis`, `main.tex:294-306`), proved directly via the
  DP-derived Bellman expansion.

The DP subinstance complexity bounds across component orderings (Figure 1, ESTF, EFTF, and
Figure 2 from Sections 2.1 and 2.3) are formalized in `IntervalSchedulingOrders.lean`.
-/

public section

namespace Papers.arxiv_2508_00776

/-! ### Half-open intervals, compatibility, and optimal values -/

/-- The half-open interval $I_i = [s_i, f_i) \subseteq \mathbb{R}$ (`main.tex:165`). -/
def intervalSet {n : ℕ} (s f : Fin n → ℝ) (i : Fin n) : Set ℝ :=
  Set.Ico (s i) (f i)

/-- A subset $S \subseteq [n]$ is compatible if its intervals are pairwise disjoint
(`main.tex:167, 261`). -/
def IsCompatible {n : ℕ} (s f : Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  (S : Set (Fin n)).Pairwise fun i j ↦ Disjoint (intervalSet s f i) (intervalSet s f j)

/-- Total value $\sum_{i \in S} v_i$ of a selection $S$ (`main.tex:167`). -/
def intervalValue {n : ℕ} (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, v i

/-- The suffix $\{j \in \mathrm{Fin}\,n \mid i \le j\}$ for $i \in \mathrm{Fin}\,(n + 1)$. -/
def suffixFinset {n : ℕ} (i : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val

@[simp]
theorem mem_suffixFinset {n : ℕ} {i : Fin (n + 1)} {j : Fin n} :
    j ∈ suffixFinset i ↔ i.val ≤ j.val := by
  simp [suffixFinset]

@[simp]
theorem suffixFinset_zero (n : ℕ) : suffixFinset (0 : Fin (n + 1)) = Finset.univ := by
  ext j; simp

@[simp]
theorem suffixFinset_last (n : ℕ) : suffixFinset (Fin.last n) = ∅ := by
  ext j
  simp only [mem_suffixFinset, Fin.val_last, Finset.notMem_empty, iff_false, not_le]
  exact j.isLt

theorem suffixFinset_antitone {n : ℕ} : Antitone (@suffixFinset n) := by
  intro a b hab j hj
  simp only [mem_suffixFinset] at hj ⊢
  exact le_trans hab hj

theorem intervalSet_disjoint_iff {n : ℕ} {s f : Fin n → ℝ} (hsf : ∀ i, s i < f i)
    {i j : Fin n} :
    Disjoint (intervalSet s f i) (intervalSet s f j) ↔ f i ≤ s j ∨ f j ≤ s i := by
  unfold intervalSet
  rw [Set.Ico_disjoint_Ico]
  constructor
  · intro h
    rcases le_total (f i) (f j) with hle | hle
    · rw [min_eq_left hle] at h
      rcases le_total (s i) (s j) with hs | hs
      · rw [max_eq_right hs] at h; exact Or.inl h
      · rw [max_eq_left hs] at h; exact absurd h (not_le_of_gt (hsf i))
    · rw [min_eq_right hle] at h
      rcases le_total (s i) (s j) with hs | hs
      · rw [max_eq_right hs] at h; exact absurd h (not_le_of_gt (hsf j))
      · rw [max_eq_left hs] at h; exact Or.inr h
  · intro h
    rcases h with h | h
    · exact le_trans (min_le_left _ _) (le_trans h (le_max_right _ _))
    · exact le_trans (min_le_right _ _) (le_trans h (le_max_left _ _))

theorem intervalSet_disjoint_of_le_start {n : ℕ} {s f : Fin n → ℝ} (hsf : ∀ i, s i < f i)
    {i j : Fin n} (hs : s i ≤ s j) :
    Disjoint (intervalSet s f i) (intervalSet s f j) ↔ f i ≤ s j := by
  rw [intervalSet_disjoint_iff hsf]
  constructor
  · rintro (h | h)
    · exact h
    · exfalso; linarith [hsf j]
  · exact Or.inl

theorem intervalSet_disjoint_of_le_finish {n : ℕ} {s f : Fin n → ℝ} (hsf : ∀ i, s i < f i)
    {i j : Fin n} (hf : f i ≤ f j) :
    Disjoint (intervalSet s f i) (intervalSet s f j) ↔ f i ≤ s j := by
  rw [intervalSet_disjoint_iff hsf]
  constructor
  · rintro (h | h)
    · exact h
    · exfalso; linarith [hsf i]
  · exact Or.inl

@[simp]
theorem isCompatible_empty {n : ℕ} (s f : Fin n → ℝ) : IsCompatible s f ∅ := by
  simp [IsCompatible]

@[simp]
theorem isCompatible_singleton {n : ℕ} (s f : Fin n → ℝ) (i : Fin n) :
    IsCompatible s f {i} := by
  simp [IsCompatible]

theorem IsCompatible.subset {n : ℕ} {s f : Fin n → ℝ} {S T : Finset (Fin n)}
    (hT : IsCompatible s f T) (hST : S ⊆ T) : IsCompatible s f S :=
  hT.mono (Finset.coe_subset.mpr hST)

theorem isCompatible_insert {n : ℕ} {s f : Fin n → ℝ} {i : Fin n} {S : Finset (Fin n)} :
    IsCompatible s f (insert i S) ↔
      IsCompatible s f S ∧
        ∀ j ∈ S, j ≠ i → Disjoint (intervalSet s f i) (intervalSet s f j) := by
  unfold IsCompatible
  rw [Finset.coe_insert, Set.pairwise_insert]
  constructor
  · rintro ⟨hS, hi⟩
    refine ⟨hS, fun j hj hji ↦ (hi j hj hji.symm).1⟩
  · rintro ⟨hS, hi⟩
    refine ⟨hS, fun j hj hij ↦ ⟨hi j hj (Ne.symm hij), (hi j hj (Ne.symm hij)).symm⟩⟩

@[simp]
theorem intervalValue_empty {n : ℕ} (v : Fin n → ℝ) : intervalValue v ∅ = 0 := by
  simp [intervalValue]

theorem intervalValue_insert {n : ℕ} (v : Fin n → ℝ) {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∉ S) : intervalValue v (insert i S) = v i + intervalValue v S := by
  simp [intervalValue, Finset.sum_insert hi]

theorem intervalValue_ones {n : ℕ} (S : Finset (Fin n)) :
    intervalValue (fun _ ↦ (1 : ℝ)) S = (S.card : ℝ) := by
  simp [intervalValue]

theorem intervalValue_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin n)) : 0 ≤ intervalValue v S :=
  Finset.sum_nonneg fun i _ ↦ hv i

/-- Optimal total value over compatible subsets $S \subseteq J$ (`main.tex:167`). -/
noncomputable def intervalOptSubset {n : ℕ} (s f v : Fin n → ℝ) (J : Finset (Fin n)) : ℝ := by
  classical
  exact (J.powerset.filter (IsCompatible s f)).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset J, isCompatible_empty s f⟩⟩
    (intervalValue v)

/-- Optimal value `OPT(i)` for the suffix instance $x_i, \dots, x_n$
(`eq:is:OPT`, `main.tex:201-203`). -/
noncomputable def intervalOpt {n : ℕ} (s f v : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  intervalOptSubset s f v (suffixFinset i)

theorem intervalOptSubset_spec {n : ℕ} (s f v : Fin n → ℝ) (J : Finset (Fin n)) :
    IsGreatest ((intervalValue v) '' {S : Finset (Fin n) | S ⊆ J ∧ IsCompatible s f S})
      (intervalOptSubset s f v J) := by
  classical
  unfold intervalOptSubset
  set F := J.powerset.filter (IsCompatible s f)
  have hF : F.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset J, isCompatible_empty s f⟩⟩
  constructor
  · obtain ⟨S, hSF, hSval⟩ := Finset.exists_mem_eq_sup' hF (intervalValue v)
    rw [Finset.mem_filter, Finset.mem_powerset] at hSF
    exact ⟨S, hSF, hSval.symm⟩
  · rintro _ ⟨S, ⟨hSJ, hSc⟩, rfl⟩
    exact Finset.le_sup' (intervalValue v)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSJ, hSc⟩)

theorem intervalValue_le_intervalOptSubset {n : ℕ} {s f v : Fin n → ℝ} {J S : Finset (Fin n)}
    (hSJ : S ⊆ J) (hSc : IsCompatible s f S) :
    intervalValue v S ≤ intervalOptSubset s f v J :=
  (intervalOptSubset_spec s f v J).2 ⟨S, ⟨hSJ, hSc⟩, rfl⟩

theorem exists_compatible_eq_intervalOptSubset {n : ℕ} (s f v : Fin n → ℝ)
    (J : Finset (Fin n)) :
    ∃ S : Finset (Fin n), S ⊆ J ∧ IsCompatible s f S ∧
      intervalValue v S = intervalOptSubset s f v J := by
  obtain ⟨S, ⟨hSJ, hSc⟩, hval⟩ := (intervalOptSubset_spec s f v J).1
  exact ⟨S, hSJ, hSc, hval⟩

theorem intervalOptSubset_mono {n : ℕ} (s f v : Fin n → ℝ) {J₁ J₂ : Finset (Fin n)}
    (h : J₁ ⊆ J₂) : intervalOptSubset s f v J₁ ≤ intervalOptSubset s f v J₂ := by
  obtain ⟨S, hSJ, hSc, hval⟩ := exists_compatible_eq_intervalOptSubset s f v J₁
  rw [← hval]
  exact intervalValue_le_intervalOptSubset (hSJ.trans h) hSc

@[simp]
theorem intervalOptSubset_empty {n : ℕ} (s f v : Fin n → ℝ) :
    intervalOptSubset s f v ∅ = 0 := by
  obtain ⟨S, hSe, _, hval⟩ := exists_compatible_eq_intervalOptSubset s f v ∅
  rw [Finset.subset_empty.mp hSe, intervalValue_empty] at hval
  exact hval.symm

theorem intervalOptSubset_nonneg {n : ℕ} (s f v : Fin n → ℝ) (J : Finset (Fin n)) :
    0 ≤ intervalOptSubset s f v J := by
  have h := intervalValue_le_intervalOptSubset (s := s) (f := f) (v := v)
    (Finset.empty_subset J) (isCompatible_empty s f)
  simpa using h

theorem intervalOptSubset_comp_perm {n : ℕ} (s f v : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (J : Finset (Fin n)) :
    intervalOptSubset (s ∘ σ) (f ∘ σ) (v ∘ σ) J =
      intervalOptSubset s f v (J.image σ) := by
  apply le_antisymm
  · obtain ⟨S, hSJ, hSc, hval⟩ :=
      exists_compatible_eq_intervalOptSubset (s ∘ σ) (f ∘ σ) (v ∘ σ) J
    rw [← hval]
    have hImgSub : S.image σ ⊆ J.image σ := Finset.image_subset_image hSJ
    have hImgComp : IsCompatible s f (S.image σ) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h ↦ hxy (congrArg σ h)
      exact hSc (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
    have hSum : intervalValue v (S.image σ) = intervalValue (v ∘ σ) S := by
      simp [intervalValue, Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
    rw [← hSum]
    exact intervalValue_le_intervalOptSubset hImgSub hImgComp
  · obtain ⟨S, hSJ, hSc, hval⟩ :=
      exists_compatible_eq_intervalOptSubset s f v (J.image σ)
    rw [← hval]
    set S' := S.image σ.symm
    have hSub : S' ⊆ J := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (hSJ hx) with ⟨b, hb, rfl⟩
      simpa using hb
    have hComp : IsCompatible (s ∘ σ) (f ∘ σ) S' := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h ↦ hab (congrArg σ.symm h)
      simpa [intervalSet] using hSc (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
    have hSum : intervalValue (v ∘ σ) S' = intervalValue v S := by
      simp only [S', intervalValue, Function.comp_apply]
      rw [Finset.sum_image (fun a _ b _ h ↦ σ.symm.injective h)]
      refine Finset.sum_congr rfl fun x _ ↦ by simp
    rw [← hSum]
    exact intervalValue_le_intervalOptSubset hSub hComp

theorem intervalOpt_spec {n : ℕ} (s f v : Fin n → ℝ) (i : Fin (n + 1)) :
    IsGreatest
      ((intervalValue v) '' {S : Finset (Fin n) | S ⊆ suffixFinset i ∧ IsCompatible s f S})
      (intervalOpt s f v i) :=
  intervalOptSubset_spec s f v (suffixFinset i)

theorem intervalOpt_zero_eq_univ {n : ℕ} (s f v : Fin n → ℝ) :
    intervalOpt s f v 0 = intervalOptSubset s f v Finset.univ := by
  simp [intervalOpt]

@[simp]
theorem intervalOpt_last {n : ℕ} (s f v : Fin n → ℝ) :
    intervalOpt s f v (Fin.last n) = 0 := by
  simp [intervalOpt]

/-- `OPT(i)` is non-increasing in `i` (`main.tex:289`). -/
theorem intervalOpt_antitone {n : ℕ} (s f v : Fin n → ℝ) :
    Antitone (intervalOpt s f v) :=
  fun _ _ h ↦ intervalOptSubset_mono s f v (suffixFinset_antitone h)

theorem intervalOpt_nonneg {n : ℕ} (s f v : Fin n → ℝ) (i : Fin (n + 1)) :
    0 ≤ intervalOpt s f v i :=
  intervalOptSubset_nonneg s f v (suffixFinset i)

/-! ### `next(i)`, Bellman equations, and Algorithms 1 & 2 (`main.tex:204-249`) -/

/-- $\mathrm{next}(i) = \min \{k \in \{i, \dots, n + 1\} : s_k \ge f_i\}$ with sentinel
$s_{n+1} = \infty$ (`eq:is:next`, `main.tex:212-215`). -/
noncomputable def nextInterval {n : ℕ} (s f : Fin n → ℝ) (i : Fin n) : Fin (n + 1) := by
  classical
  exact if h : (Finset.univ.filter fun k : Fin n ↦ i.val ≤ k.val ∧ f i ≤ s k).Nonempty then
    ((Finset.univ.filter fun k : Fin n ↦ i.val ≤ k.val ∧ f i ≤ s k).min' h).castSucc
  else Fin.last n

theorem nextInterval_le_iff {n : ℕ} {s f : Fin n → ℝ} (hsf : ∀ j, s j < f j)
    (hs : Monotone s) (i j : Fin n) :
    (nextInterval s f i).val ≤ j.val ↔ f i ≤ s j := by
  classical
  unfold nextInterval
  split_ifs with h
  · set compat := Finset.univ.filter fun k : Fin n ↦ i.val ≤ k.val ∧ f i ≤ s k
    set m := compat.min' h
    have hm : i.val ≤ m.val ∧ f i ≤ s m := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    simp only [Fin.val_castSucc]
    constructor
    · intro hmj; exact le_trans hm.2 (hs hmj)
    · intro hfj
      have hij : i.val ≤ j.val := by
        by_contra hlt
        have hji : j ≤ i := Fin.mk_le_mk.mpr (by omega)
        linarith [hs hji, hsf i]
      exact Finset.min'_le compat j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hfj⟩)
  · simp only [Fin.val_last]
    constructor
    · intro hge; exact absurd hge (not_le_of_gt j.isLt)
    · intro hfj
      exfalso
      have hij : i.val ≤ j.val := by
        by_contra hlt
        have hji : j ≤ i := Fin.mk_le_mk.mpr (by omega)
        linarith [hs hji, hsf i]
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hfj⟩⟩

theorem lt_nextInterval {n : ℕ} {s f : Fin n → ℝ} (hsf : ∀ j, s j < f j)
    (hs : Monotone s) (i : Fin n) : i.val < (nextInterval s f i).val := by
  by_contra hle
  have hge := (nextInterval_le_iff hsf hs i i).mp (not_lt.mp hle)
  linarith [hsf i]

theorem nextInterval_ge_succ {n : ℕ} {s f : Fin n → ℝ} (hsf : ∀ j, s j < f j)
    (hs : Monotone s) (i : Fin n) : i.succ ≤ nextInterval s f i :=
  lt_nextInterval hsf hs i

/-- Under ESTF, `next(j)` depends only on `f j` and is non-decreasing in `f j`
(`main.tex:291`). -/
theorem nextInterval_mono_finish {n : ℕ} {s f : Fin n → ℝ} (hsf : ∀ j, s j < f j)
    (hs : Monotone s) {i j : Fin n} (hfij : f i ≤ f j) :
    nextInterval s f i ≤ nextInterval s f j := by
  by_cases hlast : (nextInterval s f j).val < n
  · set k : Fin n := ⟨(nextInterval s f j).val, hlast⟩
    have hfk : f j ≤ s k := (nextInterval_le_iff hsf hs j k).mp (le_refl _)
    exact (nextInterval_le_iff hsf hs i k).mpr (le_trans hfij hfk)
  · have hlt : (nextInterval s f i).val < n + 1 := (nextInterval s f i).isLt
    exact Fin.le_iff_val_le_val.mpr (by omega)

/-- Bellman equations (`eq:is:bellman`, `main.tex:205-210`) for Interval Scheduling under ESTF:
$$\mathrm{OPT}(i) = \max(\mathrm{OPT}(i+1), v_i + \mathrm{OPT}(\mathrm{next}(i))).$$ -/
theorem intervalOpt_bellman {n : ℕ} {s f v : Fin n → ℝ} (hsf : ∀ j, s j < f j)
    (hs : Monotone s) (i : Fin n) :
    intervalOpt s f v i.castSucc =
      max (intervalOpt s f v i.succ) (v i + intervalOpt s f v (nextInterval s f i)) := by
  apply le_antisymm
  · obtain ⟨S, hSsub, hSc, hSval⟩ :=
      exists_compatible_eq_intervalOptSubset s f v (suffixFinset i.castSucc)
    rw [intervalOpt, ← hSval]
    by_cases hi : i ∈ S
    · apply le_max_of_le_right
      set S' := S.erase i
      have hS'sub : S' ⊆ suffixFinset (nextInterval s f i) := by
        intro j hj
        have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
        have hij : i ≤ j := mem_suffixFinset.mp (hSsub hjS)
        have hdisj : Disjoint (intervalSet s f i) (intervalSet s f j) :=
          hSc (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hjS) hjne.symm
        have hfi : f i ≤ s j := (intervalSet_disjoint_of_le_start hsf (hs hij)).mp hdisj
        exact mem_suffixFinset.mpr ((nextInterval_le_iff hsf hs i j).mpr hfi)
      have hS'c : IsCompatible s f S' := hSc.subset (Finset.erase_subset i S)
      have hsum : intervalValue v S = v i + intervalValue v S' := by
        rw [← intervalValue_insert v (Finset.notMem_erase i S), Finset.insert_erase hi]
      rw [hsum, intervalOpt]
      linarith [intervalValue_le_intervalOptSubset (v := v) hS'sub hS'c]
    · apply le_max_of_le_left
      have hSsub' : S ⊆ suffixFinset i.succ := by
        intro j hj
        have hji : i.val ≤ j.val := mem_suffixFinset.mp (hSsub hj)
        have hjne : j ≠ i := fun h ↦ hi (h ▸ hj)
        have hne_val : j.val ≠ i.val := fun h ↦ hjne (Fin.ext h)
        exact mem_suffixFinset.mpr (by simp only [Fin.val_succ]; omega)
      exact intervalValue_le_intervalOptSubset hSsub' hSc
  · apply max_le
    · exact intervalOpt_antitone s f v (Fin.castSucc_le_succ i)
    · obtain ⟨S', hS'sub, hS'c, hS'val⟩ :=
        exists_compatible_eq_intervalOptSubset s f v (suffixFinset (nextInterval s f i))
      rw [intervalOpt, ← hS'val]
      have hi_notmem : i ∉ S' := by
        intro hi
        have hle := mem_suffixFinset.mp (hS'sub hi)
        exact absurd hle (not_le_of_gt (lt_nextInterval hsf hs i))
      have hsub : insert i S' ⊆ suffixFinset i.castSucc := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS'
        · simp
        · have hle := mem_suffixFinset.mp (hS'sub hjS')
          exact mem_suffixFinset.mpr (le_of_lt (lt_of_lt_of_le (lt_nextInterval hsf hs i) hle))
      have hcomp : IsCompatible s f (insert i S') := by
        rw [isCompatible_insert]
        refine ⟨hS'c, fun j hj _ ↦ ?_⟩
        have hle := mem_suffixFinset.mp (hS'sub hj)
        have hfi : f i ≤ s j := (nextInterval_le_iff hsf hs i j).mp hle
        have hij : i ≤ j :=
          Fin.mk_le_mk.mpr (le_of_lt (lt_of_lt_of_le (lt_nextInterval hsf hs i) hle))
        exact (intervalSet_disjoint_of_le_start hsf (hs hij)).mpr hfi
      rw [← intervalValue_insert v hi_notmem]
      exact intervalValue_le_intervalOptSubset hsub hcomp

/-- Iterative bottom-up table update for Algorithm 1 (`alg:is`, `main.tex:219-229`):
after `k` iterations of the reverse loop, entries `n - k, ..., n` are populated. -/
noncomputable def intervalDPTableLoop {n : ℕ} (s f v : Fin n → ℝ) : ℕ → (Fin (n + 1) → ℝ)
  | 0 => fun _ ↦ 0
  | k + 1 =>
    let tbl := intervalDPTableLoop s f v k
    if hk : k < n then
      let idx : Fin n := ⟨n - 1 - k, by omega⟩
      Function.update tbl idx.castSucc
        (max (tbl idx.succ) (v idx + tbl (nextInterval s f idx)))
    else tbl

/-- Full bottom-up DP table after `n` iterations of Algorithm 1 (`alg:is`, `main.tex:219-229`)
on ESTF-sorted intervals. -/
noncomputable def intervalDPTable {n : ℕ} (s f v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  intervalDPTableLoop s f v n

/-- Algorithm 1 (`alg:is`, `main.tex:219-229`) on arbitrary (possibly unsorted) input:
sort intervals by earliest start time first via `Tuple.sort s`, compute the DP table, and
return `OPT(0)`. -/
noncomputable def intervalDPValue {n : ℕ} (s f v : Fin n → ℝ) : ℝ :=
  let σ := Tuple.sort s
  intervalDPTable (s ∘ σ) (f ∘ σ) (v ∘ σ) 0

private theorem intervalDPTableLoop_eq_opt {n : ℕ} {s f v : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hs : Monotone s) (k : ℕ) (hk : k ≤ n) :
    ∀ i : Fin (n + 1), n - k ≤ i.val →
      intervalDPTableLoop s f v k i = intervalOpt s f v i := by
  induction k with
  | zero =>
    intro i hi
    have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
    subst hlast
    simp [intervalDPTableLoop]
  | succ k ih =>
    intro i hi
    have hk_lt : k < n := by omega
    set idx : Fin n := ⟨n - 1 - k, by omega⟩
    have hih := ih (Nat.le_of_succ_le hk)
    unfold intervalDPTableLoop
    simp only [hk_lt, ↓reduceDIte]
    by_cases heq : i = idx.castSucc
    · rw [heq, Function.update_self]
      have hidx_val : idx.val = n - 1 - k := rfl
      have hsucc_ge : n - k ≤ idx.succ.val := by rw [Fin.val_succ, hidx_val]; omega
      have hnxt_gt : idx.val < (nextInterval s f idx).val := lt_nextInterval hsf hs idx
      have hnxt_ge : n - k ≤ (nextInterval s f idx).val := by omega
      rw [hih idx.succ hsucc_ge, hih (nextInterval s f idx) hnxt_ge]
      exact (intervalOpt_bellman hsf hs idx).symm
    · rw [Function.update_of_ne heq]
      have hne_val : i.val ≠ n - 1 - k := fun h ↦ heq (Fin.ext (by simpa [idx] using h))
      exact hih i (by omega)

/-- Correctness of the bottom-up DP table (Algorithm 1, `alg:is`, `main.tex:219-229`) on
ESTF-sorted inputs. -/
theorem intervalDPTable_eq_opt {n : ℕ} {s f v : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hs : Monotone s) (i : Fin (n + 1)) :
    intervalDPTable s f v i = intervalOpt s f v i :=
  intervalDPTableLoop_eq_opt hsf hs n (le_refl n) i (by simp)

/-- Full correctness of Algorithm 1 (`alg:is`, `main.tex:219-229`) on arbitrary unsorted
instances: `intervalDPValue s f v` equals the maximum compatible value. -/
theorem intervalDPValue_correct {n : ℕ} {s f v : Fin n → ℝ} (hsf : ∀ j, s j < f j) :
    intervalDPValue s f v = intervalOptSubset s f v Finset.univ := by
  unfold intervalDPValue
  set σ := Tuple.sort s
  have hsf' : ∀ j, (s ∘ σ) j < (f ∘ σ) j := fun j ↦ hsf (σ j)
  have hs' : Monotone (s ∘ σ) := Tuple.monotone_sort s
  rw [intervalDPTable_eq_opt hsf' hs' 0, intervalOpt_zero_eq_univ,
    intervalOptSubset_comp_perm s f v σ Finset.univ]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  exact ⟨σ.symm x, by simp⟩

/-- Inner loop of Algorithm 2 (`alg:is:retrieval`, `main.tex:236-249`) starting from index `i`
on ESTF-sorted intervals, given the DP table `tbl`. -/
noncomputable def intervalDPRetrieveAux {n : ℕ} (s f : Fin n → ℝ) (tbl : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : Finset (Fin n) := by
  classical
  exact if h : i.val < n then
    let idx : Fin n := ⟨i.val, h⟩
    if tbl i = tbl idx.succ then
      intervalDPRetrieveAux s f tbl idx.succ
    else if hgt : i.val < (nextInterval s f idx).val then
      insert idx (intervalDPRetrieveAux s f tbl (nextInterval s f idx))
    else
      {idx}
  else ∅
termination_by n - i.val
decreasing_by
  · simp; omega
  · dsimp only [idx] at hgt; omega

/-- Algorithm 2 (`alg:is:retrieval`, `main.tex:236-249`) on ESTF-sorted intervals. -/
noncomputable def intervalDPRetrieveSorted {n : ℕ} (s f v : Fin n → ℝ) : Finset (Fin n) :=
  intervalDPRetrieveAux s f (intervalDPTable s f v) 0

/-- Algorithm 2 (`alg:is:retrieval`, `main.tex:236-249`) on arbitrary (unsorted) intervals. -/
noncomputable def intervalDPRetrieve {n : ℕ} (s f v : Fin n → ℝ) : Finset (Fin n) :=
  let σ := Tuple.sort s
  (intervalDPRetrieveSorted (s ∘ σ) (f ∘ σ) (v ∘ σ)).image σ

private theorem intervalDPRetrieveAux_spec {n : ℕ} {s f v : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hs : Monotone s) :
    ∀ d : ℕ, ∀ i : Fin (n + 1), n - i.val ≤ d →
      let S := intervalDPRetrieveAux s f (intervalOpt s f v) i
      S ⊆ suffixFinset i ∧ IsCompatible s f S ∧ intervalValue v S = intervalOpt s f v i := by
  classical
  intro d
  induction d with
  | zero =>
    intro i hi
    have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
    subst hlast
    rw [intervalDPRetrieveAux]
    simp
  | succ d ih =>
    intro i hi
    by_cases hi_lt : i.val < n
    · set idx : Fin n := ⟨i.val, hi_lt⟩
      have hi_eq : i = idx.castSucc := Fin.ext rfl
      rw [intervalDPRetrieveAux]
      simp only [hi_lt, ↓reduceDIte]
      split_ifs with heq hgt
      · have hrec := ih idx.succ (by simp [idx]; omega)
        have hle_i : i ≤ idx.succ := Fin.le_iff_val_le_val.mpr (by simp [idx])
        refine ⟨hrec.1.trans (suffixFinset_antitone hle_i), hrec.2.1, ?_⟩
        rw [hrec.2.2, ← heq]
      · set nxt := nextInterval s f idx
        have hbell := intervalOpt_bellman hsf hs idx (v := v)
        rw [← hi_eq] at hbell
        have hval_eq : intervalOpt s f v i = v idx + intervalOpt s f v nxt := by
          rcases max_choice (intervalOpt s f v idx.succ) (v idx + intervalOpt s f v nxt) with
            hmax | hmax
          · rw [hmax] at hbell; exact absurd hbell heq
          · rw [hmax] at hbell; exact hbell
        have hrec := ih nxt (by omega)
        set S' := intervalDPRetrieveAux s f (intervalOpt s f v) nxt
        have hidx_notmem : idx ∉ S' := by
          intro hmem
          have h1 := mem_suffixFinset.mp (hrec.1 hmem)
          have h2 : idx.val = i.val := rfl
          omega
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact mem_suffixFinset.mpr (le_refl _)
          · exact mem_suffixFinset.mpr
              (le_of_lt (lt_of_lt_of_le hgt (mem_suffixFinset.mp (hrec.1 hj'))))
        · rw [isCompatible_insert]
          refine ⟨hrec.2.1, fun j hj _ ↦ ?_⟩
          have hle := mem_suffixFinset.mp (hrec.1 hj)
          have hfi : f idx ≤ s j := (nextInterval_le_iff hsf hs idx j).mp hle
          have hidx_val : idx.val = i.val := rfl
          have hij : idx ≤ j := Fin.mk_le_mk.mpr (by omega)
          exact (intervalSet_disjoint_of_le_start hsf (hs hij)).mpr hfi
        · rw [intervalValue_insert v hidx_notmem, hrec.2.2, hval_eq]
      · exfalso
        exact hgt (lt_nextInterval hsf hs idx)
    · have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      subst hlast
      rw [intervalDPRetrieveAux]
      simp

/-- Correctness of Algorithm 2 (`alg:is:retrieval`, `main.tex:236-249`) on ESTF-sorted input:
the retrieved subset is compatible and attains `OPT(0)`. -/
theorem intervalDPRetrieveSorted_correct {n : ℕ} {s f v : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hs : Monotone s) :
    IsCompatible s f (intervalDPRetrieveSorted s f v) ∧
      intervalValue v (intervalDPRetrieveSorted s f v) = intervalOpt s f v 0 := by
  unfold intervalDPRetrieveSorted
  have htbl : intervalDPTable s f v = intervalOpt s f v :=
    funext fun i ↦ intervalDPTable_eq_opt hsf hs i
  rw [htbl]
  have h := intervalDPRetrieveAux_spec (v := v) hsf hs n 0 (by simp)
  exact ⟨h.2.1, h.2.2⟩

/-- Correctness of Algorithm 2 (`alg:is:retrieval`, `main.tex:236-249`) on arbitrary unsorted
instances: the retrieved subset is compatible and attains the global maximum value. -/
theorem intervalDPRetrieve_correct {n : ℕ} {s f v : Fin n → ℝ} (hsf : ∀ j, s j < f j) :
    IsCompatible s f (intervalDPRetrieve s f v) ∧
      intervalValue v (intervalDPRetrieve s f v) = intervalOptSubset s f v Finset.univ := by
  unfold intervalDPRetrieve
  set σ := Tuple.sort s
  have hsf' : ∀ j, (s ∘ σ) j < (f ∘ σ) j := fun j ↦ hsf (σ j)
  have hs' : Monotone (s ∘ σ) := Tuple.monotone_sort s
  have ⟨hcomp, hval⟩ := intervalDPRetrieveSorted_correct (v := v ∘ σ) hsf' hs'
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hcomp (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (fun h ↦ hxy (congrArg σ h))
  · rw [intervalValue, Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
    change intervalValue (v ∘ σ) _ = _
    rw [hval, intervalOpt_zero_eq_univ, intervalOptSubset_comp_perm s f v σ Finset.univ]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.symm x, by simp⟩

/-! ### Section 2.2: Deriving the unit-value greedy algorithm from Bellman equations -/

/-- Equation `\eqref{eq:is:bellman:rewritten}` (`main.tex:266`) for unit values $v \equiv 1$:
$$\mathrm{OPT}(i) = \max(1 + \mathrm{OPT}(\mathrm{next}(i)), \mathrm{OPT}(i + 1)).$$ -/
theorem unitIntervalOpt_bellman_rewritten {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hs : Monotone s) (i : Fin n) :
    intervalOpt s f (fun _ ↦ 1) i.castSucc =
      max (1 + intervalOpt s f (fun _ ↦ 1) (nextInterval s f i))
        (intervalOpt s f (fun _ ↦ 1) i.succ) := by
  rw [intervalOpt_bellman hsf hs i, max_comm]

/-- Equation `\eqref{eq:is:expanded}` (`main.tex:270-276`): repeatedly expanding the Bellman
equation under $v \equiv 1$ gives
$$\mathrm{OPT}(i) = \max_{i \le j \le n} (1 + \mathrm{OPT}(\mathrm{next}(j))).$$ -/
theorem unitIntervalOpt_expanded {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hs : Monotone s) (i : Fin n) :
    intervalOpt s f (fun _ ↦ 1) i.castSucc =
      (Finset.Ici i).sup' Finset.nonempty_Ici
        fun j ↦ 1 + intervalOpt s f (fun _ ↦ 1) (nextInterval s f j) := by
  induction hd : n - 1 - i.val generalizing i with
  | zero =>
    have hi_val : i.val = n - 1 := by omega
    have hsucc_last : i.succ = Fin.last n := Fin.ext (by simp [Fin.val_succ, hi_val]; omega)
    have hIci : Finset.Ici i = {i} := by
      ext j
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_iff_val_le_val]
      constructor
      · intro h; exact Fin.ext (by omega)
      · rintro rfl; exact le_refl _
    rw [unitIntervalOpt_bellman_rewritten hsf hs i, hsucc_last, intervalOpt_last]
    have hge : 0 ≤ 1 + intervalOpt s f (fun _ ↦ 1) (nextInterval s f i) := by
      linarith [intervalOpt_nonneg s f (fun _ ↦ 1) (nextInterval s f i)]
    rw [max_eq_left hge]
    rw [Finset.sup'_congr _ hIci (fun _ _ ↦ rfl)]
    simp
  | succ d ih =>
    have hsucc_lt : i.val + 1 < n := by omega
    set i' : Fin n := ⟨i.val + 1, hsucc_lt⟩
    have hi'_cast : i'.castSucc = i.succ := Fin.ext (by simp [i'])
    have hIci : Finset.Ici i = insert i (Finset.Ici i') := by
      ext j
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_iff_val_le_val, i']
      constructor
      · intro h
        rcases eq_or_lt_of_le h with h | h
        · left; exact Fin.ext h.symm
        · right; omega
      · rintro (rfl | h)
        · exact le_refl _
        · omega
    rw [unitIntervalOpt_bellman_rewritten hsf hs i, ← hi'_cast, ih i' (by simp [i']; omega)]
    rw [Finset.sup'_congr _ hIci (fun _ _ ↦ rfl)]
    rw [Finset.sup'_insert (H := Finset.nonempty_Ici)]

/-- Equation `\eqref{eq:is:special}` (`main.tex:281`): extracting the constant $1$ yields
$$\mathrm{OPT}(i) = 1 + \max_{i \le j \le n} \mathrm{OPT}(\mathrm{next}(j)).$$ -/
theorem unitIntervalOpt_extract_one {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hs : Monotone s) (i : Fin n) :
    intervalOpt s f (fun _ ↦ 1) i.castSucc =
      1 + (Finset.Ici i).sup' Finset.nonempty_Ici
        fun j ↦ intervalOpt s f (fun _ ↦ 1) (nextInterval s f j) := by
  rw [unitIntervalOpt_expanded hsf hs i]
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    have := Finset.le_sup' (fun k ↦ intervalOpt s f (fun _ ↦ 1) (nextInterval s f k)) hj
    linarith
  · obtain ⟨j, hj, hmax⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_Ici (a := i))
        (fun k ↦ intervalOpt s f (fun _ ↦ 1) (nextInterval s f k))
    rw [hmax]
    exact Finset.le_sup' (fun k ↦ 1 + intervalOpt s f (fun _ ↦ 1) (nextInterval s f k)) hj

/-- Equation `\eqref{eq:is:monotone}` (`main.tex:282`): since `OPT` is non-increasing,
$$\mathrm{OPT}(i) = 1 + \mathrm{OPT}\bigl(\min_{i \le j \le n} \mathrm{next}(j)\bigr).$$ -/
theorem unitIntervalOpt_monotone_step {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hs : Monotone s) (i : Fin n) :
    intervalOpt s f (fun _ ↦ 1) i.castSucc =
      1 + intervalOpt s f (fun _ ↦ 1)
        ((Finset.Ici i).inf' Finset.nonempty_Ici (nextInterval s f)) := by
  rw [unitIntervalOpt_extract_one hsf hs i]
  congr 1
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    exact intervalOpt_antitone s f (fun _ ↦ 1) (Finset.inf'_le (nextInterval s f) hj)
  · obtain ⟨j, hj, hmin⟩ :=
      Finset.exists_mem_eq_inf' (Finset.nonempty_Ici (a := i)) (nextInterval s f)
    rw [hmin]
    exact Finset.le_sup' (fun k ↦ intervalOpt s f (fun _ ↦ 1) (nextInterval s f k)) hj

/-- Equations `\eqref{eq:is:arg}` and `\eqref{eq:is:star}` (`main.tex:283-288`): any minimizer
$i^* \in \arg\min_{i \le j \le n} \mathrm{next}(j)$ satisfies
$\mathrm{OPT}(i) = 1 + \mathrm{OPT}(\mathrm{next}(i^*))$. -/
theorem unitIntervalOpt_eq_one_add_next_of_min_next {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hs : Monotone s) {i iStar : Fin n}
    (hi : i ≤ iStar) (hmin : ∀ j, i ≤ j → nextInterval s f iStar ≤ nextInterval s f j) :
    intervalOpt s f (fun _ ↦ 1) i.castSucc =
      1 + intervalOpt s f (fun _ ↦ 1) (nextInterval s f iStar) := by
  rw [unitIntervalOpt_monotone_step hsf hs i]
  congr 2
  apply le_antisymm
  · exact Finset.inf'_le (nextInterval s f) (Finset.mem_Ici.mpr hi)
  · exact Finset.le_inf' Finset.nonempty_Ici (nextInterval s f)
      fun j hj ↦ hmin j (Finset.mem_Ici.mp hj)

/-- Consequence of monotonicity of `next(j)` in finish time `f j` (`main.tex:291`):
any interval $i^* \in \{i, \dots, n\}$ with earliest **finish** time minimizes `next` on
$\{i, \dots, n\}$ and satisfies $\mathrm{OPT}(i) = 1 + \mathrm{OPT}(\mathrm{next}(i^*))$. -/
theorem unitIntervalOpt_eq_one_add_next_of_min_finish {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hs : Monotone s) {i iStar : Fin n}
    (hi : i ≤ iStar) (hmin : ∀ j, i ≤ j → f iStar ≤ f j) :
    intervalOpt s f (fun _ ↦ 1) i.castSucc =
      1 + intervalOpt s f (fun _ ↦ 1) (nextInterval s f iStar) :=
  unitIntervalOpt_eq_one_add_next_of_min_next hsf hs hi
    (fun j hj ↦ nextInterval_mono_finish hsf hs (hmin j hj))

/-- Prefix state `(S, lastFinish)` after scanning the first `k` intervals in Algorithm 3
(`alg:uis`, `main.tex:294-306`) on finish-time-sorted intervals. -/
noncomputable def greedyIntervalLoop {n : ℕ} (s f : Fin n → ℝ) :
    ℕ → Finset (Fin n) × WithBot ℝ
  | 0 => (∅, ⊥)
  | k + 1 =>
    let st := greedyIntervalLoop s f k
    if hk : k < n then
      let i : Fin n := ⟨k, hk⟩
      if st.2 ≤ (s i : WithBot ℝ) then (insert i st.1, (f i : WithBot ℝ)) else st
    else st

/-- Algorithm 3 (`alg:uis`, `main.tex:294-306`) on EFTF-sorted intervals. -/
noncomputable def greedyIntervalScheduleSorted {n : ℕ} (s f : Fin n → ℝ) : Finset (Fin n) :=
  (greedyIntervalLoop s f n).1

/-- Algorithm 3 (`alg:uis`, `main.tex:294-306`) on arbitrary (possibly unsorted) intervals:
sort by earliest finish time first, greedily select compatible intervals, and map back. -/
noncomputable def greedyIntervalSchedule {n : ℕ} (s f : Fin n → ℝ) : Finset (Fin n) :=
  let σ := Tuple.sort f
  (greedyIntervalScheduleSorted (s ∘ σ) (f ∘ σ)).image σ

private noncomputable def remainingAfter {n : ℕ} (s : Fin n → ℝ) (t : WithBot ℝ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n ↦ t ≤ (s j : WithBot ℝ)

private theorem mem_remainingAfter {n : ℕ} (s : Fin n → ℝ) (t : WithBot ℝ) (j : Fin n) :
    j ∈ remainingAfter s t ↔ t ≤ (s j : WithBot ℝ) := by
  classical
  simp [remainingAfter]

private theorem intervalOptSubset_remainingAfter_step {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) {t : WithBot ℝ} {k : Fin n}
    (hk : k ∈ remainingAfter s t)
    (hmin : ∀ j ∈ remainingAfter s t, f k ≤ f j) :
    intervalOptSubset s f (fun _ ↦ 1) (remainingAfter s t) =
      1 + intervalOptSubset s f (fun _ ↦ 1) (remainingAfter s (f k : WithBot ℝ)) := by
  set σ := Tuple.sort s
  have hsf' : ∀ j, (s ∘ σ) j < (f ∘ σ) j := fun j ↦ hsf (σ j)
  have hs' : Monotone (s ∘ σ) := Tuple.monotone_sort s
  set preR : Finset (Fin n) := (remainingAfter s t).image σ.symm
  have hpreR_eq : preR.image σ = remainingAfter s t := by
    ext x
    simp only [preR, Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
    · intro hx; exact ⟨σ.symm x, ⟨x, hx, rfl⟩, by simp⟩
  have hpreR_ne : preR.Nonempty := ⟨σ.symm k, Finset.mem_image_of_mem _ hk⟩
  set i₀ := preR.min' hpreR_ne
  have hpreR_suffix : preR = suffixFinset i₀.castSucc := by
    ext j
    simp only [mem_suffixFinset, Fin.val_castSucc]
    constructor
    · intro hj; exact Finset.min'_le preR j hj
    · intro hij
      have hi₀_mem : i₀ ∈ preR := Finset.min'_mem preR hpreR_ne
      rcases Finset.mem_image.mp hi₀_mem with ⟨x, hx, hx_eq⟩
      have hx_s : t ≤ (s (σ i₀) : WithBot ℝ) := by
        rw [← hx_eq, Equiv.apply_symm_apply]; exact (mem_remainingAfter s t x).mp hx
      have hle_s : (s (σ i₀) : WithBot ℝ) ≤ (s (σ j) : WithBot ℝ) :=
        WithBot.coe_le_coe.mpr (hs' hij)
      exact Finset.mem_image.mpr ⟨σ j, (mem_remainingAfter s t (σ j)).mpr (le_trans hx_s hle_s),
        by simp⟩
  set k' := σ.symm k
  have hk'_ge : i₀ ≤ k' := Finset.min'_le preR k' (Finset.mem_image_of_mem _ hk)
  have hk'_min : ∀ j, i₀ ≤ j → (f ∘ σ) k' ≤ (f ∘ σ) j := by
    intro j hj
    have hj_mem : j ∈ preR := by rw [hpreR_suffix]; exact mem_suffixFinset.mpr hj
    rcases Finset.mem_image.mp hj_mem with ⟨x, hx, hx_eq⟩
    have hσj : σ j = x := by rw [← hx_eq, Equiv.apply_symm_apply]
    simp only [Function.comp_apply, k', Equiv.apply_symm_apply, hσj]
    exact hmin x hx
  have hnext_img : (suffixFinset (nextInterval (s ∘ σ) (f ∘ σ) k')).image σ =
      remainingAfter s (f k : WithBot ℝ) := by
    ext x
    simp only [Finset.mem_image, mem_suffixFinset, mem_remainingAfter]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hfk : (f ∘ σ) k' ≤ (s ∘ σ) j := (nextInterval_le_iff hsf' hs' k' j).mp hj
      simp only [Function.comp_apply, k', Equiv.apply_symm_apply] at hfk
      exact WithBot.coe_le_coe.mpr hfk
    · intro hx
      refine ⟨σ.symm x, ?_, by simp⟩
      have hfk : (f ∘ σ) k' ≤ (s ∘ σ) (σ.symm x) := by
        simpa [k'] using WithBot.coe_le_coe.mp hx
      exact (nextInterval_le_iff hsf' hs' k' (σ.symm x)).mpr hfk
  have hperm1 : intervalOptSubset (s ∘ σ) (f ∘ σ) (fun _ ↦ 1) preR =
      intervalOptSubset s f (fun _ ↦ 1) (preR.image σ) :=
    intervalOptSubset_comp_perm s f (fun _ ↦ 1) σ preR
  have hperm2 : intervalOptSubset (s ∘ σ) (f ∘ σ) (fun _ ↦ 1)
      (suffixFinset (nextInterval (s ∘ σ) (f ∘ σ) k')) =
      intervalOptSubset s f (fun _ ↦ 1)
        ((suffixFinset (nextInterval (s ∘ σ) (f ∘ σ) k')).image σ) :=
    intervalOptSubset_comp_perm s f (fun _ ↦ 1) σ _
  calc
    intervalOptSubset s f (fun _ ↦ 1) (remainingAfter s t)
      = intervalOptSubset s f (fun _ ↦ 1) (preR.image σ) := by rw [hpreR_eq]
    _ = intervalOptSubset (s ∘ σ) (f ∘ σ) (fun _ ↦ 1) preR := hperm1.symm
    _ = intervalOpt (s ∘ σ) (f ∘ σ) (fun _ ↦ 1) i₀.castSucc := by
        rw [intervalOpt, hpreR_suffix]
    _ = 1 + intervalOpt (s ∘ σ) (f ∘ σ) (fun _ ↦ 1) (nextInterval (s ∘ σ) (f ∘ σ) k') :=
        unitIntervalOpt_eq_one_add_next_of_min_finish hsf' hs' hk'_ge hk'_min
    _ = 1 + intervalOptSubset s f (fun _ ↦ 1)
          ((suffixFinset (nextInterval (s ∘ σ) (f ∘ σ) k')).image σ) := by
        rw [intervalOpt, hperm2]
    _ = 1 + intervalOptSubset s f (fun _ ↦ 1) (remainingAfter s (f k : WithBot ℝ)) := by
        rw [hnext_img]

private theorem greedyIntervalLoop_inv {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hf : Monotone f) (k : ℕ) (hk : k ≤ n) :
    let st := greedyIntervalLoop s f k
    IsCompatible s f st.1 ∧
    (∀ j ∈ st.1, (f j : WithBot ℝ) ≤ st.2) ∧
    (∀ j : Fin n, j.val < k → (s j : WithBot ℝ) < st.2) ∧
    (st.1.card : ℝ) + intervalOptSubset s f (fun _ ↦ 1) (remainingAfter s st.2) =
      intervalOptSubset s f (fun _ ↦ 1) Finset.univ := by
  induction k with
  | zero =>
    have hrem : remainingAfter s (⊥ : WithBot ℝ) = Finset.univ := by
      ext j; simp [mem_remainingAfter]
    simp [greedyIntervalLoop, hrem]
  | succ k ih =>
    have hk_lt : k < n := by omega
    obtain ⟨hcomp, hfin, hpast, hopt⟩ := ih (Nat.le_of_succ_le hk)
    set st := greedyIntervalLoop s f k
    set i : Fin n := ⟨k, hk_lt⟩
    unfold greedyIntervalLoop
    simp only [hk_lt, ↓reduceDIte]
    split_ifs with hle
    · have hi_notmem : i ∉ st.1 := by
        intro hmem
        have hfi : (f i : WithBot ℝ) ≤ st.2 := hfin i hmem
        have hlt : (s i : WithBot ℝ) < (f i : WithBot ℝ) := WithBot.coe_lt_coe.mpr (hsf i)
        exact absurd (le_trans hfi hle) (not_le_of_gt hlt)
      have hcomp' : IsCompatible s f (insert i st.1) := by
        rw [isCompatible_insert]
        refine ⟨hcomp, fun j hj _ ↦ ?_⟩
        have hfj : (f j : WithBot ℝ) ≤ st.2 := hfin j hj
        have hfj_si : f j ≤ s i := WithBot.coe_le_coe.mp (le_trans hfj hle)
        exact (intervalSet_disjoint_iff hsf).mpr (Or.inr hfj_si)
      have hfin' : ∀ j ∈ insert i st.1, (f j : WithBot ℝ) ≤ (f i : WithBot ℝ) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact le_refl _
        · exact le_trans (hfin j hj') (le_trans hle (WithBot.coe_le_coe.mpr (le_of_lt (hsf i))))
      have hpast' : ∀ j : Fin n, j.val < k + 1 → (s j : WithBot ℝ) < (f i : WithBot ℝ) := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact lt_of_lt_of_le (hpast j hlt)
            (le_trans hle (WithBot.coe_le_coe.mpr (le_of_lt (hsf i))))
        · have hji : j = i := Fin.ext heq
          rw [hji]
          exact WithBot.coe_lt_coe.mpr (hsf i)
      have hi_rem : i ∈ remainingAfter s st.2 := (mem_remainingAfter s st.2 i).mpr hle
      have hi_min : ∀ j ∈ remainingAfter s st.2, f i ≤ f j := by
        intro j hj
        have hge : st.2 ≤ (s j : WithBot ℝ) := (mem_remainingAfter s st.2 j).mp hj
        have hjk : k ≤ j.val := by
          by_contra hlt
          exact absurd hge (not_le_of_gt (hpast j (not_le.mp hlt)))
        exact hf (Fin.mk_le_mk.mpr hjk)
      have hstep := intervalOptSubset_remainingAfter_step hsf hi_rem hi_min
      refine ⟨hcomp', hfin', hpast', ?_⟩
      rw [Finset.card_insert_of_notMem hi_notmem, Nat.cast_add, Nat.cast_one]
      linarith
    · have hlt : (s i : WithBot ℝ) < st.2 := lt_of_not_ge hle
      refine ⟨hcomp, hfin, fun j hj ↦ ?_, hopt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
      · exact hpast j hlt'
      · have hji : j = i := Fin.ext heq
        rwa [hji]

/-- Correctness of Algorithm 3 (`alg:uis`, `main.tex:294-306`) on EFTF-sorted intervals,
proved directly from the Bellman-equation derivation (`eq:is:arg`). -/
theorem greedyIntervalScheduleSorted_correct {n : ℕ} {s f : Fin n → ℝ}
    (hsf : ∀ j, s j < f j) (hf : Monotone f) :
    IsCompatible s f (greedyIntervalScheduleSorted s f) ∧
      ∀ S : Finset (Fin n), IsCompatible s f S →
        S.card ≤ (greedyIntervalScheduleSorted s f).card := by
  obtain ⟨hcomp, _, hpast, hopt⟩ := greedyIntervalLoop_inv hsf hf n (le_refl n)
  have hrem_empty : remainingAfter s (greedyIntervalLoop s f n).2 = ∅ := by
    ext j
    simp only [mem_remainingAfter, Finset.notMem_empty, iff_false, not_le]
    exact hpast j j.isLt
  rw [hrem_empty, intervalOptSubset_empty, add_zero] at hopt
  refine ⟨hcomp, fun S hSc ↦ ?_⟩
  have hle : (S.card : ℝ) ≤ ((greedyIntervalScheduleSorted s f).card : ℝ) := by
    rw [greedyIntervalScheduleSorted, hopt, ← intervalValue_ones S]
    exact intervalValue_le_intervalOptSubset (Finset.subset_univ S) hSc
  exact_mod_cast hle

/-- Full correctness of Algorithm 3 (`alg:uis`, `main.tex:294-306`) on arbitrary unsorted
instances: `greedyIntervalSchedule s f` is compatible and maximizes `|S|` over all
compatible subsets `S ⊆ [n]`. -/
theorem greedyIntervalSchedule_correct {n : ℕ} {s f : Fin n → ℝ} (hsf : ∀ j, s j < f j) :
    IsCompatible s f (greedyIntervalSchedule s f) ∧
      ∀ S : Finset (Fin n), IsCompatible s f S →
        S.card ≤ (greedyIntervalSchedule s f).card := by
  unfold greedyIntervalSchedule
  set σ := Tuple.sort f
  have hsf' : ∀ j, (s ∘ σ) j < (f ∘ σ) j := fun j ↦ hsf (σ j)
  have hf' : Monotone (f ∘ σ) := Tuple.monotone_sort f
  obtain ⟨hcomp, hopt⟩ := greedyIntervalScheduleSorted_correct hsf' hf'
  refine ⟨?_, fun S hSc ↦ ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hcomp (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (fun h ↦ hxy (congrArg σ h))
  · set S' := S.image σ.symm
    have hS'c : IsCompatible (s ∘ σ) (f ∘ σ) S' := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
      simpa [intervalSet] using hSc (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
        (fun h ↦ hab (congrArg σ.symm h))
    have hcard_S' : S'.card = S.card := Finset.card_image_of_injective S σ.symm.injective
    have hcard_G : ((greedyIntervalScheduleSorted (s ∘ σ) (f ∘ σ)).image σ).card =
        (greedyIntervalScheduleSorted (s ∘ σ) (f ∘ σ)).card :=
      Finset.card_image_of_injective _ σ.injective
    rw [hcard_G, ← hcard_S']
    exact hopt S' hS'c

/-! ### Non-vacuity witness on a non-degenerate 4-interval instance -/

/-- Non-vacuity witness: 4 overlapping intervals where earliest start time first and earliest
finish time first disagree, illustrating DP retrieval and unit-value greedy optimality. -/
theorem intervalScheduling_nonvacuity :
    ∃ (s f v : Fin 4 → ℝ),
      (∀ i, s i < f i) ∧ Monotone s ∧ (∀ i, 0 ≤ v i) ∧ ¬ Monotone f ∧
      intervalDPValue s f v = intervalOptSubset s f v Finset.univ ∧
      IsCompatible s f (greedyIntervalSchedule s f) ∧
      2 ≤ (greedyIntervalSchedule s f).card := by
  let s : Fin 4 → ℝ := ![0, 1, 2, 4]
  let f : Fin 4 → ℝ := ![5, 3, 4, 6]
  let v : Fin 4 → ℝ := ![10, 3, 4, 3]
  have hsf : ∀ i, s i < f i := by
    intro i; fin_cases i <;> norm_num [s, f]
  have hs : Monotone s := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [s]
  have hv : ∀ i, 0 ≤ v i := by
    intro i; fin_cases i <;> norm_num [v]
  have hnf : ¬ Monotone f := by
    intro h
    have h01 : f 0 ≤ f 1 := h (by decide : (0 : Fin 4) ≤ 1)
    norm_num [f] at h01
  have htwo : IsCompatible s f ({1, 3} : Finset (Fin 4)) := by
    rw [isCompatible_insert]
    refine ⟨isCompatible_singleton s f 3, fun j hj _ ↦ ?_⟩
    rw [Finset.mem_singleton] at hj; subst hj
    rw [intervalSet_disjoint_iff hsf]
    left; norm_num [s, f]
  have ⟨hgc, hgo⟩ := greedyIntervalSchedule_correct hsf
  have hcard : 2 ≤ (greedyIntervalSchedule s f).card := by
    have := hgo {1, 3} htwo
    simpa using this
  exact ⟨s, f, v, hsf, hs, hv, hnf, intervalDPValue_correct hsf, hgc, hcard⟩

end Papers.arxiv_2508_00776
