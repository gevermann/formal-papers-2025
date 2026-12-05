module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyao Zhong, Jiabao Jin, Peng Cheng,
   Mingyu Yang, Haoyang Li, Zhitao Shen, Heng Tao Shen, Jingkuan Song, "EnhanceGraph: A
   Continuously Enhanced Graph-based Index for High-dimensional Approximate Nearest Neighbor
   Search", arXiv:2506.13144, https://arxiv.org/abs/2506.13144. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EnhanceGraph Core Definitions

Core mathematical definitions from Sections 2–3 of Xiaoyao Zhong, Jiabao Jin, Peng Cheng,
Mingyu Yang, Haoyang Li, Zhitao Shen, Heng Tao Shen, and Jingkuan Song, *EnhanceGraph: A
Continuously Enhanced Graph-based Index for High-dimensional Approximate Nearest Neighbor Search*
(`arXiv:2506.13144`):

- **Definition 1** (`main.tex:159-162`): accurate $k$-NNs set (`IsKNNSet`) and its boundary-strict
  / unique refinement (`IsStrictKNNSet`).
- **Recall@$k$ and Global Optimum** (`main.tex:163`): `recallAtK`, `IsGlobalOptimum`, and
  `IsUniqueGlobalOptimum`.
- **Definition 2** (`main.tex:166-168`): proximity graph (`ProximityGraph`) on a finite dataset
  `D`, with canonical conversion to Mathlib's `Digraph`.
- **Definition 3** (`main.tex:201-204`): local optimum of an
  approximate $k$-NNs search result (`IsLocalOptimum`), together with the Algorithm 1 state
  structure `GreedySearchState`.
- Deterministic distance-ordered selection (`distLe`, `topKByDist`, `nearestByDist`) used by
  Algorithms 1–4.
-/

public section

namespace Papers.arxiv_2506_13144

section RecallDefs

variable {X : Type*}

/-- **Recall@$k$** (`main.tex:163`): the ratio `|ANN_k ∩ NN_k| / k` measuring the overlap between
the approximate $k$-NNs set `ANN_k` and an accurate $k$-NNs set `NN_k`. -/
noncomputable def recallAtK [DecidableEq X] (NN_k ANN_k : Finset X) (k : ℕ) : ℝ :=
  ((ANN_k ∩ NN_k).card : ℝ) / (k : ℝ)

/-- Recall@$k$ is always nonnegative. -/
theorem recallAtK_nonneg [DecidableEq X] (NN_k ANN_k : Finset X) (k : ℕ) :
    0 ≤ recallAtK NN_k ANN_k k := by
  unfold recallAtK
  positivity

/-- For `k > 0`, `Recall@k > 0` holds iff `ANN_k` and `NN_k` intersect nontrivially. -/
theorem recallAtK_pos_iff [DecidableEq X] {NN_k ANN_k : Finset X} {k : ℕ} (hk : 0 < k) :
    0 < recallAtK NN_k ANN_k k ↔ (ANN_k ∩ NN_k).Nonempty := by
  unfold recallAtK
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_pos_iff_of_pos_right hk', Nat.cast_pos, Finset.card_pos]

/-- Recall@$k$ is monotone in the overlap `ANN_k ∩ NN_k`. -/
theorem recallAtK_le_of_inter_subset [DecidableEq X] {NN_k A B : Finset X} {k : ℕ}
    (h : A ∩ NN_k ⊆ B ∩ NN_k) :
    recallAtK NN_k A k ≤ recallAtK NN_k B k := by
  unfold recallAtK
  have hcard : (A ∩ NN_k).card ≤ (B ∩ NN_k).card := Finset.card_le_card h
  gcongr

/-- Recall@$k$ is monotone in the approximate result set `ANN_k`. -/
@[gcongr]
theorem recallAtK_mono [DecidableEq X] {NN_k A B : Finset X} {k : ℕ} (h : A ⊆ B) :
    recallAtK NN_k A k ≤ recallAtK NN_k B k :=
  recallAtK_le_of_inter_subset (Finset.inter_subset_inter_right h)

/-- When `|NN_k| ≤ k` and `0 < k`, `Recall@k ≤ 1`. -/
theorem recallAtK_le_one_of_card_le [DecidableEq X] {NN_k ANN_k : Finset X} {k : ℕ}
    (hk : 0 < k) (hcard : NN_k.card ≤ k) :
    recallAtK NN_k ANN_k k ≤ 1 := by
  unfold recallAtK
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_one hk']
  have hle : (ANN_k ∩ NN_k).card ≤ k :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) hcard
  exact_mod_cast hle

/-- If `NN_k ⊆ ANN_k` and `|NN_k| = k > 0`, then `Recall@k = 1`. -/
theorem recallAtK_eq_one_of_subset [DecidableEq X] {NN_k ANN_k : Finset X} {k : ℕ}
    (hk : 0 < k) (hcard : NN_k.card = k) (hsub : NN_k ⊆ ANN_k) :
    recallAtK NN_k ANN_k k = 1 := by
  unfold recallAtK
  rw [Finset.inter_eq_right.mpr hsub, hcard]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk))

/-- Explicit formula for `recallAtK` from the cardinality of `ANN_k ∩ NN_k`. -/
theorem recallAtK_eq_div [DecidableEq X] (NN_k ANN_k : Finset X) (k : ℕ) :
    recallAtK NN_k ANN_k k = ((ANN_k ∩ NN_k).card : ℝ) / (k : ℝ) := by
  rfl

/-- If `ANN_k ∩ NN_k = ∅`, then `Recall@k = 0`. -/
theorem recallAtK_eq_zero_of_inter_empty [DecidableEq X] {NN_k ANN_k : Finset X} {k : ℕ}
    (h : ANN_k ∩ NN_k = ∅) :
    recallAtK NN_k ANN_k k = 0 := by
  rw [recallAtK_eq_div, h, Finset.card_empty, Nat.cast_zero, zero_div]

/-- For `k = 1` with singleton ground truth `{x_g}`, `Recall@1 = 1` iff `x_g ∈ ANN_k`. -/
theorem recallAtK_singleton_eq_one_iff [DecidableEq X] {x_g : X} {ANN_k : Finset X} :
    recallAtK {x_g} ANN_k 1 = 1 ↔ x_g ∈ ANN_k := by
  unfold recallAtK
  simp only [Nat.cast_one, div_one, Nat.cast_eq_one]
  constructor
  · intro h
    have hne : (ANN_k ∩ {x_g}).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hne
    rw [Finset.mem_inter, Finset.mem_singleton] at hy
    exact hy.2 ▸ hy.1
  · intro h
    rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr h), Finset.card_singleton]

end RecallDefs

section MetricDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- **Definition 1 ($k$-NNs Search)** (`main.tex:159-162`): given a finite dataset `D`, query
point `x_q`, and integer `k`, a set `S ⊆ D` of cardinality `k` is an accurate $k$-NNs set of
`x_q` in `D` if every `x_r ∈ S` is at least as close to `x_q` as every `x_b ∈ D \ S`. -/
def IsKNNSet (D : Finset X) (x_q : X) (k : ℕ) (S : Finset X) : Prop :=
  S ⊆ D ∧ S.card = k ∧ ∀ x_r ∈ S, ∀ x_b ∈ D, x_b ∉ S → dist x_r x_q ≤ dist x_b x_q

/-- Boundary-strict $k$-NNs set: every point in `S` is strictly closer to `x_q` than every point
in `D \ S`. Equivalent to uniqueness of the accurate $k$-NNs set (`isStrictKNNSet_iff_unique`). -/
def IsStrictKNNSet (D : Finset X) (x_q : X) (k : ℕ) (S : Finset X) : Prop :=
  S ⊆ D ∧ S.card = k ∧ ∀ x_r ∈ S, ∀ x_b ∈ D, x_b ∉ S → dist x_r x_q < dist x_b x_q

/-- **Global Nearest Neighbor / Global Optimum** (`main.tex:163`): a base point `x_g ∈ D`
minimizing `dist · x_q` over the dataset `D`. -/
def IsGlobalOptimum (D : Finset X) (x_q x_g : X) : Prop :=
  x_g ∈ D ∧ ∀ x_b ∈ D, dist x_g x_q ≤ dist x_b x_q

/-- Unique global nearest neighbor: `x_g ∈ D` is strictly closer to `x_q` than every other base
point in `D`. -/
def IsUniqueGlobalOptimum (D : Finset X) (x_q x_g : X) : Prop :=
  x_g ∈ D ∧ ∀ x_b ∈ D, x_b ≠ x_g → dist x_g x_q < dist x_b x_q

/-- **Definition 3 (Local Optimum of Greedy Search)** (`main.tex:201-204`): a point `x_l` in the
approximate $k$-NNs set `ANN_k` minimizing
`dist · x_q` over `ANN_k`. -/
def IsLocalOptimum (ANN_k : Finset X) (x_q x_l : X) : Prop :=
  x_l ∈ ANN_k ∧ ∀ x ∈ ANN_k, dist x_l x_q ≤ dist x x_q

/-- Characterization of `IsKNNSet`. -/
theorem isKNNSet_iff {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X} :
    IsKNNSet D x_q k S ↔
      S ⊆ D ∧ S.card = k ∧ ∀ x_r ∈ S, ∀ x_b ∈ D, x_b ∉ S → dist x_r x_q ≤ dist x_b x_q :=
  Iff.rfl

/-- Subset projection of `IsKNNSet`. -/
theorem IsKNNSet.subset {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X}
    (h : IsKNNSet D x_q k S) : S ⊆ D := h.1

/-- Cardinality projection of `IsKNNSet`. -/
theorem IsKNNSet.card_eq {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X}
    (h : IsKNNSet D x_q k S) : S.card = k := h.2.1

/-- Distance separation projection of `IsKNNSet`. -/
theorem IsKNNSet.dist_le {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X}
    (h : IsKNNSet D x_q k S) {x_r x_b : X} (hr : x_r ∈ S) (hb : x_b ∈ D) (hnot : x_b ∉ S) :
    dist x_r x_q ≤ dist x_b x_q := h.2.2 x_r hr x_b hb hnot

/-- Characterization of `IsStrictKNNSet`. -/
theorem isStrictKNNSet_iff {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X} :
    IsStrictKNNSet D x_q k S ↔
      S ⊆ D ∧ S.card = k ∧ ∀ x_r ∈ S, ∀ x_b ∈ D, x_b ∉ S → dist x_r x_q < dist x_b x_q :=
  Iff.rfl

/-- Subset projection of `IsStrictKNNSet`. -/
theorem IsStrictKNNSet.subset {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X}
    (h : IsStrictKNNSet D x_q k S) : S ⊆ D := h.1

/-- Cardinality projection of `IsStrictKNNSet`. -/
theorem IsStrictKNNSet.card_eq {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X}
    (h : IsStrictKNNSet D x_q k S) : S.card = k := h.2.1

/-- Strict distance separation projection of `IsStrictKNNSet`. -/
theorem IsStrictKNNSet.dist_lt {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X}
    (h : IsStrictKNNSet D x_q k S) {x_r x_b : X} (hr : x_r ∈ S) (hb : x_b ∈ D) (hnot : x_b ∉ S) :
    dist x_r x_q < dist x_b x_q := h.2.2 x_r hr x_b hb hnot

/-- Characterization of `IsGlobalOptimum`. -/
theorem isGlobalOptimum_iff {D : Finset X} {x_q x_g : X} :
    IsGlobalOptimum D x_q x_g ↔ x_g ∈ D ∧ ∀ x_b ∈ D, dist x_g x_q ≤ dist x_b x_q :=
  Iff.rfl

/-- Membership projection of `IsGlobalOptimum`. -/
theorem IsGlobalOptimum.mem {D : Finset X} {x_q x_g : X} (h : IsGlobalOptimum D x_q x_g) :
    x_g ∈ D := h.1

/-- Minimality projection of `IsGlobalOptimum`. -/
theorem IsGlobalOptimum.dist_le {D : Finset X} {x_q x_g : X} (h : IsGlobalOptimum D x_q x_g)
    {x_b : X} (hb : x_b ∈ D) : dist x_g x_q ≤ dist x_b x_q := h.2 x_b hb

/-- Characterization of `IsUniqueGlobalOptimum`. -/
theorem isUniqueGlobalOptimum_iff {D : Finset X} {x_q x_g : X} :
    IsUniqueGlobalOptimum D x_q x_g ↔
      x_g ∈ D ∧ ∀ x_b ∈ D, x_b ≠ x_g → dist x_g x_q < dist x_b x_q :=
  Iff.rfl

/-- Membership projection of `IsUniqueGlobalOptimum`. -/
theorem IsUniqueGlobalOptimum.mem {D : Finset X} {x_q x_g : X}
    (h : IsUniqueGlobalOptimum D x_q x_g) : x_g ∈ D := h.1

/-- Strict minimality projection of `IsUniqueGlobalOptimum`. -/
theorem IsUniqueGlobalOptimum.dist_lt {D : Finset X} {x_q x_g : X}
    (h : IsUniqueGlobalOptimum D x_q x_g) {x_b : X} (hb : x_b ∈ D) (hne : x_b ≠ x_g) :
    dist x_g x_q < dist x_b x_q := h.2 x_b hb hne

/-- Characterization of `IsLocalOptimum`. -/
theorem isLocalOptimum_iff {ANN_k : Finset X} {x_q x_l : X} :
    IsLocalOptimum ANN_k x_q x_l ↔ x_l ∈ ANN_k ∧ ∀ x ∈ ANN_k, dist x_l x_q ≤ dist x x_q :=
  Iff.rfl

/-- Membership projection of `IsLocalOptimum`. -/
theorem IsLocalOptimum.mem {ANN_k : Finset X} {x_q x_l : X} (h : IsLocalOptimum ANN_k x_q x_l) :
    x_l ∈ ANN_k := h.1

/-- Minimality projection of `IsLocalOptimum`. -/
theorem IsLocalOptimum.dist_le {ANN_k : Finset X} {x_q x_l : X} (h : IsLocalOptimum ANN_k x_q x_l)
    {x : X} (hx : x ∈ ANN_k) : dist x_l x_q ≤ dist x x_q := h.2 x hx

/-- Set-difference form of `IsKNNSet`, matching `x_b ∈ D \ NN_k(x_q)` in `main.tex:160`. -/
theorem isKNNSet_iff_sdiff [DecidableEq X] {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X} :
    IsKNNSet D x_q k S ↔
      S ⊆ D ∧ S.card = k ∧ ∀ x_r ∈ S, ∀ x_b ∈ D \ S, dist x_r x_q ≤ dist x_b x_q := by
  simp only [IsKNNSet, Finset.mem_sdiff, and_imp]

/-- Every boundary-strict $k$-NNs set is an accurate $k$-NNs set. -/
theorem IsStrictKNNSet.isKNNSet {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X}
    (h : IsStrictKNNSet D x_q k S) : IsKNNSet D x_q k S :=
  ⟨h.1, h.2.1, fun x_r hr x_b hb hnot ↦ le_of_lt (h.2.2 x_r hr x_b hb hnot)⟩

/-- Every unique global optimum is a global optimum. -/
theorem IsUniqueGlobalOptimum.isGlobalOptimum {D : Finset X} {x_q x_g : X}
    (h : IsUniqueGlobalOptimum D x_q x_g) : IsGlobalOptimum D x_q x_g :=
  ⟨h.1, fun x_b hb ↦ by
    by_cases hEq : x_b = x_g
    · subst hEq; exact le_rfl
    · exact le_of_lt (h.2 x_b hb hEq)⟩

/-- Any global optimum equals the unique global optimum. -/
theorem IsUniqueGlobalOptimum.eq_of_isGlobalOptimum {D : Finset X} {x_q x_g y : X}
    (hu : IsUniqueGlobalOptimum D x_q x_g) (hy : IsGlobalOptimum D x_q y) : y = x_g := by
  by_contra hne
  have hlt := hu.2 y hy.1 hne
  have hle := hy.2 x_g hu.1
  linarith

/-- Global optimality is equivalent to being a 1-NN set `{x_g}`. -/
theorem isGlobalOptimum_iff_isKNNSet_one {D : Finset X} {x_q x_g : X} :
    IsGlobalOptimum D x_q x_g ↔ IsKNNSet D x_q 1 {x_g} := by
  constructor
  · rintro ⟨hg, hmin⟩
    refine ⟨Finset.singleton_subset_iff.mpr hg, Finset.card_singleton x_g, ?_⟩
    intro x_r hr x_b hb _
    rw [Finset.mem_singleton.mp hr]
    exact hmin x_b hb
  · rintro ⟨hsub, _, hle⟩
    refine ⟨Finset.singleton_subset_iff.mp hsub, fun x_b hb ↦ ?_⟩
    by_cases hEq : x_b = x_g
    · subst hEq; exact le_rfl
    · exact hle x_g (Finset.mem_singleton_self x_g) x_b hb
        (by simpa [Finset.mem_singleton] using hEq)

/-- Unique global optimality is equivalent to being a boundary-strict 1-NN set `{x_g}`. -/
theorem isUniqueGlobalOptimum_iff_isStrictKNNSet_one {D : Finset X} {x_q x_g : X} :
    IsUniqueGlobalOptimum D x_q x_g ↔ IsStrictKNNSet D x_q 1 {x_g} := by
  constructor
  · rintro ⟨hg, hlt⟩
    refine ⟨Finset.singleton_subset_iff.mpr hg, Finset.card_singleton x_g, ?_⟩
    intro x_r hr x_b hb hnot
    rw [Finset.mem_singleton.mp hr]
    exact hlt x_b hb (by simpa [Finset.mem_singleton] using hnot)
  · rintro ⟨hsub, _, hlt⟩
    refine ⟨Finset.singleton_subset_iff.mp hsub, fun x_b hb hne ↦ ?_⟩
    exact hlt x_g (Finset.mem_singleton_self x_g) x_b hb
      (by simpa [Finset.mem_singleton] using hne)

/-- A $k$-NNs set is boundary-strict if and only if it is the unique accurate $k$-NNs set of `x_q`
in `D`. -/
theorem isStrictKNNSet_iff_unique {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X} :
    IsStrictKNNSet D x_q k S ↔ IsKNNSet D x_q k S ∧ ∀ S', IsKNNSet D x_q k S' → S' = S := by
  classical
  constructor
  · intro hS
    refine ⟨hS.isKNNSet, fun S' hS' ↦ ?_⟩
    apply Finset.eq_of_subset_of_card_le _ (by rw [hS.2.1, hS'.2.1])
    intro x hx
    by_contra hxS
    have hnot : ¬ S ⊆ S' := fun hsub ↦ by
      have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hS.2.1, hS'.2.1])
      exact hxS (hEq ▸ hx)
    obtain ⟨y, hyS, hyS'⟩ := Finset.not_subset.mp hnot
    have hlt := hS.2.2 y hyS x (hS'.1 hx) hxS
    have hle := hS'.2.2 x hx y (hS.1 hyS) hyS'
    linarith
  · rintro ⟨hS, huniq⟩
    refine ⟨hS.1, hS.2.1, fun x_r hr x_b hb hnot ↦ ?_⟩
    by_contra hnotlt
    have hle := hS.2.2 x_r hr x_b hb hnot
    have heq : dist x_r x_q = dist x_b x_q := le_antisymm hle (not_lt.mp hnotlt)
    let S' : Finset X := insert x_b (S.erase x_r)
    have hb_not_erase : x_b ∉ S.erase x_r := fun h ↦ hnot (Finset.mem_of_mem_erase h)
    have hS'_sub : S' ⊆ D := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hb
      · exact hS.1 (Finset.mem_of_mem_erase hz')
    have hS'_card : S'.card = k := by
      rw [Finset.card_insert_of_notMem hb_not_erase, Finset.card_erase_of_mem hr,
        Nat.sub_add_cancel]
      · exact hS.2.1
      · exact Finset.card_pos.mpr ⟨x_r, hr⟩
    have hS'_knn : IsKNNSet D x_q k S' := by
      refine ⟨hS'_sub, hS'_card, fun y hy z hz hzn ↦ ?_⟩
      have hz_cases : z = x_r ∨ z ∉ S := by
        by_cases hzr : z = x_r
        · exact Or.inl hzr
        · exact Or.inr fun hzS ↦
            hzn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzr, hzS⟩))
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · rcases hz_cases with rfl | hzS
        · exact le_of_eq heq.symm
        · exact heq ▸ hS.2.2 x_r hr z hz hzS
      · have hyS : y ∈ S := Finset.mem_of_mem_erase hy'
        rcases hz_cases with rfl | hzS
        · exact heq.symm ▸ hS.2.2 y hyS x_b hb hnot
        · exact hS.2.2 y hyS z hz hzS
    have hEq := huniq S' hS'_knn
    exact hnot (hEq ▸ Finset.mem_insert_self x_b _)

/-- If `dist · x_q` is injective on `D`, then every accurate $k$-NNs set is automatically
boundary-strict (and hence unique). -/
theorem isStrictKNNSet_of_dist_injOn {D : Finset X} {x_q : X} {k : ℕ} {S : Finset X}
    (hS : IsKNNSet D x_q k S) (hinj : Set.InjOn (fun x ↦ dist x x_q) (D : Set X)) :
    IsStrictKNNSet D x_q k S := by
  refine ⟨hS.1, hS.2.1, fun x_r hr x_b hb hnot ↦ ?_⟩
  apply lt_of_le_of_ne (hS.2.2 x_r hr x_b hb hnot)
  intro heq
  have hEq : x_r = x_b := hinj (hS.1 hr) hb heq
  exact hnot (hEq ▸ hr)

/-- Any two global optima for the same query have equal distance to `x_q`. -/
theorem isGlobalOptimum_dist_eq {D : Finset X} {x_q x y : X}
    (hx : IsGlobalOptimum D x_q x) (hy : IsGlobalOptimum D x_q y) :
    dist x x_q = dist y x_q :=
  le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- Any global optimum belonging to `ANN_k ⊆ D` is a local optimum of `ANN_k`. -/
theorem IsGlobalOptimum.isLocalOptimum_of_mem {D ANN_k : Finset X} {x_q x_g : X}
    (hg : IsGlobalOptimum D x_q x_g) (hsub : ANN_k ⊆ D) (hmem : x_g ∈ ANN_k) :
    IsLocalOptimum ANN_k x_q x_g :=
  ⟨hmem, fun x hx ↦ hg.2 x (hsub hx)⟩

/-- Every finite nonempty dataset `D` admits a global nearest neighbor for any query `x_q`. -/
theorem exists_isGlobalOptimum {D : Finset X} (hD : D.Nonempty) (x_q : X) :
    ∃ x_g : X, IsGlobalOptimum D x_q x_g := by
  obtain ⟨x_g, hmem, hmin⟩ := Finset.exists_min_image D (fun x ↦ dist x x_q) hD
  exact ⟨x_g, hmem, hmin⟩

/-- Every finite dataset `D` of size at least `k` admits an accurate $k$-NNs set for any query
point `x_q`. -/
theorem exists_isKNNSet {D : Finset X} {x_q : X} {k : ℕ} (hk : k ≤ D.card) :
    ∃ S : Finset X, IsKNNSet D x_q k S := by
  classical
  induction k with
  | zero =>
    refine ⟨∅, Finset.empty_subset D, Finset.card_empty, ?_⟩
    intro _ hx
    exact False.elim (Finset.notMem_empty _ hx)
  | succ k ih =>
    obtain ⟨S, hsub, hcard, hle⟩ := ih (Nat.le_of_succ_le hk)
    have hrem_ne : (D \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨y, hy_sdiff, hy_min⟩ := Finset.exists_min_image (D \ S) (fun x ↦ dist x x_q) hrem_ne
    have hyD : y ∈ D := (Finset.mem_sdiff.mp hy_sdiff).1
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy_sdiff).2
    refine ⟨insert y S, Finset.insert_subset hyD hsub, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hyS, hcard]
    · intro x_r hr x_b hb hnot
      have hxb_not_S : x_b ∉ S := fun h ↦ hnot (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · exact hy_min x_b (Finset.mem_sdiff.mpr ⟨hb, hxb_not_S⟩)
      · exact hle x_r hrS x_b hb hxb_not_S

end MetricDefs

section ProximityGraphDef

/-- **Definition 2 (Proximity Graph)** (`main.tex:166-168`): a directed graph `G = (V, E)` whose
vertex set is a finite dataset `D : Finset X`, represented by its finite adjacency lists `G[u]`
with every directed edge connecting two base points in `D`. This representation models both the
proximity graph `G` and the conjugate graph `G'` in Algorithms 1–4. -/
@[ext]
structure ProximityGraph {X : Type*} (D : Finset X) where
  /-- Out-neighbor set `G[u]` of each vertex `u`. -/
  neighbors : X → Finset X
  /-- Every neighbor belongs to the base dataset `D`. -/
  neighbors_subset : ∀ u : X, neighbors u ⊆ D
  /-- Vertices outside `D` have no outgoing edges. -/
  neighbors_of_notMem : ∀ u : X, u ∉ D → neighbors u = ∅

namespace ProximityGraph

variable {X : Type*} {D : Finset X}

/-- Canonical Mathlib `Digraph X` associated to a proximity graph `G` on `D`. -/
def toDigraph (G : ProximityGraph D) : Digraph X where
  Adj u v := v ∈ G.neighbors u

/-- Adjacency in `G.toDigraph` is membership in `G.neighbors`. -/
theorem toDigraph_adj_iff (G : ProximityGraph D) (u v : X) :
    G.toDigraph.Adj u v ↔ v ∈ G.neighbors u := by
  rfl

/-- Every directed edge of `G.toDigraph` connects two base points in `D`. -/
theorem toDigraph_edge_mem (G : ProximityGraph D) {u v : X} (h : G.toDigraph.Adj u v) :
    u ∈ D ∧ v ∈ D := by
  refine ⟨?_, G.neighbors_subset u h⟩
  by_contra hu
  have hempty := G.neighbors_of_notMem u hu
  rw [toDigraph_adj_iff, hempty] at h
  exact Finset.notMem_empty v h

/-- `toDigraph` embeds `ProximityGraph D` injectively into Mathlib's `Digraph X`. -/
theorem toDigraph_injective : Function.Injective (toDigraph (D := D)) := by
  intro G₁ G₂ h
  ext u v
  exact iff_of_eq (congrFun (congrFun (congrArg Digraph.Adj h) u) v)

/-- Total number of directed edges `∑_{u ∈ D} |G[u]|` in `G`. -/
def edgeCount (G : ProximityGraph D) : ℕ :=
  ∑ u ∈ D, (G.neighbors u).card

/-- Uniform out-degree bound implies total edge-count bound `G.edgeCount ≤ m * D.card`. -/
theorem edgeCount_le_mul_card (G : ProximityGraph D) {m : ℕ}
    (h : ∀ u ∈ D, (G.neighbors u).card ≤ m) :
    G.edgeCount ≤ m * D.card := by
  unfold edgeCount
  have hsum : ∑ u ∈ D, (G.neighbors u).card ≤ ∑ _u ∈ D, m := Finset.sum_le_sum h
  simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hsum

/-- Empty proximity graph on `D` with no edges. -/
def empty (D : Finset X) : ProximityGraph D where
  neighbors _ := ∅
  neighbors_subset _ := Finset.empty_subset D
  neighbors_of_notMem _ _ := rfl

/-- The empty proximity graph has empty out-neighborhoods. -/
@[simp]
theorem neighbors_empty (u : X) : (empty D).neighbors u = ∅ := by
  rfl

/-- The empty proximity graph has zero edges. -/
@[simp]
theorem edgeCount_empty : (empty D).edgeCount = 0 := by
  simp [edgeCount]

instance : Inhabited (ProximityGraph D) := ⟨empty D⟩

/-- Replace the out-neighbor set of a single base point `u ∈ D` with `S ∩ D`. -/
def setNeighbors [DecidableEq X] (G : ProximityGraph D) (u : X) (S : Finset X) :
    ProximityGraph D where
  neighbors x := if x = u ∧ u ∈ D then S ∩ D else G.neighbors x
  neighbors_subset x := by
    split_ifs
    · exact Finset.inter_subset_right
    · exact G.neighbors_subset x
  neighbors_of_notMem x hx := by
    split_ifs with h
    · exact absurd (h.1 ▸ h.2) hx
    · exact G.neighbors_of_notMem x hx

/-- Out-neighbors of `u ∈ D` after `setNeighbors u S`. -/
theorem neighbors_setNeighbors_self [DecidableEq X] (G : ProximityGraph D) {u : X} (hu : u ∈ D)
    (S : Finset X) : (G.setNeighbors u S).neighbors u = S ∩ D := by
  simp [setNeighbors, hu]

/-- Out-neighbors of `u ∈ D` after `setNeighbors u S` when `S ⊆ D`. -/
theorem neighbors_setNeighbors_self_of_subset [DecidableEq X] (G : ProximityGraph D) {u : X}
    (hu : u ∈ D) {S : Finset X} (hS : S ⊆ D) : (G.setNeighbors u S).neighbors u = S := by
  rw [neighbors_setNeighbors_self G hu S, Finset.inter_eq_left.mpr hS]

/-- `setNeighbors u S` leaves out-neighbors of all other vertices `x ≠ u` unchanged. -/
theorem neighbors_setNeighbors_ne [DecidableEq X] (G : ProximityGraph D) {u x : X} (hne : x ≠ u)
    (S : Finset X) : (G.setNeighbors u S).neighbors x = G.neighbors x := by
  simp [setNeighbors, hne]

/-- Insert a directed edge `(u, v)` into `G` (if both endpoints belong to `D`). -/
def insertEdge [DecidableEq X] (G : ProximityGraph D) (u v : X) : ProximityGraph D where
  neighbors x := if x = u ∧ u ∈ D ∧ v ∈ D then insert v (G.neighbors u) else G.neighbors x
  neighbors_subset x := by
    split_ifs with h
    · exact Finset.insert_subset h.2.2 (G.neighbors_subset u)
    · exact G.neighbors_subset x
  neighbors_of_notMem x hx := by
    split_ifs with h
    · exact absurd (h.1 ▸ h.2.1) hx
    · exact G.neighbors_of_notMem x hx

/-- Inserting a directed edge preserves all existing edges. -/
theorem neighbors_subset_insertEdge [DecidableEq X] (G : ProximityGraph D) (u v x : X) :
    G.neighbors x ⊆ (G.insertEdge u v).neighbors x := by
  simp only [insertEdge]
  split_ifs with h
  · rw [h.1]
    exact Finset.subset_insert v (G.neighbors u)
  · exact Finset.Subset.refl _

/-- Out-neighbors of `u` after inserting `(u, v)` with `u, v ∈ D`. -/
theorem neighbors_insertEdge_self [DecidableEq X] (G : ProximityGraph D) {u v : X}
    (hu : u ∈ D) (hv : v ∈ D) :
    (G.insertEdge u v).neighbors u = insert v (G.neighbors u) := by
  simp [insertEdge, hu, hv]

/-- After inserting `(u, v)` with `u, v ∈ D`, `v` is an out-neighbor of `u`. -/
theorem mem_neighbors_insertEdge_self [DecidableEq X] (G : ProximityGraph D) {u v : X}
    (hu : u ∈ D) (hv : v ∈ D) : v ∈ (G.insertEdge u v).neighbors u := by
  simp [insertEdge, hu, hv]

/-- Inserting `(u, v)` leaves out-neighbors of all vertices `x ≠ u` unchanged. -/
theorem neighbors_insertEdge_ne [DecidableEq X] (G : ProximityGraph D) {u v x : X} (hne : x ≠ u) :
    (G.insertEdge u v).neighbors x = G.neighbors x := by
  simp [insertEdge, hne]

/-- Batch insertion of a finite set `E` of directed edges `(u, v)` into `G` (Lines 11–12 of
Algorithm 3, `main.tex:412-415`). -/
def insertEdges [DecidableEq X] (G : ProximityGraph D) (E : Finset (X × X)) :
    ProximityGraph D where
  neighbors u :=
    if u ∈ D then G.neighbors u ∪ ((E.filter (fun e ↦ e.1 = u ∧ e.2 ∈ D)).image Prod.snd)
    else ∅
  neighbors_subset u := by
    split_ifs with hu
    · refine Finset.union_subset (G.neighbors_subset u) ?_
      intro v hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp he).2.2
    · exact Finset.empty_subset D
  neighbors_of_notMem u hu := by
    simp [hu]

/-- Batch edge insertion preserves all pre-existing edges. -/
theorem neighbors_subset_insertEdges [DecidableEq X] (G : ProximityGraph D)
    (E : Finset (X × X)) (u : X) :
    G.neighbors u ⊆ (G.insertEdges E).neighbors u := by
  simp only [insertEdges]
  split_ifs with hu
  · exact Finset.subset_union_left
  · rw [G.neighbors_of_notMem u hu]

/-- Every edge `(u, v) ∈ E` with `u, v ∈ D` is present after `insertEdges G E`. -/
theorem mem_neighbors_insertEdges_of_mem [DecidableEq X] (G : ProximityGraph D)
    {E : Finset (X × X)} {u v : X} (hu : u ∈ D) (hv : v ∈ D) (hmem : (u, v) ∈ E) :
    v ∈ (G.insertEdges E).neighbors u := by
  simp only [insertEdges, hu, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  exact Or.inr ⟨(u, v), ⟨hmem, rfl, hv⟩, rfl⟩

/-- Batch insertion of `E` increases the total directed edge count by at most `|E|`. -/
theorem edgeCount_insertEdges_le [DecidableEq X] (G : ProximityGraph D) (E : Finset (X × X)) :
    (G.insertEdges E).edgeCount ≤ G.edgeCount + E.card := by
  unfold edgeCount
  have h1 : ∀ u ∈ D, ((G.insertEdges E).neighbors u).card ≤
      (G.neighbors u).card + (E.filter (fun e ↦ e.1 = u ∧ e.2 ∈ D)).card := by
    intro u hu
    simp only [insertEdges, hu, ↓reduceIte]
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left Finset.card_image_le _)
  have hsum : ∑ u ∈ D, ((G.insertEdges E).neighbors u).card ≤
      ∑ u ∈ D, (G.neighbors u).card +
        ∑ u ∈ D, (E.filter (fun e ↦ e.1 = u ∧ e.2 ∈ D)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum h1
  refine le_trans hsum (Nat.add_le_add_left ?_ _)
  have hdisj : (D : Set X).PairwiseDisjoint (fun u ↦ E.filter (fun e ↦ e.1 = u ∧ e.2 ∈ D)) := by
    intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun e heu hev ↦
      huv ((Finset.mem_filter.mp heu).2.1.symm.trans (Finset.mem_filter.mp hev).2.1)
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro e he
  obtain ⟨u, _, heu⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp heu).1

/-- Remove edges from `G'` that already appear in `G` (Phase 2 of Algorithm 4, `main.tex:469`). -/
def removeOverlap [DecidableEq X] (G G' : ProximityGraph D) : ProximityGraph D where
  neighbors u := G'.neighbors u \ G.neighbors u
  neighbors_subset u := Finset.Subset.trans Finset.sdiff_subset (G'.neighbors_subset u)
  neighbors_of_notMem u hu := by
    rw [G'.neighbors_of_notMem u hu, Finset.empty_sdiff]

/-- Out-neighbors after removing overlap with `G`. -/
@[simp]
theorem neighbors_removeOverlap [DecidableEq X] (G G' : ProximityGraph D) (u : X) :
    (removeOverlap G G').neighbors u = G'.neighbors u \ G.neighbors u := by
  rfl

/-- After Phase 2 overlap removal, `G[u]` and `G'[u]` are disjoint for every vertex `u`. -/
theorem disjoint_removeOverlap [DecidableEq X] (G G' : ProximityGraph D) (u : X) :
    Disjoint (G.neighbors u) ((removeOverlap G G').neighbors u) := by
  rw [neighbors_removeOverlap]
  exact Finset.disjoint_sdiff

/-- Phase 2 overlap removal preserves the union `G[u] ∪ G'[u]` (`main.tex:486`). -/
theorem union_removeOverlap [DecidableEq X] (G G' : ProximityGraph D) (u : X) :
    G.neighbors u ∪ (removeOverlap G G').neighbors u = G.neighbors u ∪ G'.neighbors u := by
  rw [neighbors_removeOverlap, Finset.union_sdiff_self_eq_union]

/-- Phase 2 overlap removal does not increase out-degrees of `G'`. -/
theorem card_neighbors_removeOverlap_le [DecidableEq X] (G G' : ProximityGraph D) (u : X) :
    ((removeOverlap G G').neighbors u).card ≤ (G'.neighbors u).card :=
  Finset.card_le_card Finset.sdiff_subset

end ProximityGraph

/-- Internal state of Algorithm 1 (`\label{algo:greedy}`, `main.tex:176-196`), tracking the
bounded top-`L` candidate set `C`, the set of already-expanded vertices, and the set `V` of
visited vertices. -/
@[ext]
structure GreedySearchState (X : Type*) where
  /-- Current candidate set `C` (maintained at size `≤ L`). -/
  candidates : Finset X
  /-- Vertices whose out-neighborhoods have already been explored. -/
  expanded : Finset X
  /-- All vertices visited (expanded or encountered as neighbors) during the search. -/
  visited : Finset X

end ProximityGraphDef

section DeterministicSelection

variable {X : Type*} [PseudoMetricSpace X]

/-- Total order relation comparing points `a, b : X` first by `dist · x_q` and breaking ties by a
fixed linear order `tie` on `X`. -/
def distLe (tie : LinearOrder X) (x_q : X) (a b : X) : Prop :=
  dist a x_q < dist b x_q ∨ (dist a x_q = dist b x_q ∧ tie.le a b)

/-- `distLe` is reflexive. -/
theorem distLe_refl (tie : LinearOrder X) (x_q : X) (a : X) : distLe tie x_q a a :=
  Or.inr ⟨rfl, tie.le_refl a⟩

/-- `distLe` is transitive. -/
theorem distLe_trans (tie : LinearOrder X) (x_q : X) {a b c : X}
    (hab : distLe tie x_q a b) (hbc : distLe tie x_q b c) : distLe tie x_q a c := by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1.symm ▸ h2)
  · exact Or.inr ⟨h1.trans h2, tie.le_trans a b c h1' h2'⟩

/-- `distLe` is antisymmetric. -/
theorem distLe_antisymm (tie : LinearOrder X) (x_q : X) {a b : X}
    (hab : distLe tie x_q a b) (hba : distLe tie x_q b a) : a = b := by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hba with h2 | ⟨h2, h2'⟩
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · exact absurd (h2 ▸ h1) (lt_irrefl _)
  · exact absurd (h1 ▸ h2) (lt_irrefl _)
  · exact tie.le_antisymm a b h1' h2'

/-- `distLe` is total. -/
theorem distLe_total (tie : LinearOrder X) (x_q : X) (a b : X) :
    distLe tie x_q a b ∨ distLe tie x_q b a := by
  rcases lt_trichotomy (dist a x_q) (dist b x_q) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases tie.le_total a b with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

/-- `distLe` implies non-strict distance inequality. -/
theorem dist_le_of_distLe {tie : LinearOrder X} {x_q a b : X} (h : distLe tie x_q a b) :
    dist a x_q ≤ dist b x_q := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Strict distance inequality implies `distLe`. -/
theorem distLe_of_dist_lt {tie : LinearOrder X} {x_q a b : X} (h : dist a x_q < dist b x_q) :
    distLe tie x_q a b :=
  Or.inl h

local instance instIsTransDistLe (tie : LinearOrder X) (x_q : X) :
    IsTrans X (distLe tie x_q) :=
  ⟨fun _ _ _ ↦ distLe_trans tie x_q⟩

local instance instAntisymmDistLe (tie : LinearOrder X) (x_q : X) :
    Std.Antisymm (distLe tie x_q) :=
  ⟨fun _ _ ↦ distLe_antisymm tie x_q⟩

local instance instTotalDistLe (tie : LinearOrder X) (x_q : X) :
    Std.Total (distLe tie x_q) :=
  ⟨distLe_total tie x_q⟩

/-- Deterministic top-`m` selection from a finite set `S` ordered by `distLe tie x_q`, modeling
the bounded max-heap truncation to size `L` and top-`k` extraction in Algorithms 1–4. -/
noncomputable def topKByDist [DecidableEq X] (tie : LinearOrder X) (x_q : X) (m : ℕ)
    (S : Finset X) : Finset X := by
  classical
  exact ((S.sort (distLe tie x_q)).take m).toFinset

/-- Deterministic nearest point of `S` to `x_q` under `distLe tie x_q`, modeling `argmin` in
Algorithms 1–3. -/
noncomputable def nearestByDist (tie : LinearOrder X) (x_q : X) (S : Finset X)
    (hS : S.Nonempty) : X := by
  classical
  have hne : S.sort (distLe tie x_q) ≠ [] := by
    intro h
    have hlen := S.length_sort (distLe tie x_q)
    rw [h, List.length_nil] at hlen
    exact (Finset.card_pos.mpr hS).ne hlen
  exact (S.sort (distLe tie x_q)).head hne

/-- `topKByDist` always returns a subset of `S`. -/
theorem topKByDist_subset [DecidableEq X] (tie : LinearOrder X) (x_q : X) (m : ℕ) (S : Finset X) :
    topKByDist tie x_q m S ⊆ S := by
  classical
  unfold topKByDist
  intro x hx
  rw [List.mem_toFinset] at hx
  exact (S.mem_sort (distLe tie x_q)).mp (List.mem_of_mem_take hx)

/-- Exact cardinality of `topKByDist tie x_q m S`. -/
theorem card_topKByDist [DecidableEq X] (tie : LinearOrder X) (x_q : X) (m : ℕ) (S : Finset X) :
    (topKByDist tie x_q m S).card = min m S.card := by
  classical
  unfold topKByDist
  have hnd : ((S.sort (distLe tie x_q)).take m).Nodup :=
    (S.sort_nodup (distLe tie x_q)).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, S.length_sort (distLe tie x_q)]

/-- Cardinality of `topKByDist tie x_q m S` is at most `m`. -/
theorem card_topKByDist_le [DecidableEq X] (tie : LinearOrder X) (x_q : X) (m : ℕ) (S : Finset X) :
    (topKByDist tie x_q m S).card ≤ m := by
  rw [card_topKByDist]
  exact Nat.min_le_left _ _

/-- `topKByDist` is nonempty whenever `m > 0` and `S` is nonempty. -/
theorem topKByDist_nonempty [DecidableEq X] (tie : LinearOrder X) (x_q : X) {m : ℕ} {S : Finset X}
    (hm : 0 < m) (hS : S.Nonempty) : (topKByDist tie x_q m S).Nonempty := by
  rw [← Finset.card_pos, card_topKByDist]
  exact lt_min hm (Finset.card_pos.mpr hS)

/-- Every selected point in `topKByDist` precedes every unselected point of `S` under `distLe`. -/
theorem topKByDist_distLe [DecidableEq X] (tie : LinearOrder X) (x_q : X) (m : ℕ) (S : Finset X)
    {x_r x_b : X} (hr : x_r ∈ topKByDist tie x_q m S) (hb : x_b ∈ S)
    (hnot : x_b ∉ topKByDist tie x_q m S) : distLe tie x_q x_r x_b := by
  classical
  unfold topKByDist at hr hnot
  rw [List.mem_toFinset] at hr hnot
  let L := S.sort (distLe tie x_q)
  have hpw : L.Pairwise (distLe tie x_q) := S.pairwise_sort (distLe tie x_q)
  have hr' : x_r ∈ L.take m := hr
  have hbL : x_b ∈ L := (S.mem_sort (distLe tie x_q)).mpr hb
  have hsplit : L = L.take m ++ L.drop m := (List.take_append_drop m L).symm
  have hb_drop : x_b ∈ L.drop m := by
    have hmem : x_b ∈ L.take m ++ L.drop m := hsplit ▸ hbL
    rcases List.mem_append.mp hmem with h | h
    · exact absurd h hnot
    · exact h
  rw [hsplit, List.pairwise_append] at hpw
  exact hpw.2.2 x_r hr' x_b hb_drop

/-- Every selected point in `topKByDist` is at least as close to `x_q` as every unselected point. -/
theorem topKByDist_dist_le [DecidableEq X] (tie : LinearOrder X) (x_q : X) (m : ℕ) (S : Finset X)
    {x_r x_b : X} (hr : x_r ∈ topKByDist tie x_q m S) (hb : x_b ∈ S)
    (hnot : x_b ∉ topKByDist tie x_q m S) : dist x_r x_q ≤ dist x_b x_q :=
  dist_le_of_distLe (topKByDist_distLe tie x_q m S hr hb hnot)

/-- When `m ≤ S.card`, `topKByDist tie x_q m S` is an accurate $m$-NNs set of `x_q` in `S`. -/
theorem isKNNSet_topKByDist [DecidableEq X] (tie : LinearOrder X) (x_q : X) {m : ℕ} {S : Finset X}
    (hm : m ≤ S.card) : IsKNNSet S x_q m (topKByDist tie x_q m S) := by
  refine ⟨topKByDist_subset tie x_q m S, ?_, fun x_r hr x_b hb hnot ↦
    topKByDist_dist_le tie x_q m S hr hb hnot⟩
  rw [card_topKByDist, Nat.min_eq_left hm]

/-- Under strict boundary separation, `topKByDist` recovers the unique accurate $k$-NNs set
independently of the tie-breaker `tie`. -/
theorem topKByDist_eq_of_isStrictKNNSet [DecidableEq X] (tie : LinearOrder X) {D S : Finset X}
    {x_q : X} {k : ℕ} (hS : IsStrictKNNSet D x_q k S) :
    topKByDist tie x_q k D = S := by
  have hle : k ≤ D.card := hS.2.1 ▸ Finset.card_le_card hS.1
  exact (isStrictKNNSet_iff_unique.mp hS).2 _ (isKNNSet_topKByDist tie x_q hle)

/-- `nearestByDist` returns an element of `S`. -/
theorem nearestByDist_mem (tie : LinearOrder X) (x_q : X) (S : Finset X) (hS : S.Nonempty) :
    nearestByDist tie x_q S hS ∈ S := by
  classical
  unfold nearestByDist
  exact (S.mem_sort (distLe tie x_q)).mp (List.head_mem _)

omit [PseudoMetricSpace X] in
private theorem list_head_rel_of_pairwise {r : X → X → Prop} {L : List X} (hne : L ≠ [])
    (hpw : L.Pairwise r) (hrefl : ∀ x, r x x) {y : X} (hy : y ∈ L) : r (L.head hne) y := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.head_cons]
    rcases List.mem_cons.mp hy with rfl | hyt
    · exact hrefl y
    · exact (List.pairwise_cons.mp hpw).1 y hyt

omit [PseudoMetricSpace X] in
private theorem list_head_mem_take {L : List X} (hne : L ≠ []) {m : ℕ} (hm : 0 < m) :
    L.head hne ∈ L.take m := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a t =>
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m' => simp

/-- `nearestByDist` precedes every element of `S` under `distLe`. -/
theorem nearestByDist_distLe (tie : LinearOrder X) (x_q : X) (S : Finset X) (hS : S.Nonempty)
    {y : X} (hy : y ∈ S) : distLe tie x_q (nearestByDist tie x_q S hS) y := by
  classical
  unfold nearestByDist
  exact list_head_rel_of_pairwise _ (S.pairwise_sort (distLe tie x_q))
    (distLe_refl tie x_q) ((S.mem_sort (distLe tie x_q)).mpr hy)

/-- `nearestByDist` minimizes `dist · x_q` over `S`. -/
theorem nearestByDist_le (tie : LinearOrder X) (x_q : X) (S : Finset X) (hS : S.Nonempty)
    {y : X} (hy : y ∈ S) : dist (nearestByDist tie x_q S hS) x_q ≤ dist y x_q :=
  dist_le_of_distLe (nearestByDist_distLe tie x_q S hS hy)

/-- `nearestByDist` is a local optimum of `S` for query `x_q`. -/
theorem isLocalOptimum_nearestByDist (tie : LinearOrder X) (x_q : X) (S : Finset X)
    (hS : S.Nonempty) : IsLocalOptimum S x_q (nearestByDist tie x_q S hS) :=
  ⟨nearestByDist_mem tie x_q S hS, fun _ hy ↦ nearestByDist_le tie x_q S hS hy⟩

/-- For `m > 0`, `nearestByDist tie x_q S hS` belongs to `topKByDist tie x_q m S`. -/
theorem nearestByDist_mem_topKByDist [DecidableEq X] (tie : LinearOrder X) (x_q : X) {m : ℕ}
    {S : Finset X} (hm : 0 < m) (hS : S.Nonempty) :
    nearestByDist tie x_q S hS ∈ topKByDist tie x_q m S := by
  classical
  unfold nearestByDist topKByDist
  rw [List.mem_toFinset]
  exact list_head_mem_take _ hm

/-- Truncating `S` to `topKByDist tie x_q m S` (`m > 0`) preserves the minimum distance to `x_q`. -/
theorem nearestByDist_topKByDist_dist_eq [DecidableEq X] (tie : LinearOrder X) (x_q : X) {m : ℕ}
    {S : Finset X} (hm : 0 < m) (hS : S.Nonempty) :
    dist (nearestByDist tie x_q (topKByDist tie x_q m S) (topKByDist_nonempty tie x_q hm hS)) x_q =
      dist (nearestByDist tie x_q S hS) x_q := by
  apply le_antisymm
  · exact nearestByDist_le tie x_q _ _ (nearestByDist_mem_topKByDist tie x_q hm hS)
  · exact nearestByDist_le tie x_q S hS
      (topKByDist_subset tie x_q m S (nearestByDist_mem tie x_q _ _))

/-- If `x_g` is the unique global optimum in `S`, then `nearestByDist` returns `x_g` independently
of `tie`. -/
theorem nearestByDist_eq_of_isUniqueGlobalOptimum (tie : LinearOrder X) {S : Finset X}
    {x_q x_g : X} (hS : S.Nonempty) (hu : IsUniqueGlobalOptimum S x_q x_g) :
    nearestByDist tie x_q S hS = x_g :=
  hu.eq_of_isGlobalOptimum
    ⟨nearestByDist_mem tie x_q S hS, fun _ hy ↦ nearestByDist_le tie x_q S hS hy⟩

end DeterministicSelection

end Papers.arxiv_2506_13144
