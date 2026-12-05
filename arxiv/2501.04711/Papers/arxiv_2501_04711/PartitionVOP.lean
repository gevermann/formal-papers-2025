module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debdas Ghosh, Anshika, Jen-Chih Yao, and
   Xiaopeng Zhao, "Quasi-Newton Method for Set Optimization Problems with Set-Valued Mapping Given
   by Finitely Many Vector-Valued Functions", arXiv:2501.04711, https://arxiv.org/abs/2501.04711.
   Original paper copyright (c) 2024 the author(s), licensed under CC-BY-4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_04711.Preliminaries
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card

/-!
# Section 3.1: Active Indices, Partition Sets, Family of `(VOP)`s, and Stationarity

This module formalizes Section 3.1 (`Revision_Paper.tex`, lines 280–471) of `arXiv:2501.04711`:

1. **Active index mappings (Definition 3.1, `Revision_Paper.tex:296-312`)**: `activeMinIdx` (`I`),
   `activeWMinIdx` (`I_W`), and fiber indices `activeFiberIdx` (`I_r`), together with fiber
   emptiness outside `Min(F(x), K)`, pairwise disjointness, and the disjoint union identity
   `I(x) = ⋃_{u ∈ Min(F(x), K)} I_u(x)`.
2. **Minimal-set cardinality and partition set (Definitions 3.2–3.3,
   `Revision_Paper.tex:317-338`)**: `minCard` (`w(x) = |Min(F(x), K)|`), enumeration Cartesian
   products `enumPartitionSet` (`∏_{j=1}^{w(x)} I_{r_j}(x)`), canonical sorted-tuple partition set
   `partitionSet` (`P_x`), explicit bijection between `enumPartitionSet` and `partitionSet` for
   every enumeration of `Min(F(x), K)`, product cardinality formula, and nonemptiness.
3. **Vector optimization family `(VOP)` & equivalence theorem (Theorem 3.4,
`Revision_Paper.tex:350-360`)**:
   `vopObj` (`f̃^a`), product cone `vopConeSet` (`K̃ = ∏_{j=1}^{w̄} K`), `IsLocalWeakMinVOP`, and
   the bidirectional equivalence `isLocalWeakMinSOP_iff_forall_vop`.
4. **Stationary points and necessary optimality (Definitions 3.5–3.6, Lemmas 3.7–3.8,
   `Revision_Paper.tex:374-470`)**: `IsStationarySOP`, Gerstewitz characterization
   `isStationarySOP_iff_gerstewitz`, `IsStationaryVOP`,
   `isStationarySOP_iff_forall_isStationaryVOP`, and `IsLocalWeakMinSOP.isStationarySOP`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2501_04711

/-! ### Active index mappings and minimal-set cardinality -/

section ActiveIndicesAndPartition

variable {n m p : ℕ}

/-- **Definition 3.1(i) (`Revision_Paper.tex:298-300`)**:
Active index set of minimal elements `I(x) = {i ∈ [p] : f^i(x) ∈ Min(F(x), K)}`. -/
noncomputable def activeMinIdx (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter (fun i ↦ F.f i x ∈ coneMinSet K (F.eval x))

/-- **Definition 3.1(ii) (`Revision_Paper.tex:302-305`)**:
Active index set of weakly minimal elements `I_W(x) = {i ∈ [p] : f^i(x) ∈ WMin(F(x), K)}`. -/
noncomputable def activeWMinIdx (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter (fun i ↦ F.f i x ∈ coneWMinSet K (F.eval x))

/-- **Definition 3.1(iii) (`Revision_Paper.tex:306-309`)**:
Active fiber index set `I_r(x) = {i ∈ I(x) : f^i(x) = r}` for `r ∈ ℝ^m`. -/
noncomputable def activeFiberIdx (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) (r : EuclidVec m) : Finset (Fin p) := by
  classical
  exact (activeMinIdx F K x).filter (fun i ↦ F.f i x = r)

@[simp]
theorem mem_activeMinIdx_iff {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {x : EuclidVec n} {i : Fin p} :
    i ∈ activeMinIdx F K x ↔ F.f i x ∈ coneMinSet K (F.eval x) := by
  classical
  simp [activeMinIdx]

@[simp]
theorem mem_activeWMinIdx_iff {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {x : EuclidVec n} {i : Fin p} :
    i ∈ activeWMinIdx F K x ↔ F.f i x ∈ coneWMinSet K (F.eval x) := by
  classical
  simp [activeWMinIdx]

@[simp]
theorem mem_activeFiberIdx_iff {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {x : EuclidVec n} {r : EuclidVec m} {i : Fin p} :
    i ∈ activeFiberIdx F K x r ↔ i ∈ activeMinIdx F K x ∧ F.f i x = r := by
  classical
  simp [activeFiberIdx]

/-- Every active minimal index is an active weakly minimal index (`I(x) ⊆ I_W(x)`). -/
theorem activeMinIdx_subset_activeWMinIdx [NeZero m] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient) (x : EuclidVec n) :
    activeMinIdx F K x ⊆ activeWMinIdx F K x := by
  intro i hi
  rw [mem_activeMinIdx_iff] at hi
  exact mem_activeWMinIdx_iff.mpr (coneMinSet_subset_coneWMinSet hK (F.eval x) hi)

/-- Finite `Finset` realization of `Min(F(x), K)` as the image of `activeMinIdx F K x`. -/
noncomputable def minValFinset (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) : Finset (EuclidVec m) := by
  classical
  exact (activeMinIdx F K x).image (fun i ↦ F.f i x)

@[simp]
theorem coe_minValFinset (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) :
    (minValFinset F K x : Set (EuclidVec m)) = coneMinSet K (F.eval x) := by
  classical
  ext r
  simp only [minValFinset, Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_activeMinIdx_iff]
  refine ⟨fun ⟨i, hi, hri⟩ ↦ hri ▸ hi, fun hr ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hr.1
  exact ⟨i, hr, rfl⟩

@[simp]
theorem mem_minValFinset_iff {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {x : EuclidVec n} {r : EuclidVec m} :
    r ∈ minValFinset F K x ↔ r ∈ coneMinSet K (F.eval x) := by
  rw [← Finset.mem_coe, coe_minValFinset]

/-- **Definition 3.1(iii) (`Revision_Paper.tex:310`)**:
For `u ∉ Min(F(x), K)`, the fiber `I_u(x)` is empty. -/
theorem activeFiberIdx_eq_empty_of_notMem {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} {x : EuclidVec n} {u : EuclidVec m}
    (hu : u ∉ coneMinSet K (F.eval x)) :
    activeFiberIdx F K x u = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_activeFiberIdx_iff, mem_activeMinIdx_iff] at hi
  exact hu (hi.2 ▸ hi.1)

/-- Every `u ∈ Min(F(x), K)` has a nonempty index fiber `I_u(x)`. -/
theorem activeFiberIdx_nonempty_of_mem {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} {x : EuclidVec n} {u : EuclidVec m}
    (hu : u ∈ coneMinSet K (F.eval x)) :
    (activeFiberIdx F K x u).Nonempty := by
  obtain ⟨i, rfl⟩ := hu.1
  exact ⟨i, mem_activeFiberIdx_iff.mpr ⟨mem_activeMinIdx_iff.mpr hu, rfl⟩⟩

/-- **Definition 3.1(iii) (`Revision_Paper.tex:310`)**:
Distinct vectors `u ≠ v` in `ℝ^m` have disjoint active fibers `I_u(x) ∩ I_v(x) = ∅`. -/
theorem disjoint_activeFiberIdx {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {x : EuclidVec n} {u v : EuclidVec m} (huv : u ≠ v) :
    Disjoint (activeFiberIdx F K x u) (activeFiberIdx F K x v) := by
  rw [Finset.disjoint_left]
  intro i hiu hiv
  rw [mem_activeFiberIdx_iff] at hiu hiv
  exact huv (hiu.2.symm.trans hiv.2)

/-- **Definition 3.1(iii) (`Revision_Paper.tex:310`)**:
`I(x) = ⋃_{u ∈ Min(F(x), K)} I_u(x)`. -/
theorem biUnion_activeFiberIdx_eq_activeMinIdx (F : FiniteSetObj n m p)
    (K : ProperCone ℝ (EuclidVec m)) (x : EuclidVec n) :
    (minValFinset F K x).biUnion (activeFiberIdx F K x) = activeMinIdx F K x := by
  ext i
  simp only [Finset.mem_biUnion, mem_minValFinset_iff, mem_activeFiberIdx_iff,
    mem_activeMinIdx_iff]
  exact ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ⟨F.f i x, hi, hi, rfl⟩⟩

/-- **Definition 3.2 (`\label{cardinality_w}`, `Revision_Paper.tex:317-321`)**:
Cardinality `w(x) = |Min(F(x), K)|` of the set of minimal elements of `F(x)` wrt `K`. -/
noncomputable def minCard (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) : ℕ :=
  (coneMinSet K (F.eval x)).ncard

theorem minCard_def (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) :
    minCard F K x = (coneMinSet K (F.eval x)).ncard := rfl

theorem minCard_eq_card_minValFinset (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) :
    minCard F K x = (minValFinset F K x).card := by
  rw [minCard, ← coe_minValFinset, Set.ncard_coe_finset]

theorem minCard_pos [NeZero p] {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    (hK : K.IsSalient) (x : EuclidVec n) :
    0 < minCard F K x := by
  rw [minCard_eq_card_minValFinset, Finset.card_pos]
  obtain ⟨z, hz⟩ := coneMinSet_nonempty_of_isCompact hK (F.eval_isCompact x) (F.eval_nonempty x)
  exact ⟨z, mem_minValFinset_iff.mpr hz⟩

theorem minCard_le_card_activeMinIdx (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) :
    minCard F K x ≤ (activeMinIdx F K x).card := by
  classical
  rw [minCard_eq_card_minValFinset, minValFinset]
  exact Finset.card_image_le

theorem minCard_le (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) :
    minCard F K x ≤ p :=
  (minCard_le_card_activeMinIdx F K x).trans
    ((Finset.card_le_univ (activeMinIdx F K x)).trans_eq (Fintype.card_fin p))

/-- Predicate asserting that `r = [r_1, ..., r_w]` is a duplicate-free enumeration of
`Min(F(x), K)` (`Revision_Paper.tex:326-327`). -/
def IsMinEnumeration (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) (r : List (EuclidVec m)) : Prop :=
  r.Nodup ∧ ∀ z : EuclidVec m, z ∈ r ↔ z ∈ coneMinSet K (F.eval x)

theorem IsMinEnumeration.length_eq {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {x : EuclidVec n} {r : List (EuclidVec m)} (hr : IsMinEnumeration F K x r) :
    r.length = minCard F K x := by
  classical
  have hfin : r.toFinset = minValFinset F K x := by
    ext z
    simp [hr.2]
  rw [minCard_eq_card_minValFinset, ← hfin, List.toFinset_card_of_nodup hr.1]

/-- **Definition 3.3 (`Revision_Paper.tex:325-328`)**:
Ordered Cartesian product `∏_{j=1}^{w(x)} I_{r_j}(x)` associated with an enumeration `r` of
`Min(F(x), K)`: tuples `a = [a_1, ..., a_w]` with `a_j ∈ I_{r_j}(x)` for every `j`. -/
def enumPartitionSet (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) (r : List (EuclidVec m)) : Set (List (Fin p)) :=
  {a : List (Fin p) | List.Forall₂ (fun i z ↦ i ∈ activeFiberIdx F K x z) a r}

theorem mem_enumPartitionSet_iff {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} {x : EuclidVec n} {r : List (EuclidVec m)}
    {a : List (Fin p)} :
    a ∈ enumPartitionSet F K x r ↔
      a.length = r.length ∧
        ∀ (j : ℕ) (ha : j < a.length) (hr : j < r.length),
          a[j] ∈ activeFiberIdx F K x r[j] := by
  rw [enumPartitionSet, Set.mem_ofPred_eq, List.forall₂_iff_get]
  rfl

private theorem pairwise_lt_sort {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hne : (s.sort (· ≤ ·)).Pairwise (· ≠ ·) := s.sort_nodup (· ≤ ·)
  exact (List.pairwise_and_iff.mpr ⟨hle, hne⟩).imp fun h ↦ lt_of_le_of_ne h.1 h.2

theorem eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | a :: l₁, [], _, _, h => False.elim ((h a).mp List.mem_cons_self |> List.not_mem_nil)
  | [], b :: l₂, _, _, h => False.elim ((h b).mpr List.mem_cons_self |> List.not_mem_nil)
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      have ha_mem : a ∈ b :: l₂ := (h a).mp List.mem_cons_self
      have hb_mem : b ∈ a :: l₁ := (h b).mpr List.mem_cons_self
      rcases List.mem_cons.mp ha_mem with rfl | ha_tl
      · rfl
      · rcases List.mem_cons.mp hb_mem with rfl | hb_tl
        · rfl
        · exact False.elim ((lt_asymm (h₂.1 a ha_tl) (h₁.1 b hb_tl)))
    subst hab
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff h₁.2 h₂.2 fun x ↦ ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
    · have hne : x ≠ a := (h₁.1 x hx₁).ne'
      exact (List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx₁))).resolve_left hne
    · have hne : x ≠ a := (h₂.1 x hx₂).ne'
      exact (List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx₂))).resolve_left hne

private theorem forall₂_attach_map {α β : Type*} {R : α → β → Prop}
    (l : List β) (idx : ∀ z ∈ l, α) (hR : ∀ z (hz : z ∈ l), R (idx z hz) z) :
    List.Forall₂ R (l.attach.map fun z ↦ idx z.1 z.2) l := by
  rw [List.forall₂_map_left_iff]
  have hsame : ∀ s : List {z // z ∈ l},
      List.Forall₂ (fun z b ↦ R (idx z.1 z.2) b) s (s.map Subtype.val) := by
    intro s
    induction s with
    | nil => exact List.Forall₂.nil
    | cons z tl ih => exact List.Forall₂.cons (hR z.1 z.2) ih
  simpa [List.attach_map_subtype_val] using hsame l.attach

/-- **Definition 3.3 (`Revision_Paper.tex:325-338`)**:
Canonical `Finset` of partition selectors `P_x` at `x`: strictly increasing index tuples
`a = [a_1, ..., a_{w(x)}]` in `[p]` picking exactly one active index from each fiber `I_r(x)`
for `r ∈ Min(F(x), K)`. -/
noncomputable def partitionSet (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (x : EuclidVec n) : Finset (List (Fin p)) := by
  classical
  exact ((Finset.powersetCard (minCard F K x) (activeMinIdx F K x)).filter
    (fun s ↦ s.image (fun i ↦ F.f i x) = minValFinset F K x)).image
    (fun s ↦ s.sort (· ≤ ·))

/-- Characterization of `a ∈ partitionSet F K x`: `a` is strictly increasing, has length `w(x)`,
consists of minimal indices `I(x)`, and hits every `r ∈ Min(F(x), K)` exactly once. -/
theorem mem_partitionSet_iff {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {x : EuclidVec n} {a : List (Fin p)} :
    a ∈ partitionSet F K x ↔
      a.Pairwise (· < ·) ∧ a.length = minCard F K x ∧
        (∀ i ∈ a, i ∈ activeMinIdx F K x) ∧
        (∀ r ∈ coneMinSet K (F.eval x), ∃ i ∈ a, F.f i x = r) := by
  classical
  simp only [partitionSet, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, ⟨⟨hs_sub, hs_card⟩, hs_img⟩, rfl⟩
    refine ⟨pairwise_lt_sort s, ?_, ?_, ?_⟩
    · rw [Finset.length_sort, hs_card]
    · intro i hi
      rw [Finset.mem_sort] at hi
      exact hs_sub hi
    · intro r hr
      have hr' : r ∈ s.image (fun i ↦ F.f i x) := by
        rw [hs_img, mem_minValFinset_iff]
        exact hr
      obtain ⟨i, his, hfi⟩ := Finset.mem_image.mp hr'
      exact ⟨i, (Finset.mem_sort (· ≤ ·)).mpr his, hfi⟩
  · rintro ⟨hpw, hlen, hsub, hsurj⟩
    refine ⟨a.toFinset, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i hi
      exact hsub i (List.mem_toFinset.mp hi)
    · rw [List.toFinset_card_of_nodup hpw.nodup, hlen]
    · ext r
      simp only [Finset.mem_image, List.mem_toFinset, mem_minValFinset_iff]
      exact ⟨fun ⟨i, hi, hfi⟩ ↦ hfi ▸ mem_activeMinIdx_iff.mp (hsub i hi), hsurj r⟩
    · refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_sort a.toFinset) hpw fun i ↦ ?_
      rw [Finset.mem_sort, List.mem_toFinset]

theorem length_of_mem_partitionSet {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {x : EuclidVec n} {a : List (Fin p)} (ha : a ∈ partitionSet F K x) :
    a.length = minCard F K x :=
  (mem_partitionSet_iff.mp ha).2.1

theorem nodup_map_of_mem_partitionSet {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {x : EuclidVec n} {a : List (Fin p)} (ha : a ∈ partitionSet F K x) :
    (a.map (fun i ↦ F.f i x)).Nodup := by
  classical
  obtain ⟨hpw, hlen, _, hsurj⟩ := mem_partitionSet_iff.mp ha
  have hsub : minValFinset F K x ⊆ a.toFinset.image (fun i ↦ F.f i x) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := hsurj r (mem_minValFinset_iff.mp hr)
    exact Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩
  have hcard_ge : a.toFinset.card ≤ (a.toFinset.image (fun i ↦ F.f i x)).card := by
    rw [List.toFinset_card_of_nodup hpw.nodup, hlen, minCard_eq_card_minValFinset]
    exact Finset.card_le_card hsub
  have hinj : Set.InjOn (fun i ↦ F.f i x) (a.toFinset : Set (Fin p)) :=
    Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le hcard_ge)
  rw [List.nodup_map_iff_inj_on hpw.nodup]
  intro i₁ hi₁ i₂ hi₂ heq
  exact hinj (List.mem_toFinset.mpr hi₁) (List.mem_toFinset.mpr hi₂) heq

/-- Canonical bijection between the ordered product `{a | List.Forall₂ (i ∈ I_z(x)) a r}` for any
minimal-set enumeration `r` and `partitionSet F K x`, given by sorting indices (`s.sort (· ≤ ·)`).
Because the fibers `I_{r_j}(x)` are pairwise disjoint, every tuple in `∏_j I_{r_j}(x)` is uniquely
recovered from its sorted index list. -/
theorem bijOn_sort_forall₂_partitionSet {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {x : EuclidVec n} {r : List (EuclidVec m)} (hr : IsMinEnumeration F K x r) :
    Set.BijOn (fun a : List (Fin p) ↦ a.toFinset.sort (· ≤ ·))
      {a : List (Fin p) | List.Forall₂ (fun i z ↦ i ∈ activeFiberIdx F K x z) a r}
      (partitionSet F K x : Set (List (Fin p))) := by
  classical
  have hnodup_a : ∀ {a : List (Fin p)},
      List.Forall₂ (fun i z ↦ i ∈ activeFiberIdx F K x z) a r → a.Nodup := by
    intro a hfa
    have hmem_fa := List.forall₂_iff_get.mp hfa
    rw [List.nodup_iff_injective_get]
    intro j₁ j₂ hj
    have h₁ := mem_activeFiberIdx_iff.mp (hmem_fa.2 j₁.1 j₁.2 (hmem_fa.1 ▸ j₁.2))
    have h₂ := mem_activeFiberIdx_iff.mp (hmem_fa.2 j₂.1 j₂.2 (hmem_fa.1 ▸ j₂.2))
    have heq_r : r.get ⟨j₁.1, hmem_fa.1 ▸ j₁.2⟩ = r.get ⟨j₂.1, hmem_fa.1 ▸ j₂.2⟩ := by
      change r[j₁.1]'(hmem_fa.1 ▸ j₁.2) = r[j₂.1]'(hmem_fa.1 ▸ j₂.2)
      have hget : a[j₁.1] = a[j₂.1] := hj
      calc
        r[j₁.1]'(hmem_fa.1 ▸ j₁.2) = F.f a[j₁.1] x := h₁.2.symm
        _ = F.f a[j₂.1] x := by rw [hget]
        _ = r[j₂.1]'(hmem_fa.1 ▸ j₂.2) := h₂.2
    have hfin_r := (List.nodup_iff_injective_get.mp hr.1) heq_r
    exact Fin.ext (by simpa using congrArg Fin.val hfin_r)
  refine ⟨fun a hfa ↦ ?_, fun a₁ hfa₁ a₂ hfa₂ heq ↦ ?_, fun b hb ↦ ?_⟩
  · have hnd := hnodup_a hfa
    have hmem_fa := List.forall₂_iff_get.mp hfa
    rw [Finset.mem_coe, mem_partitionSet_iff]
    refine ⟨pairwise_lt_sort a.toFinset, ?_, ?_, ?_⟩
    · rw [Finset.length_sort, List.toFinset_card_of_nodup hnd, hmem_fa.1, hr.length_eq]
    · intro i hi
      rw [Finset.mem_sort, List.mem_toFinset, List.mem_iff_get] at hi
      obtain ⟨j, rfl⟩ := hi
      exact (mem_activeFiberIdx_iff.mp (hmem_fa.2 j.1 j.2 (hmem_fa.1 ▸ j.2))).1
    · intro z hz
      have hzr : z ∈ r := (hr.2 z).mpr hz
      rw [List.mem_iff_get] at hzr
      obtain ⟨j, rfl⟩ := hzr
      have hj' : j.1 < a.length := hmem_fa.1.symm ▸ j.2
      have hmem := mem_activeFiberIdx_iff.mp (hmem_fa.2 j.1 hj' j.2)
      refine ⟨a[j.1]'hj', ?_, hmem.2⟩
      rw [Finset.mem_sort, List.mem_toFinset]
      exact List.getElem_mem hj'
  · dsimp only at heq
    have hfin : a₁.toFinset = a₂.toFinset := by
      ext i
      rw [← Finset.mem_sort (r := (· ≤ ·)), heq, Finset.mem_sort]
    have hm₁ := List.forall₂_iff_get.mp hfa₁
    have hm₂ := List.forall₂_iff_get.mp hfa₂
    refine List.ext_getElem (hm₁.1.trans hm₂.1.symm) fun j hj₁ hj₂ ↦ ?_
    have himem : a₁[j] ∈ a₂ := by
      rw [← List.mem_toFinset, ← hfin, List.mem_toFinset]
      exact List.getElem_mem hj₁
    rw [List.mem_iff_get] at himem
    obtain ⟨k, hk⟩ := himem
    have h₁ := mem_activeFiberIdx_iff.mp (hm₁.2 j hj₁ (hm₁.1 ▸ hj₁))
    have h₂ := mem_activeFiberIdx_iff.mp (hm₂.2 k.1 k.2 (hm₂.1 ▸ k.2))
    have hrjk : r.get ⟨j, hm₁.1 ▸ hj₁⟩ = r.get ⟨k.1, hm₂.1 ▸ k.2⟩ := by
      change r[j]'(hm₁.1 ▸ hj₁) = r[k.1]'(hm₂.1 ▸ k.2)
      have hk' : a₂[k.1] = a₁[j] := hk
      calc
        r[j]'(hm₁.1 ▸ hj₁) = F.f a₁[j] x := h₁.2.symm
        _ = F.f a₂[k.1] x := by rw [hk']
        _ = r[k.1]'(hm₂.1 ▸ k.2) := h₂.2
    have hjk : j = k.1 :=
      congrArg Fin.val ((List.nodup_iff_injective_get.mp hr.1) hrjk)
    subst hjk
    exact hk.symm
  · rw [Finset.mem_coe, mem_partitionSet_iff] at hb
    obtain ⟨hpw, hlen, hsub, hsurj⟩ := hb
    have hex : ∀ z ∈ r, ∃ i ∈ b, i ∈ activeFiberIdx F K x z := by
      intro z hzr
      have hz := (hr.2 z).mp hzr
      obtain ⟨i, hib, hfi⟩ := hsurj z hz
      exact ⟨i, hib, mem_activeFiberIdx_iff.mpr ⟨hsub i hib, hfi⟩⟩
    choose idx hidx_mem hidx_fib using hex
    let a : List (Fin p) := r.attach.map (fun z ↦ idx z.1 z.2)
    have hfa : List.Forall₂ (fun i z ↦ i ∈ activeFiberIdx F K x z) a r :=
      forall₂_attach_map r idx hidx_fib
    refine ⟨a, hfa, ?_⟩
    dsimp only
    have hnd := hnodup_a hfa
    have hsub_fin : a.toFinset ⊆ b.toFinset := by
      intro i hi
      rw [List.mem_toFinset] at hi ⊢
      simp only [a, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hi
      obtain ⟨z, hzr, rfl⟩ := hi
      exact hidx_mem z hzr
    have hcard_eq : a.toFinset.card = b.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hpw.nodup]
      simp [a, hr.length_eq, hlen]
    have hfin_eq : a.toFinset = b.toFinset := Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
    rw [hfin_eq]
    refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_sort b.toFinset) hpw fun i ↦ ?_
    rw [Finset.mem_sort, List.mem_toFinset]

/-- The partition set `P_x` is nonempty at every `x ∈ ℝ^n`. -/
theorem partitionSet_nonempty (F : FiniteSetObj n m p)
    (K : ProperCone ℝ (EuclidVec m)) (x : EuclidVec n) :
    (partitionSet F K x).Nonempty := by
  classical
  let r : List (EuclidVec m) := (minValFinset F K x).toList
  have hr : IsMinEnumeration F K x r :=
    ⟨Finset.nodup_toList _, fun z ↦ by simp [r]⟩
  have hex : ∀ z ∈ r, ∃ i : Fin p, i ∈ activeFiberIdx F K x z := fun z hz ↦
    activeFiberIdx_nonempty_of_mem ((hr.2 z).mp hz)
  choose idx hidx using hex
  let a : List (Fin p) := r.attach.map (fun z ↦ idx z.1 z.2)
  have hfa : List.Forall₂ (fun i z ↦ i ∈ activeFiberIdx F K x z) a r :=
    forall₂_attach_map r idx hidx
  exact ⟨a.toFinset.sort (· ≤ ·), (bijOn_sort_forall₂_partitionSet hr).mapsTo hfa⟩

end ActiveIndicesAndPartition

/-! ### Family of vector optimization problems `(VOP)` and Theorem 3.4 -/

section VectorOptimizationEquivalence

variable {n m p : ℕ}

/-- Vector-valued objective `f̃^a : ℝ^n → ∏_{j=1}^{|a|} ℝ^m` associated with a tuple
`a = [a_1, ..., a_w]` (`Revision_Paper.tex:351-355`). -/
def vopObj (F : FiniteSetObj n m p) (a : List (Fin p)) (x : EuclidVec n) :
    Fin a.length → EuclidVec m :=
  fun j ↦ F.f a[j] x

/-- Product ordering cone `K̃ = ∏_{j=1}^w K` in `∏_{j=1}^w ℝ^m` (`Revision_Paper.tex:356`). -/
def vopConeSet (K : ProperCone ℝ (EuclidVec m)) (w : ℕ) : Set (Fin w → EuclidVec m) :=
  Set.univ.pi (fun _ : Fin w ↦ (K : Set (EuclidVec m)))

/-- The topological interior of the finite product cone `K̃ = ∏_{j=1}^w K` equals
`∏_{j=1}^w interior K`. -/
theorem interior_vopConeSet (K : ProperCone ℝ (EuclidVec m)) (w : ℕ) :
    interior (vopConeSet K w) =
      Set.univ.pi (fun _ : Fin w ↦ interior (K : Set (EuclidVec m))) := by
  rw [vopConeSet, interior_pi_set Set.finite_univ]

/-- Product-cone partial order `y ≼_{K̃} z` (`Revision_Paper.tex:356`). -/
def VopConeLe (K : ProperCone ℝ (EuclidVec m)) {w : ℕ} (y z : Fin w → EuclidVec m) : Prop :=
  z - y ∈ vopConeSet K w

/-- Product-cone strict order `y ≺_{K̃} z` (`Revision_Paper.tex:356-359`). -/
def VopConeLt (K : ProperCone ℝ (EuclidVec m)) {w : ℕ} (y z : Fin w → EuclidVec m) : Prop :=
  z - y ∈ interior (vopConeSet K w)

@[simp]
theorem vopConeLe_iff {K : ProperCone ℝ (EuclidVec m)} {w : ℕ} {y z : Fin w → EuclidVec m} :
    VopConeLe K y z ↔ ∀ j : Fin w, ConeLe K (y j) (z j) := by
  simp [VopConeLe, vopConeSet, coneLe_iff]

@[simp]
theorem vopConeLt_iff {K : ProperCone ℝ (EuclidVec m)} {w : ℕ} {y z : Fin w → EuclidVec m} :
    VopConeLt K y z ↔ ∀ j : Fin w, ConeLt K (y j) (z j) := by
  rw [VopConeLt, interior_vopConeSet]
  simp [coneLt_iff]

/-- Local weak minimality for the vector optimization problem `(VOP)` associated with `a`
(`Revision_Paper.tex:356-360`). -/
def IsLocalWeakMinVOP (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (a : List (Fin p)) (xBar : EuclidVec n) : Prop :=
  ∃ U ∈ 𝓝 xBar, ∀ x ∈ U, ¬ VopConeLt K (vopObj F a x) (vopObj F a xBar)

/-- **Theorem 3.4 (`\label{equivalence_relation}`, `Revision_Paper.tex:350-360`)**:
`xBar` is a local weakly minimal solution of `(SOP)` if and only if for every `a ∈ P_{xBar}`,
`xBar` is a local weakly minimal solution of `(VOP)` for `f̃^a`. -/
theorem isLocalWeakMinSOP_iff_forall_vop {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient) {xBar : EuclidVec n} :
    IsLocalWeakMinSOP F K xBar ↔
      ∀ a ∈ partitionSet F K xBar, IsLocalWeakMinVOP F K a xBar := by
  classical
  refine ⟨fun ⟨U, hU, hmin⟩ a ha ↦ ⟨U, hU, fun x hx hvop ↦ hmin x hx ?_⟩, fun hvop ↦ ?_⟩
  · rw [vopConeLt_iff] at hvop
    obtain ⟨_, _, _, hsurj⟩ := mem_partitionSet_iff.mp ha
    rintro z hz
    obtain ⟨r, hr, hrz⟩ :=
      exists_mem_coneMinSet_coneLe_of_isCompact hK (F.eval_isCompact xBar) hz
    obtain ⟨i, hia, rfl⟩ := hsurj r hr
    rw [List.mem_iff_get] at hia
    obtain ⟨j, hj_eq⟩ := hia
    subst hj_eq
    have hjlt : F.f a[j.1] xBar - F.f a[j.1] x ∈ interior (K : Set (EuclidVec m)) := hvop j
    refine ⟨F.f a[j.1] x, ⟨a[j.1], rfl⟩, z - F.f a[j.1] x, ?_, add_sub_cancel _ _⟩
    have hrz' : z - F.f a[j.1] xBar ∈ K := hrz
    have hsum := add_mem_interior_cone hjlt hrz'
    rwa [add_comm, sub_add_sub_cancel] at hsum
  · choose Ua hUa hUa_min using fun a : {a // a ∈ partitionSet F K xBar} ↦ hvop a.1 a.2
    let U₁ : Set (EuclidVec n) := ⋂ a : {a // a ∈ partitionSet F K xBar}, Ua a
    have hU₁ : U₁ ∈ 𝓝 xBar := Filter.iInter_mem.mpr hUa
    have hopen : ∀ r ∈ minValFinset F K xBar, ∀ b : Fin p,
        b ∉ activeFiberIdx F K xBar r →
        ∀ᶠ x in 𝓝 xBar, r - F.f b x ∉ (K : Set (EuclidVec m)) := by
      intro r hr b hb
      rw [mem_minValFinset_iff] at hr
      have hne : F.f b xBar ≠ r := fun heq ↦
        hb (mem_activeFiberIdx_iff.mpr ⟨mem_activeMinIdx_iff.mpr (heq ▸ hr), heq⟩)
      have hnotK : r - F.f b xBar ∉ (K : Set (EuclidVec m)) := fun hmem ↦
        hne ((mem_coneMinSet_iff.mp hr).2 (F.f b xBar) ⟨b, rfl⟩ hmem)
      exact (K.isClosed.isOpen_compl.preimage (continuous_const.sub (F.continuous b))).mem_nhds
        hnotK
    let U₂ : Set (EuclidVec n) :=
      ⋂ r ∈ minValFinset F K xBar,
        ⋂ (b : Fin p) (_ : b ∉ activeFiberIdx F K xBar r),
          {x | r - F.f b x ∉ (K : Set (EuclidVec m))}
    have hU₂ : U₂ ∈ 𝓝 xBar := by
      refine (Filter.biInter_finset_mem (minValFinset F K xBar)).mpr fun r hr ↦ ?_
      refine Filter.iInter_mem.mpr fun b ↦ Filter.iInter_mem.mpr fun hb ↦
        hopen r hr b hb
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun x ⟨hx₁, hx₂⟩ hlt ↦ ?_⟩
    let rList : List (EuclidVec m) := (minValFinset F K xBar).toList
    have hrEnum : IsMinEnumeration F K xBar rList :=
      ⟨Finset.nodup_toList _, fun z ↦ by simp [rList]⟩
    have hex : ∀ z ∈ rList, ∃ b : Fin p,
        b ∈ activeFiberIdx F K xBar z ∧ ConeLt K (F.f b x) z := by
      intro z hzr
      have hz_min : z ∈ coneMinSet K (F.eval xBar) := (hrEnum.2 z).mp hzr
      obtain ⟨y₀, ⟨b, hy₀_eq⟩, k, hk, hzk⟩ := hlt hz_min.1
      have hzk' : F.f b x + k = z := by
        dsimp at hy₀_eq
        rwa [hy₀_eq]
      have hdiff : z - F.f b x ∈ interior (K : Set (EuclidVec m)) := by
        rwa [← hzk', add_sub_cancel_left]
      have hfib : b ∈ activeFiberIdx F K xBar z := by
        by_contra hb
        have hnot : z - F.f b x ∉ (K : Set (EuclidVec m)) := by
          simp only [U₂, Set.mem_iInter] at hx₂
          exact hx₂ z (mem_minValFinset_iff.mpr hz_min) b hb
        exact hnot (interior_subset hdiff)
      exact ⟨b, hfib, hdiff⟩
    choose bIdx hb_fib hb_lt using hex
    let c : List (Fin p) := rList.attach.map (fun z ↦ bIdx z.1 z.2)
    have hfc : List.Forall₂ (fun i z ↦ i ∈ activeFiberIdx F K xBar z) c rList :=
      forall₂_attach_map rList bIdx hb_fib
    let a : List (Fin p) := c.toFinset.sort (· ≤ ·)
    have ha_mem : a ∈ partitionSet F K xBar :=
      (bijOn_sort_forall₂_partitionSet hrEnum).mapsTo hfc
    have hxUa : x ∈ Ua ⟨a, ha_mem⟩ := Set.mem_iInter.mp hx₁ ⟨a, ha_mem⟩
    refine hUa_min ⟨a, ha_mem⟩ x hxUa (vopConeLt_iff.mpr fun j ↦ ?_)
    have hj_mem : a[j.1] ∈ c := by
      have h1 : a[j.1] ∈ c.toFinset := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem j.2)
      exact List.mem_toFinset.mp h1
    simp only [c, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hj_mem
    obtain ⟨z, hzr, hbeq⟩ := hj_mem
    have hfib := mem_activeFiberIdx_iff.mp (hb_fib z hzr)
    change ConeLt K (F.f a[j.1] x) (F.f a[j.1] xBar)
    rw [← hbeq, hfib.2]
    exact hb_lt z hzr

end VectorOptimizationEquivalence

/-! ### Stationary points for `(SOP)` and `(VOP)`, Lemma 3.7, and Lemma 3.8 -/

section Stationarity

variable {n m p : ℕ}

/-- **Definition 3.5 (`\label{stationary_dfn}`, `Revision_Paper.tex:374-379`)**:
`xBar` is a *stationary point* of `(SOP)` if for every `a ∈ P_{xBar}` and every `u ∈ ℝ^n`, there
exists `j ∈ [w̄]` such that `Df^{a_j}(xBar)[u] ∉ -interior K`. -/
def IsStationarySOP (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (xBar : EuclidVec n) : Prop :=
  ∀ a ∈ partitionSet F K xBar, ∀ u : EuclidVec n,
    ∃ j : Fin a.length, fderiv ℝ (F.f a[j]) xBar u ∉ -interior (K : Set (EuclidVec m))

/-- **Equation `(1)` (`\label{stationary_1}`, `Revision_Paper.tex:377`)**:
Characterization of `IsStationarySOP` via `0 ≤ K.gerstewitz e (Df^{a_j}(xBar)[u])`. -/
theorem isStationarySOP_iff_gerstewitz [NeZero m] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m))) {xBar : EuclidVec n} :
    IsStationarySOP F K xBar ↔
      ∀ a ∈ partitionSet F K xBar, ∀ u : EuclidVec n,
        ∃ j : Fin a.length, 0 ≤ K.gerstewitz e (fderiv ℝ (F.f a[j]) xBar u) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  refine forall₂_congr fun a _ ↦ forall_congr' fun u ↦ exists_congr fun j ↦ ?_
  rw [Set.mem_neg, ← zero_sub, ← zero_smul ℝ e, ← ProperCone.gerstewitz_lt_iff htop he, not_lt]

/-- **Definition 3.6 (Drummond–Svaiter `(VOP)` stationarity, `Revision_Paper.tex:383-392`)**:
`xBar` is a stationary (critical) point of `(VOP)` for `a` when the Jacobian image of `f̃^a` at
`xBar` is disjoint from `-interior K̃` (repaired from the quantifier slip in
`Revision_Paper.tex:386,390`; see `Counterexamples.lean` and `README.md`). -/
def IsStationaryVOP (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (a : List (Fin p)) (xBar : EuclidVec n) : Prop :=
  Set.range (fderiv ℝ (vopObj F a) xBar) ∩ (-interior (vopConeSet K a.length)) = ∅

/-- Directional characterization of `IsStationaryVOP`: for every `u ∈ ℝ^n`, there exists
`j ∈ [|a|]` such that `Df^{a_j}(xBar)[u] ∉ -interior K`. -/
theorem isStationaryVOP_iff {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {a : List (Fin p)} {xBar : EuclidVec n} :
    IsStationaryVOP F K a xBar ↔
      ∀ u : EuclidVec n,
        ∃ j : Fin a.length, fderiv ℝ (F.f a[j]) xBar u ∉ -interior (K : Set (EuclidVec m)) := by
  have hfderiv : fderiv ℝ (vopObj F a) xBar =
      ContinuousLinearMap.pi (fun j : Fin a.length ↦ fderiv ℝ (F.f a[j]) xBar) :=
    fderiv_pi fun j ↦ (F.differentiable a[j]) xBar
  rw [IsStationaryVOP, hfderiv, interior_vopConeSet, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h u ↦ ?_, fun h y ⟨⟨u, hu_eq⟩, hy⟩ ↦ ?_⟩
  · by_contra! hall
    refine h ((ContinuousLinearMap.pi fun j ↦ fderiv ℝ (F.f a[j]) xBar) u) ⟨⟨u, rfl⟩, ?_⟩
    rw [Set.mem_neg]
    intro j _
    simpa [Set.mem_neg] using hall j
  · subst hu_eq
    obtain ⟨j, hj⟩ := h u
    rw [Set.mem_neg] at hy
    exact hj (Set.mem_neg.mpr (hy j (Set.mem_univ j)))

/-- **Lemma 3.7 (`\label{rtyrrsv}`, `Revision_Paper.tex:396-424`)**:
`xBar ∈ ℝ^n` is a stationary point of `(SOP)` if and only if `xBar` is a stationary point of
`(VOP)` for every `a ∈ P_{xBar}`. -/
theorem isStationarySOP_iff_forall_isStationaryVOP {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} {xBar : EuclidVec n} :
    IsStationarySOP F K xBar ↔
      ∀ a ∈ partitionSet F K xBar, IsStationaryVOP F K a xBar := by
  simp only [IsStationarySOP, isStationaryVOP_iff]

/-- **Lemma 3.8 (`\label{weak_min_iff_stationary}`, `Revision_Paper.tex:427-455`)**:
Every local weakly minimal point `xBar` of `(SOP)` is a stationary point of `(SOP)`. -/
theorem IsLocalWeakMinSOP.isStationarySOP {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient) {xBar : EuclidVec n}
    (hmin : IsLocalWeakMinSOP F K xBar) :
    IsStationarySOP F K xBar := by
  intro a ha u
  by_contra! hall
  have hvop : IsLocalWeakMinVOP F K a xBar :=
    (isLocalWeakMinSOP_iff_forall_vop hK).mp hmin a ha
  obtain ⟨U, hU, hU_min⟩ := hvop
  have hev_U : ∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • u ∈ U := by
    have hcont : Continuous (fun t : ℝ ↦ xBar + t • u) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ ↦ xBar + t • u) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
      apply hcont.continuousAt.preimage_mem_nhds
      simpa using hU
    exact nhdsWithin_le_nhds hnhds
  have hev_desc : ∀ j : Fin a.length, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ConeLt K (F.f a[j] (xBar + t • u)) (F.f a[j] xBar) := by
    intro j
    have hslope_pos : Tendsto (fun t : ℝ ↦ t⁻¹ • (F.f a[j] (xBar + t • u) - F.f a[j] xBar))
        (𝓝[>] 0) (𝓝 (fderiv ℝ (F.f a[j]) xBar u)) :=
      tendsto_pos_slope_fderiv (F.differentiable a[j] xBar) u
    have hopen : IsOpen (-interior (K : Set (EuclidVec m))) := isOpen_interior.neg
    have hev := hslope_pos.eventually (hopen.mem_nhds (hall j))
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    have ht_int : -(t⁻¹ • (F.f a[j] (xBar + t • u) - F.f a[j] xBar)) ∈
        interior (K : Set (EuclidVec m)) := ht
    have ht_pos : (0 : ℝ) < t := htpos
    have hscaled : t • -(t⁻¹ • (F.f a[j] (xBar + t • u) - F.f a[j] xBar)) ∈
        interior (K : Set (EuclidVec m)) := by
      have hsub : t • (K : Set (EuclidVec m)) ⊆ (K : Set (EuclidVec m)) := by
        rintro _ ⟨y, hy, rfl⟩
        exact K.smul_mem hy ht_pos.le
      exact interior_mono hsub
        (by rw [interior_smul₀ ht_pos.ne']; exact Set.smul_mem_smul_set ht_int)
    rwa [smul_neg, smul_inv_smul₀ ht_pos.ne', neg_sub] at hscaled
  have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0, xBar + t • u ∈ U ∧
      ∀ j : Fin a.length, ConeLt K (F.f a[j] (xBar + t • u)) (F.f a[j] xBar) :=
    hev_U.and (Filter.eventually_all.mpr hev_desc)
  obtain ⟨t, htU, htdesc⟩ := (hev_all.and self_mem_nhdsWithin).exists
  exact hU_min (xBar + t • u) htU.1 (vopConeLt_iff.mpr htU.2)

/-- Global weakly minimal solutions of `(SOP)` are stationary points of `(SOP)`. -/
theorem IsWeakMinSOP.isStationarySOP {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    (hK : K.IsSalient) {xBar : EuclidVec n} (hmin : IsWeakMinSOP F K xBar) :
    IsStationarySOP F K xBar :=
  hmin.isLocalWeakMinSOP.isStationarySOP hK

end Stationarity

end Papers.arxiv_2501_04711
