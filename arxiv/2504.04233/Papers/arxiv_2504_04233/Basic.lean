module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Data.Set.Card

/-!
# Cascade Sequences, Flooding Sets, and Minimal Flooding Sets

Formalizes Section 2.3 of `arXiv:2504.04233`: the two-neighbor graph flooding cascade process,
cascade sequences and stabilization, flooding cascade sets $\mathcal{F}(G)$, minimal flooding
cascade sets, computable finset cascades, and the concrete Section 2.3 examples (`2 × 4` grid and
$K_6$).

## Main declarations

- **Cascade process**: `Papers.«arxiv-2504.04233».cascadeStep`, `cascadeSeq`, `cascadeClosure`,
  `cascadeStep_mono`, `cascadeSeq_eq_of_cascadeStep_eq`, `exists_cascadeSeq_stabilizes`,
  `cascadeClosure_eq_cascadeSeq_natCard`, `cascadeClosure_cascadeSeq`, `mem_cascadeClosure_of_adj`.
- **Flooding and minimal flooding sets**: `IsFloodingCascadeSet`, `isFloodingCascadeSet_mono`,
  `not_isFloodingCascadeSet_of_disjoint_unstable`, `floodSet`,
  `isFloodingCascadeSet_iff_natCard_eq_one_of_ncard_eq_one`, `IsMinimalFloodingCascadeSet`,
  `exists_isMinimalFloodingCascadeSet_subset`, `cascadeStep_top_of_two_le_ncard`,
  `isFloodingCascadeSet_completeGraph_of_two_le_ncard`,
  `isMinimalFloodingCascadeSet_completeGraph_of_ncard_eq_two`.
- **Computable finset cascade**: `cascadeFinsetStep`, `cascadeFinsetSeq`,
  `isFloodingCascadeSet_coe_iff_cascadeFinsetSeq`, `instDecidableIsFloodingCascadeSetCoe`.
- **Section 2.3 examples**: `rectGridGraph_two_four_cascade_example`,
  `isMinimalFloodingCascadeSet_completeGraph_fin_six`,
  `isFloodingCascadeSet_completeGraph_fin_six`.

## Source correspondence

Formalizes Section 2.3 of `arXiv:2504.04233` (`main.tex`),
including `\label{cascade set example}`, singleton flooding, `\label{flooding superset}`, minimal
flooding cascade sets, and the complete-graph $K_6$ example.
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

open SimpleGraph

section CascadeProcess

variable {V W : Type*}

/-- One step of the two-neighbor flooding cascade process on `G`. -/
def cascadeStep (G : SimpleGraph V) (C : Set V) : Set V :=
  C ∪ {x : V | ∃ u ∈ C, ∃ w ∈ C, u ≠ w ∧ G.Adj x u ∧ G.Adj x w}

lemma cascadeStep_def (G : SimpleGraph V) (C : Set V) :
    cascadeStep G C = C ∪ {x : V | ∃ u ∈ C, ∃ w ∈ C, u ≠ w ∧ G.Adj x u ∧ G.Adj x w} := rfl

@[simp, grind =] lemma mem_cascadeStep {G : SimpleGraph V} {C : Set V} {x : V} :
    x ∈ cascadeStep G C ↔ x ∈ C ∨ ∃ u ∈ C, ∃ w ∈ C, u ≠ w ∧ G.Adj x u ∧ G.Adj x w := Iff.rfl

lemma subset_cascadeStep (G : SimpleGraph V) (C : Set V) : C ⊆ cascadeStep G C :=
  Set.subset_union_left

/-- A vertex lies in `cascadeStep G C` iff it lies in `C` or `(G.neighborSet x ∩ C).Nontrivial`. -/
theorem mem_cascadeStep_iff_nontrivial {G : SimpleGraph V} {C : Set V} {x : V} :
    x ∈ cascadeStep G C ↔ x ∈ C ∨ (G.neighborSet x ∩ C).Nontrivial :=
  or_congr_right ⟨fun ⟨u, hu, w, hw, hne, hxu, hxw⟩ ↦ ⟨u, ⟨hxu, hu⟩, w, ⟨hxw, hw⟩, hne⟩,
    fun ⟨u, ⟨hxu, hu⟩, w, ⟨hxw, hw⟩, hne⟩ ↦ ⟨u, hu, w, hw, hne, hxu, hxw⟩⟩

/-- On a finite vertex type, `x ∈ cascadeStep G C` iff `x ∈ C` or
`2 ≤ (G.neighborSet x ∩ C).ncard`. -/
theorem mem_cascadeStep_iff_two_le_ncard [Finite V] {G : SimpleGraph V} {C : Set V} {x : V} :
    x ∈ cascadeStep G C ↔ x ∈ C ∨ 2 ≤ (G.neighborSet x ∩ C).ncard := by
  rw [mem_cascadeStep_iff_nontrivial, ← Set.one_lt_ncard_iff_nontrivial]
  exact or_congr_right ⟨Nat.succ_le_of_lt, Nat.lt_of_succ_le⟩

@[gcongr] lemma cascadeStep_mono {G : SimpleGraph V} {C C' : Set V} (h : C ⊆ C') :
    cascadeStep G C ⊆ cascadeStep G C' :=
  fun _ hx ↦ hx.elim (fun hc ↦ Or.inl (h hc))
    fun ⟨u, hu, w, hw, hne, hxu, hxw⟩ ↦ Or.inr ⟨u, h hu, w, h hw, hne, hxu, hxw⟩

lemma cascadeStep_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (C : Set V) :
    cascadeStep G C ⊆ cascadeStep H C :=
  fun _ hx ↦ hx.elim Or.inl
    fun ⟨u, hu, w, hw, hne, hxu, hxw⟩ ↦ Or.inr ⟨u, hu, w, hw, hne, hGH hxu, hGH hxw⟩

@[simp] lemma cascadeStep_empty (G : SimpleGraph V) : cascadeStep G ∅ = ∅ := by ext; simp

@[simp] lemma cascadeStep_univ (G : SimpleGraph V) : cascadeStep G Set.univ = Set.univ := by
  ext; simp

@[simp] lemma cascadeStep_bot (C : Set V) : cascadeStep (⊥ : SimpleGraph V) C = C := by ext; simp

@[simp] lemma cascadeStep_singleton (G : SimpleGraph V) (v : V) :
    cascadeStep G {v} = {v} := by
  ext x; simp only [mem_cascadeStep, Set.mem_singleton_iff, or_iff_left_iff_imp]
  rintro ⟨_, rfl, _, rfl, hne, _⟩; exact absurd rfl hne

/-- Graph isomorphisms commute with `cascadeStep`. -/
theorem iso_image_cascadeStep {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (C : Set V) :
    e '' cascadeStep G C = cascadeStep H (e '' C) := by
  ext y; constructor
  · rintro ⟨x, hx | ⟨u, hu, w, hw, hne, hxu, hxw⟩, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨e u, ⟨u, hu, rfl⟩, e w, ⟨w, hw, rfl⟩, fun h ↦ hne (e.injective h),
        e.map_adj_iff.mpr hxu, e.map_adj_iff.mpr hxw⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, hne, hyu, hyw⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨e.symm y, Or.inr ⟨u, hu, w, hw, fun h ↦ hne (congrArg e h),
        e.map_adj_iff.mp (by simpa using hyu), e.map_adj_iff.mp (by simpa using hyw)⟩,
        e.apply_symm_apply y⟩

/-- The cascade sequence $(C_k)_{k \in \mathbb{N}}$ starting from `C` in `G`. -/
def cascadeSeq (G : SimpleGraph V) (C : Set V) : ℕ → Set V
  | 0 => C
  | k + 1 => cascadeStep G (cascadeSeq G C k)

@[simp] lemma cascadeSeq_zero (G : SimpleGraph V) (C : Set V) : cascadeSeq G C 0 = C := rfl

@[simp] lemma cascadeSeq_succ (G : SimpleGraph V) (C : Set V) (k : ℕ) :
    cascadeSeq G C (k + 1) = cascadeStep G (cascadeSeq G C k) := rfl

lemma cascadeSeq_one (G : SimpleGraph V) (C : Set V) : cascadeSeq G C 1 = cascadeStep G C := rfl

/-- Shift-additivity of `cascadeSeq`. -/
theorem cascadeSeq_add (G : SimpleGraph V) (C : Set V) (j k : ℕ) :
    cascadeSeq G C (j + k) = cascadeSeq G (cascadeSeq G C j) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Nat.add_succ, cascadeSeq_succ, ih]

lemma subset_cascadeSeq (G : SimpleGraph V) (C : Set V) (k : ℕ) : C ⊆ cascadeSeq G C k := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ _ ih => exact ih.trans (subset_cascadeStep G _)

/-- Monotonicity of `cascadeSeq` in the step index. -/
theorem cascadeSeq_mono_nat (G : SimpleGraph V) (C : Set V) {j k : ℕ} (hjk : j ≤ k) :
    cascadeSeq G C j ⊆ cascadeSeq G C k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; rw [cascadeSeq_add]; exact subset_cascadeSeq G _ d

/-- Monotonicity of `cascadeSeq` in the initial set `C`. -/
theorem cascadeSeq_mono_set (G : SimpleGraph V) {C C' : Set V} (h : C ⊆ C') (k : ℕ) :
    cascadeSeq G C k ⊆ cascadeSeq G C' k := by
  induction k with
  | zero => exact h
  | succ _ ih => exact cascadeStep_mono ih

lemma cascadeSeq_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (C : Set V) (k : ℕ) :
    cascadeSeq G C k ⊆ cascadeSeq H C k := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ _ ih => exact (cascadeStep_mono ih).trans (cascadeStep_mono_graph hGH _)

/-- Once $C_{k + 1} = C_k$, all subsequent terms $C_j$ ($j \ge k$) equal $C_k$. -/
theorem cascadeSeq_eq_of_cascadeStep_eq {G : SimpleGraph V} {C : Set V} {k : ℕ}
    (h : cascadeSeq G C (k + 1) = cascadeSeq G C k) {j : ℕ} (hj : k ≤ j) :
    cascadeSeq G C j = cascadeSeq G C k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; clear hj
  induction d with
  | zero => rfl
  | succ _ ih => rw [Nat.add_succ, cascadeSeq_succ, ih, ← cascadeSeq_succ, h]

/-- On a finite graph, the cascade sequence stabilizes by step `Nat.card V`. -/
theorem cascadeStep_cascadeSeq_natCard [Finite V] (G : SimpleGraph V) (C : Set V) :
    cascadeStep G (cascadeSeq G C (Nat.card V)) = cascadeSeq G C (Nat.card V) := by
  by_contra hne
  have hstrict : ∀ i ≤ Nat.card V, (cascadeSeq G C i).ncard < (cascadeSeq G C (i + 1)).ncard :=
    fun i hi ↦ Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨subset_cascadeStep G _, fun heq ↦
      hne (by rw [← cascadeSeq_succ, cascadeSeq_eq_of_cascadeStep_eq heq.symm
        (Nat.le_succ_of_le hi), cascadeSeq_eq_of_cascadeStep_eq heq.symm hi])⟩) (Set.toFinite _)
  have hge : ∀ m ≤ Nat.card V + 1, m ≤ (cascadeSeq G C m).ncard := by
    intro m hm; induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have := hstrict m (Nat.le_of_succ_le_succ hm); have := ih (Nat.le_of_succ_le hm); omega
  have htop := hge (Nat.card V + 1) le_rfl
  have hle : (cascadeSeq G C (Nat.card V + 1)).ncard ≤ Nat.card V :=
    Set.ncard_univ V ▸ Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  omega

/-- On a finite graph, `cascadeSeq G C j = cascadeSeq G C (Nat.card V)` for `j ≥ Nat.card V`. -/
theorem cascadeSeq_natCard_eq [Finite V] (G : SimpleGraph V) (C : Set V) {j : ℕ}
    (hj : Nat.card V ≤ j) : cascadeSeq G C j = cascadeSeq G C (Nat.card V) :=
  cascadeSeq_eq_of_cascadeStep_eq (cascadeStep_cascadeSeq_natCard G C) hj

/-- Every cascade sequence on a finite graph eventually stabilizes. -/
theorem exists_cascadeSeq_stabilizes [Finite V] (G : SimpleGraph V) (C : Set V) :
    ∃ k : ℕ, ∀ j ≥ k, cascadeSeq G C j = cascadeSeq G C k :=
  ⟨Nat.card V, fun _ hj ↦ cascadeSeq_natCard_eq G C hj⟩

/-- Graph isomorphisms commute with `cascadeSeq`. -/
theorem iso_image_cascadeSeq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (C : Set V)
    (k : ℕ) : e '' cascadeSeq G C k = cascadeSeq H (e '' C) k := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [cascadeSeq_succ, cascadeSeq_succ, ← ih, iso_image_cascadeStep]

/-- The cascade closure $\overline{C} = \bigcup_{k \in \mathbb{N}} C_k$ of `C` in `G`. -/
def cascadeClosure (G : SimpleGraph V) (C : Set V) : Set V := ⋃ k : ℕ, cascadeSeq G C k

lemma cascadeClosure_def (G : SimpleGraph V) (C : Set V) :
    cascadeClosure G C = ⋃ k : ℕ, cascadeSeq G C k := rfl

@[simp, grind =] lemma mem_cascadeClosure {G : SimpleGraph V} {C : Set V} {x : V} :
    x ∈ cascadeClosure G C ↔ ∃ k : ℕ, x ∈ cascadeSeq G C k := Set.mem_iUnion

lemma subset_cascadeClosure (G : SimpleGraph V) (C : Set V) : C ⊆ cascadeClosure G C :=
  fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩

lemma cascadeSeq_subset_cascadeClosure (G : SimpleGraph V) (C : Set V) (k : ℕ) :
    cascadeSeq G C k ⊆ cascadeClosure G C := Set.subset_iUnion _ k

@[gcongr] theorem cascadeClosure_mono {G : SimpleGraph V} {C C' : Set V} (h : C ⊆ C') :
    cascadeClosure G C ⊆ cascadeClosure G C' :=
  Set.iUnion_mono fun k ↦ cascadeSeq_mono_set G h k

lemma cascadeClosure_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H) (C : Set V) :
    cascadeClosure G C ⊆ cascadeClosure H C :=
  Set.iUnion_mono fun k ↦ cascadeSeq_mono_graph hGH C k

/-- If `C ⊆ S` and `cascadeStep G S ⊆ S`, then `cascadeClosure G C ⊆ S`. -/
theorem cascadeClosure_subset_of_cascadeStep_subset {G : SimpleGraph V} {C S : Set V}
    (hCS : C ⊆ S) (hstep : cascadeStep G S ⊆ S) : cascadeClosure G C ⊆ S :=
  Set.iUnion_subset fun k ↦ by
    induction k with
    | zero => exact hCS
    | succ _ ih => exact (cascadeStep_mono ih).trans hstep

/-- `cascadeClosure G C` is closed under `cascadeStep G`. -/
@[simp] theorem cascadeStep_cascadeClosure (G : SimpleGraph V) (C : Set V) :
    cascadeStep G (cascadeClosure G C) = cascadeClosure G C := by
  refine Set.Subset.antisymm ?_ (subset_cascadeStep G _)
  rintro x (hx | ⟨u, hu, w, hw, hne, hxu, hxw⟩)
  · exact hx
  · obtain ⟨k₁, hu₁⟩ := mem_cascadeClosure.mp hu; obtain ⟨k₂, hw₂⟩ := mem_cascadeClosure.mp hw
    exact mem_cascadeClosure.mpr ⟨max k₁ k₂ + 1, Or.inr ⟨u,
      cascadeSeq_mono_nat G C (le_max_left k₁ k₂) hu₁, w,
      cascadeSeq_mono_nat G C (le_max_right k₁ k₂) hw₂, hne, hxu, hxw⟩⟩

lemma mem_cascadeClosure_of_adj {G : SimpleGraph V} {C : Set V} {x u w : V}
    (hu : u ∈ cascadeClosure G C) (hw : w ∈ cascadeClosure G C) (hne : u ≠ w)
    (hxu : G.Adj x u) (hxw : G.Adj x w) : x ∈ cascadeClosure G C := by
  rw [← cascadeStep_cascadeClosure G C]
  exact mem_cascadeStep.mpr (Or.inr ⟨u, hu, w, hw, hne, hxu, hxw⟩)

/-- On a finite graph, `cascadeClosure G C` agrees with `cascadeSeq G C (Nat.card V)`. -/
theorem cascadeClosure_eq_cascadeSeq_natCard [Finite V] (G : SimpleGraph V) (C : Set V) :
    cascadeClosure G C = cascadeSeq G C (Nat.card V) :=
  Set.Subset.antisymm (Set.iUnion_subset fun j ↦ (le_or_gt j (Nat.card V)).elim
    (cascadeSeq_mono_nat G C) fun hj ↦ (cascadeSeq_natCard_eq G C hj.le).le)
    (cascadeSeq_subset_cascadeClosure G C _)

/-- Every term of the cascade sequence of `C` has the same cascade closure as `C`. -/
@[simp] theorem cascadeClosure_cascadeSeq (G : SimpleGraph V) (C : Set V) (k : ℕ) :
    cascadeClosure G (cascadeSeq G C k) = cascadeClosure G C := by
  ext x; simp only [mem_cascadeClosure]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨k + j, by rwa [cascadeSeq_add]⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, by rw [← cascadeSeq_add]; exact cascadeSeq_mono_nat G C (by omega) hj⟩⟩

@[simp] lemma cascadeClosure_cascadeStep (G : SimpleGraph V) (C : Set V) :
    cascadeClosure G (cascadeStep G C) = cascadeClosure G C := cascadeClosure_cascadeSeq G C 1

/-- Idempotence of `cascadeClosure`. -/
@[simp] theorem cascadeClosure_idem (G : SimpleGraph V) (C : Set V) :
    cascadeClosure G (cascadeClosure G C) = cascadeClosure G C :=
  Set.Subset.antisymm
    (cascadeClosure_subset_of_cascadeStep_subset Set.Subset.rfl (cascadeStep_cascadeClosure G C).le)
    (subset_cascadeClosure G _)

@[simp] lemma cascadeClosure_empty (G : SimpleGraph V) : cascadeClosure G ∅ = ∅ :=
  Set.Subset.antisymm (cascadeClosure_subset_of_cascadeStep_subset Set.Subset.rfl (by simp))
    (Set.empty_subset _)

@[simp] lemma cascadeClosure_univ (G : SimpleGraph V) : cascadeClosure G Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_cascadeClosure G _)

@[simp] lemma cascadeClosure_singleton (G : SimpleGraph V) (v : V) :
    cascadeClosure G {v} = {v} :=
  Set.Subset.antisymm (cascadeClosure_subset_of_cascadeStep_subset Set.Subset.rfl (by simp))
    (subset_cascadeClosure G _)

@[simp] lemma cascadeClosure_bot (C : Set V) : cascadeClosure (⊥ : SimpleGraph V) C = C :=
  Set.Subset.antisymm (cascadeClosure_subset_of_cascadeStep_subset Set.Subset.rfl (by simp))
    (subset_cascadeClosure (⊥ : SimpleGraph V) C)

/-- Graph isomorphisms commute with `cascadeClosure`. -/
theorem iso_image_cascadeClosure {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (C : Set V) :
    e '' cascadeClosure G C = cascadeClosure H (e '' C) := by
  rw [cascadeClosure_def, cascadeClosure_def, Set.image_iUnion]; simp_rw [iso_image_cascadeSeq]

/-- A vertex set `C` is a flooding cascade set of `G` if `cascadeClosure G C = Set.univ`. -/
def IsFloodingCascadeSet (G : SimpleGraph V) (C : Set V) : Prop :=
  cascadeClosure G C = Set.univ

lemma isFloodingCascadeSet_def (G : SimpleGraph V) (C : Set V) :
    IsFloodingCascadeSet G C = (cascadeClosure G C = Set.univ) := rfl

@[grind =] lemma isFloodingCascadeSet_iff {G : SimpleGraph V} {C : Set V} :
    IsFloodingCascadeSet G C ↔ cascadeClosure G C = Set.univ := Iff.rfl

@[simp] lemma isFloodingCascadeSet_univ (G : SimpleGraph V) : IsFloodingCascadeSet G Set.univ := by
  simp [isFloodingCascadeSet_iff]

@[simp] lemma isFloodingCascadeSet_empty_iff (G : SimpleGraph V) :
    IsFloodingCascadeSet G ∅ ↔ IsEmpty V := by
  rw [isFloodingCascadeSet_iff, cascadeClosure_empty, Set.eq_univ_iff_forall]
  exact ⟨fun h ↦ ⟨fun v ↦ h v⟩, fun _ v ↦ isEmptyElim v⟩

/-- Any superset of a flooding cascade set of `G` is also a flooding cascade set of `G`. -/
theorem isFloodingCascadeSet_mono {G : SimpleGraph V} {C C' : Set V}
    (hC : IsFloodingCascadeSet G C) (hsub : C ⊆ C') : IsFloodingCascadeSet G C' := by
  rw [isFloodingCascadeSet_iff] at hC ⊢
  exact Set.eq_univ_of_univ_subset (hC ▸ cascadeClosure_mono hsub)

@[simp] theorem isFloodingCascadeSet_cascadeStep_iff (G : SimpleGraph V) (C : Set V) :
    IsFloodingCascadeSet G (cascadeStep G C) ↔ IsFloodingCascadeSet G C := by
  rw [isFloodingCascadeSet_iff, isFloodingCascadeSet_iff, cascadeClosure_cascadeStep]

@[simp] theorem isFloodingCascadeSet_cascadeSeq_iff (G : SimpleGraph V) (C : Set V) (k : ℕ) :
    IsFloodingCascadeSet G (cascadeSeq G C k) ↔ IsFloodingCascadeSet G C := by
  rw [isFloodingCascadeSet_iff, isFloodingCascadeSet_iff, cascadeClosure_cascadeSeq]

/-- Graph isomorphisms preserve and reflect flooding cascade sets. -/
theorem iso_isFloodingCascadeSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : Set V) : IsFloodingCascadeSet H (e '' C) ↔ IsFloodingCascadeSet G C := by
  rw [isFloodingCascadeSet_iff, isFloodingCascadeSet_iff, ← iso_image_cascadeClosure]
  exact ⟨fun h ↦ Set.eq_univ_of_forall fun v ↦ by
      obtain ⟨_, hu, heq⟩ := Set.eq_univ_iff_forall.mp h (e v); exact e.injective heq ▸ hu,
    fun h ↦ by rw [h, Set.image_univ_of_surjective e.surjective]⟩

/-- Adding edges preserves flooding cascade sets. -/
theorem isFloodingCascadeSet_of_le {G H : SimpleGraph V} {C : Set V} (hGH : G ≤ H)
    (hC : IsFloodingCascadeSet G C) : IsFloodingCascadeSet H C := by
  rw [isFloodingCascadeSet_iff] at hC ⊢
  exact Set.eq_univ_of_univ_subset (hC ▸ cascadeClosure_mono_graph hGH C)

@[simp] lemma isFloodingCascadeSet_bot_iff (C : Set V) :
    IsFloodingCascadeSet (⊥ : SimpleGraph V) C ↔ C = Set.univ := by
  rw [isFloodingCascadeSet_iff, cascadeClosure_bot]

/-- If `C` lies in a proper `cascadeStep`-closed subset `S`, then `C` does not flood `G`. -/
theorem not_isFloodingCascadeSet_of_cascadeStep_subset {G : SimpleGraph V} {C S : Set V}
    (hCS : C ⊆ S) (hstep : cascadeStep G S ⊆ S) (hS : S ≠ Set.univ) :
    ¬ IsFloodingCascadeSet G C := fun hflood ↦ hS <| Set.eq_univ_of_univ_subset <|
  (isFloodingCascadeSet_iff.mp hflood) ▸ cascadeClosure_subset_of_cascadeStep_subset hCS hstep

/-- If `Disjoint C T` and every `x ∈ T` has at most one neighbor outside `T`, then `T` stays
disjoint from `cascadeClosure G C`. -/
theorem disjoint_cascadeClosure_of_subsingleton_neighborSet_diff {G : SimpleGraph V}
    {C T : Set V} (hCT : Disjoint C T)
    (hT : ∀ x ∈ T, (G.neighborSet x \ T).Subsingleton) :
    Disjoint (cascadeClosure G C) T := by
  rw [← Set.subset_compl_iff_disjoint_right] at hCT ⊢
  refine cascadeClosure_subset_of_cascadeStep_subset hCT ?_
  rintro x (hx | ⟨u, hu, w, hw, hne, hxu, hxw⟩) hxT
  · exact hx hxT
  · exact hne (hT x hxT ⟨hxu, hu⟩ ⟨hxw, hw⟩)

/-- Obstruction criterion: if `T` is nonempty, disjoint from `C`, and every `x ∈ T` has at most
one neighbor outside `T`, then `C` cannot flood `G`. -/
theorem not_isFloodingCascadeSet_of_disjoint_unstable {G : SimpleGraph V} {C T : Set V}
    (hne : T.Nonempty) (hCT : Disjoint C T)
    (hT : ∀ x ∈ T, (G.neighborSet x \ T).Subsingleton) :
    ¬ IsFloodingCascadeSet G C := fun hflood ↦ by
  obtain ⟨x, hx⟩ := hne
  have hdisj := disjoint_cascadeClosure_of_subsingleton_neighborSet_diff hCT hT
  rw [isFloodingCascadeSet_iff.mp hflood] at hdisj
  exact Set.disjoint_left.mp hdisj (Set.mem_univ x) hx

/-- The flood set $\mathcal{F}(G)$ of all vertex subsets `C : Set V` that completely flood `G`. -/
def floodSet (G : SimpleGraph V) : Set (Set V) := {C | IsFloodingCascadeSet G C}

lemma floodSet_def (G : SimpleGraph V) : floodSet G = {C | IsFloodingCascadeSet G C} := rfl

@[simp, grind =] lemma mem_floodSet {G : SimpleGraph V} {C : Set V} :
    C ∈ floodSet G ↔ IsFloodingCascadeSet G C := Iff.rfl

/-- On a finite graph `G`, a singleton cascade set `C` floods `G` iff `Nat.card V = 1`. -/
theorem isFloodingCascadeSet_iff_natCard_eq_one_of_ncard_eq_one [Finite V] (G : SimpleGraph V)
    {C : Set V} (hC : C.ncard = 1) : IsFloodingCascadeSet G C ↔ Nat.card V = 1 := by
  obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp hC
  rw [isFloodingCascadeSet_iff, cascadeClosure_singleton]
  exact ⟨fun h ↦ by rw [← Set.ncard_univ V, ← h, Set.ncard_singleton],
    fun h ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [Set.ncard_univ, h, Set.ncard_singleton]) (Set.toFinite _)⟩

/-- A vertex set `C` is a minimal flooding cascade set of `G` if `C` floods `G` and no proper
subset of `C` floods `G`. -/
def IsMinimalFloodingCascadeSet (G : SimpleGraph V) (C : Set V) : Prop :=
  IsFloodingCascadeSet G C ∧ ∀ K, IsFloodingCascadeSet G K → K ⊆ C → K = C

lemma isMinimalFloodingCascadeSet_def (G : SimpleGraph V) (C : Set V) :
    IsMinimalFloodingCascadeSet G C =
      (IsFloodingCascadeSet G C ∧ ∀ K, IsFloodingCascadeSet G K → K ⊆ C → K = C) := rfl

@[simp, grind =] lemma isMinimalFloodingCascadeSet_iff {G : SimpleGraph V} {C : Set V} :
    IsMinimalFloodingCascadeSet G C ↔
      IsFloodingCascadeSet G C ∧ ∀ K, IsFloodingCascadeSet G K → K ⊆ C → K = C := Iff.rfl

lemma isMinimalFloodingCascadeSet_isFlooding {G : SimpleGraph V} {C : Set V}
    (h : IsMinimalFloodingCascadeSet G C) : IsFloodingCascadeSet G C := h.1

/-- On a finite graph, every flooding cascade set contains a minimal flooding cascade subset. -/
theorem exists_isMinimalFloodingCascadeSet_subset [Finite V] {G : SimpleGraph V} {C : Set V}
    (hC : IsFloodingCascadeSet G C) : ∃ M ⊆ C, IsMinimalFloodingCascadeSet G M := by
  let S : Set ℕ := {k | ∃ M ⊆ C, IsFloodingCascadeSet G M ∧ M.ncard = k}
  obtain ⟨M, hMC, hMflood, hMcard⟩ := Nat.sInf_mem (s := S) ⟨C.ncard, C, Set.Subset.rfl, hC, rfl⟩
  exact ⟨M, hMC, hMflood, fun K hK hKM ↦ Set.eq_of_subset_of_ncard_le hKM
    (hMcard ▸ Nat.sInf_le ⟨K, hKM.trans hMC, hK, rfl⟩) (Set.toFinite _)⟩

/-- Graph isomorphisms preserve and reflect minimal flooding cascade sets. -/
theorem iso_isMinimalFloodingCascadeSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : Set V) :
    IsMinimalFloodingCascadeSet H (e '' C) ↔ IsMinimalFloodingCascadeSet G C := by
  rw [isMinimalFloodingCascadeSet_iff, isMinimalFloodingCascadeSet_iff,
    iso_isFloodingCascadeSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h K hK hKC ↦ e.injective.image_injective
    (h (e '' K) ((iso_isFloodingCascadeSet_image_iff e K).mpr hK) (Set.image_mono hKC)),
    fun h K hK hKC ↦ ?_⟩
  have hpre : e.symm '' K ⊆ C := by
    rintro _ ⟨y, hy, rfl⟩; obtain ⟨z, hz, rfl⟩ := hKC hy; simpa using hz
  have heq := h (e.symm '' K) ((iso_isFloodingCascadeSet_image_iff e.symm K).mpr hK) hpre
  calc K = e '' (e.symm '' K) := by ext; simp
    _ = e '' C := by rw [heq]

/-- On `⊤ : SimpleGraph V`, any nontrivial vertex set floods all of `V` in one cascade step. -/
theorem cascadeStep_top_of_nontrivial {C : Set V} (hC : C.Nontrivial) :
    cascadeStep (⊤ : SimpleGraph V) C = Set.univ := by
  obtain ⟨u, hu, w, hw, hne⟩ := hC
  ext x; simp only [Set.mem_univ, iff_true, mem_cascadeStep, top_adj]
  exact (em (x ∈ C)).imp id fun hx ↦ ⟨u, hu, w, hw, hne, fun h ↦ hx (h ▸ hu), fun h ↦ hx (h ▸ hw)⟩

/-- On `⊤ : SimpleGraph V`, any vertex set with `2 ≤ C.ncard` floods `V` in one cascade step. -/
theorem cascadeStep_top_of_two_le_ncard {C : Set V} (hC : 2 ≤ C.ncard) :
    cascadeStep (⊤ : SimpleGraph V) C = Set.univ := by
  have hfin : C.Finite := by by_contra hinf; have := Set.Infinite.ncard hinf; omega
  obtain ⟨S, rfl⟩ := hfin.exists_finset_coe; rw [Set.ncard_coe_finset] at hC
  obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact cascadeStep_top_of_nontrivial ⟨u, hu, w, hw, hne⟩

/-- Every vertex set with `2 ≤ C.ncard` is a flooding cascade set of `completeGraph V`. -/
theorem isFloodingCascadeSet_completeGraph_of_two_le_ncard {C : Set V} (hC : 2 ≤ C.ncard) :
    IsFloodingCascadeSet (completeGraph V) C := by
  rw [← isFloodingCascadeSet_cascadeStep_iff]
  change IsFloodingCascadeSet (⊤ : SimpleGraph V) (cascadeStep (⊤ : SimpleGraph V) C)
  rw [cascadeStep_top_of_two_le_ncard hC]; exact isFloodingCascadeSet_univ _

/-- Every two-element vertex set (`C.ncard = 2`) is a minimal flooding cascade set of
`completeGraph V`. -/
theorem isMinimalFloodingCascadeSet_completeGraph_of_ncard_eq_two {C : Set V}
    (hC : C.ncard = 2) : IsMinimalFloodingCascadeSet (completeGraph V) C := by
  refine ⟨isFloodingCascadeSet_completeGraph_of_two_le_ncard (by omega), fun K hK hKC ↦ ?_⟩
  obtain ⟨u, w, hne, rfl⟩ := Set.ncard_eq_two.mp hC
  by_contra hneK
  have huw : ¬ (u ∈ K ∧ w ∈ K) := fun ⟨hu, hw⟩ ↦ hneK <| Set.Subset.antisymm hKC <| by
    rintro _ (rfl | rfl) <;> assumption
  have hsing : ∀ a b : V, a ≠ b → K ⊆ {a} → False := fun a b hab hsub ↦ by
    have hcl := cascadeClosure_mono (G := completeGraph V) hsub
    rw [isFloodingCascadeSet_iff.mp hK, cascadeClosure_singleton] at hcl
    exact hab (Set.mem_singleton_iff.mp (hcl (Set.mem_univ b))).symm
  rcases not_and_or.mp huw with hu | hw
  · exact (hsing w u hne.symm fun x hx ↦ (hKC hx).elim (fun h ↦ absurd (h ▸ hx) hu) id).elim
  · exact (hsing u w hne fun x hx ↦ (hKC hx).elim id fun h ↦ absurd (h ▸ hx) hw).elim

end CascadeProcess

section FinsetCascade

variable {V : Type*}

/-- Computable finset-level cascade step on a finite decidable graph `G`. -/
def cascadeFinsetStep [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) : Finset V :=
  C ∪ Finset.univ.filter fun x ↦ 2 ≤ (C.filter (G.Adj x)).card

@[simp, norm_cast] lemma coe_cascadeFinsetStep [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) :
    ((cascadeFinsetStep G C : Finset V) : Set V) = cascadeStep G (C : Set V) := by
  ext x; simp only [cascadeFinsetStep, Finset.coe_union, Finset.coe_filter, Finset.mem_univ,
    true_and, Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, mem_cascadeStep]
  refine or_congr_right ?_
  rw [show 2 ≤ (C.filter (G.Adj x)).card ↔ 1 < (C.filter (G.Adj x)).card from
    ⟨Nat.lt_of_succ_le, Nat.succ_le_of_lt⟩, Finset.one_lt_card_iff]
  exact ⟨fun ⟨u, w, hu, hw, hne⟩ ↦ ⟨u, (Finset.mem_filter.mp hu).1, w, (Finset.mem_filter.mp hw).1,
      hne, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hw).2⟩,
    fun ⟨u, hu, w, hw, hne, hxu, hxw⟩ ↦
      ⟨u, w, Finset.mem_filter.mpr ⟨hu, hxu⟩, Finset.mem_filter.mpr ⟨hw, hxw⟩, hne⟩⟩

/-- Computable `k`-step finset cascade sequence on a finite decidable graph `G`. -/
def cascadeFinsetSeq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) : ℕ → Finset V
  | 0 => C
  | k + 1 => cascadeFinsetStep G (cascadeFinsetSeq G C k)

@[simp, norm_cast] lemma coe_cascadeFinsetSeq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (k : ℕ) :
    ((cascadeFinsetSeq G C k : Finset V) : Set V) = cascadeSeq G (C : Set V) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cascadeFinsetSeq, coe_cascadeFinsetStep, ih, cascadeSeq_succ]

lemma isFloodingCascadeSet_coe_iff_cascadeFinsetSeq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    IsFloodingCascadeSet G (C : Set V) ↔ cascadeFinsetSeq G C (Fintype.card V) = Finset.univ := by
  rw [isFloodingCascadeSet_iff, cascadeClosure_eq_cascadeSeq_natCard, Nat.card_eq_fintype_card,
    ← coe_cascadeFinsetSeq, ← Finset.coe_univ, Finset.coe_inj]

/-- Decidability of `IsFloodingCascadeSet` for finsets in a finite decidable graph. -/
instance instDecidableIsFloodingCascadeSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) : Decidable (IsFloodingCascadeSet G (C : Set V)) :=
  decidable_of_iff' _ (isFloodingCascadeSet_coe_iff_cascadeFinsetSeq G C)

end FinsetCascade

section Section23Examples

/-- On `Combinatorics.Grid.rectGridGraph 2 4`, starting from $C = \{(0, 0), (1, 1), (1, 2)\}$
gives $C_1 = C \cup \{(1, 0), (0, 1)\}$, $C_2 = C_1 \cup \{(0, 2)\}$, stabilizes at $C_3 = C_2$,
and fails to flood the rightmost column. -/
theorem rectGridGraph_two_four_cascade_example :
    let G := Combinatorics.Grid.rectGridGraph 2 4
    let C : Finset (Fin 2 × Fin 4) := {(0, 0), (1, 1), (1, 2)}
    let C₁ : Finset (Fin 2 × Fin 4) := C ∪ {(1, 0), (0, 1)}
    let C₂ : Finset (Fin 2 × Fin 4) := C₁ ∪ {(0, 2)}
    cascadeSeq G (C : Set (Fin 2 × Fin 4)) 1 = (C₁ : Set (Fin 2 × Fin 4)) ∧
      cascadeSeq G (C : Set (Fin 2 × Fin 4)) 2 = (C₂ : Set (Fin 2 × Fin 4)) ∧
      cascadeSeq G (C : Set (Fin 2 × Fin 4)) 3 = (C₂ : Set (Fin 2 × Fin 4)) ∧
      cascadeClosure G (C : Set (Fin 2 × Fin 4)) = (C₂ : Set (Fin 2 × Fin 4)) ∧
      ¬ IsFloodingCascadeSet G (C : Set (Fin 2 × Fin 4)) := by
  intro G C C₁ C₂
  have hs1 : cascadeSeq G (C : Set _) 1 = (C₁ : Set _) := by
    rw [← coe_cascadeFinsetSeq]; exact Finset.coe_inj.mpr (by decide)
  have hs2 : cascadeSeq G (C : Set _) 2 = (C₂ : Set _) := by
    rw [← coe_cascadeFinsetSeq]; exact Finset.coe_inj.mpr (by decide)
  have hs3 : cascadeSeq G (C : Set _) 3 = (C₂ : Set _) := by
    rw [← coe_cascadeFinsetSeq]; exact Finset.coe_inj.mpr (by decide)
  have hcl : cascadeClosure G (C : Set _) = (C₂ : Set _) := by
    rw [cascadeClosure_eq_cascadeSeq_natCard, show Nat.card (Fin 2 × Fin 4) = 8 by simp,
      cascadeSeq_eq_of_cascadeStep_eq (k := 2) (by rw [hs3, hs2]) (by omega), hs2]
  refine ⟨hs1, hs2, hs3, hcl, fun huniv ↦ ?_⟩
  have hmem : ((0 : Fin 2), (3 : Fin 4)) ∈ C₂ :=
    Finset.mem_coe.mp ((hcl.symm.trans (isFloodingCascadeSet_iff.mp huniv)).symm ▸ Set.mem_univ _)
  exact absurd hmem (by decide)

/-- On `completeGraph (Fin 6)`, $\{0, 1\}$ is a minimal flooding cascade set. -/
theorem isMinimalFloodingCascadeSet_completeGraph_fin_six :
    IsMinimalFloodingCascadeSet (completeGraph (Fin 6)) ({0, 1} : Set (Fin 6)) :=
  isMinimalFloodingCascadeSet_completeGraph_of_ncard_eq_two (by rw [Set.ncard_pair (by decide)])

/-- On `completeGraph (Fin 6)`, $\{0, 1\}$ is a flooding cascade set. -/
theorem isFloodingCascadeSet_completeGraph_fin_six :
    IsFloodingCascadeSet (completeGraph (Fin 6)) ({0, 1} : Set (Fin 6)) :=
  isMinimalFloodingCascadeSet_completeGraph_fin_six.1

end Section23Examples

end Papers.arxiv_2504_04233
