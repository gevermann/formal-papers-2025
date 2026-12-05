module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibtsam A. R. Alroily and Brahim Chaourar,
   "A super-multiplicative inequality for the number of finite unlabeled arbitrary and T_0
   topologies", arXiv:2511.17263 (v1), https://arxiv.org/abs/2511.17263v1. Original paper copyright
   (c) 2025 Ibtsam A. R. Alroily and Brahim Chaourar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_17263.Operations

/-!
# The $w$-Sum Operation, Factor Recovery, Topology Closure, and $T_0$ Permanence

Theory of the non-commutative $w$-sum $\tau_1 \oplus_w \tau_2 = \tau_1 \cup (\tau_2 + E_1)$ of
finite ground-set topologies, recovery of both summands via intersection and shift topologies,
topology closure and ground-set size additivity, and $T_0$ separation permanence for Ibtsam A. R.
Alroily and Brahim Chaourar, *A super-multiplicative inequality for the number of finite unlabeled
arbitrary and $T_0$ topologies* (`arXiv:2511.17263v1`).

## Main declarations

* **The $w$-sum operation and non-commutativity**:
  - `Papers.arxiv_2511_17263.wSum`, `Papers.arxiv_2511_17263.mem_wSum_iff`,
    `Papers.arxiv_2511_17263.subset_wSum_left`,
    `Papers.arxiv_2511_17263.invShiftTopology_subset_wSum`,
    `Papers.arxiv_2511_17263.left_ground_mem_wSum`: definition and membership API for
    $\tau_1 \oplus_w \tau_2 = \tau_1 \cup (\tau_2 + E_1)$.
  - `Papers.arxiv_2511_17263.exists_wSum_ne_comm`: disjoint singleton $T_0$ topologies on
    `Fin 2` witnessing non-commutativity of `wSum`.
* **Factor recovery, topology closure, and $T_0$ permanence**:
  - `Papers.arxiv_2511_17263.interTopology_wSum_eq_left`,
    `Papers.arxiv_2511_17263.shiftTopology_wSum_eq_right`,
    `Papers.arxiv_2511_17263.wSum_inter_and_shift_eq`: recovery identities
    $(\tau_1 \oplus_w \tau_2) \cap E_1 = \tau_1$ and $(\tau_1 \oplus_w \tau_2) - E_1 = \tau_2$.
  - `Papers.arxiv_2511_17263.IsFiniteTopologyOn.wSum`,
    `Papers.arxiv_2511_17263.IsFiniteTopologyOn.wSum_and_size`: closure of finite topologies
    under `wSum` on $E_1 \cup E_2$ and additivity of ground-set size for disjoint ground sets.
  - `Papers.arxiv_2511_17263.isT0TopologyOn_wSum_iff`,
    `Papers.arxiv_2511_17263.IsT0TopologyOn.wSum`: equivalence between the $T_0$ property on
    $\tau_1 \oplus_w \tau_2$ and on both summands.

## Source correspondence

- `Axioms_TmnInequality.tex` (`arXiv:2511.17263v1`), Section 2
  (lines 141–180):
  - `\label{wSum}` (Definition 2.9, lines 143–148) and non-commutativity remark (line 150):
    `Papers.arxiv_2511_17263.wSum`, `Papers.arxiv_2511_17263.left_ground_mem_wSum`,
    `Papers.arxiv_2511_17263.exists_wSum_ne_comm`.
  - `\label{taui}` (Proposition 2.10, lines 152–157):
    `Papers.arxiv_2511_17263.interTopology_wSum_eq_left`,
    `Papers.arxiv_2511_17263.shiftTopology_wSum_eq_right`,
    `Papers.arxiv_2511_17263.wSum_inter_and_shift_eq`.
  - `\label{sumw}` (Lemma 2.11, lines 159–167):
    `Papers.arxiv_2511_17263.isT0TopologyOn_wSum_iff`.
  - `\label{Wsum}` (Theorem 2.12, lines 171–180):
    `Papers.arxiv_2511_17263.IsFiniteTopologyOn.wSum`,
    `Papers.arxiv_2511_17263.IsFiniteTopologyOn.wSum_and_size`,
    `Papers.arxiv_2511_17263.IsT0TopologyOn.wSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17263

/-! ### 1. Definition of `wSum` and non-commutativity -/

section WSumBasic

variable {α : Type*}

/-- The $w$-sum $\tau_1 \oplus_w \tau_2 = \tau_1 \cup (\tau_2 + E_1)$ of two ground-set families
$\tau_1$ and $\tau_2$ relative to the left ground set $E_1$. -/
def wSum (E₁ : Set α) (τ₁ τ₂ : Set (Set α)) : Set (Set α) :=
  τ₁ ∪ invShiftTopology τ₂ E₁

theorem wSum_def (E₁ : Set α) (τ₁ τ₂ : Set (Set α)) :
    wSum E₁ τ₁ τ₂ = τ₁ ∪ invShiftTopology τ₂ E₁ := by rfl

@[simp, grind =] theorem mem_wSum_iff {E₁ : Set α} {τ₁ τ₂ : Set (Set α)} {U : Set α} :
    U ∈ wSum E₁ τ₁ τ₂ ↔ U ∈ τ₁ ∨ U ∈ invShiftTopology τ₂ E₁ := Iff.rfl

/-- Every member of the left family `τ₁` belongs to `wSum E₁ τ₁ τ₂`. -/
theorem subset_wSum_left {E₁ : Set α} {τ₁ τ₂ : Set (Set α)} :
    τ₁ ⊆ wSum E₁ τ₁ τ₂ :=
  Set.subset_union_left

/-- Every member of the inverse-shifted right family `invShiftTopology τ₂ E₁` belongs to
`wSum E₁ τ₁ τ₂`. -/
theorem invShiftTopology_subset_wSum {E₁ : Set α} {τ₁ τ₂ : Set (Set α)} :
    invShiftTopology τ₂ E₁ ⊆ wSum E₁ τ₁ τ₂ :=
  Set.subset_union_right

/-- For any finite topology `τ₁` on `E₁`, the left ground set `E₁` belongs to `wSum E₁ τ₁ τ₂`. -/
theorem left_ground_mem_wSum {E₁ : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) : E₁ ∈ wSum E₁ τ₁ τ₂ :=
  subset_wSum_left hτ₁.ground_mem

private lemma isT0TopologyOn_singleton (a : α) :
    IsT0TopologyOn ({a} : Set α) {∅, {a}} := by
  refine isT0TopologyOn_iff.mpr ⟨isFiniteTopologyOn_iff.mpr
    ⟨Set.finite_singleton a, ?_, Or.inl rfl, Or.inr rfl, ?_, ?_⟩, ?_⟩
  · rintro A (rfl | rfl)
    · exact Set.empty_subset _
    · exact Set.Subset.rfl
  · rintro A B (rfl | rfl) (rfl | rfl) <;> simp
  · rintro A B (rfl | rfl) (rfl | rfl) <;> simp
  · intro x hx y hy hxy
    rw [Set.mem_singleton_iff] at hx hy
    exact (hxy (hx.trans hy.symm)).elim

/-- The $w$-sum operation is not commutative in general, witnessed by disjoint singleton $T_0$
topologies on `Fin 2`. -/
theorem exists_wSum_ne_comm :
    ∃ (E₁ E₂ : Set (Fin 2)) (τ₁ τ₂ : Set (Set (Fin 2))),
      Disjoint E₁ E₂ ∧ IsT0TopologyOn E₁ τ₁ ∧ IsT0TopologyOn E₂ τ₂ ∧
        wSum E₁ τ₁ τ₂ ≠ wSum E₂ τ₂ τ₁ := by
  refine ⟨{(0 : Fin 2)}, {(1 : Fin 2)}, {∅, {(0 : Fin 2)}}, {∅, {(1 : Fin 2)}},
    Set.disjoint_singleton.mpr (by decide),
    isT0TopologyOn_singleton 0, isT0TopologyOn_singleton 1, ?_⟩
  intro hEq
  have hmem : ({(0 : Fin 2)} : Set (Fin 2)) ∈ wSum {(0 : Fin 2)}
      {∅, {(0 : Fin 2)}} {∅, {(1 : Fin 2)}} :=
    left_ground_mem_wSum (isT0TopologyOn_singleton 0).isFiniteTopologyOn
  rw [hEq, mem_wSum_iff, mem_invShiftTopology_iff] at hmem
  rcases hmem with (h0 | h01) | ⟨O, _, hO⟩
  · have hzero : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h0 ▸ Set.mem_singleton 0
    exact Set.notMem_empty 0 hzero
  · have hzero : (0 : Fin 2) = 1 :=
      Set.mem_singleton_iff.mp (Set.mem_of_eq_of_mem (by rfl) (h01 ▸ Set.mem_singleton 0))
    exact absurd hzero (by decide)
  · have hone : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) :=
      hO ▸ Set.mem_union_right O (Set.mem_singleton 1)
    exact absurd (Set.mem_singleton_iff.mp hone) (by decide)

end WSumBasic

/-! ### 2. Factor recovery via intersection and shift topologies -/

section FactorRecovery

variable {α : Type*}

/-- Intersecting `wSum E₁ τ₁ τ₂` with the left ground set `E₁` recovers `τ₁`. -/
theorem interTopology_wSum_eq_left {E₁ : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) :
    interTopology (wSum E₁ τ₁ τ₂) E₁ = τ₁ := by
  ext A
  rw [mem_interTopology_iff]
  refine ⟨?_, fun hA ↦ ⟨A, subset_wSum_left hA,
    Set.inter_eq_self_of_subset_left (hτ₁.subset_ground hA)⟩⟩
  rintro ⟨U, hU, rfl⟩
  rw [mem_wSum_iff] at hU
  rcases hU with hU₁ | hU₂
  · rwa [Set.inter_eq_self_of_subset_left (hτ₁.subset_ground hU₁)]
  · rcases mem_invShiftTopology_iff.mp hU₂ with ⟨O₂, _, rfl⟩
    rw [Set.inter_eq_self_of_subset_right Set.subset_union_right]
    exact hτ₁.ground_mem

/-- Shifting `wSum E₁ τ₁ τ₂` by the left ground set `E₁` recovers `τ₂` whenever `τ₁` and `τ₂` are
finite topologies on disjoint ground sets `E₁` and `E₂`. -/
theorem shiftTopology_wSum_eq_right {E₁ E₂ : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂) (hd : Disjoint E₁ E₂) :
    shiftTopology (wSum E₁ τ₁ τ₂) E₁ = τ₂ := by
  ext B
  rw [mem_shiftTopology_iff]
  refine ⟨?_, fun hB ↦ ?_⟩
  · rintro ⟨U, hU, rfl⟩
    rw [mem_wSum_iff] at hU
    rcases hU with hU₁ | hU₂
    · rw [Set.sdiff_eq_empty.mpr (hτ₁.subset_ground hU₁)]
      exact hτ₂.empty_mem
    · rcases mem_invShiftTopology_iff.mp hU₂ with ⟨O₂, hO₂, rfl⟩
      have hdO : Disjoint O₂ E₁ := hd.symm.mono_left (hτ₂.subset_ground hO₂)
      rwa [Set.union_sdiff_right, sdiff_eq_left.mpr hdO]
  · have hdB : Disjoint B E₁ := hd.symm.mono_left (hτ₂.subset_ground hB)
    refine ⟨B ∪ E₁, invShiftTopology_subset_wSum (mem_invShiftTopology_iff.mpr ⟨B, hB, rfl⟩), ?_⟩
    rw [Set.union_sdiff_right, sdiff_eq_left.mpr hdB]

/-- Combined factor recovery for `wSum E₁ τ₁ τ₂` via `interTopology` and `shiftTopology` on
disjoint finite topologies. -/
theorem wSum_inter_and_shift_eq {E₁ E₂ : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂) (hd : Disjoint E₁ E₂) :
    interTopology (wSum E₁ τ₁ τ₂) E₁ = τ₁ ∧ shiftTopology (wSum E₁ τ₁ τ₂) E₁ = τ₂ :=
  ⟨interTopology_wSum_eq_left hτ₁, shiftTopology_wSum_eq_right hτ₁ hτ₂ hd⟩

end FactorRecovery

/-! ### 3. Topology closure and $T_0$ permanence of `wSum` -/

section WSumTopologyAndT0

variable {α : Type*}

private lemma subset_of_mem_left_of_mem_invShift {E₁ A B : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hA : A ∈ τ₁) (hB : B ∈ invShiftTopology τ₂ E₁) :
    A ⊆ B := by
  rcases mem_invShiftTopology_iff.mp hB with ⟨O₂, _, rfl⟩
  exact (hτ₁.subset_ground hA).trans Set.subset_union_right

/-- For finite topologies `τ₁` on `E₁` and `τ₂` on `E₂`, their $w$-sum `wSum E₁ τ₁ τ₂` is a finite
topology on `E₁ ∪ E₂`. -/
theorem IsFiniteTopologyOn.wSum {E₁ E₂ : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂) :
    IsFiniteTopologyOn (E₁ ∪ E₂) (Papers.arxiv_2511_17263.wSum E₁ τ₁ τ₂) := by
  refine isFiniteTopologyOn_iff.mpr ⟨hτ₁.finite_ground.union hτ₂.finite_ground, ?_,
    subset_wSum_left hτ₁.empty_mem, ?_, ?_, ?_⟩
  · rintro U hU
    rw [mem_wSum_iff] at hU
    rcases hU with hU₁ | hU₂
    · exact (hτ₁.subset_ground hU₁).trans Set.subset_union_left
    · rcases mem_invShiftTopology_iff.mp hU₂ with ⟨O₂, hO₂, rfl⟩
      exact Set.union_subset
        ((hτ₂.subset_ground hO₂).trans Set.subset_union_right) Set.subset_union_left
  · rw [Set.union_comm]
    exact invShiftTopology_subset_wSum (union_ground_mem_invShiftTopology hτ₂ E₁)
  · rintro A B hA hB
    rw [mem_wSum_iff] at hA hB
    rcases hA with hA₁ | hA₂ <;> rcases hB with hB₁ | hB₂
    · exact subset_wSum_left (hτ₁.union_mem hA₁ hB₁)
    · rw [Set.union_eq_self_of_subset_left (subset_of_mem_left_of_mem_invShift hτ₁ hA₁ hB₂)]
      exact invShiftTopology_subset_wSum hB₂
    · rw [Set.union_eq_self_of_subset_right (subset_of_mem_left_of_mem_invShift hτ₁ hB₁ hA₂)]
      exact invShiftTopology_subset_wSum hA₂
    · exact invShiftTopology_subset_wSum (invShiftTopology_union_mem hτ₂ hA₂ hB₂)
  · rintro A B hA hB
    rw [mem_wSum_iff] at hA hB
    rcases hA with hA₁ | hA₂ <;> rcases hB with hB₁ | hB₂
    · exact subset_wSum_left (hτ₁.inter_mem hA₁ hB₁)
    · rw [Set.inter_eq_self_of_subset_left (subset_of_mem_left_of_mem_invShift hτ₁ hA₁ hB₂)]
      exact subset_wSum_left hA₁
    · rw [Set.inter_eq_self_of_subset_right (subset_of_mem_left_of_mem_invShift hτ₁ hB₁ hA₂)]
      exact subset_wSum_left hB₁
    · exact invShiftTopology_subset_wSum (invShiftTopology_inter_mem hτ₂ hA₂ hB₂)

/-- For finite topologies `τ₁` on `E₁` and `τ₂` on `E₂` with disjoint ground sets `E₁` and `E₂`,
their $w$-sum `wSum E₁ τ₁ τ₂` is a finite topology on `E₁ ∪ E₂` of ground-set size
`groundTopologySize E₁ + groundTopologySize E₂`. -/
theorem IsFiniteTopologyOn.wSum_and_size {E₁ E₂ : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂) (hd : Disjoint E₁ E₂) :
    IsFiniteTopologyOn (E₁ ∪ E₂) (Papers.arxiv_2511_17263.wSum E₁ τ₁ τ₂) ∧
      groundTopologySize (E₁ ∪ E₂) = groundTopologySize E₁ + groundTopologySize E₂ :=
  ⟨hτ₁.wSum hτ₂, groundTopologySize_union_of_disjoint hτ₁.finite_ground hτ₂.finite_ground hd⟩

/-- For finite topologies `τ₁` on `E₁` and `τ₂` on `E₂` with disjoint ground sets `E₁` and `E₂`,
the $w$-sum `wSum E₁ τ₁ τ₂` is a $T_0$ topology on `E₁ ∪ E₂` if and only if both `τ₁` and `τ₂` are
$T_0$ topologies on their respective ground sets. -/
theorem isT0TopologyOn_wSum_iff {E₁ E₂ : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂) (hd : Disjoint E₁ E₂) :
    IsT0TopologyOn (E₁ ∪ E₂) (wSum E₁ τ₁ τ₂) ↔ IsT0TopologyOn E₁ τ₁ ∧ IsT0TopologyOn E₂ τ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hE₁ : E₁ ∈ wSum E₁ τ₁ τ₂ := left_ground_mem_wSum hτ₁
    have hleft : IsT0TopologyOn E₁ τ₁ := by
      simpa only [interTopology_wSum_eq_left hτ₁] using h.interTopology hE₁
    have hright : IsT0TopologyOn E₂ τ₂ := by
      have hsh := h.shiftTopology hE₁
      rwa [Set.union_sdiff_left, sdiff_eq_left.mpr hd.symm,
        shiftTopology_wSum_eq_right hτ₁ hτ₂ hd] at hsh
    exact ⟨hleft, hright⟩
  · refine isT0TopologyOn_iff.mpr ⟨hτ₁.wSum hτ₂, fun x hx y hy hxy ↦ ?_⟩
    rcases hx with hx₁ | hx₂ <;> rcases hy with hy₁ | hy₂
    · obtain ⟨A, hA, hcard⟩ := h₁.exists_ncard_pair_inter_eq_one hx₁ hy₁ hxy
      exact ⟨A, subset_wSum_left hA, hcard⟩
    · refine ⟨E₁, left_ground_mem_wSum hτ₁, (ncard_pair_inter_eq_one_iff hxy E₁).mpr ?_⟩
      exact Or.inl ⟨hx₁, Set.disjoint_right.mp hd hy₂⟩
    · refine ⟨E₁, left_ground_mem_wSum hτ₁, (ncard_pair_inter_eq_one_iff hxy E₁).mpr ?_⟩
      exact Or.inr ⟨Set.disjoint_right.mp hd hx₂, hy₁⟩
    · obtain ⟨B, hB, hcard⟩ := h₂.exists_ncard_pair_inter_eq_one hx₂ hy₂ hxy
      refine ⟨B ∪ E₁, invShiftTopology_subset_wSum (mem_invShiftTopology_iff.mpr ⟨B, hB, rfl⟩), ?_⟩
      have hxE₁ : x ∉ E₁ := Set.disjoint_right.mp hd hx₂
      have hyE₁ : y ∉ E₁ := Set.disjoint_right.mp hd hy₂
      have hpair : ({x, y} : Set α) ∩ (B ∪ E₁) = ({x, y} : Set α) ∩ B := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
        refine ⟨fun ⟨hz, hzBE⟩ ↦ ⟨hz, hzBE.resolve_right ?_⟩,
          fun ⟨hz, hzB⟩ ↦ ⟨hz, Or.inl hzB⟩⟩
        rcases hz with rfl | rfl
        · exact hxE₁
        · exact hyE₁
      rwa [hpair]

/-- If `τ₁` and `τ₂` are finite $T_0$ topologies on disjoint ground sets `E₁` and `E₂`, then
`wSum E₁ τ₁ τ₂` is a finite $T_0$ topology on `E₁ ∪ E₂`. -/
theorem IsT0TopologyOn.wSum {E₁ E₂ : Set α} {τ₁ τ₂ : Set (Set α)}
    (hτ₁ : IsT0TopologyOn E₁ τ₁) (hτ₂ : IsT0TopologyOn E₂ τ₂) (hd : Disjoint E₁ E₂) :
    IsT0TopologyOn (E₁ ∪ E₂) (Papers.arxiv_2511_17263.wSum E₁ τ₁ τ₂) :=
  (isT0TopologyOn_wSum_iff hτ₁.isFiniteTopologyOn hτ₂.isFiniteTopologyOn hd).mpr ⟨hτ₁, hτ₂⟩

end WSumTopologyAndT0

end Papers.arxiv_2511_17263
