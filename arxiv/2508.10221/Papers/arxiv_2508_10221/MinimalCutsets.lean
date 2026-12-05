module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Ginsburg and Bill Sands,
   "Cutsets in ${\mathcal P}(X)$", arXiv:2508.10221 (v1), https://arxiv.org/abs/2508.10221v1.
   Original paper copyright (c) 2025 John Ginsburg and Bill Sands, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10221.Defs

/-!
# Two-Point Cutsets and Minimal Cutsets in Power Sets

This module constructs the two-point cutsets $\mathcal{C}_{x, y} = \{S \in \mathcal{P}(X) :
|S \cap \{x, y\}| = 1\}$ for distinct elements $x, y \in X$, proves that each $\mathcal{C}_{x, y}$
is both a non-trivial cutset and a minimal cutset in $\mathcal{P}(X)$, and deduces that every
subset $A \subseteq X$ belongs to a minimal cutset of $\mathcal{P}(X)$, formalizing Section 3
(Theorem 3) of John Ginsburg and Bill Sands, *Cutsets in $\mathcal{P}(X)$* (`arXiv:2508.10221v1`),
under standard Lean axioms.

## Main declarations

- Two-point cutsets in $\mathcal{P}(X)$ (`Papers.arxiv_2508_10221`, building on
  `Papers.arxiv_2508_10221.pairCutset`):
  - `Papers.arxiv_2508_10221.mem_pairCutset_iff_ncard`
  - `Papers.arxiv_2508_10221.pairCutset_comm`, `Papers.arxiv_2508_10221.pairCutset_self`,
    `Papers.arxiv_2508_10221.mem_pairCutset_iff_of_ne`
  - `Papers.arxiv_2508_10221.empty_notMem_pairCutset`,
    `Papers.arxiv_2508_10221.univ_notMem_pairCutset`
  - `Papers.arxiv_2508_10221.isCutset_pairCutset`,
    `Papers.arxiv_2508_10221.isNontrivialCutset_pairCutset`,
    `Papers.arxiv_2508_10221.minimal_isCutset_pairCutset`
- Minimal cutset membership and non-trivial minimal cutset existence (`Papers.arxiv_2508_10221`):
  - `Papers.arxiv_2508_10221.exists_minimal_isCutset_mem`
  - `Papers.arxiv_2508_10221.exists_isNontrivialCutset_and_minimal_isCutset`
  - `Papers.arxiv_2508_10221.not_exists_isNontrivialCutset_of_subsingleton`

## Source correspondence

- `cutsetsfinal.tex` (`arXiv:2508.10221v1`):
  - Section 3, proof of Theorem 3, two-point cutset $\mathcal{C} = \{S \in \mathcal{P}(X) :
    |S \cap \{x, y\}| = 1\}$ (lines 181–184): `Papers.arxiv_2508_10221.pairCutset` (defined in
    `Papers.arxiv_2508_10221.Defs`), `Papers.arxiv_2508_10221.mem_pairCutset_iff_ncard`,
    `Papers.arxiv_2508_10221.mem_pairCutset_iff_of_ne`,
    `Papers.arxiv_2508_10221.isCutset_pairCutset`,
    `Papers.arxiv_2508_10221.isNontrivialCutset_pairCutset`.
  - Section 3, proof of Theorem 3, minimality of $\mathcal{C}$ via the three-element chain
    $G = \{S_0 \setminus \{x\}, S_0, S_0 \cup \{y\}\}$ (lines 186–187):
    `Papers.arxiv_2508_10221.minimal_isCutset_pairCutset`.
  - Section 3, Theorem 3 (lines 178–191):
    `Papers.arxiv_2508_10221.exists_minimal_isCutset_mem` (proved uniformly for arbitrary types
    `X : Type u`, covering both finite and infinite ground sets without requiring `[Infinite X]`),
    together with `Papers.arxiv_2508_10221.exists_isNontrivialCutset_and_minimal_isCutset`
    (applying in particular to every `[Infinite X]` via `Infinite.instNontrivial`) and sharpness on
    subsingleton types (`Papers.arxiv_2508_10221.not_exists_isNontrivialCutset_of_subsingleton`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_10221

universe u

open Cardinal Set

/-! ### 1. Two-Point Cutsets $\mathcal{C}_{x, y}$ in $\mathcal{P}(X)$ -/

private lemma mk_eq_one_iff_exists_eq_singleton {X : Type u} {T : Set X} :
    #(T : Set X) = 1 ↔ ∃ z : X, T = {z} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hsub, ⟨z, hz⟩⟩ := Cardinal.eq_one_iff_unique.mp h
    refine ⟨z, ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
    · exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨w, hw⟩ ⟨z, hz⟩)
    · rw [mem_singleton_iff.mp hw]
      exact hz
  · rintro ⟨z, rfl⟩
    exact Cardinal.mk_singleton z

/-- A subset `S : Set X` belongs to `pairCutset x y` if and only if `(S ∩ {x, y}).ncard = 1`. -/
theorem mem_pairCutset_iff_ncard {X : Type u} {x y : X} {S : Set X} :
    S ∈ pairCutset x y ↔ (S ∩ {x, y}).ncard = 1 := by
  rw [mem_pairCutset_iff, mk_eq_one_iff_exists_eq_singleton, ncard_eq_one]

/-- `pairCutset x y` is symmetric in `x` and `y`. -/
theorem pairCutset_comm {X : Type u} (x y : X) :
    pairCutset x y = pairCutset y x := by
  simp only [pairCutset_def, pair_comm]

/-- On the diagonal `x = y`, `pairCutset x x` is the principal filter `{S : Set X | x ∈ S}`. -/
theorem pairCutset_self {X : Type u} (x : X) :
    pairCutset x x = {S : Set X | x ∈ S} := by
  ext S
  change S ∈ pairCutset x x ↔ x ∈ S
  rw [mem_pairCutset_iff, pair_eq_singleton, mk_eq_one_iff_exists_eq_singleton]
  refine ⟨?_, fun hx ↦ ⟨x, inter_eq_right.mpr (singleton_subset_iff.mpr hx)⟩⟩
  rintro ⟨z, hz⟩
  have hz_mem : z ∈ S ∩ {x} := hz ▸ mem_singleton z
  exact mem_singleton_iff.mp hz_mem.2 ▸ hz_mem.1

/-- For distinct `x, y : X`, a subset `S : Set X` belongs to `pairCutset x y` if and only if
`S` contains `x` and not `y`, or `S` contains `y` and not `x`. -/
theorem mem_pairCutset_iff_of_ne {X : Type u} {x y : X} (hxy : x ≠ y) {S : Set X} :
    S ∈ pairCutset x y ↔ (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) := by
  rw [mem_pairCutset_iff, mk_eq_one_iff_exists_eq_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    have hz_mem : z ∈ S ∩ {x, y} := hz ▸ mem_singleton z
    rcases hz_mem.2 with rfl | rfl
    · refine Or.inl ⟨hz_mem.1, fun hyS ↦ hxy ?_⟩
      have hy_mem : y ∈ ({z} : Set X) := hz ▸ ⟨hyS, Or.inr rfl⟩
      exact (mem_singleton_iff.mp hy_mem).symm
    · refine Or.inr ⟨hz_mem.1, fun hxS ↦ hxy ?_⟩
      have hx_mem : x ∈ ({z} : Set X) := hz ▸ ⟨hxS, Or.inl rfl⟩
      exact mem_singleton_iff.mp hx_mem
  · rintro (⟨hxS, hyS⟩ | ⟨hyS, hxS⟩)
    · refine ⟨x, ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
      · rcases hw.2 with rfl | rfl
        · rfl
        · exact (hyS hw.1).elim
      · rw [mem_singleton_iff.mp hw]
        exact ⟨hxS, Or.inl rfl⟩
    · refine ⟨y, ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
      · rcases hw.2 with rfl | rfl
        · exact (hxS hw.1).elim
        · rfl
      · rw [mem_singleton_iff.mp hw]
        exact ⟨hyS, Or.inr rfl⟩

/-- The empty set never belongs to `pairCutset x y`. -/
theorem empty_notMem_pairCutset {X : Type u} (x y : X) :
    ∅ ∉ pairCutset x y := by
  rw [mem_pairCutset_iff_ncard, empty_inter, ncard_empty]
  exact zero_ne_one

/-- For distinct `x, y : X`, `Set.univ` does not belong to `pairCutset x y`. -/
theorem univ_notMem_pairCutset {X : Type u} {x y : X} (hxy : x ≠ y) :
    Set.univ ∉ pairCutset x y := by
  rw [mem_pairCutset_iff_of_ne hxy]
  rintro (⟨_, hy⟩ | ⟨_, hx⟩)
  · exact hy (mem_univ y)
  · exact hx (mem_univ x)

private lemma mem_and_eq_sdiff_singleton_of_notMem_sUnion_ssubset {X : Type u}
    {M : Set (Set X)} (hM : IsMaxChain (· ⊆ ·) M) {A₀ : Set X} (hA₀M : A₀ ∈ M)
    {z : X} (hzA₀ : z ∈ A₀) (hzU₀ : z ∉ ⋃₀ {B ∈ M | B ⊂ A₀}) :
    ⋃₀ {B ∈ M | B ⊂ A₀} = A₀ \ {z} := by
  let U₀ : Set X := ⋃₀ {B ∈ M | B ⊂ A₀}
  have hU₀_sub : U₀ ⊆ A₀ := sUnion_subset fun _ hB ↦ hB.2.subset
  refine Subset.antisymm (subset_sdiff_singleton hU₀_sub hzU₀) ?_
  let D : Set X := A₀ \ {z}
  have hD_chain : IsChain (· ⊆ ·) (insert D M) := by
    refine hM.isChain.insert fun C hCM _ ↦ ?_
    rcases hM.isChain.total hA₀M hCM with hA₀C | hCA₀
    · exact Or.inl (sdiff_subset.trans hA₀C)
    · by_cases hCA₀_eq : C = A₀
      · exact Or.inl (hCA₀_eq ▸ sdiff_subset)
      · have hC_ssub : C ⊂ A₀ := ssubset_of_subset_of_ne hCA₀ hCA₀_eq
        have hCU₀ : C ⊆ U₀ := subset_sUnion_of_mem ⟨hCM, hC_ssub⟩
        have hzC : z ∉ C := fun hzC ↦ hzU₀ (hCU₀ hzC)
        exact Or.inr (subset_sdiff_singleton hCA₀ hzC)
  have hDM : D ∈ M := (hM.2 hD_chain (subset_insert D M)).symm ▸ mem_insert D M
  have hD_ssub : D ⊂ A₀ := sdiff_singleton_ssubset.mpr hzA₀
  exact subset_sUnion_of_mem ⟨hDM, hD_ssub⟩

/-- For distinct `x, y : X`, `pairCutset x y` is a cutset in `Set X`. -/
theorem isCutset_pairCutset {X : Type u} {x y : X} (hxy : x ≠ y) :
    IsCutset (pairCutset x y) := by
  refine Order.isCutset_iff.mpr fun M hM ↦ ?_
  have hM_sub : IsMaxChain (· ⊆ ·) M := hM
  let A₀ : Set X := ⋂₀ {B ∈ M | x ∈ B ∧ y ∈ B}
  have hA₀M : A₀ ∈ M := hM_sub.sInter_mem fun _ h ↦ h.1
  have hxA₀ : x ∈ A₀ := mem_sInter.mpr fun _ hB ↦ hB.2.1
  have hyA₀ : y ∈ A₀ := mem_sInter.mpr fun _ hB ↦ hB.2.2
  let U₀ : Set X := ⋃₀ {B ∈ M | B ⊂ A₀}
  have hU₀M : U₀ ∈ M := hM_sub.sUnion_mem fun _ h ↦ h.1
  have hnot_both : ¬ (x ∈ U₀ ∧ y ∈ U₀) := by
    rintro ⟨hxU₀, hyU₀⟩
    obtain ⟨B₁, ⟨hB₁M, hB₁_ssub⟩, hxB₁⟩ := mem_sUnion.mp hxU₀
    obtain ⟨B₂, ⟨hB₂M, hB₂_ssub⟩, hyB₂⟩ := mem_sUnion.mp hyU₀
    rcases hM_sub.isChain.total hB₁M hB₂M with h12 | h21
    · exact hB₂_ssub.not_ge (sInter_subset_of_mem ⟨hB₂M, h12 hxB₁, hyB₂⟩)
    · exact hB₁_ssub.not_ge (sInter_subset_of_mem ⟨hB₁M, hxB₁, h21 hyB₂⟩)
  by_cases hxU₀ : x ∈ U₀
  · have hyU₀ : y ∉ U₀ := fun hy ↦ hnot_both ⟨hxU₀, hy⟩
    have hU₀_eq : U₀ = A₀ \ {y} :=
      mem_and_eq_sdiff_singleton_of_notMem_sUnion_ssubset hM_sub hA₀M hyA₀ hyU₀
    refine ⟨U₀, (mem_pairCutset_iff_of_ne hxy).mpr (Or.inl ⟨?_, hyU₀⟩), hU₀M⟩
    rw [hU₀_eq]
    exact ⟨hxA₀, hxy⟩
  · have hU₀_eq : U₀ = A₀ \ {x} :=
      mem_and_eq_sdiff_singleton_of_notMem_sUnion_ssubset hM_sub hA₀M hxA₀ hxU₀
    refine ⟨U₀, (mem_pairCutset_iff_of_ne hxy).mpr (Or.inr ⟨?_, hxU₀⟩), hU₀M⟩
    rw [hU₀_eq]
    exact ⟨hyA₀, hxy.symm⟩

/-- For distinct `x, y : X`, `pairCutset x y` is a non-trivial cutset in `Set X`. -/
theorem isNontrivialCutset_pairCutset {X : Type u} {x y : X} (hxy : x ≠ y) :
    IsNontrivialCutset (pairCutset x y) :=
  Order.isNontrivialCutset_set_iff.mpr
    ⟨isCutset_pairCutset hxy, univ_notMem_pairCutset hxy, empty_notMem_pairCutset x y⟩

private lemma exists_isMaxChain_inter_pairCutset_eq_singleton {X : Type u} {x y : X}
    (hxy : x ≠ y) {S₀ : Set X} (hxS₀ : x ∈ S₀) (hyS₀ : y ∉ S₀) :
    ∃ M : Set (Set X), IsMaxChain (· ≤ ·) M ∧ pairCutset x y ∩ M = {S₀} := by
  let G : Set (Set X) := {S₀ \ {x}, S₀, S₀ ∪ {y}}
  have hG_chain : IsChain (· ≤ ·) G := by
    intro A hA B hB _
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact Or.inl Subset.rfl
    · exact Or.inl sdiff_subset
    · exact Or.inl (sdiff_subset.trans subset_union_left)
    · exact Or.inr sdiff_subset
    · exact Or.inl Subset.rfl
    · exact Or.inl subset_union_left
    · exact Or.inr (sdiff_subset.trans subset_union_left)
    · exact Or.inr subset_union_left
    · exact Or.inl Subset.rfl
  obtain ⟨M, hM, hGM⟩ := hG_chain.exists_maxChain
  have h1 : S₀ \ {x} ∈ M := hGM (Or.inl rfl)
  have h2 : S₀ ∈ M := hGM (Or.inr (Or.inl rfl))
  have h3 : S₀ ∪ {y} ∈ M := hGM (Or.inr (Or.inr rfl))
  refine ⟨M, hM, Subset.antisymm ?_ ?_⟩
  · rintro T ⟨hT_cut, hTM⟩
    rw [mem_singleton_iff]
    by_contra hne
    have hT_cases := (mem_pairCutset_iff_of_ne hxy).mp hT_cut
    rcases hM.isChain.total hTM h2 with hTS₀ | hS₀T
    · rcases hM.isChain.total hTM h1 with hT_sub | h_subT
      · have hxT : x ∉ T := fun hx ↦ (hT_sub hx).2 rfl
        have hyT : y ∉ T := fun hy ↦ hyS₀ (hTS₀ hy)
        rcases hT_cases with ⟨hx, _⟩ | ⟨hy, _⟩
        · exact hxT hx
        · exact hyT hy
      · by_cases hxT : x ∈ T
        · apply hne
          refine Subset.antisymm hTS₀ fun z hz ↦ ?_
          by_cases hzx : z = x
          · exact hzx ▸ hxT
          · exact h_subT ⟨hz, hzx⟩
        · have hyT : y ∉ T := fun hy ↦ hyS₀ (hTS₀ hy)
          rcases hT_cases with ⟨hx, _⟩ | ⟨hy, _⟩
          · exact hxT hx
          · exact hyT hy
    · rcases hM.isChain.total hTM h3 with hT_sub | h_subT
      · by_cases hyT : y ∈ T
        · have hxT : x ∈ T := hS₀T hxS₀
          rcases hT_cases with ⟨_, hy⟩ | ⟨_, hx⟩
          · exact hy hyT
          · exact hx hxT
        · apply hne
          refine Subset.antisymm (fun z hz ↦ ?_) hS₀T
          rcases hT_sub hz with hzS₀ | hzy
          · exact hzS₀
          · exact (hyT (mem_singleton_iff.mp hzy ▸ hz)).elim
      · have hxT : x ∈ T := hS₀T hxS₀
        have hyT : y ∈ T := h_subT (Or.inr (mem_singleton y))
        rcases hT_cases with ⟨_, hy⟩ | ⟨_, hx⟩
        · exact hy hyT
        · exact hx hxT
  · rw [singleton_subset_iff]
    exact ⟨(mem_pairCutset_iff_of_ne hxy).mpr (Or.inl ⟨hxS₀, hyS₀⟩), h2⟩

/-- For distinct `x, y : X`, `pairCutset x y` is a minimal cutset in `Set X`. -/
theorem minimal_isCutset_pairCutset {X : Type u} {x y : X} (hxy : x ≠ y) :
    Minimal IsCutset (pairCutset x y) := by
  refine Order.minimal_isCutset_iff.mpr ⟨isCutset_pairCutset hxy, fun S₀ hS₀_cut hDcut ↦ ?_⟩
  have hexM : ∃ M : Set (Set X), IsMaxChain (· ≤ ·) M ∧ pairCutset x y ∩ M = {S₀} := by
    rcases (mem_pairCutset_iff_of_ne hxy).mp hS₀_cut with ⟨hxS₀, hyS₀⟩ | ⟨hyS₀, hxS₀⟩
    · exact exists_isMaxChain_inter_pairCutset_eq_singleton hxy hxS₀ hyS₀
    · obtain ⟨M, hM, h_inter⟩ :=
        exists_isMaxChain_inter_pairCutset_eq_singleton hxy.symm hyS₀ hxS₀
      rw [pairCutset_comm y x] at h_inter
      exact ⟨M, hM, h_inter⟩
  obtain ⟨M, hM, h_inter⟩ := hexM
  obtain ⟨T, hTD, hTM⟩ := Order.isCutset_iff.mp hDcut hM
  have hT_mem : T ∈ ({S₀} : Set (Set X)) := h_inter ▸ ⟨hTD.1, hTM⟩
  exact hTD.2 (mem_singleton_iff.mp hT_mem)

/-! ### 2. Minimal Cutset Membership and Non-Trivial Minimal Cutsets -/

/-- Every subset `A : Set X` of any type `X` belongs to a minimal cutset of `Set X`. -/
theorem exists_minimal_isCutset_mem {X : Type u} (A : Set X) :
    ∃ C : Set (Set X), Minimal IsCutset C ∧ A ∈ C := by
  by_cases hAe : A = ∅
  · subst hAe
    exact ⟨{∅}, Order.minimal_isCutset_singleton_bot, mem_singleton ∅⟩
  · by_cases hAu : A = Set.univ
    · subst hAu
      exact ⟨{Set.univ}, Order.minimal_isCutset_singleton_top, mem_singleton Set.univ⟩
    · obtain ⟨x, hxA⟩ := nonempty_iff_ne_empty.mpr hAe
      obtain ⟨y, hyA⟩ := nonempty_compl.mpr hAu
      have hxy : x ≠ y := fun h ↦ hyA (h ▸ hxA)
      exact ⟨pairCutset x y, minimal_isCutset_pairCutset hxy,
        (mem_pairCutset_iff_of_ne hxy).mpr (Or.inl ⟨hxA, hyA⟩)⟩

/-- For every nontrivial type `X`, `Set X` admits a family `C` that is simultaneously a non-trivial
cutset and a minimal cutset. -/
theorem exists_isNontrivialCutset_and_minimal_isCutset {X : Type u} [Nontrivial X] :
    ∃ C : Set (Set X), IsNontrivialCutset C ∧ Minimal IsCutset C := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨pairCutset x y, isNontrivialCutset_pairCutset hxy, minimal_isCutset_pairCutset hxy⟩

/-- On a subsingleton type `X`, `Set X` admits no non-trivial cutset (showing that `[Nontrivial X]`
is exact in `exists_isNontrivialCutset_and_minimal_isCutset`). -/
theorem not_exists_isNontrivialCutset_of_subsingleton {X : Type u} [Subsingleton X] :
    ¬ ∃ C : Set (Set X), IsNontrivialCutset C := by
  rintro ⟨C, hC⟩
  obtain ⟨hcut, huniv, hempty⟩ := Order.isNontrivialCutset_set_iff.mp hC
  obtain ⟨S, hSC, _⟩ := Order.isCutset_iff.mp hcut (maxChain_spec (α := Set X) (r := (· ≤ ·)))
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact hempty hSC
  · have hSu : S = Set.univ := eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
    exact huniv (hSu ▸ hSC)

end Papers.arxiv_2508_10221
