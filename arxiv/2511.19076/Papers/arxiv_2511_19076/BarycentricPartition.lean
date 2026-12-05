module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matjaž Konvalinka, T. Kyle Petersen, "The
   Eulerian numbers can D.I.E", arXiv:2511.19076, https://arxiv.org/abs/2511.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19076.BarycentricSubdivision

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partitionability of Barycentric Subdivisions and Topological Proofs of `(3)` and `(2)`

Formalizes the second half of Section 2.4 of Konvalinka and Petersen,
*The Eulerian numbers can D.I.E.* (`arXiv:2511.19076`, `EulerianDIE_arxiv.tex` lines 846–919):
- Interval partition `barycentricSimplexPartition` of the barycentric subdivision $\Delta_n$ of the
  $(n - 1)$-simplex indexed by permutations $\pi \in S_n$, where the maximal facet of $\pi$ is the
  flag of all $n$ nonempty prefixes $\{\pi(0), \dots, \pi(m)\}$ and its anchor face consists of
  the descent prefixes $\{\pi(0), \dots, \pi(r)\}$ for $r \in \mathrm{Des}(\pi)$.
- **Observation (Section 2.4, lines 848–850)**: $\Delta_n$ is partitionable, and the number of
  facets $F \in \Delta_n$ whose anchor face $\widetilde{F}$ has cardinality $k$ equals the
  Eulerian number $\langle \begin{smallmatrix} n \\ k \end{smallmatrix} \rangle$
  (`card_anchor_barycentricSimplexPartition`).
- **Equation `\eqref{eq3}` (Section 2.4, line 852)**: substituting `\eqref{eq:fiDelta}`
  (`augFaceCount_barycentricSimplex`) and `card_anchor_barycentricSimplexPartition` into the
  topological D.I.E. identity `\eqref{eq:DIEsimp}` (`hNumber_eq_card_anchor`) yields
  $$\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle =
    \sum_{i = 0}^{k} (-1)^{k - i} \binom{n - i}{k - i} \genfrac{\{}{\}}{0pt}{}{n + 1}{i + 1} i!$$
  (`eulerianNumber_eq_stirling_succ_sum`).
- **Boundary complex $\Delta'_n$ and Equation `\eqref{eq2}` (Section 2.4, lines 854–919)**:
  interval partition `barycentricSimplexBoundaryPartition` of $\Delta'_n = \mathrm{sd}(\partial
  \Sigma_n)$, anchor count `card_anchor_barycentricSimplexBoundaryPartition`, and the topological
  D.I.E. derivation of Equation `\eqref{eq2}` (`eulerianNumber_eq_stirling_sum_via_complex`).

## Main declarations

- `Papers.«arxiv-2511.19076».permPrefixSet`, `Papers.«arxiv-2511.19076».permPrefixFace`,
  `Papers.«arxiv-2511.19076».simplexPermFacet`, `Papers.«arxiv-2511.19076».simplexPermAnchor`:
  permutation prefix flags and descent anchors in $\Delta_n$.
- `Papers.«arxiv-2511.19076».barycentricSimplexPartition`,
  `Papers.«arxiv-2511.19076».card_anchor_barycentricSimplexPartition`: partitionability of
  $\Delta_n$ and the Eulerian anchor-count Observation (Section 2.4, lines 848–850).
- `Papers.«arxiv-2511.19076».eulerianNumber_eq_stirling_succ_sum`: Equation `\eqref{eq3}` via
  `hNumber_eq_card_anchor` on $\Delta_n$ (Section 2.4, line 852).
- `Papers.«arxiv-2511.19076».barycentricSimplexBoundaryPartition`,
  `Papers.«arxiv-2511.19076».card_anchor_barycentricSimplexBoundaryPartition`,
  `Papers.«arxiv-2511.19076».eulerianNumber_eq_stirling_sum_via_complex`: partitionability of
  $\Delta'_n$ and topological D.I.E. proof of Equation `\eqref{eq2}` (Section 2.4, lines 854–919).
-/

@[expose] public section

namespace Papers.arxiv_2511_19076

open scoped Finset

/-! ### 1. Permutation Prefix Flags, Descent Anchors, and Partitionability of `Δ_n` -/

section BarycentricSimplexPartition

/-- Cardinality-first linear order on `TauCeti.SetLike.Face K`, passed explicitly to
`hNumber_eq_card_anchor`. -/
@[instance_reducible]
private noncomputable def faceLiftLinearOrder {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n)) : LinearOrder (TauCeti.SetLike.Face K) :=
  LinearOrder.lift' faceSortKey faceSortKey_injective

/-- Transport a `ComplexPartition` across equal `DecidableEq` instances (which are
subsingletons). -/
private def complexPartitionChangeDecidableEq {V : Type*} {d₁ d₂ : DecidableEq V}
    {K : PreAbstractSimplicialComplex V} {d : ℕ}
    (P : @ComplexPartition V d₁ K d) : @ComplexPartition V d₂ K d :=
  Subsingleton.elim d₁ d₂ ▸ P

private lemma complexPartitionChangeDecidableEq_facets {V : Type*} {d₁ d₂ : DecidableEq V}
    {K : PreAbstractSimplicialComplex V} {d : ℕ}
    (P : @ComplexPartition V d₁ K d) :
    @ComplexPartition.facets V d₂ K d (complexPartitionChangeDecidableEq (d₂ := d₂) P) =
      @ComplexPartition.facets V d₁ K d P := by
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma complexPartitionChangeDecidableEq_anchor {V : Type*} {d₁ d₂ : DecidableEq V}
    {K : PreAbstractSimplicialComplex V} {d : ℕ}
    (P : @ComplexPartition V d₁ K d) :
    @ComplexPartition.anchor V d₂ K d (complexPartitionChangeDecidableEq (d₂ := d₂) P) =
      @ComplexPartition.anchor V d₁ K d P := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- The `(m + 1)`-element prefix `{π 0, ..., π m}` of `π : Equiv.Perm (Fin n)`. -/
def permPrefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ j ≤ m).image π

/-- The `(m + 1)`-element prefix of `π : Equiv.Perm (Fin n)` as a face of `simplexComplex n`. -/
def permPrefixFace {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n) :
    TauCeti.SetLike.Face (simplexComplex n) :=
  ⟨permPrefixSet π m, PreAbstractSimplicialComplex.mem_simplex.mpr
    ⟨⟨π ⟨0, lt_of_le_of_lt (Nat.zero_le _) m.isLt⟩, Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.zero_le _)⟩)⟩,
      Finset.subset_univ _⟩⟩

@[simp]
lemma mem_permPrefixSet_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {m x : Fin n} :
    x ∈ permPrefixSet π m ↔ π.symm x ≤ m := by
  simp only [permPrefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hjm, rfl⟩
    simpa using hjm
  · intro hx
    exact ⟨π.symm x, hx, π.apply_symm_apply x⟩

lemma card_permPrefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (m : Fin n) :
    (permPrefixSet π m).card = (m : ℕ) + 1 := by
  dsimp only [permPrefixSet]
  rw [Finset.card_image_of_injective _ π.injective]
  refine (Finset.card_bij (fun (j : Fin n) _ ↦ (j : ℕ)) ?_ ?_ ?_).trans (Finset.card_range _)
  · intro j hj
    have hjm : (j : ℕ) ≤ (m : ℕ) := Fin.le_def.mp (Finset.mem_filter.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro k hk
    have hkm : k ≤ (m : ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hkn : k < n := lt_of_le_of_lt hkm m.isLt
    exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hkm⟩, rfl⟩

lemma permPrefixSet_ssubset_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {m₁ m₂ : Fin n}
    (hlt : m₁ < m₂) : permPrefixSet π m₁ ⊂ permPrefixSet π m₂ := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx
    rw [mem_permPrefixSet_iff] at hx ⊢
    exact hx.trans (le_of_lt hlt)
  · intro heq
    have h1 := congrArg Finset.card heq
    rw [card_permPrefixSet, card_permPrefixSet] at h1
    have := Fin.lt_def.mp hlt
    omega

lemma permPrefixFace_injective {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (permPrefixFace π) := by
  intro m₁ m₂ h
  have h1 := congrArg (fun S : TauCeti.SetLike.Face (simplexComplex n) ↦ S.1.card) h
  dsimp only [permPrefixFace] at h1
  rw [card_permPrefixSet, card_permPrefixSet] at h1
  exact Fin.ext (by omega)

/-- The maximal facet `F_π = {permPrefixFace π m | m : Fin n}` of `Δ_n` associated to
`π : Equiv.Perm (Fin n)`. -/
def simplexPermFacet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (TauCeti.SetLike.Face (simplexComplex n)) :=
  Finset.univ.image (permPrefixFace π)

/-- The lower-end anchor face `\widetilde{F}_π = {permPrefixFace π r | r ∈ descents π}` of `Δ_n`
associated to `π : Equiv.Perm (Fin n)`. -/
def simplexPermAnchor {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (TauCeti.SetLike.Face (simplexComplex n)) :=
  (descents π).image fun r : Fin (n - 1) ↦ permPrefixFace π (posLeft r)

lemma simplexPermAnchor_subset_facet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    simplexPermAnchor π ⊆ simplexPermFacet π := by
  intro S hS
  rcases Finset.mem_image.mp hS with ⟨r, _, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma card_simplexPermAnchor {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (simplexPermAnchor π).card = des π := by
  rw [des_def]
  dsimp only [simplexPermAnchor]
  refine Finset.card_image_of_injective _ fun r₁ r₂ h ↦ ?_
  have hL : posLeft r₁ = posLeft r₂ := permPrefixFace_injective π h
  exact Fin.ext (congrArg (fun x : Fin n ↦ (x : ℕ)) hL)

lemma simplexPermFacet_mem_and_card {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    simplexPermFacet π ∈ (barycentricSimplex n).toPreAbstractSimplicialComplex ∧
      (simplexPermFacet π).card = n := by
  refine ⟨?_, ?_⟩
  · change simplexPermFacet π ∈
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexComplex n)
    rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
    refine ⟨Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩ |>.image _, ?_⟩
    intro S₁ hS₁ S₂ hS₂
    rcases Finset.mem_image.mp hS₁ with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨m₂, _, rfl⟩
    rcases le_total m₁ m₂ with hle | hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inl (le_of_lt (permPrefixSet_ssubset_of_lt π hlt))
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inr Finset.Subset.rfl
      · exact Or.inr (le_of_lt (permPrefixSet_ssubset_of_lt π hlt))
  · rw [simplexPermFacet, Finset.card_image_of_injective _ (permPrefixFace_injective π),
      Finset.card_univ, Fintype.card_fin]

lemma simplexPermFacet_injective {n : ℕ} :
    Function.Injective (simplexPermFacet (n := n)) := by
  intro π₁ π₂ h
  have hprefix_eq : ∀ m : Fin n, permPrefixSet π₁ m = permPrefixSet π₂ m := by
    intro m
    have hmem : permPrefixFace π₁ m ∈ simplexPermFacet π₂ :=
      h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ m)
    rcases Finset.mem_image.mp hmem with ⟨m', _, hm'⟩
    have hcard := congrArg (fun S : TauCeti.SetLike.Face (simplexComplex n) ↦ S.1.card) hm'
    dsimp only [permPrefixFace] at hcard
    rw [card_permPrefixSet, card_permPrefixSet] at hcard
    have heq_m : m' = m := Fin.ext (by omega)
    subst heq_m
    exact (congrArg Subtype.val hm').symm
  ext m
  rcases m with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 := hprefix_eq ⟨0, hk⟩
    have hmem : π₁ ⟨0, hk⟩ ∈ permPrefixSet π₂ ⟨0, hk⟩ :=
      h0 ▸ mem_permPrefixSet_iff.mpr (by rw [π₁.symm_apply_apply])
    rw [mem_permPrefixSet_iff] at hmem
    have hle : (π₂.symm (π₁ ⟨0, hk⟩) : ℕ) ≤ 0 := Fin.le_def.mp hmem
    have h0' : π₂.symm (π₁ ⟨0, hk⟩) = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle)
    exact congrArg (fun x : Fin n ↦ (x : ℕ)) ((π₂.apply_symm_apply _).symm.trans (congrArg π₂ h0'))
  | succ k _ =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hmem1 : π₁ ⟨k + 1, hk⟩ ∈ permPrefixSet π₂ ⟨k + 1, hk⟩ :=
      hprefix_eq ⟨k + 1, hk⟩ ▸ mem_permPrefixSet_iff.mpr (by rw [π₁.symm_apply_apply])
    rw [mem_permPrefixSet_iff] at hmem1
    have hle : (π₂.symm (π₁ ⟨k + 1, hk⟩) : ℕ) ≤ k + 1 := Fin.le_def.mp hmem1
    have hnot_le : ¬ (π₂.symm (π₁ ⟨k + 1, hk⟩) : ℕ) ≤ k := by
      intro hle_k
      have hmem0 : π₁ ⟨k + 1, hk⟩ ∈ permPrefixSet π₁ ⟨k, hk'⟩ := by
        rw [hprefix_eq ⟨k, hk'⟩, mem_permPrefixSet_iff]
        exact Fin.le_def.mpr hle_k
      rw [mem_permPrefixSet_iff, Fin.le_def, π₁.symm_apply_apply] at hmem0
      dsimp only at hmem0
      omega
    have heq_idx : π₂.symm (π₁ ⟨k + 1, hk⟩) = ⟨k + 1, hk⟩ := by
      apply Fin.ext
      dsimp only
      omega
    exact congrArg (fun x : Fin n ↦ (x : ℕ))
      ((π₂.apply_symm_apply _).symm.trans (congrArg π₂ heq_idx))

/-- Number of blocks `U ∈ G` strictly above `x` (`x ∉ U.1`). -/
private def aboveCount {n : ℕ} (G : Finset (TauCeti.SetLike.Face (simplexComplex n)))
    (x : Fin n) : ℕ :=
  (G.filter fun U ↦ x ∉ U.1).card

/-- Lexicographic key `(aboveCount G x, x)` whose increasing order on `Fin n` is the unique
permutation `π` with `G ∈ [simplexPermAnchor π, simplexPermFacet π]`. -/
private def blockLexKey {n : ℕ} (G : Finset (TauCeti.SetLike.Face (simplexComplex n)))
    (x : Fin n) : ℕ ×ₗ Fin n :=
  toLex (aboveCount G x, x)

private lemma blockLexKey_injective {n : ℕ}
    (G : Finset (TauCeti.SetLike.Face (simplexComplex n))) :
    Function.Injective (blockLexKey G) := by
  intro x y h
  exact (Prod.mk.inj (toLex.injective h)).2

/-- Characterization of `[simplexPermAnchor π, simplexPermFacet π]`: an augmented face `G` of `Δ_n`
lies between `simplexPermAnchor π` and `simplexPermFacet π` if and only if `π.symm` orders `Fin n`
according to `blockLexKey G`. -/
private lemma mem_simplexPermInterval_iff {n : ℕ}
    {G : Finset (TauCeti.SetLike.Face (simplexComplex n))}
    (hG : IsAugFace (barycentricSimplex n).toPreAbstractSimplicialComplex G)
    (π : Equiv.Perm (Fin n)) :
    (simplexPermAnchor π ⊆ G ∧ G ⊆ simplexPermFacet π) ↔
      ∀ x y : Fin n, π.symm x < π.symm y ↔ blockLexKey G x < blockLexKey G y := by
  constructor
  · rintro ⟨hanc, hfac⟩
    have hfwd : ∀ x y : Fin n, π.symm x < π.symm y → blockLexKey G x < blockLexKey G y := by
      intro x y hxy
      have hsub : G.filter (fun U ↦ x ∉ U.1) ⊆ G.filter (fun U ↦ y ∉ U.1) := by
        intro U hU
        rcases Finset.mem_filter.mp hU with ⟨hUG, hxU⟩
        refine Finset.mem_filter.mpr ⟨hUG, fun hyU ↦ hxU ?_⟩
        rcases Finset.mem_image.mp (hfac hUG) with ⟨m, _, rfl⟩
        dsimp only [permPrefixFace] at hyU ⊢
        rw [mem_permPrefixSet_iff] at hyU ⊢
        exact (le_of_lt hxy).trans hyU
      have hle_cnt : aboveCount G x ≤ aboveCount G y := Finset.card_le_card hsub
      change toLex (aboveCount G x, x) < toLex (aboveCount G y, y)
      rw [Prod.Lex.lt_iff]
      rcases lt_or_eq_of_le hle_cnt with hlt_cnt | heq_cnt
      · exact Or.inl hlt_cnt
      · refine Or.inr ⟨heq_cnt, ?_⟩
        have hfilt_eq : G.filter (fun U ↦ x ∉ U.1) = G.filter (fun U ↦ y ∉ U.1) :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq heq_cnt.symm)
        have hmono_seg : ∀ (d : ℕ) (hd : (π.symm x : ℕ) + d < n)
            (hbound : (π.symm x : ℕ) + d ≤ (π.symm y : ℕ)),
            x ≤ π ⟨(π.symm x : ℕ) + d, hd⟩ := by
          intro d
          induction d with
          | zero =>
            intro hd _
            have heq_x : (⟨(π.symm x : ℕ) + 0, hd⟩ : Fin n) = π.symm x :=
              Fin.ext (by simp)
            rw [heq_x, π.apply_symm_apply]
          | succ d ih =>
            intro hd hbound
            have hd0 : (π.symm x : ℕ) + d < n := Nat.lt_of_succ_lt hd
            refine (ih hd0 (by omega)).trans ?_
            have hy_lt : (π.symm y : ℕ) < n := (π.symm y).isLt
            let r : Fin (n - 1) := ⟨(π.symm x : ℕ) + d, by omega⟩
            have hr_not_des : r ∉ descents π := by
              intro hr_des
              have hU_mem : permPrefixFace π (posLeft r) ∈ G :=
                hanc (Finset.mem_image_of_mem _ hr_des)
              have hx_in : x ∈ (permPrefixFace π (posLeft r)).1 := by
                dsimp only [permPrefixFace]
                rw [mem_permPrefixSet_iff, Fin.le_def, val_posLeft]
                dsimp only [r]
                omega
              have hy_not : y ∉ (permPrefixFace π (posLeft r)).1 := by
                dsimp only [permPrefixFace]
                rw [mem_permPrefixSet_iff, Fin.le_def, val_posLeft]
                dsimp only [r]
                omega
              have hy_filt : permPrefixFace π (posLeft r) ∈ G.filter (fun U ↦ y ∉ U.1) :=
                Finset.mem_filter.mpr ⟨hU_mem, hy_not⟩
              rw [← hfilt_eq, Finset.mem_filter] at hy_filt
              exact hy_filt.2 hx_in
            rw [mem_descents_iff, not_lt] at hr_not_des
            exact hr_not_des
        have hxy_nat : (π.symm x : ℕ) < (π.symm y : ℕ) := Fin.lt_def.mp hxy
        have hyd : (π.symm x : ℕ) + ((π.symm y : ℕ) - (π.symm x : ℕ)) < n := by
          have := (π.symm y).isLt
          omega
        have hxy_le := hmono_seg ((π.symm y : ℕ) - (π.symm x : ℕ)) hyd (by omega)
        have heq_y : (⟨(π.symm x : ℕ) + ((π.symm y : ℕ) - (π.symm x : ℕ)), hyd⟩ : Fin n) =
            π.symm y := by
          apply Fin.ext
          dsimp only
          omega
        rw [heq_y, π.apply_symm_apply] at hxy_le
        exact lt_of_le_of_ne hxy_le fun h ↦ hxy.ne (congrArg π.symm h)
    intro x y
    refine ⟨hfwd x y, fun hlt ↦ ?_⟩
    rcases lt_trichotomy (π.symm x) (π.symm y) with h | h | h
    · exact h
    · exfalso
      have := π.symm.injective h
      subst this
      exact lt_irrefl _ hlt
    · exfalso
      exact lt_asymm hlt (hfwd y x h)
  · intro hord
    refine ⟨?_, ?_⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨r, hr_des, rfl⟩
      rw [mem_descents_iff] at hr_des
      set x := π (posLeft r)
      set y := π (posRight r)
      have hxy_idx : π.symm x < π.symm y := by
        dsimp only [x, y]
        rw [π.symm_apply_apply, π.symm_apply_apply, Fin.lt_def, val_posLeft, val_posRight]
        omega
      have hkey : blockLexKey G x < blockLexKey G y := (hord x y).mp hxy_idx
      change toLex (aboveCount G x, x) < toLex (aboveCount G y, y) at hkey
      rw [Prod.Lex.lt_iff] at hkey
      have hcnt_lt : aboveCount G x < aboveCount G y := by
        rcases hkey with hlt | ⟨_, hyx⟩
        · exact hlt
        · exfalso
          exact lt_asymm hr_des hyx
      have hex_U : ∃ U ∈ G, x ∈ U.1 ∧ y ∉ U.1 := by
        by_contra hall
        push Not at hall
        have hsub : G.filter (fun U ↦ y ∉ U.1) ⊆ G.filter (fun U ↦ x ∉ U.1) := by
          intro U hU
          rcases Finset.mem_filter.mp hU with ⟨hUG, hyU⟩
          refine Finset.mem_filter.mpr ⟨hUG, fun hxU ↦ hyU (hall U hUG hxU)⟩
        have := Finset.card_le_card hsub
        dsimp only [aboveCount] at hcnt_lt
        omega
      rcases hex_U with ⟨U, hUG, hxU, hyU⟩
      have hU_eq : U = permPrefixFace π (posLeft r) := by
        rcases hG with rfl | hG_mem
        · simp at hUG
        · have hG_mem' : G ∈
              TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexComplex n) :=
            hG_mem
          have hnested :=
            (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hG_mem').2
          apply Subtype.ext
          ext z
          dsimp only [permPrefixFace]
          rw [mem_permPrefixSet_iff, Fin.le_def, val_posLeft]
          constructor
          · intro hzU
            by_contra hz_gt
            have hzy_idx : π.symm y ≤ π.symm z := by
              rw [Fin.le_def]
              dsimp only [y]
              rw [π.symm_apply_apply, val_posRight]
              omega
            have hzy_key : blockLexKey G y ≤ blockLexKey G z := by
              rcases eq_or_lt_of_le hzy_idx with heq | hlt
              · rw [π.symm.injective heq]
              · exact le_of_lt ((hord y z).mp hlt)
            have hcnt_yz : aboveCount G y ≤ aboveCount G z := by
              change toLex (aboveCount G y, y) ≤ toLex (aboveCount G z, z) at hzy_key
              rw [Prod.Lex.le_iff] at hzy_key
              rcases hzy_key with hlt | ⟨heq, _⟩
              · exact le_of_lt hlt
              · exact le_of_eq heq
            have hsub_zy : G.filter (fun V ↦ z ∉ V.1) ⊆ G.filter (fun V ↦ y ∉ V.1) := by
              intro V hV
              rcases Finset.mem_filter.mp hV with ⟨hVG, hzV⟩
              refine Finset.mem_filter.mpr ⟨hVG, fun hyV ↦ hzV ?_⟩
              rcases hnested U hUG V hVG with hUV | hVU
              · exact absurd (hUV hzU) hzV
              · exact absurd (hVU hyV) hyU
            have hfilt_eq : G.filter (fun V ↦ z ∉ V.1) = G.filter (fun V ↦ y ∉ V.1) :=
              Finset.eq_of_subset_of_card_le hsub_zy hcnt_yz
            have hU_y : U ∈ G.filter (fun V ↦ y ∉ V.1) := Finset.mem_filter.mpr ⟨hUG, hyU⟩
            rw [← hfilt_eq, Finset.mem_filter] at hU_y
            exact hU_y.2 hzU
          · intro hz_le
            have hzx_idx : π.symm z ≤ π.symm x := by
              rw [Fin.le_def]
              dsimp only [x]
              rw [π.symm_apply_apply, val_posLeft]
              exact hz_le
            have hzx_key : blockLexKey G z ≤ blockLexKey G x := by
              rcases eq_or_lt_of_le hzx_idx with heq | hlt
              · rw [π.symm.injective heq]
              · exact le_of_lt ((hord z x).mp hlt)
            have hcnt_zx : aboveCount G z ≤ aboveCount G x := by
              change toLex (aboveCount G z, z) ≤ toLex (aboveCount G x, x) at hzx_key
              rw [Prod.Lex.le_iff] at hzx_key
              rcases hzx_key with hlt | ⟨heq, _⟩
              · exact le_of_lt hlt
              · exact le_of_eq heq
            by_contra hzU
            have hsub_xz : G.filter (fun V ↦ x ∉ V.1) ⊆ G.filter (fun V ↦ z ∉ V.1) := by
              intro V hV
              rcases Finset.mem_filter.mp hV with ⟨hVG, hxV⟩
              refine Finset.mem_filter.mpr ⟨hVG, fun hzV ↦ hxV ?_⟩
              rcases hnested U hUG V hVG with hUV | hVU
              · exact absurd (hUV hxU) hxV
              · exact absurd (hVU hzV) hzU
            have hfilt_eq : G.filter (fun V ↦ x ∉ V.1) = G.filter (fun V ↦ z ∉ V.1) :=
              Finset.eq_of_subset_of_card_le hsub_xz hcnt_zx
            have hU_z : U ∈ G.filter (fun V ↦ z ∉ V.1) := Finset.mem_filter.mpr ⟨hUG, hzU⟩
            rw [← hfilt_eq, Finset.mem_filter] at hU_z
            exact hU_z.2 hxU
      exact hU_eq ▸ hUG
    · intro U hUG
      rcases hG with rfl | hG_mem
      · simp at hUG
      · have hG_mem' : G ∈
            TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexComplex n) :=
          hG_mem
        have hnested :=
          (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hG_mem').2
        have hne : U.1.Nonempty := (PreAbstractSimplicialComplex.mem_simplex.mp U.2).1
        have hpos : 1 ≤ U.1.card := Finset.card_pos.mpr hne
        have hle_n : U.1.card ≤ n := by
          have := Finset.card_le_univ U.1
          rwa [Fintype.card_fin] at this
        let m : Fin n := ⟨U.1.card - 1, by omega⟩
        refine Finset.mem_image.mpr ⟨m, Finset.mem_univ _, ?_⟩
        apply Subtype.ext
        dsimp only [permPrefixFace]
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rw [mem_permPrefixSet_iff] at hz
          by_contra hzU
          have hsub_all : U.1 ⊆ permPrefixSet π m := by
            intro w hwU
            rw [mem_permPrefixSet_iff]
            have hsub_wz : G.filter (fun V ↦ w ∉ V.1) ⊆ G.filter (fun V ↦ z ∉ V.1) := by
              intro V hV
              rcases Finset.mem_filter.mp hV with ⟨hVG, hwV⟩
              refine Finset.mem_filter.mpr ⟨hVG, fun hzV ↦ hwV ?_⟩
              rcases hnested U hUG V hVG with hUV | hVU
              · exact hUV hwU
              · exact absurd (hVU hzV) hzU
            have hssub_wz : G.filter (fun V ↦ w ∉ V.1) ⊂ G.filter (fun V ↦ z ∉ V.1) := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_wz, fun heq ↦ ?_⟩
              have hU_z : U ∈ G.filter (fun V ↦ z ∉ V.1) := Finset.mem_filter.mpr ⟨hUG, hzU⟩
              rw [← heq, Finset.mem_filter] at hU_z
              exact hU_z.2 hwU
            have hcnt_lt : aboveCount G w < aboveCount G z := Finset.card_lt_card hssub_wz
            have hkey_lt : blockLexKey G w < blockLexKey G z :=
              Prod.Lex.left _ _ hcnt_lt
            exact (le_of_lt ((hord w z).mpr hkey_lt)).trans hz
          have hssub_all : U.1 ⊂ permPrefixSet π m :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub_all, fun heq ↦ hzU (heq ▸ mem_permPrefixSet_iff.mpr hz)⟩
          have hcard_lt := Finset.card_lt_card hssub_all
          rw [card_permPrefixSet] at hcard_lt
          dsimp only [m] at hcard_lt
          omega
        · rw [card_permPrefixSet]
          dsimp only [m]
          omega

private lemma existsUnique_perm_of_isAugFace {n : ℕ}
    {G : Finset (TauCeti.SetLike.Face (simplexComplex n))}
    (hG : IsAugFace (barycentricSimplex n).toPreAbstractSimplicialComplex G) :
    ∃! π : Equiv.Perm (Fin n), simplexPermAnchor π ⊆ G ∧ G ⊆ simplexPermFacet π := by
  let keySet : Finset (ℕ ×ₗ Fin n) := Finset.univ.image (blockLexKey G)
  have hkey_card : keySet.card = n := by
    rw [Finset.card_image_of_injective _ (blockLexKey_injective G),
      Finset.card_univ, Fintype.card_fin]
  let iso : Fin n ≃o ↥keySet := Finset.orderIsoOfFin keySet hkey_card
  let eKey : Fin n ≃ ↥keySet :=
    { toFun := fun x ↦ ⟨blockLexKey G x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
      invFun := fun k ↦ (ofLex k.1).2
      left_inv := fun _ ↦ rfl
      right_inv := fun k ↦ by
        rcases Finset.mem_image.mp k.2 with ⟨x, _, hx⟩
        apply Subtype.ext
        dsimp only
        rw [← hx]
        rfl }
  let π₀ : Equiv.Perm (Fin n) := iso.toEquiv.trans eKey.symm
  have hπ₀_ord : ∀ x y : Fin n, π₀.symm x < π₀.symm y ↔ blockLexKey G x < blockLexKey G y := by
    intro x y
    change iso.symm (eKey x) < iso.symm (eKey y) ↔ blockLexKey G x < blockLexKey G y
    rw [iso.symm.lt_iff_lt]
    rfl
  refine ⟨π₀, (mem_simplexPermInterval_iff hG π₀).mpr hπ₀_ord, fun π hπ ↦ ?_⟩
  have hπ_ord := (mem_simplexPermInterval_iff hG π).mp hπ
  have hsymm_eq : π.symm = π₀.symm := by
    ext x
    have hcard_eq :
        (Finset.univ.filter fun y : Fin n ↦ π.symm y < π.symm x).card =
          (Finset.univ.filter fun y : Fin n ↦ π₀.symm y < π₀.symm x).card := by
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ_ord, hπ₀_ord]
    have hcard_lt : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n),
        (Finset.univ.filter fun y : Fin n ↦ σ.symm y < σ.symm z).card = (σ.symm z : ℕ) := by
      intro σ z
      refine (Finset.card_bij (fun (y : Fin n) _ ↦ (σ.symm y : ℕ)) ?_ ?_ ?_).trans
        (Finset.card_range _)
      · intro y hy
        have hlt := Fin.lt_def.mp (Finset.mem_filter.mp hy).2
        exact Finset.mem_range.mpr hlt
      · intro y₁ _ y₂ _ h
        exact σ.symm.injective (Fin.ext h)
      · intro k hk
        have hkz : k < (σ.symm z : ℕ) := Finset.mem_range.mp hk
        have hkn : k < n := lt_trans hkz (σ.symm z).isLt
        refine ⟨σ ⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [σ.symm_apply_apply, Fin.lt_def]
          exact hkz
        · rw [σ.symm_apply_apply]
    rw [hcard_lt π x, hcard_lt π₀ x] at hcard_eq
    exact hcard_eq
  ext x
  have h1 : π.symm (π₀ x) = π₀.symm (π₀ x) :=
    congrArg (fun e : Equiv.Perm (Fin n) ↦ e (π₀ x)) hsymm_eq
  have h2 : π.symm (π₀ x) = π.symm (π x) :=
    h1.trans ((π₀.symm_apply_apply x).trans (π.symm_apply_apply x).symm)
  exact congrArg (fun u : Fin n ↦ (u : ℕ)) (π.symm.injective h2).symm

/-- **Interval partition of `Δ_n`** (`1 ≤ n`, Section 2.4, lines 846–850): the barycentric
subdivision `Δ_n` of the `(n - 1)`-simplex is partitioned into intervals
`[simplexPermAnchor π, simplexPermFacet π]` indexed by permutations `π : Equiv.Perm (Fin n)`. -/
noncomputable def barycentricSimplexPartition {n : ℕ} (hn : 1 ≤ n) :
    ComplexPartition (barycentricSimplex n).toPreAbstractSimplicialComplex n where
  facets := Finset.univ.image simplexPermFacet
  facet_spec := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨π, _, rfl⟩
    exact simplexPermFacet_mem_and_card hn π
  anchor := fun F ↦
    if h : ∃ π : Equiv.Perm (Fin n), simplexPermFacet π = F
    then simplexPermAnchor (Classical.choose h)
    else ∅
  anchor_subset := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨π, _, rfl⟩
    have hex : ∃ π' : Equiv.Perm (Fin n), simplexPermFacet π' = simplexPermFacet π := ⟨π, rfl⟩
    rw [dite_eq_left hex]
    have hchoose : Classical.choose hex = π :=
      simplexPermFacet_injective (Classical.choose_spec hex)
    rw [hchoose]
    exact simplexPermAnchor_subset_facet π
  partition_unique := by
    intro G hG
    obtain ⟨π, hπ_mem, hπ_uniq⟩ := existsUnique_perm_of_isAugFace hG
    have hex : ∃ π' : Equiv.Perm (Fin n), simplexPermFacet π' = simplexPermFacet π := ⟨π, rfl⟩
    have hanc_eq : (if h : ∃ π' : Equiv.Perm (Fin n), simplexPermFacet π' = simplexPermFacet π
        then simplexPermAnchor (Classical.choose h) else ∅) = simplexPermAnchor π := by
      rw [dite_eq_left hex]
      have hchoose : Classical.choose hex = π :=
        simplexPermFacet_injective (Classical.choose_spec hex)
      rw [hchoose]
    refine ⟨simplexPermFacet π,
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ π), by rw [hanc_eq]; exact hπ_mem.1, hπ_mem.2⟩,
      ?_⟩
    intro F ⟨hF, haF, hGF⟩
    rcases Finset.mem_image.mp hF with ⟨π', _, rfl⟩
    have hex' : ∃ σ : Equiv.Perm (Fin n), simplexPermFacet σ = simplexPermFacet π' := ⟨π', rfl⟩
    rw [dite_eq_left hex', simplexPermFacet_injective (Classical.choose_spec hex')] at haF
    rw [hπ_uniq π' ⟨haF, hGF⟩]

/-- **Observation (Section 2.4, lines 848–850)**: for `1 ≤ n` and any `k : ℕ`, the number of
facets `F` of `Δ_n` whose anchor set `\widetilde{F}` in `barycentricSimplexPartition hn` has
cardinality `k` equals the Eulerian number `\langle n / k \rangle`. -/
theorem card_anchor_barycentricSimplexPartition {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    #{F ∈ (barycentricSimplexPartition hn).facets |
        ((barycentricSimplexPartition hn).anchor F).card = k} =
      eulerianNumber n k := by
  rw [eulerianNumber_def]
  refine (Finset.card_bij
    (s := Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ des π = k)
    (t := (barycentricSimplexPartition hn).facets.filter fun F ↦
      ((barycentricSimplexPartition hn).anchor F).card = k)
    (fun π _ ↦ simplexPermFacet π) ?_ ?_ ?_).symm
  · intro π hπ
    have hdes : des π = k := (Finset.mem_filter.mp hπ).2
    have hex : ∃ σ : Equiv.Perm (Fin n), simplexPermFacet σ = simplexPermFacet π := ⟨π, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ π), ?_⟩
    dsimp only [barycentricSimplexPartition]
    rw [dite_eq_left hex, simplexPermFacet_injective (Classical.choose_spec hex),
      card_simplexPermAnchor, hdes]
  · intro π₁ _ π₂ _ h
    exact simplexPermFacet_injective h
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hF_mem, hcard⟩
    rcases Finset.mem_image.mp hF_mem with ⟨π, _, rfl⟩
    have hex : ∃ σ : Equiv.Perm (Fin n), simplexPermFacet σ = simplexPermFacet π := ⟨π, rfl⟩
    dsimp only [barycentricSimplexPartition] at hcard
    rw [dite_eq_left hex, simplexPermFacet_injective (Classical.choose_spec hex),
      card_simplexPermAnchor] at hcard
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hcard⟩, rfl⟩

/-- **Equation `\eqref{eq3}`** (Section 2.4, line 852): for `k < n`,
$$\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle =
  \sum_{i = 0}^{k} (-1)^{k - i} \binom{n - i}{k - i} \genfrac{\{}{\}}{0pt}{}{n + 1}{i + 1} i!,$$
proved by substituting Equation `\eqref{eq:fiDelta}` (`augFaceCount_barycentricSimplex`) and the
Eulerian anchor count (`card_anchor_barycentricSimplexPartition`) of `Δ_n` into the topological
D.I.E. identity `\eqref{eq:DIEsimp}` (`hNumber_eq_card_anchor`). -/
theorem eulerianNumber_eq_stirling_succ_sum {n k : ℕ} (hk : k < n) :
    (eulerianNumber n k : ℤ) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - i) * ((n - i).choose (k - i) : ℤ) *
          ((Nat.stirlingSecond (n + 1) (i + 1) * i.factorial : ℕ) : ℤ) := by
  have hn : 1 ≤ n := by omega
  let lo := faceLiftLinearOrder (simplexComplex n)
  have hdie :=
    @hNumber_eq_card_anchor _ _ lo
      (barycentricSimplex n).toPreAbstractSimplicialComplex n
      (complexPartitionChangeDecidableEq (barycentricSimplexPartition hn)) k (le_of_lt hk)
  rw [complexPartitionChangeDecidableEq_facets, complexPartitionChangeDecidableEq_anchor,
    card_anchor_barycentricSimplexPartition hn k,
    PreAbstractSimplicialComplex.hNumber_eq_sum (le_of_lt hk)] at hdie
  rw [← hdie]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hin : i ≤ n := hik.trans (le_of_lt hk)
  rw [augFaceCount_barycentricSimplex hn hin]

end BarycentricSimplexPartition

/-! ### 2. Partitionability of `Δ'_n` and Topological Proof of Equation `(2)` -/

section BarycentricBoundaryPartition

/-- The `(r + 1)`-element proper prefix `{π 0, ..., π r}` of `π : Equiv.Perm (Fin n)`
(`r : Fin (n - 1)`), viewed as a vertex of `Δ'_n = barycentricSimplexBoundary n`. -/
def boundaryPermPrefixFace {n : ℕ} (π : Equiv.Perm (Fin n)) (r : Fin (n - 1)) :
    TauCeti.SetLike.Face (simplexBoundaryComplex n) :=
  ⟨permPrefixSet π (posLeft r), PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
    ⟨(PreAbstractSimplicialComplex.mem_simplex.mp (permPrefixFace π (posLeft r)).2).1,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by
        have h1 := congrArg Finset.card heq
        rw [card_permPrefixSet, Finset.card_univ, Fintype.card_fin, val_posLeft] at h1
        have := r.isLt
        omega⟩⟩⟩

lemma boundaryPermPrefixFace_injective {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (boundaryPermPrefixFace π) := by
  intro r₁ r₂ h
  have h1 := congrArg (fun S : TauCeti.SetLike.Face (simplexBoundaryComplex n) ↦ S.1.card) h
  dsimp only [boundaryPermPrefixFace] at h1
  rw [card_permPrefixSet, card_permPrefixSet, val_posLeft, val_posLeft] at h1
  exact Fin.ext (by omega)

/-- The maximal facet `F'_π` of `Δ'_n` (`2 ≤ n`) associated to `π : Equiv.Perm (Fin n)`. -/
def boundaryPermFacet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (TauCeti.SetLike.Face (simplexBoundaryComplex n)) :=
  Finset.univ.image (boundaryPermPrefixFace π)

/-- The lower-end anchor face `\widetilde{F}'_π` of `Δ'_n` (`2 ≤ n`) associated to
`π : Equiv.Perm (Fin n)`. -/
def boundaryPermAnchor {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (TauCeti.SetLike.Face (simplexBoundaryComplex n)) :=
  (descents π).image (boundaryPermPrefixFace π)

lemma boundaryPermAnchor_subset_facet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    boundaryPermAnchor π ⊆ boundaryPermFacet π := by
  intro S hS
  rcases Finset.mem_image.mp hS with ⟨r, _, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma card_boundaryPermAnchor {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (boundaryPermAnchor π).card = des π := by
  rw [des_def]
  dsimp only [boundaryPermAnchor]
  exact Finset.card_image_of_injective _ (boundaryPermPrefixFace_injective π)

lemma boundaryPermFacet_image_eq_erase_top {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    (boundaryPermFacet π).image boundaryVertexToSimplexVertex =
      (simplexPermFacet π).erase (topSimplexVertex (by omega : 1 ≤ n)) := by
  ext S
  simp only [boundaryPermFacet, simplexPermFacet, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_erase]
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    refine ⟨fun htop ↦ ?_, ⟨posLeft r, rfl⟩⟩
    have h1 := congrArg (fun U : TauCeti.SetLike.Face (simplexComplex n) ↦ U.1.card) htop
    rw [boundaryVertexToSimplexVertex_val, topSimplexVertex_val] at h1
    dsimp only [boundaryPermPrefixFace] at h1
    rw [card_permPrefixSet, Finset.card_univ, Fintype.card_fin, val_posLeft] at h1
    have := r.isLt
    omega
  · rintro ⟨hne_top, ⟨m, rfl⟩⟩
    have hm_lt : (m : ℕ) < n - 1 := by
      by_contra hge
      have hme : (m : ℕ) = n - 1 := by have := m.isLt; omega
      apply hne_top
      apply Subtype.ext
      apply Finset.eq_univ_of_card
      dsimp only [permPrefixFace]
      rw [card_permPrefixSet, Fintype.card_fin]
      omega
    exact ⟨boundaryPermPrefixFace π ⟨m, hm_lt⟩, ⟨⟨m, hm_lt⟩, rfl⟩, Subtype.ext rfl⟩

lemma boundaryPermAnchor_image_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (boundaryPermAnchor π).image boundaryVertexToSimplexVertex = simplexPermAnchor π := by
  ext S
  simp only [boundaryPermAnchor, simplexPermAnchor, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, Subtype.ext rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨boundaryPermPrefixFace π r, ⟨r, hr, rfl⟩, Subtype.ext rfl⟩

lemma boundaryPermFacet_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (boundaryPermFacet (n := n)) := by
  intro π₁ π₂ h
  have him := congrArg (fun s : Finset (TauCeti.SetLike.Face (simplexBoundaryComplex n)) ↦
    insert (topSimplexVertex (by omega : 1 ≤ n)) (s.image boundaryVertexToSimplexVertex)) h
  rw [boundaryPermFacet_image_eq_erase_top hn π₁, boundaryPermFacet_image_eq_erase_top hn π₂] at him
  have htop1 : topSimplexVertex (by omega : 1 ≤ n) ∈ simplexPermFacet π₁ := by
    refine Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    apply Finset.eq_univ_of_card
    dsimp only [permPrefixFace]
    rw [card_permPrefixSet, Fintype.card_fin]
    dsimp only
    omega
  have htop2 : topSimplexVertex (by omega : 1 ≤ n) ∈ simplexPermFacet π₂ := by
    refine Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    apply Finset.eq_univ_of_card
    dsimp only [permPrefixFace]
    rw [card_permPrefixSet, Fintype.card_fin]
    dsimp only
    omega
  rw [Finset.insert_erase htop1, Finset.insert_erase htop2] at him
  exact simplexPermFacet_injective him

/-- **Interval partition of `Δ'_n`** (`2 ≤ n`, Section 2.4, line 919): the barycentric subdivision
`Δ'_n` of the boundary of the `(n - 1)`-simplex is partitioned into intervals
`[boundaryPermAnchor π, boundaryPermFacet π]` indexed by permutations `π : Equiv.Perm (Fin n)`. -/
noncomputable def barycentricSimplexBoundaryPartition {n : ℕ} (hn : 2 ≤ n) :
    ComplexPartition (barycentricSimplexBoundary n).toPreAbstractSimplicialComplex (n - 1) where
  facets := Finset.univ.image boundaryPermFacet
  facet_spec := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨π, _, rfl⟩
    refine ⟨?_, ?_⟩
    · change boundaryPermFacet π ∈
        TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexBoundaryComplex n)
      rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
      refine ⟨Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩ |>.image _, ?_⟩
      intro S₁ hS₁ S₂ hS₂
      rcases Finset.mem_image.mp hS₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hS₂ with ⟨r₂, _, rfl⟩
      rcases le_total r₁ r₂ with hle | hle
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl Finset.Subset.rfl
        · exact Or.inl (le_of_lt (permPrefixSet_ssubset_of_lt π
            (Fin.lt_def.mpr (by rw [val_posLeft, val_posLeft]; exact Fin.lt_def.mp hlt))))
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inr Finset.Subset.rfl
        · exact Or.inr (le_of_lt (permPrefixSet_ssubset_of_lt π
            (Fin.lt_def.mpr (by rw [val_posLeft, val_posLeft]; exact Fin.lt_def.mp hlt))))
    · rw [boundaryPermFacet, Finset.card_image_of_injective _ (boundaryPermPrefixFace_injective π),
        Finset.card_univ, Fintype.card_fin]
  anchor := fun F ↦
    if h : ∃ π : Equiv.Perm (Fin n), boundaryPermFacet π = F
    then boundaryPermAnchor (Classical.choose h)
    else ∅
  anchor_subset := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨π, _, rfl⟩
    have hex : ∃ π' : Equiv.Perm (Fin n), boundaryPermFacet π' = boundaryPermFacet π := ⟨π, rfl⟩
    rw [dite_eq_left hex, boundaryPermFacet_injective hn (Classical.choose_spec hex)]
    exact boundaryPermAnchor_subset_facet π
  partition_unique := by
    intro G hG
    have hlift_inj : Function.Injective (boundaryVertexToSimplexVertex (n := n)) :=
      fun S₁ S₂ h ↦ Subtype.ext (congrArg (fun x : TauCeti.SetLike.Face (simplexComplex n) ↦ x.1) h)
    let Glift : Finset (TauCeti.SetLike.Face (simplexComplex n)) :=
      G.image boundaryVertexToSimplexVertex
    have hGlift : IsAugFace (barycentricSimplex n).toPreAbstractSimplicialComplex Glift := by
      rcases hG with rfl | hmem
      · left; simp [Glift]
      · right
        have hmem' : G ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            (simplexBoundaryComplex n) :=
          hmem
        change Glift ∈
          TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision (simplexComplex n)
        rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hmem' ⊢
        refine ⟨hmem'.1.image _, ?_⟩
        intro U hU V hV
        rcases Finset.mem_image.mp hU with ⟨S₁, hS₁, rfl⟩
        rcases Finset.mem_image.mp hV with ⟨S₂, hS₂, rfl⟩
        exact hmem'.2 S₁ hS₁ S₂ hS₂
    obtain ⟨π, hπ_mem, hπ_uniq⟩ := existsUnique_perm_of_isAugFace hGlift
    have hnot_top_G : topSimplexVertex (by omega : 1 ≤ n) ∉ Glift := by
      rw [Finset.mem_image]
      rintro ⟨S, _, hS_top⟩
      exact (Finset.ssubset_iff_subset_ne.mp
        (PreAbstractSimplicialComplex.mem_simplexBoundary.mp S.2).2).2
        (congrArg (fun x : TauCeti.SetLike.Face (simplexComplex n) ↦ x.1) hS_top)
    have hmem_bnd : boundaryPermAnchor π ⊆ G ∧ G ⊆ boundaryPermFacet π := by
      refine ⟨?_, ?_⟩
      · rw [← Finset.image_subset_image_iff hlift_inj, boundaryPermAnchor_image_eq]
        exact hπ_mem.1
      · rw [← Finset.image_subset_image_iff hlift_inj, boundaryPermFacet_image_eq_erase_top hn π]
        intro U hU
        exact Finset.mem_erase.mpr ⟨fun htop ↦ hnot_top_G (htop ▸ hU), hπ_mem.2 hU⟩
    have hex : ∃ σ : Equiv.Perm (Fin n), boundaryPermFacet σ = boundaryPermFacet π := ⟨π, rfl⟩
    have hanc_eq : (if h : ∃ σ : Equiv.Perm (Fin n), boundaryPermFacet σ = boundaryPermFacet π
        then boundaryPermAnchor (Classical.choose h) else ∅) = boundaryPermAnchor π := by
      rw [dite_eq_left hex, boundaryPermFacet_injective hn (Classical.choose_spec hex)]
    refine ⟨boundaryPermFacet π,
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ π),
        by rw [hanc_eq]; exact hmem_bnd.1, hmem_bnd.2⟩,
      ?_⟩
    intro F ⟨hF, haF, hGF⟩
    rcases Finset.mem_image.mp hF with ⟨π', _, rfl⟩
    have hex' : ∃ σ : Equiv.Perm (Fin n), boundaryPermFacet σ = boundaryPermFacet π' := ⟨π', rfl⟩
    rw [dite_eq_left hex', boundaryPermFacet_injective hn (Classical.choose_spec hex')] at haF
    have hπ'_lift : simplexPermAnchor π' ⊆ Glift ∧ Glift ⊆ simplexPermFacet π' := by
      refine ⟨?_, ?_⟩
      · rw [← boundaryPermAnchor_image_eq]
        exact Finset.image_subset_image haF
      · have h1 := Finset.image_subset_image (f := boundaryVertexToSimplexVertex) hGF
        rw [boundaryPermFacet_image_eq_erase_top hn π'] at h1
        exact h1.trans (Finset.erase_subset _ _)
    rw [hπ_uniq π' hπ'_lift]

/-- **Section 2.4 (`Δ'_n`, line 919)**: for `2 ≤ n` and any `k : ℕ`, the number of facets `F'` of
`Δ'_n` whose anchor set `\widetilde{F}'` in `barycentricSimplexBoundaryPartition hn` has
cardinality `k` equals `\langle n / k \rangle`. -/
theorem card_anchor_barycentricSimplexBoundaryPartition {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    #{F ∈ (barycentricSimplexBoundaryPartition hn).facets |
        ((barycentricSimplexBoundaryPartition hn).anchor F).card = k} =
      eulerianNumber n k := by
  rw [eulerianNumber_def]
  refine (Finset.card_bij
    (s := Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ des π = k)
    (t := (barycentricSimplexBoundaryPartition hn).facets.filter fun F ↦
      ((barycentricSimplexBoundaryPartition hn).anchor F).card = k)
    (fun π _ ↦ boundaryPermFacet π) ?_ ?_ ?_).symm
  · intro π hπ
    have hdes : des π = k := (Finset.mem_filter.mp hπ).2
    have hex : ∃ σ : Equiv.Perm (Fin n), boundaryPermFacet σ = boundaryPermFacet π := ⟨π, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ π), ?_⟩
    dsimp only [barycentricSimplexBoundaryPartition]
    rw [dite_eq_left hex, boundaryPermFacet_injective hn (Classical.choose_spec hex),
      card_boundaryPermAnchor, hdes]
  · intro π₁ _ π₂ _ h
    exact boundaryPermFacet_injective hn h
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hF_mem, hcard⟩
    rcases Finset.mem_image.mp hF_mem with ⟨π, _, rfl⟩
    have hex : ∃ σ : Equiv.Perm (Fin n), boundaryPermFacet σ = boundaryPermFacet π := ⟨π, rfl⟩
    dsimp only [barycentricSimplexBoundaryPartition] at hcard
    rw [dite_eq_left hex, boundaryPermFacet_injective hn (Classical.choose_spec hex),
      card_boundaryPermAnchor] at hcard
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hcard⟩, rfl⟩

/-- **Topological D.I.E. proof of Equation `\eqref{eq2}` via `Δ'_n`** (Section 2.4, line 919):
for `1 ≤ n` and `k : ℕ`,
$$\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle =
  \sum_{i = 1}^{k + 1} (-1)^{k + 1 - i} \binom{n - i}{k + 1 - i}
    \genfrac{\{}{\}}{0pt}{}{n}{i} i!,$$
obtained from `hNumber_eq_card_anchor` on `Δ'_n = barycentricSimplexBoundary n` and
`augFaceCount_barycentricSimplexBoundary` (`f_{i-1}(Δ'_n) = \st{n}{i} i!`). -/
theorem eulerianNumber_eq_stirling_sum_via_complex {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (eulerianNumber n k : ℤ) =
      ∑ i ∈ Finset.Icc 1 (k + 1),
        (-1 : ℤ) ^ (k + 1 - i) * ((n - i).choose (k + 1 - i) : ℤ) *
          ((Nat.stirlingSecond n i * i.factorial : ℕ) : ℤ) := by
  by_cases hn2 : 2 ≤ n
  · by_cases hk : k ≤ n - 1
    · let lo := faceLiftLinearOrder (simplexBoundaryComplex n)
      have hdie :=
        @hNumber_eq_card_anchor _ _ lo
          (barycentricSimplexBoundary n).toPreAbstractSimplicialComplex (n - 1)
          (complexPartitionChangeDecidableEq (barycentricSimplexBoundaryPartition hn2)) k hk
      rw [complexPartitionChangeDecidableEq_facets, complexPartitionChangeDecidableEq_anchor,
        card_anchor_barycentricSimplexBoundaryPartition hn2 k,
        PreAbstractSimplicialComplex.hNumber_eq_sum hk] at hdie
      rw [← hdie]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h
        omega
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjn : j < n := by omega
        have hsub_n : n - 1 - j = n - (j + 1) := by omega
        have hsub_k : k + 1 - (j + 1) = k - j := by omega
        rw [augFaceCount_barycentricSimplexBoundary (by omega) hjn, hsub_n, hsub_k]
    · exact eulerianNumber_eq_stirling_sum hn k
  · have hn1 : n = 1 := by omega
    subst hn1
    exact eulerianNumber_eq_stirling_sum le_rfl k

end BarycentricBoundaryPartition

end Papers.arxiv_2511_19076
