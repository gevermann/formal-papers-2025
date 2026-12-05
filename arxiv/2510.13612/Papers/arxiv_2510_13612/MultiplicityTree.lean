module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. Farrán, J. C. Rosales, R.
   Tapia-Ramos, A. Vigneron-Tenorio, "On some affine semigroups characterized by a finite-state
   automata", arXiv:2510.13612 (v1), https://arxiv.org/abs/2510.13612. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13612.GenusTree
public import Papers.arxiv_2510_13612.MultiplicityFiniteness

/-!
# The Multiplicity Tree and Enumeration Algorithm for $\mathcal{S}(P)_m$

This module formalizes the second part of Section 5 (`\label{Sec5}`,
`Csemig_and_automata_arXiv.tex` lines 651–693) of J. I. Farrán, J. C. Rosales, R. Tapia-Ramos,
and A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state automata*
(`arXiv:2510.13612v1`), under standard Lean axioms.

Given $m \in \mathcal{C} \setminus \{0\}$, we define the directed graph
$G(\mathcal{S}(P)_m)$ (`multiplicityTreeDigraph`), prove Theorem 17
establishing that $G(\mathcal{S}(P)_m)$ is a strict rooted in-tree with root
$S_m = \{x \in \mathcal{C} \mid m \preceq x\} \cup \{0\}$ and characterizing its children set,
and formalize the adapted fixed-genus algorithm (`computePSemigroupsByMultiplicityStep`,
`computePSemigroupsByMultiplicityUpToGenus`, and `computePSemigroupsByMultiplicityFinite`) with
exactness theorems.

## Main declarations

- `Papers.arxiv_2510_13612.isCPSemigroupWithMultiplicity_insertFrobenius`,
  `Papers.arxiv_2510_13612.multiplicityParent`: closure of $\mathcal{S}(P)_m$ under
  adjoining $\mathrm{Fb}(S)$ for $S \neq S_m$.
- `Papers.arxiv_2510_13612.multiplicityTreeDigraph`,
  `Papers.arxiv_2510_13612.multiplicityTreeDigraph_isStrictRootedInTree`,
  `Papers.arxiv_2510_13612.multiplicityTreeDigraph_reverse_isRootedTree`,
  `Papers.arxiv_2510_13612.multiplicityTreeDigraph_isTree`,
  `Papers.arxiv_2510_13612.childrenSet_multiplicityTreeDigraph`: Theorem 17.
- `Papers.arxiv_2510_13612.multiplicityStep`,
  `Papers.arxiv_2510_13612.computePSemigroupsByMultiplicityStep`,
  `Papers.arxiv_2510_13612.computePSemigroupsByMultiplicityUpToGenus`,
  `Papers.arxiv_2510_13612.mem_computePSemigroupsByMultiplicityUpToGenus_iff`,
  `Papers.arxiv_2510_13612.finite_level_stabilizes_and_exact`: exactness of the adapted
  multiplicity enumeration procedures (`Csemig_and_automata_arXiv.tex`, lines 666 and 689–693).

## Source correspondence

- Section 5, Theorem 17 (`\label{thr:treemultiplicity}`, lines 651–664):
  `multiplicityTreeDigraph`, `multiplicityTreeDigraph_isStrictRootedInTree`,
  `multiplicityTreeDigraph_isRootedInTree`, `multiplicityTreeDigraph_reverse_isRootedTree`,
  `multiplicityTreeDigraph_isTree`, `childrenSet_multiplicityTreeDigraph`.
- Section 5, recursive finite enumeration & adapted genus algorithm (lines 666 and 689–693):
  `multiplicityStep`, `computePSemigroupsByMultiplicityStep`,
  `mem_computePSemigroupsByMultiplicityStep_iff`, `computePSemigroupsByMultiplicityUpToGenus`,
  `mem_computePSemigroupsByMultiplicityUpToGenus_iff`,
  `finite_level_stabilizes_and_exact`.

## Formalization Notes

- Section 5, lines 689–693 adapt Algorithm 1, inheriting the
  repaired filter `genusChildFilter` (`a - p ∈ T \ {0}`, rather than line 461's literal
  `a - p ∈ S`). Moreover, since root `S_m` has genus `genus C S_m`, executing `k` expansion steps
  yields `genus C S = genus C S_m + k`, so `computePSemigroupsByMultiplicityUpToGenus` takes the
  union over steps `k ≤ g - genus C S_m`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section GenusBoundsAndParent

theorem genus_multiplicityRoot_le_of_mem {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (hS : IsCPSemigroupWithMultiplicity C P ord m S) :
    genus C (multiplicityRoot C ord m) ≤ genus C S := by
  have hle : S ≤ multiplicityRoot C ord m :=
    le_multiplicityRoot_of_multiplicity_eq hS.isCSemigroup hS.multiplicity_eq
  have hsub : gaps C (multiplicityRoot C ord m) ⊆ gaps C S := fun x hx ↦
    mem_gaps_iff.mpr ⟨(mem_gaps_iff.mp hx).1, fun hxS ↦ (mem_gaps_iff.mp hx).2 (hle hxS)⟩
  rw [genus_def, genus_def]
  exact Set.ncard_le_ncard hsub hS.isCSemigroup.finite_gaps

theorem genus_multiplicityRoot_lt_of_ne {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (hS : IsCPSemigroupWithMultiplicity C P ord m S)
    (hne : S ≠ multiplicityRoot C ord m) :
    genus C (multiplicityRoot C ord m) < genus C S := by
  have hle : S ≤ multiplicityRoot C ord m :=
    le_multiplicityRoot_of_multiplicity_eq hS.isCSemigroup hS.multiplicity_eq
  have hex : ∃ g ∈ multiplicityRoot C ord m, g ∉ S := by
    by_contra hno
    push Not at hno
    exact hne (le_antisymm hle hno)
  obtain ⟨g, hg_root, hg_notS⟩ := hex
  have hgC : g ∈ C := by
    rcases (mem_multiplicityRoot_iff (m := ord)).mp hg_root with rfl | ⟨hgC, _⟩
    · exact (hg_notS (zero_mem S)).elim
    · exact hgC
  have hsub : insert g (gaps C (multiplicityRoot C ord m)) ⊆ gaps C S := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx_gap
    · exact mem_gaps_iff.mpr ⟨hgC, hg_notS⟩
    · exact mem_gaps_iff.mpr ⟨(mem_gaps_iff.mp hx_gap).1,
        fun hxS ↦ (mem_gaps_iff.mp hx_gap).2 (hle hxS)⟩
  have hnot_gap : g ∉ gaps C (multiplicityRoot C ord m) :=
    fun hg_gap ↦ (mem_gaps_iff.mp hg_gap).2 hg_root
  have hcard : genus C (multiplicityRoot C ord m) + 1 ≤ genus C S := by
    rw [genus_def, genus_def,
      ← Set.ncard_insert_of_notMem hnot_gap (hS.isCSemigroup.finite_gaps.subset (fun x hx ↦
        hsub (Set.mem_insert_of_mem g hx)))]
    exact Set.ncard_le_ncard hsub hS.isCSemigroup.finite_gaps
  omega

/-- Adjoining $\mathrm{Fb}(S)$ to $S \in \mathcal{S}(P)_m \setminus \{S_m\}$ preserves membership in
$\mathcal{S}(P)_m$ (`Csemig_and_automata_arXiv.tex`, Section 5, line 651). -/
theorem isCPSemigroupWithMultiplicity_insertFrobenius {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)}
    {m : Fin d →₀ ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)}
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (hm0 : m ≠ 0)
    (hS : IsCPSemigroupWithMultiplicity C P ord m S) (hne : S ≠ multiplicityRoot C ord m) :
    IsCPSemigroupWithMultiplicity C P ord m
      (insertFrobenius C ord S hS.isCSemigroup (ne_cone_of_ne_multiplicityRoot hS hne)) := by
  have hneC : S ≠ C := ne_cone_of_ne_multiplicityRoot hS hne
  have hne_bot : S ≠ ⊥ := ne_bot_of_multiplicity_eq hm0 hS.multiplicity_eq
  have hlt : m ≺[ord] frobeniusElem C ord S :=
    multiplicity_lt_frobeniusElem_of_ne_multiplicityRoot hm0 hS hne
  rw [isCPSemigroupWithMultiplicity_iff]
  refine ⟨isCPSemigroup_insertFrobenius hS.isCPSemigroup hneC hPC, ?_⟩
  rw [insertFrobenius_def,
    multiplicity_insertSpecialGap_of_gt ord hne_bot
      (frobeniusElem_mem_specialGaps hS.isCSemigroup hneC) (hS.multiplicity_eq.symm ▸ hlt),
    hS.multiplicity_eq]

/-- Parent map on `CPSemigroupWithMultiplicity C P ord m`, fixing $S_m$ and sending $S \neq S_m$
to $S \cup \{\mathrm{Fb}(S)\}$. -/
def multiplicityParent {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (hm0 : m ≠ 0) (S : CPSemigroupWithMultiplicity C P ord m) :
    CPSemigroupWithMultiplicity C P ord m := by
  classical
  exact if h : S.1 = multiplicityRoot C ord m then S
  else ⟨insertFrobenius C ord S.1 S.2.isCSemigroup (ne_cone_of_ne_multiplicityRoot S.2 h),
    isCPSemigroupWithMultiplicity_insertFrobenius hPC hm0 S.2 h⟩

theorem multiplicityParent_eq_self_of_eq_root {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (hm0 : m ≠ 0)
    {S : CPSemigroupWithMultiplicity C P ord m} (h : S.1 = multiplicityRoot C ord m) :
    multiplicityParent C P ord m hPC hm0 S = S := by
  classical
  change (if _ : S.1 = multiplicityRoot C ord m then S else _) = S
  split_ifs
  rfl

theorem multiplicityParent_val_of_ne_root {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (hm0 : m ≠ 0)
    {S : CPSemigroupWithMultiplicity C P ord m} (h : S.1 ≠ multiplicityRoot C ord m) :
    (multiplicityParent C P ord m hPC hm0 S).1 =
      insertFrobenius C ord S.1 S.2.isCSemigroup (ne_cone_of_ne_multiplicityRoot S.2 h) := by
  classical
  change (if _ : S.1 = multiplicityRoot C ord m then S else _).1 = _
  split_ifs with heq
  · exact (h heq).elim
  · rfl

@[simp]
theorem multiplicityParent_root {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) (hfis : HasFiniteInitialSegments C ord)
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (hmC : m ∈ C) (hm0 : m ≠ 0) :
    multiplicityParent C P ord m hPC hm0
        (multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0) =
      multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0 :=
  multiplicityParent_eq_self_of_eq_root C P ord m hPC hm0 (by simp)

end GenusBoundsAndParent

section MultiplicityTreeDigraph

/-- The directed graph $G(\mathcal{S}(P)_m)$ on `CPSemigroupWithMultiplicity C P ord m`, with
an arc from $S$ to $T$ when $S \neq S_m$ and $T = S \cup \{\mathrm{Fb}(S)\}$
(`Csemig_and_automata_arXiv.tex`, Section 5, line 651). -/
def multiplicityTreeDigraph {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) :
    Digraph (CPSemigroupWithMultiplicity C P ord m) where
  Adj S T :=
    S.1 ≠ multiplicityRoot C ord m ∧
      (T.1 : Set (Fin d →₀ ℕ)) = insert (frobeniusElem C ord S.1) (S.1 : Set (Fin d →₀ ℕ))

lemma multiplicityTreeDigraph_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) :
    multiplicityTreeDigraph C P ord m =
      ⟨fun S T ↦ S.1 ≠ multiplicityRoot C ord m ∧
        (T.1 : Set (Fin d →₀ ℕ)) =
          insert (frobeniusElem C ord S.1) (S.1 : Set (Fin d →₀ ℕ))⟩ := by
  rfl

@[simp, grind =]
theorem multiplicityTreeDigraph_adj {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (S T : CPSemigroupWithMultiplicity C P ord m) :
    (multiplicityTreeDigraph C P ord m).Adj S T ↔
      S.1 ≠ multiplicityRoot C ord m ∧
        (T.1 : Set (Fin d →₀ ℕ)) =
          insert (frobeniusElem C ord S.1) (S.1 : Set (Fin d →₀ ℕ)) := by
  rfl

theorem multiplicityTreeDigraph_adj_iff_insertFrobenius {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)}
    {m : Fin d →₀ ℕ} {S T : CPSemigroupWithMultiplicity C P ord m} :
    (multiplicityTreeDigraph C P ord m).Adj S T ↔
      ∃ hne : S.1 ≠ multiplicityRoot C ord m,
        T.1 = insertFrobenius C ord S.1 S.2.isCSemigroup
          (ne_cone_of_ne_multiplicityRoot S.2 hne) := by
  rw [multiplicityTreeDigraph_adj]
  constructor
  · rintro ⟨hne, hset⟩
    refine ⟨hne, SetLike.coe_injective ?_⟩
    rw [coe_insertFrobenius]
    exact hset
  · rintro ⟨hne, hT⟩
    refine ⟨hne, ?_⟩
    rw [hT, coe_insertFrobenius]

theorem multiplicityTreeDigraph_adj_iff_multiplicityParent {d : ℕ}
    (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d))
    (m : Fin d →₀ ℕ) (hfis : HasFiniteInitialSegments C ord)
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (hmC : m ∈ C) (hm0 : m ≠ 0)
    (S T : CPSemigroupWithMultiplicity C P ord m) :
    (multiplicityTreeDigraph C P ord m).Adj S T ↔
      S ≠ multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0 ∧
        T = multiplicityParent C P ord m hPC hm0 S := by
  rw [multiplicityTreeDigraph_adj_iff_insertFrobenius]
  constructor
  · rintro ⟨hne, hT⟩
    refine ⟨fun heq ↦ hne ?_, Subtype.ext ?_⟩
    · rw [← coe_multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0]
      exact congrArg Subtype.val heq
    · rw [hT, multiplicityParent_val_of_ne_root C P ord m hPC hm0 hne]
  · rintro ⟨hne_root, rfl⟩
    have hne : S.1 ≠ multiplicityRoot C ord m := fun heq ↦ hne_root (Subtype.ext (by
      simpa using heq))
    exact ⟨hne, multiplicityParent_val_of_ne_root C P ord m hPC hm0 hne⟩

/-- **Theorem 17 (part 1a)** (`\label{thr:treemultiplicity}`, `Csemig_and_automata_arXiv.tex`
lines 655–664): $G(\mathcal{S}(P)_m)$ is a strict rooted in-tree at $S_m$. -/
theorem multiplicityTreeDigraph_isStrictRootedInTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C ord) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (hmC : m ∈ C) (hm0 : m ≠ 0) :
    (multiplicityTreeDigraph C P ord m).IsStrictRootedInTree
      (multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0) := by
  refine Digraph.isStrictRootedInTree_of_parentMap (multiplicityTreeDigraph C P ord m)
    (multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0)
    (multiplicityParent C P ord m hPC hm0)
    (fun S ↦ genus C S.1 - genus C (multiplicityRoot C ord m)) ?_ ?_
  · intro S T
    rw [multiplicityTreeDigraph_adj_iff_multiplicityParent C P ord m hfis hPC hmC hm0, eq_comm]
  · intro S hne
    have hne_root : S.1 ≠ multiplicityRoot C ord m := fun heq ↦ hne (Subtype.ext (by
      simpa using heq))
    rw [multiplicityParent_val_of_ne_root C P ord m hPC hm0 hne_root]
    have hadd := genus_insertFrobenius (m := ord) S.2.isCSemigroup
      (ne_cone_of_ne_multiplicityRoot S.2 hne_root)
    have hlt := genus_multiplicityRoot_lt_of_ne S.2 hne_root
    change genus C (insertFrobenius C ord S.1 S.2.isCSemigroup
      (ne_cone_of_ne_multiplicityRoot S.2 hne_root)) + 1 = genus C S.1 at hadd
    omega

/-- **Theorem 17 (part 1b)**: $G(\mathcal{S}(P)_m)$ is a rooted
in-tree at $S_m$. -/
theorem multiplicityTreeDigraph_isRootedInTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C ord) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (hmC : m ∈ C) (hm0 : m ≠ 0) :
    (multiplicityTreeDigraph C P ord m).IsRootedInTree
      (multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0) :=
  (multiplicityTreeDigraph_isStrictRootedInTree C P ord m hfis hPC hmC hm0).isRootedInTree

/-- **Theorem 17 (part 1c)**: reversing the arcs of
$G(\mathcal{S}(P)_m)$ gives a rooted tree (`Digraph.IsRootedTree`). -/
theorem multiplicityTreeDigraph_reverse_isRootedTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C ord) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (hmC : m ∈ C) (hm0 : m ≠ 0) :
    (multiplicityTreeDigraph C P ord m).reverse.IsRootedTree :=
  (multiplicityTreeDigraph_isStrictRootedInTree C P ord m hfis hPC hmC hm0).isRootedTree_reverse

/-- **Theorem 17 (part 1d)**: the underlying undirected simple
graph of $G(\mathcal{S}(P)_m)$ is a tree (`SimpleGraph.IsTree`). -/
theorem multiplicityTreeDigraph_isTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C ord) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (hmC : m ∈ C) (hm0 : m ≠ 0) :
    (multiplicityTreeDigraph C P ord m).toSimpleGraphInclusive.IsTree :=
  (multiplicityTreeDigraph_isStrictRootedInTree
    C P ord m hfis hPC hmC hm0).isTree_toSimpleGraphInclusive

theorem inTreeDepth_multiplicityTreeDigraph {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C ord) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (hmC : m ∈ C) (hm0 : m ≠ 0) (S : CPSemigroupWithMultiplicity C P ord m) :
    (multiplicityTreeDigraph C P ord m).inTreeDepth
        (multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0) S =
      genus C S.1 - genus C (multiplicityRoot C ord m) := by
  let r := multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0
  let rank : CPSemigroupWithMultiplicity C P ord m → ℕ :=
    fun T ↦ genus C T.1 - genus C (multiplicityRoot C ord m)
  have hadj : ∀ u v, (multiplicityTreeDigraph C P ord m).Adj u v ↔
      u ≠ r ∧ multiplicityParent C P ord m hPC hm0 u = v := by
    intro u v
    rw [multiplicityTreeDigraph_adj_iff_multiplicityParent C P ord m hfis hPC hmC hm0, eq_comm]
  have hrank : ∀ u, u ≠ r → rank (multiplicityParent C P ord m hPC hm0 u) < rank u := by
    intro u hu
    have hu_ne : u.1 ≠ multiplicityRoot C ord m := fun heq ↦ hu (Subtype.ext (by
      simpa [r] using heq))
    dsimp only [rank]
    rw [multiplicityParent_val_of_ne_root C P ord m hPC hm0 hu_ne]
    have hadd := genus_insertFrobenius (m := ord) u.2.isCSemigroup
      (ne_cone_of_ne_multiplicityRoot u.2 hu_ne)
    have hlt := genus_multiplicityRoot_lt_of_ne u.2 hu_ne
    change genus C (insertFrobenius C ord u.1 u.2.isCSemigroup
      (ne_cone_of_ne_multiplicityRoot u.2 hu_ne)) + 1 = genus C u.1 at hadd
    omega
  suffices ∀ n : ℕ, ∀ T : CPSemigroupWithMultiplicity C P ord m,
      rank T = n → (multiplicityTreeDigraph C P ord m).inTreeDepth r T = n from
    this (rank S) S rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hn
    by_cases hTr : T = r
    · subst hTr
      have hr0 : rank r = 0 := by simp [rank, r]
      rw [← hn, hr0, Digraph.inTreeDepth_of_parentMap_root]
    · have hne_root : T.1 ≠ multiplicityRoot C ord m := fun heq ↦ hTr (Subtype.ext (by
        simpa [r] using heq))
      have hdepth := Digraph.inTreeDepth_of_parentMap_ne (multiplicityTreeDigraph C P ord m)
        r (multiplicityParent C P ord m hPC hm0) rank hadj hrank T hTr
      have hpar_rank : rank (multiplicityParent C P ord m hPC hm0 T) + 1 = rank T := by
        dsimp only [rank]
        rw [multiplicityParent_val_of_ne_root C P ord m hPC hm0 hne_root]
        have hadd := genus_insertFrobenius (m := ord) T.2.isCSemigroup
          (ne_cone_of_ne_multiplicityRoot T.2 hne_root)
        have hlt := genus_multiplicityRoot_lt_of_ne T.2 hne_root
        change genus C (insertFrobenius C ord T.1 T.2.isCSemigroup
          (ne_cone_of_ne_multiplicityRoot T.2 hne_root)) + 1 = genus C T.1 at hadd
        omega
      have hih := ih (rank (multiplicityParent C P ord m hPC hm0 T)) (by omega)
        (multiplicityParent C P ord m hPC hm0 T) rfl
      rw [hdepth, hih]
      omega

theorem inTreeLevel_multiplicityTreeDigraph {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C ord) (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty)
    (hmC : m ∈ C) (hm0 : m ≠ 0) (k : ℕ) :
    (multiplicityTreeDigraph C P ord m).inTreeLevel
        (multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0) k =
      {S : CPSemigroupWithMultiplicity C P ord m |
        genus C S.1 = genus C (multiplicityRoot C ord m) + k} := by
  ext S
  rw [Digraph.mem_inTreeLevel_iff,
    inTreeDepth_multiplicityTreeDigraph C P ord m hfis hPC hmC hm0 S]
  simp only [Set.mem_ofPred_eq]
  have hle := genus_multiplicityRoot_le_of_mem S.2
  omega

/-- Membership characterization for children of $T$ in $G(\mathcal{S}(P)_m)$
(`Csemig_and_automata_arXiv.tex`, Theorem 17, lines 656–659). -/
theorem mem_childrenSet_multiplicityTreeDigraph_iff {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)}
    {m : Fin d →₀ ℕ} (hm0 : m ≠ 0) {S T : CPSemigroupWithMultiplicity C P ord m} :
    S ∈ (multiplicityTreeDigraph C P ord m).childrenSet T ↔
      ∃ (a : Fin d →₀ ℕ) (ha : a ∈ msg T.1), a ≠ m ∧
        ord.toWithBotSyn (frobeniusWithBot C ord T.1) < (ord.toSyn a : WithBot ord.syn) ∧
        S.1 = eraseGenerator T.1 a ha := by
  rw [Digraph.mem_childrenSet_iff, multiplicityTreeDigraph_adj_iff_insertFrobenius]
  constructor
  · rintro ⟨hne, hT⟩
    let a : Fin d →₀ ℕ := frobeniusElem C ord S.1
    have hneC : S.1 ≠ C := ne_cone_of_ne_multiplicityRoot S.2 hne
    have ha : a ∈ msg T.1 := by
      rw [hT]
      exact frobeniusElem_mem_msg_insertFrobenius S.2.isCSemigroup hneC
    have hne_m : a ≠ m := by
      intro heq
      have hlt := multiplicity_lt_frobeniusElem_of_ne_multiplicityRoot hm0 S.2 hne
      dsimp only [a] at heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    have hgt : ord.toWithBotSyn (frobeniusWithBot C ord T.1) <
        (ord.toSyn a : WithBot ord.syn) := by
      have hlt := frobeniusWithBot_insertFrobenius_lt (m := ord) S.2.isCSemigroup hneC
      rw [← hT, frobeniusWithBot_eq_coe (m := ord) S.2.isCSemigroup hneC,
        MonomialOrder.toWithBotSyn_apply_coe] at hlt
      exact hlt
    refine ⟨a, ha, hne_m, hgt, SetLike.coe_injective ?_⟩
    have ha_not : a ∉ (S.1 : Set (Fin d →₀ ℕ)) :=
      (mem_gaps_iff.mp (frobeniusElem_mem_gaps (m := ord) S.2.isCSemigroup hneC)).2
    rw [coe_eraseGenerator, hT, coe_insertFrobenius]
    exact (Set.insert_sdiff_self_of_notMem ha_not).symm
  · rintro ⟨a, ha, _, hgt, hS⟩
    have haT : a ∈ T.1 := (mem_msg_iff.mp ha).1
    have ha_root : a ∈ multiplicityRoot C ord m := le_multiplicityRoot_of_mem T haT
    have ha_notS : a ∉ S.1 := by
      rw [hS, mem_eraseGenerator_iff]
      exact fun h ↦ h.2 rfl
    have hne : S.1 ≠ multiplicityRoot C ord m := fun heq ↦ ha_notS (heq ▸ ha_root)
    have hfb : frobeniusElem C ord S.1 = a := by
      rw [hS]
      exact frobeniusElem_eraseGenerator_of_gt T.2.isCSemigroup ha hgt
    refine ⟨hne, SetLike.coe_injective ?_⟩
    rw [coe_insertFrobenius, hfb, hS, coe_eraseGenerator]
    exact (Set.insert_sdiff_self_of_mem haT).symm

/-- **Theorem 17 (part 2)** (`\label{thr:treemultiplicity}`, `Csemig_and_automata_arXiv.tex`
lines 656–659): the set of children of any $T \in \mathcal{S}(P)_m$ in $G(\mathcal{S}(P)_m)$ is
$\{T \setminus \{a\} \in \mathcal{S}(P)_m \mid a \in \mathrm{msg}(T) \setminus \{m\},\;
a \succ \mathrm{Fb}(T)\}$. -/
theorem childrenSet_multiplicityTreeDigraph {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hm0 : m ≠ 0) (T : CPSemigroupWithMultiplicity C P ord m) :
    Subtype.val '' (multiplicityTreeDigraph C P ord m).childrenSet T =
      {S : AddSubmonoid (Fin d →₀ ℕ) | IsCPSemigroupWithMultiplicity C P ord m S ∧
        ∃ (a : Fin d →₀ ℕ) (ha : a ∈ msg T.1), a ≠ m ∧
          ord.toWithBotSyn (frobeniusWithBot C ord T.1) < (ord.toSyn a : WithBot ord.syn) ∧
          S = eraseGenerator T.1 a ha} := by
  ext S
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨S', hS', hchild, rfl⟩
    exact ⟨hS', (mem_childrenSet_multiplicityTreeDigraph_iff hm0
      (S := ⟨S', hS'⟩)).mp hchild⟩
  · rintro ⟨hS, a, ha, hne, hgt, hEq⟩
    exact ⟨_, hEq ▸ hS, (mem_childrenSet_multiplicityTreeDigraph_iff hm0
      (S := ⟨eraseGenerator T.1 a ha, hEq ▸ hS⟩)).mpr ⟨a, ha, hne, hgt, rfl⟩, hEq.symm⟩

end MultiplicityTreeDigraph

section AdaptedMultiplicityAlgorithm

/-- One expansion step of the adapted multiplicity algorithm
(`Csemig_and_automata_arXiv.tex`, lines 689–693): expand every `T ∈ X` by all `T \ {a}` with
`a ∈ msg T \ {m}`, `Fb(T) < a`, and `genusChildFilter P T a`. -/
def multiplicityStep {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (X : Set (AddSubmonoid (Fin d →₀ ℕ))) : Set (AddSubmonoid (Fin d →₀ ℕ)) :=
  {S : AddSubmonoid (Fin d →₀ ℕ) | ∃ T ∈ X, ∃ (a : Fin d →₀ ℕ) (ha : a ∈ msg T),
    a ≠ m ∧ ord.toWithBotSyn (frobeniusWithBot C ord T) < (ord.toSyn a : WithBot ord.syn) ∧
      genusChildFilter P T a ∧ S = eraseGenerator T a ha}

lemma multiplicityStep_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (X : Set (AddSubmonoid (Fin d →₀ ℕ))) :
    multiplicityStep C P ord m X =
      {S : AddSubmonoid (Fin d →₀ ℕ) | ∃ T ∈ X, ∃ (a : Fin d →₀ ℕ) (ha : a ∈ msg T),
        a ≠ m ∧ ord.toWithBotSyn (frobeniusWithBot C ord T) < (ord.toSyn a : WithBot ord.syn) ∧
          genusChildFilter P T a ∧ S = eraseGenerator T a ha} := by
  rfl

@[simp, grind =]
theorem mem_multiplicityStep_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    {X : Set (AddSubmonoid (Fin d →₀ ℕ))} {S : AddSubmonoid (Fin d →₀ ℕ)} :
    S ∈ multiplicityStep C P ord m X ↔
      ∃ T ∈ X, ∃ (a : Fin d →₀ ℕ) (ha : a ∈ msg T),
        a ≠ m ∧ ord.toWithBotSyn (frobeniusWithBot C ord T) < (ord.toSyn a : WithBot ord.syn) ∧
          genusChildFilter P T a ∧ S = eraseGenerator T a ha := by
  rfl

/-- Level `k` of the adapted multiplicity enumeration (`Csemig_and_automata_arXiv.tex`, lines
666 and 689–693), starting from `{multiplicityRoot C ord m}` at step `0`. -/
def computePSemigroupsByMultiplicityStep {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) :
    ℕ → Set (AddSubmonoid (Fin d →₀ ℕ))
  | 0 => {multiplicityRoot C ord m}
  | k + 1 => multiplicityStep C P ord m (computePSemigroupsByMultiplicityStep C P ord m k)

@[simp]
theorem computePSemigroupsByMultiplicityStep_zero {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) :
    computePSemigroupsByMultiplicityStep C P ord m 0 = {multiplicityRoot C ord m} := by
  rfl

theorem computePSemigroupsByMultiplicityStep_succ {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) (k : ℕ) :
    computePSemigroupsByMultiplicityStep C P ord m (k + 1) =
      multiplicityStep C P ord m (computePSemigroupsByMultiplicityStep C P ord m k) := by
  rfl

/-- **Step-exactness of the adapted multiplicity algorithm**: step `k` computes precisely
`{S ∈ S(P)_m | genus C S = genus C (multiplicityRoot C ord m) + k}`. -/
theorem mem_computePSemigroupsByMultiplicityStep_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    (hfis : HasFiniteInitialSegments C ord) (h0 : (0 : Fin d →₀ ℕ) ∉ P)
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (hmC : m ∈ C) (hm0 : m ≠ 0)
    {k : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} :
    S ∈ computePSemigroupsByMultiplicityStep C P ord m k ↔
      IsCPSemigroupWithMultiplicity C P ord m S ∧
        genus C S = genus C (multiplicityRoot C ord m) + k := by
  induction k generalizing S with
  | zero =>
    rw [computePSemigroupsByMultiplicityStep_zero, Set.mem_singleton_iff, add_zero]
    constructor
    · intro hEq
      subst hEq
      exact ⟨isCPSemigroupWithMultiplicity_multiplicityRoot hfis hPC hmC hm0, rfl⟩
    · rintro ⟨hS, hg⟩
      by_contra hne
      have hlt := genus_multiplicityRoot_lt_of_ne hS hne
      omega
  | succ k ih =>
    rw [computePSemigroupsByMultiplicityStep_succ, mem_multiplicityStep_iff]
    constructor
    · rintro ⟨T, hTk, a, ha, hne, _, hflt, rfl⟩
      obtain ⟨hT, hTg⟩ := ih.mp hTk
      have hS_cp := (genusChildFilter_iff_isCPSemigroup hT.isCPSemigroup h0 ha).mp hflt
      have hS_m : multiplicity ord (eraseGenerator T a ha) = m := by
        rw [multiplicity_eraseGenerator_of_ne ord ha (hT.multiplicity_eq.symm ▸ hne),
          hT.multiplicity_eq]
      refine ⟨isCPSemigroupWithMultiplicity_iff.mpr ⟨hS_cp, hS_m⟩, ?_⟩
      rw [genus_eraseGenerator hT.isCSemigroup ha, hTg, add_assoc]
    · rintro ⟨hS, hg⟩
      have hne_root : S ≠ multiplicityRoot C ord m := by
        intro hEq
        rw [hEq] at hg
        omega
      have hneC : S ≠ C := ne_cone_of_ne_multiplicityRoot hS hne_root
      let T : AddSubmonoid (Fin d →₀ ℕ) := insertFrobenius C ord S hS.isCSemigroup hneC
      have hT : IsCPSemigroupWithMultiplicity C P ord m T :=
        isCPSemigroupWithMultiplicity_insertFrobenius hPC hm0 hS hne_root
      have hTg : genus C T = genus C (multiplicityRoot C ord m) + k := by
        have hadd := genus_insertFrobenius (m := ord) hS.isCSemigroup hneC
        change genus C T + 1 = genus C S at hadd
        omega
      have hTk : T ∈ computePSemigroupsByMultiplicityStep C P ord m k := ih.mpr ⟨hT, hTg⟩
      let a : Fin d →₀ ℕ := frobeniusElem C ord S
      have ha : a ∈ msg T := frobeniusElem_mem_msg_insertFrobenius hS.isCSemigroup hneC
      have hne_m : a ≠ m := by
        intro heq
        have hlt := multiplicity_lt_frobeniusElem_of_ne_multiplicityRoot hm0 hS hne_root
        dsimp only [a] at heq
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      have hgt : ord.toWithBotSyn (frobeniusWithBot C ord T) <
          (ord.toSyn a : WithBot ord.syn) := by
        have hlt := frobeniusWithBot_insertFrobenius_lt (m := ord) hS.isCSemigroup hneC
        rw [frobeniusWithBot_eq_coe (m := ord) hS.isCSemigroup hneC,
          MonomialOrder.toWithBotSyn_apply_coe] at hlt
        exact hlt
      have hS_eq : S = eraseGenerator T a ha := by
        apply SetLike.coe_injective
        have ha_not : a ∉ (S : Set (Fin d →₀ ℕ)) :=
          (mem_gaps_iff.mp (frobeniusElem_mem_gaps (m := ord) hS.isCSemigroup hneC)).2
        rw [coe_eraseGenerator, coe_insertFrobenius]
        exact (Set.insert_sdiff_self_of_notMem ha_not).symm
      have hflt : genusChildFilter P T a :=
        (genusChildFilter_iff_isCPSemigroup hT.isCPSemigroup h0 ha).mpr (hS_eq ▸ hS.isCPSemigroup)
      exact ⟨T, hTk, a, ha, hne_m, hgt, hflt, hS_eq⟩

theorem computePSemigroupsByMultiplicityStep_eq_image_inTreeLevel {d : ℕ}
    (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d))
    (m : Fin d →₀ ℕ) (hfis : HasFiniteInitialSegments C ord) (h0 : (0 : Fin d →₀ ℕ) ∉ P)
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (hmC : m ∈ C) (hm0 : m ≠ 0) (k : ℕ) :
    computePSemigroupsByMultiplicityStep C P ord m k =
      Subtype.val '' (multiplicityTreeDigraph C P ord m).inTreeLevel
        (multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0) k := by
  ext S
  rw [mem_computePSemigroupsByMultiplicityStep_iff hfis h0 hPC hmC hm0,
    inTreeLevel_multiplicityTreeDigraph C P ord m hfis hPC hmC hm0 k]
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨hS, hg⟩ ↦ ⟨S, hS, hg, rfl⟩, fun ⟨_, hS, hg, rfl⟩ ↦ ⟨hS, hg⟩⟩

/-- Output of the adapted fixed-genus multiplicity algorithm (`Csemig_and_automata_arXiv.tex`,
lines 689–693): computes all elements of $\mathcal{S}(P)_m$ with genus at most `g`. -/
def computePSemigroupsByMultiplicityUpToGenus {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) (g : ℕ) :
    Set (AddSubmonoid (Fin d →₀ ℕ)) :=
  ⋃ k ∈ Finset.range (g + 1 - genus C (multiplicityRoot C ord m)),
    computePSemigroupsByMultiplicityStep C P ord m k

lemma computePSemigroupsByMultiplicityUpToGenus_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) (g : ℕ) :
    computePSemigroupsByMultiplicityUpToGenus C P ord m g =
      ⋃ k ∈ Finset.range (g + 1 - genus C (multiplicityRoot C ord m)),
        computePSemigroupsByMultiplicityStep C P ord m k := by
  rfl

/-- **Exactness of the adapted fixed-genus multiplicity algorithm**
(`Csemig_and_automata_arXiv.tex`, lines 689–693): `computePSemigroupsByMultiplicityUpToGenus`
returns precisely $\{S \in \mathcal{S}(P)_m \mid \mathrm{g}(S) \le g\}$. -/
theorem mem_computePSemigroupsByMultiplicityUpToGenus_iff {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)}
    {m : Fin d →₀ ℕ} (hfis : HasFiniteInitialSegments C ord) (h0 : (0 : Fin d →₀ ℕ) ∉ P)
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (hmC : m ∈ C) (hm0 : m ≠ 0)
    {g : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} :
    S ∈ computePSemigroupsByMultiplicityUpToGenus C P ord m g ↔
      IsCPSemigroupWithMultiplicity C P ord m S ∧ genus C S ≤ g := by
  rw [computePSemigroupsByMultiplicityUpToGenus_def, Set.mem_iUnion₂]
  simp only [Finset.mem_range, mem_computePSemigroupsByMultiplicityStep_iff hfis h0 hPC hmC hm0]
  constructor
  · rintro ⟨k, hk, hS, hg⟩
    exact ⟨hS, by omega⟩
  · rintro ⟨hS, hg⟩
    have hle := genus_multiplicityRoot_le_of_mem hS
    refine ⟨genus C S - genus C (multiplicityRoot C ord m), by omega, hS, by omega⟩

/-- When $\mathcal{S}(P)_m$ is finite (`Csemig_and_automata_arXiv.tex`, line 666), the
multiplicity-tree BFS levels stabilize within finitely many steps, and their bounded union
computes the entire family $\mathcal{S}(P)_m$. -/
theorem finite_level_stabilizes_and_exact {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    (hfis : HasFiniteInitialSegments C ord) (h0 : (0 : Fin d →₀ ℕ) ∉ P)
    (hPC : (P ∩ (C : Set (Fin d →₀ ℕ))).Nonempty) (hmC : m ∈ C) (hm0 : m ≠ 0)
    (hfin : Finite (CPSemigroupWithMultiplicity C P ord m)) :
    ∃ K : ℕ,
      (∀ k ≥ K, computePSemigroupsByMultiplicityStep C P ord m k = ∅) ∧
      (⋃ k ∈ Finset.range K, computePSemigroupsByMultiplicityStep C P ord m k) =
        {S : AddSubmonoid (Fin d →₀ ℕ) | IsCPSemigroupWithMultiplicity C P ord m S} := by
  let SFin : Set (CPSemigroupWithMultiplicity C P ord m) := Set.univ
  have hSFin : SFin.Finite := Set.finite_univ
  let gmax : ℕ :=
    (hSFin.toFinset.image fun S : CPSemigroupWithMultiplicity C P ord m ↦ genus C S.1).max'
      (Finset.image_nonempty.mpr (hSFin.toFinset_nonempty.mpr
        ⟨multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0, Set.mem_univ _⟩))
  have hg_le : ∀ S : CPSemigroupWithMultiplicity C P ord m, genus C S.1 ≤ gmax := fun S ↦
    Finset.le_max'
      (hSFin.toFinset.image fun S : CPSemigroupWithMultiplicity C P ord m ↦ genus C S.1)
      (genus C S.1) (Finset.mem_image_of_mem _ (hSFin.mem_toFinset.mpr (Set.mem_univ S)))
  let K : ℕ := gmax + 1 - genus C (multiplicityRoot C ord m)
  refine ⟨K, ?_, ?_⟩
  · intro k hk
    ext S
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hSk
    obtain ⟨hS, hg⟩ :=
      (mem_computePSemigroupsByMultiplicityStep_iff hfis h0 hPC hmC hm0).mp hSk
    have hle : genus C S ≤ gmax := hg_le ⟨S, hS⟩
    dsimp only [K] at hk
    omega
  · ext S
    change S ∈ computePSemigroupsByMultiplicityUpToGenus C P ord m gmax ↔ _
    rw [mem_computePSemigroupsByMultiplicityUpToGenus_iff hfis h0 hPC hmC hm0]
    exact ⟨fun h ↦ h.1, fun hS ↦ ⟨hS, hg_le ⟨S, hS⟩⟩⟩

end AdaptedMultiplicityAlgorithm

end Papers.arxiv_2510_13612
