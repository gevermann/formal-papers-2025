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

public import PaperLib.Combinatorics.Digraph.InTree
public import Papers.arxiv_2510_13612.MonomialInvariants

/-!
# The Frobenius-Element Tree and Algorithm for Affine $P$-Semigroups

This module formalizes Section 4 of J. I. Farrán, J. C. Rosales, R. Tapia-Ramos,
and A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state automata*
(`arXiv:2510.13612v1`, `Csemig_and_automata_arXiv.tex` lines 506–568), under standard Lean axioms.

Given a cone $\mathcal{C} \le \mathbb{N}^d$, a set $P \subseteq \mathbb{N}^d$, a monomial order
$\preceq$, and a nonzero cone element $f \in \mathcal{C} \setminus \{0\}$, we study the finite
family $\mathcal{S}(P, f)$ of $\mathcal{C}$-semigroups that are $P$-semigroups with Frobenius
element $f$. Under the paper's standing assumptions (`HasFiniteInitialSegments C m`,
`(P ∩ C).Nonempty`, and `0 ∉ P`), $\mathcal{S}(P, f)$ forms a strict rooted in-tree rooted at
the ordinary semigroup $\Delta(f)$, and the breadth-first enumeration of Algorithm 2 stabilizes in
at most $\mathrm{g}(\Delta(f))$ steps and returns $\mathcal{S}(P, f)$ exactly.

## Main declarations

- `Papers.arxiv_2510_13612.IsCPSemigroupWithFrobenius`,
  `Papers.arxiv_2510_13612.CPSemigroupWithFrobenius`,
  `Papers.arxiv_2510_13612.ordinaryCPSemigroupRoot`,
  `Papers.arxiv_2510_13612.ordinarySemigroup_le_of_mem`,
  `Papers.arxiv_2510_13612.finite_cpSemigroupWithFrobenius`: the family $\mathcal{S}(P, f)$,
  root $\Delta(f)$, inclusion-minimality, and finiteness.
- `Papers.arxiv_2510_13612.isCPSemigroupWithFrobenius_eraseMultiplicity`: Lemma 13 showing
  $S \setminus \{\mathrm{m}(S)\} \in \mathcal{S}(P, f)$ for $S \neq \Delta(f)$.
- `Papers.arxiv_2510_13612.frobeniusTreeDigraph`,
  `Papers.arxiv_2510_13612.frobeniusTreeDigraph_isStrictRootedInTree`,
  `Papers.arxiv_2510_13612.frobeniusTreeDigraph_reverse_isRootedTree`,
  `Papers.arxiv_2510_13612.frobeniusTreeDigraph_isTree`,
  `Papers.arxiv_2510_13612.childrenSet_frobeniusTreeDigraph`: Theorem 14 establishing the rooted
  tree $G(\mathcal{S}(P, f))$ and its exact children set characterization.
- `Papers.arxiv_2510_13612.frobeniusChildren`, `Papers.arxiv_2510_13612.frobeniusLevel`,
  `Papers.arxiv_2510_13612.computePSemigroupsByFrobenius`,
  `Papers.arxiv_2510_13612.frobeniusLevel_eq_empty_of_gt`,
  `Papers.arxiv_2510_13612.mem_computePSemigroupsByFrobenius_iff`,
  `Papers.arxiv_2510_13612.frobeniusBFS`: Algorithm 2, stabilization, and exactness.

## Source correspondence

- Section 4 (`\label{Sec4}`, `Csemig_and_automata_arXiv.tex` lines 508–510):
  `IsCPSemigroupWithFrobenius`, `CPSemigroupWithFrobenius`, `ordinaryCPSemigroupRoot`,
  `ordinarySemigroup_le_of_mem`, `finite_cpSemigroupWithFrobenius`.
- Lemma 13 (`\label{lemma:Sremovem(S)}`, lines 512–518):
  `ne_bot_of_ne_ordinarySemigroup`, `isCPSemigroupWithFrobenius_eraseMultiplicity`.
- Theorem 14 (`\label{thr:treeA(P,f)}`, lines 523–536): `frobeniusTreeDigraph`,
  `frobeniusParent`, `frobeniusTreeDigraph_isStrictRootedInTree`,
  `frobeniusTreeDigraph_reverse_isRootedTree`, `frobeniusTreeDigraph_isTree`,
  `frobeniusTreeDigraph_inTreeDepth_eq`, `frobeniusParent_iterate_smallCount`,
  `childrenSet_frobeniusTreeDigraph`.
- Algorithm 2 (`\label{alg:A(P,f)}`, lines 541–561): `frobeniusChildren`, `frobeniusLevel`,
  `computePSemigroupsByFrobenius`, `frobeniusLevel_eq_empty_of_ge`,
  `frobeniusLevel_eq_empty_of_gt`, `mem_computePSemigroupsByFrobenius_iff`, `frobeniusBFS`.
  (The Apéry-set update bound of lines 563–567 is formalized in `PSemigroups.lean` as
  `cAperySet_insertSpecialGap_subset`.)

## Formalization Notes

None in this module. (The standing paper assumptions `(0 : Fin d →₀ ℕ) ∉ P` from the
Introduction, line 90, and Section 3, line 399, `(P ∩ C).Nonempty` from Section 3, line 401,
and `HasFiniteInitialSegments C m` from Section 2, line 182, are made explicit on the
corresponding theorems.)
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

private lemma mon_add_lt_add_right {d : ℕ} {m : MonomialOrder (Fin d)} {x s : Fin d →₀ ℕ}
    (hs0 : s ≠ 0) : x ≺[m] x + s := by
  have hs_pos : (0 : m.syn) < m.toSyn s := by
    rw [m.toSyn_lt_iff_ne_zero]
    exact fun h0 ↦ hs0 ((m.toSyn_eq_zero_iff s).mp h0)
  rw [map_add]
  exact lt_add_of_pos_right (m.toSyn x) hs_pos

private lemma mon_le_add_right {d : ℕ} {m : MonomialOrder (Fin d)} (x s : Fin d →₀ ℕ) :
    x ≼[m] x + s := by
  rw [map_add]
  exact le_add_of_nonneg_right (m.zero_le (m.toSyn s))

section FamilyAndRoot

/-- Predicate expressing membership $S \in \mathcal{S}(P, f)$: $S$ is a $\mathcal{C}$-semigroup
that is a $P$-semigroup with Frobenius element `frobeniusElem C m S = f`
(`Csemig_and_automata_arXiv.tex`, Section 4, line 508). -/
def IsCPSemigroupWithFrobenius {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (S : AddSubmonoid (Fin d →₀ ℕ)) : Prop :=
  IsCPSemigroup C P S ∧ frobeniusElem C m S = f

/-- Definitional unfolding of `IsCPSemigroupWithFrobenius`. -/
lemma isCPSemigroupWithFrobenius_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (S : AddSubmonoid (Fin d →₀ ℕ)) :
    IsCPSemigroupWithFrobenius C P m f S = (IsCPSemigroup C P S ∧ frobeniusElem C m S = f) := by
  rfl

/-- Characterization of `IsCPSemigroupWithFrobenius`. -/
@[simp, grind =]
theorem isCPSemigroupWithFrobenius_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} :
    IsCPSemigroupWithFrobenius C P m f S ↔ IsCPSemigroup C P S ∧ frobeniusElem C m S = f := by
  rfl

/-- Any submonoid with nonzero Frobenius element `f` is properly contained in `C`. -/
theorem ne_of_frobeniusElem_eq {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ} (hf0 : f ≠ 0)
    (hf : frobeniusElem C m S = f) : S ≠ C := by
  rintro rfl
  rw [frobeniusElem_self] at hf
  exact hf0 hf.symm

theorem IsCPSemigroupWithFrobenius.isCPSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (h : IsCPSemigroupWithFrobenius C P m f S) :
    IsCPSemigroup C P S :=
  h.1

theorem IsCPSemigroupWithFrobenius.isCSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (h : IsCPSemigroupWithFrobenius C P m f S) :
    IsCSemigroup C S :=
  h.1.isCSemigroup

theorem IsCPSemigroupWithFrobenius.frobeniusElem_eq {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (h : IsCPSemigroupWithFrobenius C P m f S) :
    frobeniusElem C m S = f :=
  h.2

theorem IsCPSemigroupWithFrobenius.ne_cone {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (h : IsCPSemigroupWithFrobenius C P m f S) (hf0 : f ≠ 0) :
    S ≠ C :=
  ne_of_frobeniusElem_eq hf0 h.2

/-- The family $\mathcal{S}(P, f)$ of all $\mathcal{C}$-semigroups that are $P$-semigroups
with Frobenius element $f$ (`Csemig_and_automata_arXiv.tex`, Section 4, line 508). -/
abbrev CPSemigroupWithFrobenius {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) : Type :=
  {S : AddSubmonoid (Fin d →₀ ℕ) // IsCPSemigroupWithFrobenius C P m f S}

/-- For $f \in \mathcal{C} \setminus \{0\}$, the ordinary $\mathcal{C}$-semigroup $\Delta(f)$
contains $f + f \neq 0$, hence is nontrivial. -/
theorem ordinarySemigroup_ne_bot {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ} (hfC : f ∈ C) (hf0 : f ≠ 0) :
    ordinarySemigroup C m f ≠ ⊥ := by
  intro hbot
  have hmem : f + f ∈ ordinarySemigroup C m f :=
    (mem_ordinarySemigroup_iff (m := m)).mpr
      (.inr ⟨add_mem hfC hfC, mon_add_lt_add_right hf0⟩)
  rw [hbot, AddSubmonoid.mem_bot] at hmem
  have hlt : f ≺[m] f + f := mon_add_lt_add_right hf0
  rw [hmem, map_zero] at hlt
  exact not_lt_of_ge (m.zero_le (m.toSyn f)) hlt

/-- The ordinary $\mathcal{C}$-semigroup $\Delta(f)$ belongs to $\mathcal{S}(P, f)$ whenever
$P \cap \mathcal{C} \neq \emptyset$ and $f \in \mathcal{C} \setminus \{0\}$. -/
theorem isCPSemigroupWithFrobenius_ordinarySemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) :
    IsCPSemigroupWithFrobenius C P m f (ordinarySemigroup C m f) :=
  ⟨isCPSemigroup_ordinarySemigroup hfis hPC f, frobeniusElem_ordinarySemigroup hfis hfC hf0⟩

/-- The root vertex $\Delta(f)$ in `CPSemigroupWithFrobenius C P m f`. -/
def ordinaryCPSemigroupRoot {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (hfis : HasFiniteInitialSegments C m)
    (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C) (hf0 : f ≠ 0) :
    CPSemigroupWithFrobenius C P m f :=
  ⟨ordinarySemigroup C m f, isCPSemigroupWithFrobenius_ordinarySemigroup hfis hPC hfC hf0⟩

/-- Definitional unfolding of `ordinaryCPSemigroupRoot`. -/
lemma ordinaryCPSemigroupRoot_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) :
    ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0 =
      ⟨ordinarySemigroup C m f,
        isCPSemigroupWithFrobenius_ordinarySemigroup hfis hPC hfC hf0⟩ := by
  rfl

/-- Underlying submonoid of `ordinaryCPSemigroupRoot`. -/
@[simp]
theorem coe_ordinaryCPSemigroupRoot {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) :
    (ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0 : AddSubmonoid (Fin d →₀ ℕ)) =
      ordinarySemigroup C m f := by
  rfl

/-- Every element of $\mathcal{S}(P, f)$ contains $\Delta(f)$
(`Csemig_and_automata_arXiv.tex`, Section 4, line 508). -/
theorem ordinarySemigroup_le_of_mem {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    (S : CPSemigroupWithFrobenius C P m f) :
    ordinarySemigroup C m f ≤ S.1 :=
  ordinarySemigroup_le_of_frobeniusElem_eq S.2.isCSemigroup S.2.frobeniusElem_eq

/-- Every member of $\mathcal{S}(P, f)$ for $f \in \mathcal{C} \setminus \{0\}$ is nontrivial. -/
theorem ne_bot_of_mem_cpSemigroupWithFrobenius {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    (hfC : f ∈ C) (hf0 : f ≠ 0) (S : CPSemigroupWithFrobenius C P m f) :
    S.1 ≠ ⊥ := by
  intro hbot
  apply ordinarySemigroup_ne_bot (m := m) hfC hf0
  rw [← le_bot_iff, ← hbot]
  exact ordinarySemigroup_le_of_mem S

/-- Every member of $\mathcal{S}(P, f)$ for $f \in \mathcal{C} \setminus \{0\}$ has nonzero
multiplicity. -/
theorem multiplicity_ne_zero_of_mem {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    (hfC : f ∈ C) (hf0 : f ≠ 0) (S : CPSemigroupWithFrobenius C P m f) :
    multiplicity m S.1 ≠ 0 :=
  multiplicity_ne_zero m (ne_bot_of_mem_cpSemigroupWithFrobenius hfC hf0 S)

/-- Under `HasFiniteInitialSegments C m`, the family $\mathcal{S}(P, f)$ is finite, since every
member lies between $\Delta(f)$ and $\mathcal{C}$ and $\mathcal{C} \setminus \Delta(f)$ is
finite. -/
theorem finite_cpSemigroupWithFrobenius {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) :
    Finite (CPSemigroupWithFrobenius C P m f) := by
  let G : Set (Fin d →₀ ℕ) := gaps C (ordinarySemigroup C m f)
  have hGfin : G.Finite := (isCSemigroup_ordinarySemigroup hfis f).finite_gaps
  have hpow : (G.powerset).Finite := hGfin.powerset
  let _ : Finite G.powerset := hpow.to_subtype
  let φ : CPSemigroupWithFrobenius C P m f → G.powerset := fun S ↦
    ⟨(S.1 : Set (Fin d →₀ ℕ)) \ (ordinarySemigroup C m f : Set (Fin d →₀ ℕ)), by
      rw [Set.mem_powerset_iff]
      intro x hx
      exact mem_gaps_iff.mpr ⟨S.2.isCSemigroup.le hx.1, hx.2⟩⟩
  refine Finite.of_injective φ fun S₁ S₂ h ↦ ?_
  have hdiff :
      (S₁.1 : Set (Fin d →₀ ℕ)) \ (ordinarySemigroup C m f : Set (Fin d →₀ ℕ)) =
        (S₂.1 : Set (Fin d →₀ ℕ)) \ (ordinarySemigroup C m f : Set (Fin d →₀ ℕ)) :=
    congrArg Subtype.val h
  apply Subtype.ext
  apply SetLike.coe_injective
  ext x
  by_cases hx : x ∈ ordinarySemigroup C m f
  · exact ⟨fun _ ↦ ordinarySemigroup_le_of_mem S₂ hx,
      fun _ ↦ ordinarySemigroup_le_of_mem S₁ hx⟩
  · have hmem := Set.ext_iff.mp hdiff x
    simp only [Set.mem_sdiff, SetLike.mem_coe] at hmem
    exact ⟨fun hx1 ↦ (hmem.mp ⟨hx1, hx⟩).1, fun hx2 ↦ (hmem.mpr ⟨hx2, hx⟩).1⟩

/-- Finiteness of $\mathcal{S}(P, f)$ as a set of submonoids of $\mathbb{N}^d$. -/
theorem finite_isCPSemigroupWithFrobenius {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) :
    {S : AddSubmonoid (Fin d →₀ ℕ) | IsCPSemigroupWithFrobenius C P m f S}.Finite := by
  have hfin : Finite (CPSemigroupWithFrobenius C P m f) :=
    finite_cpSemigroupWithFrobenius C P m f hfis
  exact Set.toFinite _

end FamilyAndRoot

section DeletionOfMultiplicity

/-- Any submonoid $S \in \mathcal{S}(P, f) \setminus \{\Delta(f)\}$ with $f \neq 0$ is nontrivial
and has $\mathrm{m}(S) \prec f$. -/
theorem ne_bot_of_ne_ordinarySemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (hS : IsCPSemigroupWithFrobenius C P m f S)
    (hf0 : f ≠ 0) (hne_ord : S ≠ ordinarySemigroup C m f) :
    S ≠ ⊥ :=
  (multiplicity_lt_frobeniusElem_of_ne_ordinarySemigroup hS.isCSemigroup (hS.ne_cone hf0)
    (hS.frobeniusElem_eq.symm ▸ hne_ord)).1

/-- **Lemma 13** (`\label{lemma:Sremovem(S)}`, `Csemig_and_automata_arXiv.tex` lines 512–518):
if $S \in \mathcal{S}(P, f) \setminus \{\Delta(f)\}$, then
$S \setminus \{\mathrm{m}(S)\} \in \mathcal{S}(P, f)$. -/
theorem isCPSemigroupWithFrobenius_eraseMultiplicity {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (hS : IsCPSemigroupWithFrobenius C P m f S)
    (hf0 : f ≠ 0) (hne_ord : S ≠ ordinarySemigroup C m f) (hne : S ≠ ⊥) :
    IsCPSemigroupWithFrobenius C P m f (eraseMultiplicity m S hne) := by
  have hneC : S ≠ C := hS.ne_cone hf0
  have hlt : multiplicity m S ≺[m] frobeniusElem C m S :=
    (multiplicity_lt_frobeniusElem_of_ne_ordinarySemigroup hS.isCSemigroup hneC
      (hS.frobeniusElem_eq.symm ▸ hne_ord)).2
  rw [isCPSemigroupWithFrobenius_iff, isCPSemigroup_iff]
  refine ⟨⟨isCSemigroup_eraseMultiplicity m hS.isCSemigroup hne, fun s hs hs0 ↦ ?_⟩,
    (frobeniusElem_eraseMultiplicity_of_lt hS.isCSemigroup hne hneC hlt).trans
      hS.frobeniusElem_eq⟩
  have hsS : s ∈ S := ((mem_eraseMultiplicity_iff m hne).mp hs).1
  obtain ⟨p, hpP, hspS⟩ := hS.isCPSemigroup.exists_add_mem hsS hs0
  refine ⟨p, hpP, (mem_eraseMultiplicity_iff m hne).mpr ⟨hspS, ?_⟩⟩
  have hm_lt : multiplicity m S ≺[m] s :=
    multiplicity_lt_of_mem_eraseMultiplicity m hne hs hs0
  have hle : s ≼[m] s + p := mon_le_add_right s p
  exact fun heq ↦ absurd (heq ▸ lt_of_lt_of_le hm_lt hle) (lt_irrefl _)

end DeletionOfMultiplicity

section FrobeniusTreeDigraph

/-- The directed graph $G(\mathcal{S}(P, f))$ on `CPSemigroupWithFrobenius C P m f`, with a
directed arc from $S$ to $T$ when $S \neq \Delta(f)$ and $T = S \setminus \{\mathrm{m}(S)\}$
(`Csemig_and_automata_arXiv.tex`, Section 4, lines 520–521). -/
def frobeniusTreeDigraph {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) :
    Digraph (CPSemigroupWithFrobenius C P m f) where
  Adj S T :=
    S.1 ≠ ordinarySemigroup C m f ∧
      (T.1 : Set (Fin d →₀ ℕ)) = (S.1 : Set (Fin d →₀ ℕ)) \ {multiplicity m S.1}

/-- Definitional unfolding of `frobeniusTreeDigraph`. -/
lemma frobeniusTreeDigraph_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) :
    frobeniusTreeDigraph C P m f =
      ⟨fun S T ↦ S.1 ≠ ordinarySemigroup C m f ∧
        (T.1 : Set (Fin d →₀ ℕ)) = (S.1 : Set (Fin d →₀ ℕ)) \ {multiplicity m S.1}⟩ := by
  rfl

/-- Adjacency characterization for `frobeniusTreeDigraph`. -/
@[simp, grind =]
theorem frobeniusTreeDigraph_adj {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (S T : CPSemigroupWithFrobenius C P m f) :
    (frobeniusTreeDigraph C P m f).Adj S T ↔
      S.1 ≠ ordinarySemigroup C m f ∧
        (T.1 : Set (Fin d →₀ ℕ)) = (S.1 : Set (Fin d →₀ ℕ)) \ {multiplicity m S.1} := by
  rfl

/-- Characterization of `frobeniusTreeDigraph` adjacency using `eraseMultiplicity`. -/
theorem frobeniusTreeDigraph_adj_iff_eraseMultiplicity {d : ℕ}
    (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (f : Fin d →₀ ℕ) (hf0 : f ≠ 0) (S T : CPSemigroupWithFrobenius C P m f) :
    (frobeniusTreeDigraph C P m f).Adj S T ↔
      S.1 ≠ ordinarySemigroup C m f ∧
        ∃ hne : S.1 ≠ ⊥, T.1 = eraseMultiplicity m S.1 hne := by
  rw [frobeniusTreeDigraph_adj]
  constructor
  · rintro ⟨hne_ord, hset⟩
    have hne : S.1 ≠ ⊥ := ne_bot_of_ne_ordinarySemigroup S.2 hf0 hne_ord
    refine ⟨hne_ord, hne, SetLike.coe_injective ?_⟩
    simpa [coe_eraseMultiplicity] using hset
  · rintro ⟨hne_ord, hne, hT⟩
    refine ⟨hne_ord, ?_⟩
    rw [hT, coe_eraseMultiplicity]

/-- Parent map on $\mathcal{S}(P, f)$, sending $\Delta(f)$ to itself and every non-root
$S \neq \Delta(f)$ to $S \setminus \{\mathrm{m}(S)\}$. -/
def frobeniusParent {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (hf0 : f ≠ 0)
    (S : CPSemigroupWithFrobenius C P m f) : CPSemigroupWithFrobenius C P m f := by
  classical
  exact if h : S.1 = ordinarySemigroup C m f then S
  else ⟨eraseMultiplicity m S.1 (ne_bot_of_ne_ordinarySemigroup S.2 hf0 h),
    isCPSemigroupWithFrobenius_eraseMultiplicity S.2 hf0 h
      (ne_bot_of_ne_ordinarySemigroup S.2 hf0 h)⟩

theorem frobeniusParent_eq_self_of_eq_ordinary {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (hf0 : f ≠ 0)
    {S : CPSemigroupWithFrobenius C P m f} (h : S.1 = ordinarySemigroup C m f) :
    frobeniusParent C P m f hf0 S = S := by
  classical
  change (if _ : S.1 = ordinarySemigroup C m f then S else _) = S
  split_ifs
  rfl

theorem frobeniusParent_val_of_ne_ordinary {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (hf0 : f ≠ 0)
    {S : CPSemigroupWithFrobenius C P m f} (h : S.1 ≠ ordinarySemigroup C m f) :
    (frobeniusParent C P m f hf0 S).1 =
      eraseMultiplicity m S.1 (ne_bot_of_ne_ordinarySemigroup S.2 hf0 h) := by
  classical
  change (if _ : S.1 = ordinarySemigroup C m f then S else _).1 = _
  split_ifs with heq
  · exact (h heq).elim
  · rfl

@[simp]
theorem frobeniusParent_root {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (hfis : HasFiniteInitialSegments C m)
    (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C) (hf0 : f ≠ 0) :
    frobeniusParent C P m f hf0 (ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0) =
      ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0 :=
  frobeniusParent_eq_self_of_eq_ordinary C P m f hf0 rfl

/-- Adjacency in `frobeniusTreeDigraph` agrees with `frobeniusParent` relative to
`ordinaryCPSemigroupRoot`. -/
theorem frobeniusTreeDigraph_adj_iff_frobeniusParent {d : ℕ}
    (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (f : Fin d →₀ ℕ) (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty)
    (hfC : f ∈ C) (hf0 : f ≠ 0) (S T : CPSemigroupWithFrobenius C P m f) :
    (frobeniusTreeDigraph C P m f).Adj S T ↔
      S ≠ ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0 ∧
        T = frobeniusParent C P m f hf0 S := by
  rw [frobeniusTreeDigraph_adj_iff_eraseMultiplicity C P m f hf0]
  constructor
  · rintro ⟨hne_ord, hne, hT⟩
    refine ⟨fun heq ↦ hne_ord (congrArg Subtype.val heq), Subtype.ext ?_⟩
    rw [hT, frobeniusParent_val_of_ne_ordinary C P m f hf0 hne_ord]
  · rintro ⟨hne_root, rfl⟩
    have hne_ord : S.1 ≠ ordinarySemigroup C m f := fun heq ↦
      hne_root (Subtype.ext heq)
    exact ⟨hne_ord, ne_bot_of_ne_ordinarySemigroup S.2 hf0 hne_ord,
      frobeniusParent_val_of_ne_ordinary C P m f hf0 hne_ord⟩

/-- For every non-root $S \in \mathcal{S}(P, f)$, the small-element count $\mathrm{n}(S)$
strictly drops by `1` upon passing to `frobeniusParent`. -/
theorem smallCount_frobeniusParent_add_one {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    (hfis : HasFiniteInitialSegments C m) (hf0 : f ≠ 0)
    {S : CPSemigroupWithFrobenius C P m f} (h : S.1 ≠ ordinarySemigroup C m f) :
    smallCount C m (frobeniusParent C P m f hf0 S).1 + 1 = smallCount C m S.1 := by
  rw [frobeniusParent_val_of_ne_ordinary C P m f hf0 h]
  exact smallCount_eraseMultiplicity_of_ne_ordinary hfis S.2.isCSemigroup (S.2.ne_cone hf0)
    (ne_bot_of_ne_ordinarySemigroup S.2 hf0 h) (S.2.frobeniusElem_eq.symm ▸ h)

/-- **Theorem 14 (part 1a)** (`\label{thr:treeA(P,f)}`, `Csemig_and_automata_arXiv.tex` lines
523–532): $G(\mathcal{S}(P, f))$ is a strict rooted in-tree at $\Delta(f)$. -/
theorem frobeniusTreeDigraph_isStrictRootedInTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) :
    (frobeniusTreeDigraph C P m f).IsStrictRootedInTree
      (ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0) := by
  refine Digraph.isStrictRootedInTree_of_parentMap (frobeniusTreeDigraph C P m f)
    (ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0) (frobeniusParent C P m f hf0)
    (fun S ↦ smallCount C m S.1) ?_ ?_
  · intro S T
    rw [frobeniusTreeDigraph_adj_iff_frobeniusParent C P m f hfis hPC hfC hf0, eq_comm]
  · intro S hne
    have hne_ord : S.1 ≠ ordinarySemigroup C m f := fun heq ↦ hne (Subtype.ext heq)
    have hdrop := smallCount_frobeniusParent_add_one hfis hf0 hne_ord
    omega

/-- **Theorem 14 (part 1b)**: $G(\mathcal{S}(P, f))$ is a rooted
in-tree at $\Delta(f)$. -/
theorem frobeniusTreeDigraph_isRootedInTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) :
    (frobeniusTreeDigraph C P m f).IsRootedInTree
      (ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0) :=
  (frobeniusTreeDigraph_isStrictRootedInTree C P m f hfis hPC hfC hf0).isRootedInTree

/-- **Theorem 14 (part 1c)**: reversing the arcs of
$G(\mathcal{S}(P, f))$ yields a directed rooted tree (`Digraph.IsRootedTree`). -/
theorem frobeniusTreeDigraph_reverse_isRootedTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) :
    (frobeniusTreeDigraph C P m f).reverse.IsRootedTree :=
  (frobeniusTreeDigraph_isStrictRootedInTree C P m f hfis hPC hfC hf0).isRootedTree_reverse

/-- **Theorem 14 (part 1d)**: the underlying undirected simple graph
of $G(\mathcal{S}(P, f))$ is a tree (`SimpleGraph.IsTree`). -/
theorem frobeniusTreeDigraph_isTree {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) :
    (frobeniusTreeDigraph C P m f).toSimpleGraphInclusive.IsTree :=
  (frobeniusTreeDigraph_isStrictRootedInTree C P m f hfis hPC hfC hf0).isTree_toSimpleGraphInclusive

/-- The unique sink of `frobeniusTreeDigraph C P m f` is $\Delta(f)$. -/
theorem frobeniusTreeDigraph_isSink_iff {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) (S : CPSemigroupWithFrobenius C P m f) :
    (frobeniusTreeDigraph C P m f).IsSink S ↔
      S = ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0 := by
  let r := ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0
  refine (isRootedTree_reverse_of_parent_rank (frobeniusTreeDigraph C P m f) r
    (frobeniusParent C P m f hf0) (fun T ↦ smallCount C m T.1) ?_ ?_).2.2.1 S
  · exact frobeniusTreeDigraph_adj_iff_frobeniusParent C P m f hfis hPC hfC hf0
  · intro T hne
    have hdrop := smallCount_frobeniusParent_add_one hfis hf0
      (fun heq ↦ hne (Subtype.ext heq))
    omega

/-- **Exact depth and hitting-time formula** (`Csemig_and_automata_arXiv.tex`, line 532): the
sequence $S_{i+1} = S_i \setminus \{\mathrm{m}(S_i)\}$ stabilizes at $\Delta(f)$ in exactly
$\mathrm{n}(S) - 1$ steps. -/
theorem frobeniusParent_iterate_smallCount {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) (S : CPSemigroupWithFrobenius C P m f) :
    (frobeniusParent C P m f hf0)^[smallCount C m S.1 - 1] S =
        ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0 ∧
      ∀ k < smallCount C m S.1 - 1,
        (frobeniusParent C P m f hf0)^[k] S ≠
          ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0 := by
  let r := ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0
  suffices ∀ n : ℕ, ∀ T : CPSemigroupWithFrobenius C P m f,
      smallCount C m T.1 = n →
      (frobeniusParent C P m f hf0)^[n - 1] T = r ∧
        ∀ k < n - 1, (frobeniusParent C P m f hf0)^[k] T ≠ r from
    this (smallCount C m S.1) S rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hn
    by_cases hTr : T = r
    · subst hTr
      have hcnt : smallCount C m r.1 = 1 := by
        simpa [r] using smallCount_ordinarySemigroup hfis hfC hf0
      rw [← hn, hcnt]
      exact ⟨rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    · have hne_ord : T.1 ≠ ordinarySemigroup C m f := fun heq ↦ hTr (Subtype.ext heq)
      have hdrop := smallCount_frobeniusParent_add_one hfis hf0 hne_ord
      have hpos : 1 ≤ smallCount C m (frobeniusParent C P m f hf0 T).1 :=
        smallCount_pos_of_ne hfis (frobeniusParent C P m f hf0 T).2.isCSemigroup
          ((frobeniusParent C P m f hf0 T).2.ne_cone hf0)
      have hlt : smallCount C m (frobeniusParent C P m f hf0 T).1 < n := by omega
      obtain ⟨heq_r, hlt_r⟩ :=
        ih (smallCount C m (frobeniusParent C P m f hf0 T).1) hlt
          (frobeniusParent C P m f hf0 T) rfl
      have hsub : n - 1 = (smallCount C m (frobeniusParent C P m f hf0 T).1 - 1) + 1 := by omega
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [hsub, Function.iterate_succ_apply]
        exact heq_r
      · cases k with
        | zero => exact hTr
        | succ k' =>
          rw [Function.iterate_succ_apply]
          exact hlt_r k' (by omega)

/-- The in-tree depth of $S \in \mathcal{S}(P, f)$ in $G(\mathcal{S}(P, f))$ equals
$\mathrm{n}(S) - 1$. -/
theorem frobeniusTreeDigraph_inTreeDepth_eq {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) (S : CPSemigroupWithFrobenius C P m f) :
    (frobeniusTreeDigraph C P m f).inTreeDepth
        (ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0) S =
      smallCount C m S.1 - 1 := by
  let r := ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0
  have hadj : ∀ u v, (frobeniusTreeDigraph C P m f).Adj u v ↔
      u ≠ r ∧ frobeniusParent C P m f hf0 u = v := by
    intro u v
    rw [frobeniusTreeDigraph_adj_iff_frobeniusParent C P m f hfis hPC hfC hf0, eq_comm]
  have hrank : ∀ u, u ≠ r →
      smallCount C m (frobeniusParent C P m f hf0 u).1 < smallCount C m u.1 := by
    intro u hu
    have hdrop := smallCount_frobeniusParent_add_one hfis hf0 (fun heq ↦ hu (Subtype.ext heq))
    omega
  suffices ∀ n : ℕ, ∀ T : CPSemigroupWithFrobenius C P m f,
      smallCount C m T.1 = n →
      (frobeniusTreeDigraph C P m f).inTreeDepth r T = n - 1 from
    this (smallCount C m S.1) S rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T hn
    by_cases hTr : T = r
    · subst hTr
      have hcnt : smallCount C m r.1 = 1 := by
        simpa [r] using smallCount_ordinarySemigroup hfis hfC hf0
      rw [← hn, hcnt, Digraph.inTreeDepth_of_parentMap_root]
    · have hne_ord : T.1 ≠ ordinarySemigroup C m f := fun heq ↦ hTr (Subtype.ext heq)
      have hdrop := smallCount_frobeniusParent_add_one hfis hf0 hne_ord
      have hpos : 1 ≤ smallCount C m (frobeniusParent C P m f hf0 T).1 :=
        smallCount_pos_of_ne hfis (frobeniusParent C P m f hf0 T).2.isCSemigroup
          ((frobeniusParent C P m f hf0 T).2.ne_cone hf0)
      have hdepth_ne := Digraph.inTreeDepth_of_parentMap_ne (frobeniusTreeDigraph C P m f)
        r (frobeniusParent C P m f hf0) (fun U ↦ smallCount C m U.1) hadj hrank T hTr
      have hih :=
        ih (smallCount C m (frobeniusParent C P m f hf0 T).1) (by omega)
          (frobeniusParent C P m f hf0 T) rfl
      rw [hdepth_ne, hih]
      omega

/-- Every vertex in $\mathcal{S}(P, f)$ has a directed path to the root $\Delta(f)$ in
$G(\mathcal{S}(P, f))$. -/
theorem frobeniusTreeDigraph_reflTransGen {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty) (hfC : f ∈ C)
    (hf0 : f ≠ 0) (S : CPSemigroupWithFrobenius C P m f) :
    Relation.ReflTransGen (frobeniusTreeDigraph C P m f).Adj S
      (ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0) := by
  let r := ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0
  refine (isRootedTree_reverse_of_parent_rank (frobeniusTreeDigraph C P m f) r
    (frobeniusParent C P m f hf0) (fun T ↦ smallCount C m T.1) ?_ ?_).2.2.2.2 S
  · exact frobeniusTreeDigraph_adj_iff_frobeniusParent C P m f hfis hPC hfC hf0
  · intro T hne
    have hdrop := smallCount_frobeniusParent_add_one hfis hf0
      (fun heq ↦ hne (Subtype.ext heq))
    omega

/-- **Theorem 14 (part 2)** (`\label{thr:treeA(P,f)}`, `Csemig_and_automata_arXiv.tex` lines
524–536): under the standing assumption `0 ∉ P` (`Csemig_and_automata_arXiv.tex`, Introduction
line 90 and Section 3 line 399), the children of any $T \in \mathcal{S}(P, f)$ in
$G(\mathcal{S}(P, f))$ are precisely the semigroups $T \cup \{x\}$ with
$x \in \mathrm{SG}(T) \setminus \{f\}$, $x \prec \mathrm{m}(T)$, and $x + p \in T$ for some
$p \in P$. -/
theorem childrenSet_frobeniusTreeDigraph {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    (hP0 : (0 : Fin d →₀ ℕ) ∉ P) (hfC : f ∈ C) (hf0 : f ≠ 0)
    (T : CPSemigroupWithFrobenius C P m f) :
    Subtype.val '' (frobeniusTreeDigraph C P m f).childrenSet T =
      {S : AddSubmonoid (Fin d →₀ ℕ) |
        ∃ x ∈ specialGaps C T.1 \ {f},
          x ≺[m] multiplicity m T.1 ∧ (∃ p ∈ P, x + p ∈ T.1) ∧
            ∃ hx : x ∈ specialGaps C T.1, S = insertSpecialGap T.1 x hx} := by
  have hT_ne_bot : T.1 ≠ ⊥ := ne_bot_of_mem_cpSemigroupWithFrobenius hfC hf0 T
  ext S
  constructor
  · rintro ⟨U, hU, rfl⟩
    rw [Digraph.mem_childrenSet_iff, frobeniusTreeDigraph_adj] at hU
    obtain ⟨hne_ord, hset⟩ := hU
    have hU_ne_bot : U.1 ≠ ⊥ := ne_bot_of_ne_ordinarySemigroup U.2 hf0 hne_ord
    let x := multiplicity m U.1
    have hxU : x ∈ U.1 := multiplicity_mem m hU_ne_bot
    have hx0 : x ≠ 0 := multiplicity_ne_zero m hU_ne_bot
    have hx_notT : x ∉ T.1 := by
      intro hxT
      have hx_set : x ∈ (T.1 : Set (Fin d →₀ ℕ)) := hxT
      rw [hset] at hx_set
      exact hx_set.2 rfl
    have hx_gap : x ∈ gaps C T.1 := mem_gaps_iff.mpr ⟨U.2.isCSemigroup.le hxU, hx_notT⟩
    have hU_eq_insert : (U.1 : Set (Fin d →₀ ℕ)) = insert x (T.1 : Set (Fin d →₀ ℕ)) := by
      ext y
      constructor
      · intro hyU
        by_cases hyx : y = x
        · exact Set.mem_insert_iff.mpr (.inl hyx)
        · refine Set.mem_insert_of_mem x ?_
          rw [hset]
          exact ⟨hyU, hyx⟩
      · intro hy
        rcases Set.mem_insert_iff.mp hy with rfl | hyT
        · exact hxU
        · change y ∈ (T.1 : Set (Fin d →₀ ℕ)) at hyT
          rw [hset] at hyT
          exact hyT.1
    have hx_sg : x ∈ specialGaps C T.1 :=
      (mem_specialGaps_iff_exists_addSubmonoid hx_gap).mpr ⟨U.1, hU_eq_insert⟩
    have hxf : x ≠ f := by
      intro heq
      have hf_gap : f ∈ gaps C U.1 := by
        have h := frobeniusElem_mem_gaps (m := m) U.2.isCSemigroup (U.2.ne_cone hf0)
        rwa [U.2.frobeniusElem_eq] at h
      rw [heq] at hxU
      exact (mem_gaps_iff.mp hf_gap).2 hxU
    have hx_lt : x ≺[m] multiplicity m T.1 := by
      have hmT_mem : multiplicity m T.1 ∈ T.1 := multiplicity_mem m hT_ne_bot
      have hmT0 : multiplicity m T.1 ≠ 0 := multiplicity_ne_zero m hT_ne_bot
      have hmT_U : multiplicity m T.1 ∈ U.1 := by
        change multiplicity m T.1 ∈ (T.1 : Set (Fin d →₀ ℕ)) at hmT_mem
        rw [hset] at hmT_mem
        exact hmT_mem.1
      have hmT_ne : multiplicity m T.1 ≠ x := fun heq ↦ hx_notT (heq ▸ hmT_mem)
      exact lt_of_le_of_ne (multiplicity_le_of_mem m hmT_U hmT0)
        (fun heq ↦ hmT_ne (m.toSyn.injective heq).symm)
    obtain ⟨p, hpP, hxpU⟩ := U.2.isCPSemigroup.exists_add_mem hxU hx0
    have hp0 : p ≠ 0 := fun h0 ↦ hP0 (h0 ▸ hpP)
    have hxpT : x + p ∈ T.1 := by
      change x + p ∈ (T.1 : Set (Fin d →₀ ℕ))
      rw [hset]
      refine ⟨hxpU, fun heq ↦ ?_⟩
      have hlt : x ≺[m] x + p := mon_add_lt_add_right hp0
      rw [Set.mem_singleton_iff.mp heq] at hlt
      exact lt_irrefl _ hlt
    refine ⟨x, ⟨hx_sg, hxf⟩, hx_lt, ⟨p, hpP, hxpT⟩, hx_sg, SetLike.coe_injective ?_⟩
    rw [coe_insertSpecialGap, hU_eq_insert]
  · rintro ⟨x, ⟨hx_sg, hxf⟩, hx_lt, ⟨p, hpP, hxpT⟩, hx, rfl⟩
    have hx_gap : x ∈ gaps C T.1 := (mem_specialGaps_iff.mp hx).1
    have hx_notT : x ∉ T.1 := (mem_gaps_iff.mp hx_gap).2
    have hT_neC : T.1 ≠ C := T.2.ne_cone hf0
    have hxf_lt : x ≺[m] frobeniusElem C m T.1 := by
      rw [T.2.frobeniusElem_eq]
      refine lt_of_le_of_ne ?_ (fun heq ↦ hxf (m.toSyn.injective heq))
      rw [← T.2.frobeniusElem_eq]
      exact le_frobeniusElem_of_mem_gaps T.2.isCSemigroup hx_gap
    have hS_cs : IsCSemigroup C (insertSpecialGap T.1 x hx) :=
      isCSemigroup_insertSpecialGap T.2.isCSemigroup hx
    have hS_cp : IsCPSemigroup C P (insertSpecialGap T.1 x hx) := by
      rw [isCPSemigroup_iff]
      refine ⟨hS_cs, fun s hs hs0 ↦ ?_⟩
      rcases (mem_insertSpecialGap_iff hx).mp hs with rfl | hsT
      · exact ⟨p, hpP, (mem_insertSpecialGap_iff hx).mpr (.inr hxpT)⟩
      · obtain ⟨q, hqP, hsqT⟩ := T.2.isCPSemigroup.exists_add_mem hsT hs0
        exact ⟨q, hqP, (mem_insertSpecialGap_iff hx).mpr (.inr hsqT)⟩
    have hS_fb : frobeniusElem C m (insertSpecialGap T.1 x hx) = f :=
      (frobeniusElem_insertSpecialGap_of_lt T.2.isCSemigroup hT_neC hx hxf_lt).trans
        T.2.frobeniusElem_eq
    let U : CPSemigroupWithFrobenius C P m f := ⟨insertSpecialGap T.1 x hx, ⟨hS_cp, hS_fb⟩⟩
    refine ⟨U, ?_, rfl⟩
    rw [Digraph.mem_childrenSet_iff, frobeniusTreeDigraph_adj]
    have hmU : multiplicity m U.1 = x := multiplicity_insertSpecialGap_of_lt m hx (.inr hx_lt)
    have hU_ne_ord : U.1 ≠ ordinarySemigroup C m f := by
      intro heq
      have hx_ord : x ∈ ordinarySemigroup C m f :=
        heq ▸ (mem_insertSpecialGap_iff hx).mpr (.inl rfl)
      have hx0 : x ≠ 0 := fun h0 ↦ zero_notMem_gaps C T.1 (h0 ▸ hx_gap)
      rcases (mem_ordinarySemigroup_iff (m := m)).mp hx_ord with rfl | ⟨_, hfx⟩
      · exact hx0 rfl
      · rw [T.2.frobeniusElem_eq] at hxf_lt
        exact not_lt_of_ge (le_of_lt hxf_lt) hfx
    refine ⟨hU_ne_ord, ?_⟩
    change (T.1 : Set (Fin d →₀ ℕ)) =
      ((insertSpecialGap T.1 x hx : AddSubmonoid (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ)) \
        {multiplicity m U.1}
    rw [hmU, coe_insertSpecialGap, Set.insert_sdiff_self_of_notMem hx_notT]

end FrobeniusTreeDigraph

section AlgorithmByFrobenius

/-- The set of children generated from $T$ in one iteration of Algorithm 2
(`Csemig_and_automata_arXiv.tex`, Section 4, lines 553–554). -/
def frobeniusChildren {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (T : AddSubmonoid (Fin d →₀ ℕ)) :
    Set (AddSubmonoid (Fin d →₀ ℕ)) :=
  {S : AddSubmonoid (Fin d →₀ ℕ) |
    ∃ x ∈ specialGaps C T \ {f},
      x ≺[m] multiplicity m T ∧ (∃ p ∈ P, x + p ∈ T) ∧
        ∃ hx : x ∈ specialGaps C T, S = insertSpecialGap T x hx}

/-- Definitional unfolding of `frobeniusChildren`. -/
lemma frobeniusChildren_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (T : AddSubmonoid (Fin d →₀ ℕ)) :
    frobeniusChildren C P m f T =
      {S : AddSubmonoid (Fin d →₀ ℕ) |
        ∃ x ∈ specialGaps C T \ {f},
          x ≺[m] multiplicity m T ∧ (∃ p ∈ P, x + p ∈ T) ∧
            ∃ hx : x ∈ specialGaps C T, S = insertSpecialGap T x hx} := by
  rfl

/-- Membership characterization for `frobeniusChildren`. -/
@[simp, grind =]
theorem mem_frobeniusChildren_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    {T S : AddSubmonoid (Fin d →₀ ℕ)} :
    S ∈ frobeniusChildren C P m f T ↔
      ∃ (x : Fin d →₀ ℕ) (hx : x ∈ specialGaps C T),
        x ≠ f ∧ x ≺[m] multiplicity m T ∧ (∃ p ∈ P, x + p ∈ T) ∧
          S = insertSpecialGap T x hx := by
  rw [frobeniusChildren_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx, hxf⟩, hxm, hp, _, rfl⟩
    exact ⟨x, hx, hxf, hxm, hp, rfl⟩
  · rintro ⟨x, hx, hxf, hxm, hp, rfl⟩
    exact ⟨x, ⟨hx, hxf⟩, hxm, hp, hx, rfl⟩

/-- `childrenSet_frobeniusTreeDigraph` phrased directly via `frobeniusChildren`. -/
theorem childrenSet_frobeniusTreeDigraph_eq_frobeniusChildren {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    {f : Fin d →₀ ℕ} (hP0 : (0 : Fin d →₀ ℕ) ∉ P) (hfC : f ∈ C) (hf0 : f ≠ 0)
    (T : CPSemigroupWithFrobenius C P m f) :
    Subtype.val '' (frobeniusTreeDigraph C P m f).childrenSet T =
      frobeniusChildren C P m f T.1 :=
  childrenSet_frobeniusTreeDigraph hP0 hfC hf0 T

/-- Every submonoid in `frobeniusChildren C P m f T` stays in $\mathcal{S}(P, f)$. -/
theorem isCPSemigroupWithFrobenius_of_mem_frobeniusChildren {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    {f : Fin d →₀ ℕ} {T S : AddSubmonoid (Fin d →₀ ℕ)}
    (hT : IsCPSemigroupWithFrobenius C P m f T) (hf0 : f ≠ 0)
    (hS : S ∈ frobeniusChildren C P m f T) :
    IsCPSemigroupWithFrobenius C P m f S := by
  obtain ⟨x, hx, hxf, _, ⟨p, hpP, hxpT⟩, rfl⟩ := mem_frobeniusChildren_iff.mp hS
  have hT_neC : T ≠ C := hT.ne_cone hf0
  have hxf_lt : x ≺[m] frobeniusElem C m T := by
    rw [hT.frobeniusElem_eq]
    refine lt_of_le_of_ne ?_ (fun heq ↦ hxf (m.toSyn.injective heq))
    rw [← hT.frobeniusElem_eq]
    exact le_frobeniusElem_of_mem_gaps hT.isCSemigroup (mem_specialGaps_iff.mp hx).1
  rw [isCPSemigroupWithFrobenius_iff, isCPSemigroup_iff]
  refine ⟨⟨isCSemigroup_insertSpecialGap hT.isCSemigroup hx, fun s hs hs0 ↦ ?_⟩,
    (frobeniusElem_insertSpecialGap_of_lt hT.isCSemigroup hT_neC hx hxf_lt).trans
      hT.frobeniusElem_eq⟩
  rcases (mem_insertSpecialGap_iff hx).mp hs with rfl | hsT
  · exact ⟨p, hpP, (mem_insertSpecialGap_iff hx).mpr (.inr hxpT)⟩
  · obtain ⟨q, hqP, hsqT⟩ := hT.isCPSemigroup.exists_add_mem hsT hs0
    exact ⟨q, hqP, (mem_insertSpecialGap_iff hx).mpr (.inr hsqT)⟩

/-- For any $\mathcal{C}$-semigroup $T$, `frobeniusChildren C P m f T` is finite. -/
theorem finite_frobeniusChildren {d : ℕ} {C T : AddSubmonoid (Fin d →₀ ℕ)}
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hT : IsCSemigroup C T) :
    (frobeniusChildren C P m f T).Finite := by
  let sg : Set (specialGaps C T) := Set.univ
  have hsg_fin : sg.Finite := by
    have hfin : Finite (specialGaps C T) := hT.finite_specialGaps.to_subtype
    exact Set.toFinite sg
  refine (hsg_fin.image fun x : specialGaps C T ↦ insertSpecialGap T x.1 x.2).subset ?_
  intro S hS
  obtain ⟨x, hx, _, _, _, rfl⟩ := mem_frobeniusChildren_iff.mp hS
  exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩

/-- Breadth-first level $k$ of Algorithm 2 starting from $\{\Delta(f)\}$
(`Csemig_and_automata_arXiv.tex`, Section 4, lines 546–559). -/
def frobeniusLevel {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) : ℕ → Set (AddSubmonoid (Fin d →₀ ℕ))
  | 0 => {ordinarySemigroup C m f}
  | k + 1 => ⋃ T ∈ frobeniusLevel C P m f k, frobeniusChildren C P m f T

@[simp]
theorem frobeniusLevel_zero {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) :
    frobeniusLevel C P m f 0 = {ordinarySemigroup C m f} := by
  rfl

theorem frobeniusLevel_succ {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (k : ℕ) :
    frobeniusLevel C P m f (k + 1) =
      ⋃ T ∈ frobeniusLevel C P m f k, frobeniusChildren C P m f T := by
  rfl

@[simp]
theorem mem_frobeniusLevel_succ_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ} {k : ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} :
    S ∈ frobeniusLevel C P m f (k + 1) ↔
      ∃ T ∈ frobeniusLevel C P m f k, S ∈ frobeniusChildren C P m f T := by
  rw [frobeniusLevel_succ, Set.mem_iUnion₂]
  simp

/-- Any submonoid generated at level $k$ of Algorithm 2 is a $\mathcal{C}$-semigroup with
Frobenius element $f$ and genus $\mathrm{g}(\Delta(f)) - k$. -/
theorem isCSemigroup_and_genus_add_of_mem_frobeniusLevel {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    {f : Fin d →₀ ℕ} (hfis : HasFiniteInitialSegments C m) (hfC : f ∈ C) (hf0 : f ≠ 0) :
    ∀ k : ℕ, ∀ S ∈ frobeniusLevel C P m f k,
      IsCSemigroup C S ∧ frobeniusElem C m S = f ∧
        genus C S + k = genus C (ordinarySemigroup C m f) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    rw [frobeniusLevel_zero, Set.mem_singleton_iff] at hS
    subst hS
    exact ⟨isCSemigroup_ordinarySemigroup hfis f, frobeniusElem_ordinarySemigroup hfis hfC hf0,
      add_zero _⟩
  | succ k ih =>
    intro S hS
    obtain ⟨T, hTk, hST⟩ := mem_frobeniusLevel_succ_iff.mp hS
    obtain ⟨hT_cs, hT_fb, hT_g⟩ := ih T hTk
    obtain ⟨x, hx, hxf, _, _, rfl⟩ := mem_frobeniusChildren_iff.mp hST
    have hT_neC : T ≠ C := ne_of_frobeniusElem_eq hf0 hT_fb
    have hxf_lt : x ≺[m] frobeniusElem C m T := by
      rw [hT_fb]
      refine lt_of_le_of_ne ?_ (fun heq ↦ hxf (m.toSyn.injective heq))
      rw [← hT_fb]
      exact le_frobeniusElem_of_mem_gaps hT_cs (mem_specialGaps_iff.mp hx).1
    have hS_cs := isCSemigroup_insertSpecialGap hT_cs hx
    have hS_fb : frobeniusElem C m (insertSpecialGap T x hx) = f :=
      (frobeniusElem_insertSpecialGap_of_lt hT_cs hT_neC hx hxf_lt).trans hT_fb
    have hS_g := genus_insertSpecialGap hT_cs hx
    exact ⟨hS_cs, hS_fb, by omega⟩

/-- Every element of `frobeniusLevel C P m f k` belongs to $\mathcal{S}(P, f)$. -/
theorem isCPSemigroupWithFrobenius_of_mem_frobeniusLevel {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    {f : Fin d →₀ ℕ} (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty)
    (hfC : f ∈ C) (hf0 : f ≠ 0) :
    ∀ k : ℕ, ∀ S ∈ frobeniusLevel C P m f k, IsCPSemigroupWithFrobenius C P m f S := by
  intro k
  induction k with
  | zero =>
    intro S hS
    rw [frobeniusLevel_zero, Set.mem_singleton_iff] at hS
    subst hS
    exact isCPSemigroupWithFrobenius_ordinarySemigroup hfis hPC hfC hf0
  | succ k ih =>
    intro S hS
    obtain ⟨T, hTk, hST⟩ := mem_frobeniusLevel_succ_iff.mp hS
    exact isCPSemigroupWithFrobenius_of_mem_frobeniusChildren (ih T hTk) hf0 hST

/-- Each BFS level `frobeniusLevel C P m f k` is finite. -/
theorem finite_frobeniusLevel {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (hfis : HasFiniteInitialSegments C m)
    (hfC : f ∈ C) (hf0 : f ≠ 0) :
    ∀ k : ℕ, (frobeniusLevel C P m f k).Finite := by
  intro k
  induction k with
  | zero =>
    rw [frobeniusLevel_zero]
    exact Set.finite_singleton _
  | succ k ih =>
    rw [frobeniusLevel_succ]
    refine ih.biUnion fun T hTk ↦ ?_
    exact finite_frobeniusChildren P m f
      (isCSemigroup_and_genus_add_of_mem_frobeniusLevel hfis hfC hf0 k T hTk).1

/-- Once a BFS level becomes empty, all subsequent levels remain empty. -/
theorem frobeniusLevel_eq_empty_of_eq_empty {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) {k : ℕ}
    (hk : frobeniusLevel C P m f k = ∅) :
    ∀ j : ℕ, k ≤ j → frobeniusLevel C P m f j = ∅ := by
  intro j hkj
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction t with
  | zero => simpa using hk
  | succ t ih =>
    rw [← add_assoc, frobeniusLevel_succ, ih (by omega)]
    simp

/-- Algorithm 2 empties at every step `k ≥ genus C (ordinarySemigroup C m f)`, because every
generated semigroup has $f$ as a gap and hence genus at least `1`. -/
theorem frobeniusLevel_eq_empty_of_ge {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hfC : f ∈ C) (hf0 : f ≠ 0)
    {k : ℕ} (hk : genus C (ordinarySemigroup C m f) ≤ k) :
    frobeniusLevel C P m f k = ∅ := by
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hS
  obtain ⟨hS_cs, hS_fb, hS_g⟩ :=
    isCSemigroup_and_genus_add_of_mem_frobeniusLevel hfis hfC hf0 k S hS
  have hneC : S ≠ C := ne_of_frobeniusElem_eq hf0 hS_fb
  have hpos : 1 ≤ genus C S := by
    rw [genus_def]
    exact (Set.ncard_pos hS_cs.finite_gaps).mpr ((gaps_nonempty_iff hS_cs.le).mpr hneC)
  omega

/-- Algorithm 2 stabilizes within at most $\mathrm{g}(\Delta(f))$ steps: every level
`k > genus C (ordinarySemigroup C m f)` is empty. -/
theorem frobeniusLevel_eq_empty_of_gt {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hfC : f ∈ C) (hf0 : f ≠ 0)
    {k : ℕ} (hk : genus C (ordinarySemigroup C m f) < k) :
    frobeniusLevel C P m f k = ∅ :=
  frobeniusLevel_eq_empty_of_ge C P m f hfis hfC hf0 (le_of_lt hk)

/-- Under the standing assumptions `0 ∉ P` and `(P ∩ C).Nonempty`, `frobeniusLevel k` is the
underlying-submonoid image of level `k` of `frobeniusTreeDigraph`. -/
theorem frobeniusLevel_eq_val_image_inTreeLevel {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty)
    (hP0 : (0 : Fin d →₀ ℕ) ∉ P) (hfC : f ∈ C) (hf0 : f ≠ 0) (k : ℕ) :
    frobeniusLevel C P m f k =
      Subtype.val '' (frobeniusTreeDigraph C P m f).inTreeLevel
        (ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0) k := by
  let r := ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0
  have htree := frobeniusTreeDigraph_isStrictRootedInTree C P m f hfis hPC hfC hf0
  induction k with
  | zero =>
    rw [frobeniusLevel_zero, Digraph.inTreeLevel_zero htree.isRootedInTree, Set.image_singleton]
    rfl
  | succ k ih =>
    ext S
    rw [mem_frobeniusLevel_succ_iff]
    constructor
    · rintro ⟨T, hTk, hST⟩
      rw [ih] at hTk
      obtain ⟨U, hUk, rfl⟩ := hTk
      rw [← childrenSet_frobeniusTreeDigraph_eq_frobeniusChildren hP0 hfC hf0 U] at hST
      obtain ⟨V, hVU, rfl⟩ := hST
      refine ⟨V, ?_, rfl⟩
      rw [htree.inTreeLevel_succ]
      exact ⟨U, hUk, (Digraph.mem_childrenSet_iff).mp hVU⟩
    · rintro ⟨V, hVk, rfl⟩
      rw [htree.inTreeLevel_succ] at hVk
      obtain ⟨U, hUk, hVU⟩ := hVk
      refine ⟨U.1, ih ▸ ⟨U, hUk, rfl⟩, ?_⟩
      rw [← childrenSet_frobeniusTreeDigraph_eq_frobeniusChildren hP0 hfC hf0 U]
      exact ⟨V, (Digraph.mem_childrenSet_iff).mpr hVU, rfl⟩

/-- Output of **Algorithm 2** (`\label{alg:A(P,f)}`, `Csemig_and_automata_arXiv.tex` lines
541–561): the union of the BFS levels up to the genus bound $\mathrm{g}(\Delta(f))$. -/
def computePSemigroupsByFrobenius {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) :
    Set (AddSubmonoid (Fin d →₀ ℕ)) :=
  ⋃ k ∈ Finset.range (genus C (ordinarySemigroup C m f) + 1), frobeniusLevel C P m f k

/-- Definitional unfolding of `computePSemigroupsByFrobenius`. -/
lemma computePSemigroupsByFrobenius_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) :
    computePSemigroupsByFrobenius C P m f =
      ⋃ k ∈ Finset.range (genus C (ordinarySemigroup C m f) + 1),
        frobeniusLevel C P m f k := by
  rfl

/-- `computePSemigroupsByFrobenius` equals the unbounded union over all levels `k : ℕ`. -/
theorem computePSemigroupsByFrobenius_eq_iUnion {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hfC : f ∈ C) (hf0 : f ≠ 0) :
    computePSemigroupsByFrobenius C P m f = ⋃ k : ℕ, frobeniusLevel C P m f k := by
  ext S
  simp only [computePSemigroupsByFrobenius_def, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨k, _, hSk⟩
    exact ⟨k, hSk⟩
  · rintro ⟨k, hSk⟩
    refine ⟨k, Nat.lt_succ_of_le ?_, hSk⟩
    by_contra hgt
    push Not at hgt
    have hemp := frobeniusLevel_eq_empty_of_gt C P m f hfis hfC hf0 hgt
    rw [hemp] at hSk
    exact hSk

/-- Every semigroup returned by Algorithm 2 belongs to $\mathcal{S}(P, f)$. -/
theorem isCPSemigroupWithFrobenius_of_mem_computePSemigroupsByFrobenius {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    {f : Fin d →₀ ℕ} (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty)
    (hfC : f ∈ C) (hf0 : f ≠ 0) {S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : S ∈ computePSemigroupsByFrobenius C P m f) :
    IsCPSemigroupWithFrobenius C P m f S := by
  rw [computePSemigroupsByFrobenius_eq_iUnion C P m f hfis hfC hf0, Set.mem_iUnion] at hS
  obtain ⟨k, hSk⟩ := hS
  exact isCPSemigroupWithFrobenius_of_mem_frobeniusLevel hfis hPC hfC hf0 k S hSk

/-- **Exactness of Algorithm 2** (`\label{alg:A(P,f)}`, `Csemig_and_automata_arXiv.tex` lines
541–561): under the standing assumptions (`HasFiniteInitialSegments C m`, `(P ∩ C).Nonempty`,
`0 ∉ P`, `f ∈ C`, `f ≠ 0`), `computePSemigroupsByFrobenius C P m f` returns precisely
$\mathcal{S}(P, f)$. -/
theorem mem_computePSemigroupsByFrobenius_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)} {f : Fin d →₀ ℕ}
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty)
    (hP0 : (0 : Fin d →₀ ℕ) ∉ P) (hfC : f ∈ C) (hf0 : f ≠ 0)
    {S : AddSubmonoid (Fin d →₀ ℕ)} :
    S ∈ computePSemigroupsByFrobenius C P m f ↔
      IsCPSemigroup C P S ∧ frobeniusElem C m S = f := by
  constructor
  · intro hS
    exact isCPSemigroupWithFrobenius_of_mem_computePSemigroupsByFrobenius hfis hPC hfC hf0 hS
  · rintro hS
    rw [computePSemigroupsByFrobenius_eq_iUnion C P m f hfis hfC hf0, Set.mem_iUnion]
    let r := ordinaryCPSemigroupRoot C P m f hfis hPC hfC hf0
    let U : CPSemigroupWithFrobenius C P m f := ⟨S, hS⟩
    let k := (frobeniusTreeDigraph C P m f).inTreeDepth r U
    refine ⟨k, ?_⟩
    rw [frobeniusLevel_eq_val_image_inTreeLevel C P m f hfis hPC hP0 hfC hf0 k]
    exact ⟨U, (Digraph.mem_inTreeLevel_iff).mpr rfl, rfl⟩

/-- Finiteness of `computePSemigroupsByFrobenius C P m f`. -/
theorem finite_computePSemigroupsByFrobenius {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hfC : f ∈ C) (hf0 : f ≠ 0) :
    (computePSemigroupsByFrobenius C P m f).Finite := by
  rw [computePSemigroupsByFrobenius_def]
  exact (Finset.finite_toSet _).biUnion fun k _ ↦ finite_frobeniusLevel C P m f hfis hfC hf0 k

/-- State `(A, X)` after `k` iterations of the `while A ≠ ∅` loop of Algorithm 2
(`Csemig_and_automata_arXiv.tex`, lines 546–560). -/
def frobeniusBFS {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) :
    ℕ → Set (AddSubmonoid (Fin d →₀ ℕ)) × Set (AddSubmonoid (Fin d →₀ ℕ))
  | 0 => ({ordinarySemigroup C m f}, {ordinarySemigroup C m f})
  | k + 1 =>
    let st := frobeniusBFS C P m f k
    let next := ⋃ T ∈ st.1, frobeniusChildren C P m f T
    (next, st.2 ∪ next)

@[simp]
theorem frobeniusBFS_fst {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (k : ℕ) :
    (frobeniusBFS C P m f k).1 = frobeniusLevel C P m f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (⋃ T ∈ (frobeniusBFS C P m f k).1, frobeniusChildren C P m f T) =
      frobeniusLevel C P m f (k + 1)
    rw [ih, frobeniusLevel_succ]

theorem frobeniusBFS_snd {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ) (k : ℕ) :
    (frobeniusBFS C P m f k).2 = ⋃ i ≤ k, frobeniusLevel C P m f i := by
  induction k with
  | zero =>
    change ({ordinarySemigroup C m f} : Set (AddSubmonoid (Fin d →₀ ℕ))) =
      ⋃ i ≤ 0, frobeniusLevel C P m f i
    ext S
    simp
  | succ k ih =>
    change (frobeniusBFS C P m f k).2 ∪
        (⋃ T ∈ (frobeniusBFS C P m f k).1, frobeniusChildren C P m f T) =
      ⋃ i ≤ k + 1, frobeniusLevel C P m f i
    rw [ih, frobeniusBFS_fst, ← frobeniusLevel_succ]
    ext S
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨i, hik, hSi⟩ | hS)
      · exact ⟨i, Nat.le_succ_of_le hik, hSi⟩
      · exact ⟨k + 1, le_rfl, hS⟩
    · rintro ⟨i, hik, hSi⟩
      rcases Nat.lt_or_eq_of_le hik with hlt | rfl
      · exact .inl ⟨i, Nat.lt_succ_iff.mp hlt, hSi⟩
      · exact .inr hSi

/-- Termination and correctness of the `while A ≠ ∅` loop in Algorithm 2: the frontier
`(frobeniusBFS C P m f k).1` vanishes for some `k ≤ genus C (ordinarySemigroup C m f)`, and at
any stopping time `(frobeniusBFS C P m f k).1 = ∅`, the accumulator `(frobeniusBFS C P m f k).2`
equals `computePSemigroupsByFrobenius C P m f` (and hence $\mathcal{S}(P, f)$). -/
theorem frobeniusBFS_terminates_and_exact {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d)) (f : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C m) (hPC : (P ∩ C).Nonempty)
    (hP0 : (0 : Fin d →₀ ℕ) ∉ P) (hfC : f ∈ C) (hf0 : f ≠ 0) :
    (frobeniusBFS C P m f (genus C (ordinarySemigroup C m f))).1 = ∅ ∧
      ∀ k : ℕ, (frobeniusBFS C P m f k).1 = ∅ →
        (frobeniusBFS C P m f k).2 =
          {S : AddSubmonoid (Fin d →₀ ℕ) | IsCPSemigroup C P S ∧ frobeniusElem C m S = f} := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [frobeniusBFS_fst]
    exact frobeniusLevel_eq_empty_of_ge C P m f hfis hfC hf0 le_rfl
  · rw [frobeniusBFS_fst] at hk
    rw [frobeniusBFS_snd]
    ext S
    change S ∈ (⋃ i ≤ k, frobeniusLevel C P m f i) ↔
      IsCPSemigroup C P S ∧ frobeniusElem C m S = f
    rw [← mem_computePSemigroupsByFrobenius_iff hfis hPC hP0 hfC hf0,
      computePSemigroupsByFrobenius_eq_iUnion C P m f hfis hfC hf0]
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨i, _, hSi⟩ ↦ ⟨i, hSi⟩, fun ⟨i, hSi⟩ ↦ ⟨i, ?_, hSi⟩⟩
    by_contra hik
    push Not at hik
    have hemp := frobeniusLevel_eq_empty_of_eq_empty C P m f hk i (le_of_lt hik)
    rw [hemp] at hSi
    exact hSi

end AlgorithmByFrobenius

end Papers.arxiv_2510_13612
