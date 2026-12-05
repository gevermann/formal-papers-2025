module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Lawqueen Kanesh, Madhumita
   Kundu, Daniel Lokshtanov, Saket Saurabh, "A Quadratic Vertex Kernel and a Subexponential
   Algorithm for Subset-FAST", arXiv:2503.07208 (v1), https://arxiv.org/abs/2503.07208v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07208.STopologicalOrdering

import Mathlib.Tactic.Ring

/-!
# Sections 5.1 & 5.2 (Part I): Equivalence Classes of Non-Terminals and Core/Boundary Split

This module formalizes Section 5.1 (*Partitioning Non Terminal Vertices into Equivalence Classes*,
`main.tex:931-975`) and the bounded-degree core/boundary decomposition of Section 5.2
(`main.tex:982-1042, 1201-1212`) of Jana, Kanesh, Kundu, Lokshtanov, and Saurabh
(`arXiv:2503.07208v1`):

1. **Terminal-neighborhood types and equivalence classes** (`main.tex:939-974`):
   `typeTS`, `eqvCls`, `nonTrivialEqvClasses`, pairwise disjointness and partition of `V \ S`,
   initial-segment bound `(nonTrivialEqvClasses T S).ncard ≤ S.ncard + 1` on `$S$-acyclic`
   tournaments, arc-reversal type-change injection, soundness of Reduction Rule 6
   (`\label{redrule:many_types}`, core bound with explicit `|S| ≤ 4 * k`; standalone RR1–RR5 form
   `many_types_sound_of_isReducedRR1To5` in `LinearTerminalBound.lean`), and Lemma 26.
2. **Tournament bounded-degree observations and core/boundary split of `Z`**
   (`main.tex:1023-1042, 1201-1212`):
   `inDegIn`, `outDegIn`, Observation 27 globally and on
   induced subsets, `coreZ`, `tildeZ`, `tildeZMinus`, `tildeZPlus`, and Observation 28.

## Main declarations

- `Papers.arxiv_2503_07208.typeTS`, `Papers.arxiv_2503_07208.eqvCls`,
  `Papers.arxiv_2503_07208.nonTrivialEqvClasses`,
  `Papers.arxiv_2503_07208.ncard_nonTrivialEqvClasses_le_of_isSAcyclic`,
  `Papers.arxiv_2503_07208.ncard_nonTrivialEqvClasses_le_reverseArcs_add`,
  `Papers.arxiv_2503_07208.many_types_sound` (`redrule:many_types`),
  `Papers.arxiv_2503_07208.ncard_nonTrivialEqvClasses_le_of_isReducedManyTypes` (`lem:ter3`)
- `Papers.arxiv_2503_07208.inDegIn`, `Papers.arxiv_2503_07208.outDegIn`,
  `Papers.arxiv_2503_07208.ncard_inDegree_le_bound`,
  `Papers.arxiv_2503_07208.ncard_outDegree_le_bound` (`lem:bounded_deg_vertices`),
  `Papers.arxiv_2503_07208.coreZ`, `Papers.arxiv_2503_07208.tildeZ`,
  `Papers.arxiv_2503_07208.tildeZMinus`, `Papers.arxiv_2503_07208.tildeZPlus`,
  `Papers.arxiv_2503_07208.ncard_tildeZ_le` (`lem:bounded_deg_vertices1`)

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 926–1042, 1201–1212):
  - `\label{subsec:partition_nont_eqvcls}`, `\label{lem:ter3}`
  - `\label{subsec:quadratic_bound}`,
    `\label{lem:bounded_deg_vertices1}`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07208

open Finset Function Relation

/-! ### 1. Section 5.1: Equivalence Classes of Non-Terminal Vertices -/

section EquivalenceClasses
variable {V : Type*}

/-- Terminal in-neighborhood type `type_T^S(v) = {s ∈ S | T.Adj s v}` (`main.tex:941`). -/
def typeTS (T : Digraph V) (S : Set V) (v : V) : Set V :=
  {s ∈ S | T.Adj s v}

lemma typeTS_def (T : Digraph V) (S : Set V) (v : V) :
    typeTS T S v = {s ∈ S | T.Adj s v} := rfl

@[simp, grind =] theorem mem_typeTS_iff {T : Digraph V} {S : Set V} {v s : V} :
    s ∈ typeTS T S v ↔ s ∈ S ∧ T.Adj s v := .rfl

theorem typeTS_subset (T : Digraph V) (S : Set V) (v : V) : typeTS T S v ⊆ S :=
  fun _ h ↦ h.1

/-- Equivalence class `eqv_T^S[X] = {v ∉ S | typeTS T S v = X}` of non-terminal vertices with
type `X` (`main.tex:944`). -/
def eqvCls (T : Digraph V) (S X : Set V) : Set V :=
  {v : V | v ∉ S ∧ typeTS T S v = X}

lemma eqvCls_def (T : Digraph V) (S X : Set V) :
    eqvCls T S X = {v : V | v ∉ S ∧ typeTS T S v = X} := rfl

@[simp, grind =] theorem mem_eqvCls_iff {T : Digraph V} {S X : Set V} {v : V} :
    v ∈ eqvCls T S X ↔ v ∉ S ∧ typeTS T S v = X := .rfl

theorem eqvCls_subset_compl (T : Digraph V) (S X : Set V) : eqvCls T S X ⊆ Sᶜ :=
  fun _ h ↦ h.1

/-- Distinct type subsets `X ≠ Y` determine disjoint equivalence classes. -/
theorem pairwise_disjoint_eqvCls (T : Digraph V) (S : Set V) :
    Pairwise (fun X Y : Set V ↦ Disjoint (eqvCls T S X) (eqvCls T S Y)) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hvX hvY ↦ hne (hvX.2.symm.trans hvY.2)

/-- The equivalence classes `eqvCls T S X` indexed by `X ⊆ S` partition `V \ S`. -/
theorem biUnion_eqvCls_eq_sdiff (T : Digraph V) (S : Set V) :
    (⋃ X ⊆ S, eqvCls T S X) = Set.univ \ S := by
  ext v
  simp only [Set.mem_iUnion, mem_eqvCls_iff, Set.mem_sdiff, Set.mem_univ, true_and]
  exact ⟨fun ⟨_, _, hv, _⟩ ↦ hv, fun hv ↦ ⟨typeTS T S v, typeTS_subset T S v, hv, rfl⟩⟩

/-- Every `s₁ ∈ S₁` has an arc to every vertex `v ∈ eqvCls T S S₁`. -/
theorem adj_of_mem_eqvCls_of_mem {T : Digraph V} {S S₁ : Set V} {v s₁ : V}
    (hv : v ∈ eqvCls T S S₁) (hs₁ : s₁ ∈ S₁) : T.Adj s₁ v := by
  have hm : s₁ ∈ typeTS T S v := hv.2.symm ▸ hs₁
  exact hm.2

/-- In a tournament `T`, every vertex `v ∈ eqvCls T S S₁` has an arc to every `s₂ ∈ S \ S₁`. -/
theorem adj_of_mem_eqvCls_of_mem_sdiff {T : Digraph V} (hT : T.IsTournament) {S S₁ : Set V}
    {v s₂ : V} (hv : v ∈ eqvCls T S S₁) (hs₂ : s₂ ∈ S \ S₁) : T.Adj v s₂ := by
  have hne : v ≠ s₂ := fun h ↦ hv.1 (h ▸ hs₂.1)
  refine (hT.adj_or_adj hne).resolve_right fun hsv ↦ hs₂.2 ?_
  rw [← hv.2]
  exact ⟨hs₂.1, hsv⟩

/-- Any non-terminal `r ∉ S` outside `eqvCls T S S₁` (`S₁ ⊆ S`) in a tournament `T` either beats
some `s₁ ∈ S₁` or is beaten by some `s₂ ∈ S \ S₁`. -/
theorem exists_wrong_terminal_arc_of_notMem_eqvCls {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} (hS₁ : S₁ ⊆ S) {r : V} (hrS : r ∉ S) (hrZ : r ∉ eqvCls T S S₁) :
    (∃ s₁ ∈ S₁, T.Adj r s₁) ∨ (∃ s₂ ∈ S \ S₁, T.Adj s₂ r) := by
  have hne_type : typeTS T S r ≠ S₁ := fun h ↦ hrZ ⟨hrS, h⟩
  by_cases hsub : S₁ ⊆ typeTS T S r
  · right
    have hnot : ¬ (typeTS T S r ⊆ S₁) := fun h ↦ hne_type (Set.Subset.antisymm h hsub)
    rw [Set.not_subset] at hnot
    obtain ⟨s₂, hs₂t, hs₂n⟩ := hnot
    exact ⟨s₂, ⟨hs₂t.1, hs₂n⟩, hs₂t.2⟩
  · left
    rw [Set.not_subset] at hsub
    obtain ⟨s₁, hs₁, hs₁n⟩ := hsub
    have hne : r ≠ s₁ := fun h ↦ hrS (h ▸ hS₁ hs₁)
    refine ⟨s₁, hs₁, (hT.adj_or_adj hne).resolve_right fun hsr ↦ hs₁n ⟨hS₁ hs₁, hsr⟩⟩

/-- The family of non-trivial (nonempty) equivalence classes `{X ⊆ S | (eqvCls T S X).Nonempty}`
(`main.tex:945`). -/
def nonTrivialEqvClasses (T : Digraph V) (S : Set V) : Set (Set V) :=
  {X : Set V | X ⊆ S ∧ (eqvCls T S X).Nonempty}

lemma nonTrivialEqvClasses_def (T : Digraph V) (S : Set V) :
    nonTrivialEqvClasses T S = {X : Set V | X ⊆ S ∧ (eqvCls T S X).Nonempty} := rfl

@[simp, grind =] theorem mem_nonTrivialEqvClasses_iff {T : Digraph V} {S X : Set V} :
    X ∈ nonTrivialEqvClasses T S ↔ X ⊆ S ∧ (eqvCls T S X).Nonempty := .rfl

/-- `nonTrivialEqvClasses T S` is precisely the image of `Sᶜ` under `typeTS T S`. -/
theorem nonTrivialEqvClasses_eq_image (T : Digraph V) (S : Set V) :
    nonTrivialEqvClasses T S = typeTS T S '' Sᶜ := by
  ext X
  simp only [mem_nonTrivialEqvClasses_iff, Set.Nonempty, mem_eqvCls_iff, Set.mem_image,
    Set.mem_compl_iff]
  exact ⟨fun ⟨_, v, hv, hX⟩ ↦ ⟨v, hv, hX⟩,
    fun ⟨v, hv, hX⟩ ↦ ⟨hX ▸ typeTS_subset T S v, v, hv, hX⟩⟩

/-- Every `$S$-acyclic` finite tournament `T` has at most `S.ncard + 1` non-trivial equivalence
classes (`main.tex:961`). -/
theorem ncard_nonTrivialEqvClasses_le_of_isSAcyclic [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S : Set V} (hacyc : IsSAcyclic T S) :
    (nonTrivialEqvClasses T S).ncard ≤ S.ncard + 1 := by
  obtain ⟨ord⟩ := (nonempty_sTopologicalOrdering_iff hT).mpr
    ((isSAcyclic_iff_not_exists_isSTriangle hT).mp hacyc)
  have htype_eq : ∀ v : V, typeTS T S v = {s ∈ S | ord.idx s < ord.idx v} := by
    intro v; ext s
    change (s ∈ S ∧ T.Adj s v) ↔ (s ∈ S ∧ ord.idx s < ord.idx v)
    exact ⟨fun ⟨hs, hsv⟩ ↦ ⟨hs, ord.idx_lt_of_adj_of_mem_left hT.isOriented hs hsv⟩,
      fun ⟨hs, hlt⟩ ↦ ⟨hs, ord.adj_of_lt hlt (ord.mem_part_idx s) (ord.mem_part_idx v)⟩⟩
  have hinj : Set.InjOn Set.ncard (nonTrivialEqvClasses T S) := by
    rintro X ⟨_, u, -, rfl⟩ Y ⟨_, v, -, rfl⟩ hcard
    rw [htype_eq u, htype_eq v] at hcard ⊢
    rcases le_total (ord.idx u) (ord.idx v) with huv | hvu
    · exact Set.eq_of_subset_of_ncard_le
        (fun s ⟨hs, hlt⟩ ↦ ⟨hs, lt_of_lt_of_le hlt huv⟩) (le_of_eq hcard.symm)
    · exact Eq.symm (Set.eq_of_subset_of_ncard_le
        (fun s ⟨hs, hlt⟩ ↦ ⟨hs, lt_of_lt_of_le hlt hvu⟩) (le_of_eq hcard))
  have hmaps : ∀ X ∈ nonTrivialEqvClasses T S,
      X.ncard ∈ (Finset.range (S.ncard + 1) : Set ℕ) := by
    rintro X ⟨hXS, -⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Set.ncard_le_ncard hXS)
  calc (nonTrivialEqvClasses T S).ncard
      ≤ (Finset.range (S.ncard + 1) : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn Set.ncard hmaps hinj
    _ = S.ncard + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

/-- Non-terminal vertices whose terminal type changes under `reverseArcs T F` inject into `F`
(`main.tex:963`). -/
theorem exists_injOn_typeTS_ne_reverseArcs (T : Digraph V) (S : Set V) (F : Set (V × V)) :
    ∃ f : V → V × V,
      Set.MapsTo f {v ∈ Set.univ \ S | typeTS (reverseArcs T F) S v ≠ typeTS T S v} F ∧
      Set.InjOn f {v ∈ Set.univ \ S | typeTS (reverseArcs T F) S v ≠ typeTS T S v} := by
  classical
  have hex : ∀ v ∈ {v ∈ Set.univ \ S | typeTS (reverseArcs T F) S v ≠ typeTS T S v},
      ∃ e ∈ F, ∃ s ∈ S, e = (s, v) ∨ e = (v, s) := by
    rintro v ⟨-, hne⟩
    have hex_s : ∃ s, (s ∈ typeTS (reverseArcs T F) S v) ≠ (s ∈ typeTS T S v) := by
      by_contra hall; push Not at hall
      exact hne (Set.ext fun s ↦ iff_of_eq (hall s))
    obtain ⟨s, hs_ne⟩ := hex_s
    have hsS : s ∈ S := by
      by_contra hsnot
      exact hs_ne (by simp [hsnot])
    by_cases hsvF : (s, v) ∈ F
    · exact ⟨(s, v), hsvF, s, hsS, .inl rfl⟩
    · by_cases hvsF : (v, s) ∈ F
      · exact ⟨(v, s), hvsF, s, hsS, .inr rfl⟩
      · exfalso
        apply hs_ne
        simp [hsS, hsvF, hvsF]
  let f : V → V × V := fun v ↦
    if hv : v ∈ {v ∈ Set.univ \ S | typeTS (reverseArcs T F) S v ≠ typeTS T S v}
    then Classical.choose (hex v hv) else (v, v)
  refine ⟨f, fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ hfeq ↦ ?_⟩
  · simp only [f, hv, ↓reduceDIte]
    exact (Classical.choose_spec (hex v hv)).1
  · simp only [f, hv₁, hv₂, ↓reduceDIte] at hfeq
    obtain ⟨-, s₁, hs₁S, h₁⟩ := Classical.choose_spec (hex v₁ hv₁)
    obtain ⟨-, s₂, hs₂S, h₂⟩ := Classical.choose_spec (hex v₂ hv₂)
    rw [hfeq] at h₁
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (Prod.mk.inj (h₁.symm.trans h₂)).2
    · exact (hv₁.1.2 ((Prod.mk.inj (h₁.symm.trans h₂)).2 ▸ hs₂S)).elim
    · exact (hv₁.1.2 ((Prod.mk.inj (h₁.symm.trans h₂)).1 ▸ hs₂S)).elim
    · exact (Prod.mk.inj (h₁.symm.trans h₂)).1

/-- At most `F.ncard` non-terminal vertices change their terminal type when reversing a finite arc
set `F` (`main.tex:963`). -/
theorem ncard_typeTS_ne_reverseArcs_le (T : Digraph V) (S : Set V) {F : Set (V × V)}
    (hF : F.Finite) :
    {v ∈ Set.univ \ S | typeTS (reverseArcs T F) S v ≠ typeTS T S v}.ncard ≤ F.ncard := by
  obtain ⟨f, hmaps, hinj⟩ := exists_injOn_typeTS_ne_reverseArcs T S F
  exact Set.ncard_le_ncard_of_injOn f hmaps hinj hF

/-- Reversing a finite arc set `F` can reduce the number of non-trivial equivalence classes by at
most `F.ncard` (`main.tex:963`). -/
theorem ncard_nonTrivialEqvClasses_le_reverseArcs_add [Finite V] (T : Digraph V) (S : Set V)
    (F : Set (V × V)) :
    (nonTrivialEqvClasses T S).ncard ≤
      (nonTrivialEqvClasses (reverseArcs T F) S).ncard + F.ncard := by
  let U := {v ∈ Set.univ \ S | typeTS (reverseArcs T F) S v = typeTS T S v}
  let C := {v ∈ Set.univ \ S | typeTS (reverseArcs T F) S v ≠ typeTS T S v}
  have hsplit : Sᶜ = U ∪ C := by
    ext v; simp only [Set.mem_compl_iff, Set.mem_union, U, C, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_univ, true_and]
    exact ⟨fun hv ↦ (em _).imp (fun h ↦ ⟨hv, h⟩) (fun h ↦ ⟨hv, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hU_sub : typeTS T S '' U ⊆ nonTrivialEqvClasses (reverseArcs T F) S := by
    rw [nonTrivialEqvClasses_eq_image]
    rintro _ ⟨v, ⟨⟨-, hvS⟩, heq⟩, rfl⟩
    exact ⟨v, hvS, heq⟩
  calc (nonTrivialEqvClasses T S).ncard
      = (typeTS T S '' U ∪ typeTS T S '' C).ncard := by
        rw [nonTrivialEqvClasses_eq_image, hsplit, Set.image_union]
    _ ≤ (typeTS T S '' U).ncard + (typeTS T S '' C).ncard := Set.ncard_union_le _ _
    _ ≤ (nonTrivialEqvClasses (reverseArcs T F) S).ncard + C.ncard :=
        Nat.add_le_add (Set.ncard_le_ncard hU_sub) (Set.ncard_image_le)
    _ ≤ (nonTrivialEqvClasses (reverseArcs T F) S).ncard + F.ncard :=
        Nat.add_le_add_left (ncard_typeTS_ne_reverseArcs_le T S (Set.toFinite F)) _

/-- Unspecialized equivalence-class bound (`main.tex:963`): every yes-instance `(T, S, k)` of
`Subset-FAST-Rev` on a finite tournament satisfies
`((nonTrivialEqvClasses T S).ncard : ℤ) ≤ (S.ncard : ℤ) + k + 1`. -/
theorem ncard_nonTrivialEqvClasses_le_add_of_yes [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {k : ℤ} (hyes : IsSubsetFASTRevYes T S k) :
    ((nonTrivialEqvClasses T S).ncard : ℤ) ≤ (S.ncard : ℤ) + k + 1 := by
  rw [isSubsetFASTRevYes_iff] at hyes
  obtain ⟨F, _, hFcard, hF⟩ := hyes
  rw [isSFeedbackArcSetRev_iff] at hF
  have hTF : (reverseArcs T F).IsTournament := isTournament_reverseArcs hT hF.1
  have h1 := ncard_nonTrivialEqvClasses_le_of_isSAcyclic hTF hF.2
  have h2 := ncard_nonTrivialEqvClasses_le_reverseArcs_add T S F
  omega

/-- **Soundness of Many-Types Rule (given `|S| ≤ 4 * k`)** (`\label{redrule:many_types}`,
`main.tex:950-964`): if `(T, S, k)` is a yes-instance of `Subset-FAST-Rev` on a finite tournament
with `(S.ncard : ℤ) ≤ 4 * k`, then `T` has at most `5 * k + 1` non-trivial equivalence classes
(see `many_types_sound_of_isReducedRR1To5` for the standalone RR1–RR5 form). -/
theorem many_types_sound [Finite V] {T : Digraph V} (hT : T.IsTournament) {S : Set V} {k : ℤ}
    (hS : (S.ncard : ℤ) ≤ 4 * k) (hyes : IsSubsetFASTRevYes T S k) :
    ((nonTrivialEqvClasses T S).ncard : ℤ) ≤ 5 * k + 1 := by
  have h := ncard_nonTrivialEqvClasses_le_add_of_yes hT hyes
  omega

/-- Contrapositive decision form of `\label{redrule:many_types}` (given `|S| ≤ 4 * k`): if
`5 * k + 1 < ((nonTrivialEqvClasses T S).ncard : ℤ)` while `(S.ncard : ℤ) ≤ 4 * k`, then `(T, S, k)`
is a no-instance. -/
theorem not_isSubsetFASTRevYes_of_many_types [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {k : ℤ} (hS : (S.ncard : ℤ) ≤ 4 * k)
    (hmany : 5 * k + 1 < ((nonTrivialEqvClasses T S).ncard : ℤ)) :
    ¬ IsSubsetFASTRevYes T S k :=
  fun hyes ↦ by have := many_types_sound hT hS hyes; omega

/-- Inapplicability predicate for `\label{redrule:many_types}`: it is not the case that `T` has
strictly more than `5 * k + 1` non-trivial equivalence classes. -/
def IsReducedManyTypes (T : Digraph V) (S : Set V) (k : ℤ) : Prop :=
  ¬ (5 * k + 1 < ((nonTrivialEqvClasses T S).ncard : ℤ))

lemma isReducedManyTypes_def (T : Digraph V) (S : Set V) (k : ℤ) :
    IsReducedManyTypes T S k = ¬ (5 * k + 1 < ((nonTrivialEqvClasses T S).ncard : ℤ)) := rfl

/-- **Non-Trivial Equivalence-Class Bound** (`\label{lem:ter3}`, `main.tex:972-974`): in any
instance reduced with respect to `\label{redrule:many_types}`, the number of non-trivial
equivalence classes is at most `5 * k + 1`, and if every non-trivial equivalence class has size at
most `B`, then `Sᶜ.ncard ≤ (5 * k + 1) * B`. -/
theorem ncard_nonTrivialEqvClasses_le_of_isReducedManyTypes [Finite V] {T : Digraph V}
    {S : Set V} {k : ℤ} (hred : IsReducedManyTypes T S k) :
    ((nonTrivialEqvClasses T S).ncard : ℤ) ≤ 5 * k + 1 ∧
      ∀ B : ℕ, (∀ X ∈ nonTrivialEqvClasses T S, (eqvCls T S X).ncard ≤ B) →
        (Sᶜ.ncard : ℤ) ≤ (5 * k + 1) * (B : ℤ) := by
  have hle : ((nonTrivialEqvClasses T S).ncard : ℤ) ≤ 5 * k + 1 := not_lt.mp hred
  refine ⟨hle, fun B hB ↦ ?_⟩
  cases nonempty_fintype V
  classical
  let Ns := (Set.toFinite (nonTrivialEqvClasses T S)).toFinset
  have hfin_cov : Sᶜ.toFinset = Ns.biUnion (fun X ↦ (eqvCls T S X).toFinset) := by
    ext v; simp only [Set.mem_toFinset, Set.mem_compl_iff, Finset.mem_biUnion,
      Set.Finite.mem_toFinset, mem_nonTrivialEqvClasses_iff, mem_eqvCls_iff, Ns]
    exact ⟨fun hv ↦ ⟨typeTS T S v, ⟨typeTS_subset T S v, v, hv, rfl⟩, hv, rfl⟩,
      fun ⟨_, _, hv, _⟩ ↦ hv⟩
  have hnat : Sᶜ.ncard ≤ (nonTrivialEqvClasses T S).ncard * B := by
    rw [Set.ncard_eq_toFinset_card' Sᶜ, hfin_cov]
    calc (Ns.biUnion fun X ↦ (eqvCls T S X).toFinset).card
        ≤ ∑ X ∈ Ns, ((eqvCls T S X).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _X ∈ Ns, B := by
          refine Finset.sum_le_sum fun X hX ↦ ?_
          rw [← Set.ncard_eq_toFinset_card']
          exact hB X ((Set.Finite.mem_toFinset _).mp hX)
      _ = Ns.card * B := by simp
      _ = (nonTrivialEqvClasses T S).ncard * B := by
          rw [Set.ncard_eq_toFinset_card (nonTrivialEqvClasses T S)]
  have hmul : ((nonTrivialEqvClasses T S).ncard : ℤ) * (B : ℤ) ≤ (5 * k + 1) * (B : ℤ) :=
    mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg B)
  exact Int.le_trans (by exact_mod_cast hnat) hmul

end EquivalenceClasses

/-! ### 2. Section 5.2 (Part I): Bounded-Degree Vertices and Core/Boundary Split of `Z` -/

section BoundedDegreesAndCoreZ
variable {V : Type*}

/-- Number of in-neighbors `|B ∩ N^-(v)|` of `v` within a vertex subset `B` (`main.tex:1203`). -/
noncomputable def inDegIn (T : Digraph V) (B : Set V) (v : V) : ℕ :=
  (B ∩ T.inNeighborSet v).ncard

lemma inDegIn_def (T : Digraph V) (B : Set V) (v : V) :
    inDegIn T B v = (B ∩ T.inNeighborSet v).ncard := rfl

/-- Number of out-neighbors `|B ∩ N^+(v)|` of `v` within a vertex subset `B` (`main.tex:1203`). -/
noncomputable def outDegIn (T : Digraph V) (B : Set V) (v : V) : ℕ :=
  (B ∩ T.outNeighborSet v).ncard

lemma outDegIn_def (T : Digraph V) (B : Set V) (v : V) :
    outDegIn T B v = (B ∩ T.outNeighborSet v).ncard := rfl

@[simp] theorem inDegIn_reverse (T : Digraph V) (B : Set V) (v : V) :
    inDegIn T.reverse B v = outDegIn T B v := rfl

@[simp] theorem outDegIn_reverse (T : Digraph V) (B : Set V) (v : V) :
    outDegIn T.reverse B v = inDegIn T B v := rfl

theorem inDegIn_mono [Finite V] {T : Digraph V} {B₁ B₂ : Set V} (h : B₁ ⊆ B₂) (v : V) :
    inDegIn T B₁ v ≤ inDegIn T B₂ v :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)

theorem outDegIn_mono [Finite V] {T : Digraph V} {B₁ B₂ : Set V} (h : B₁ ⊆ B₂) (v : V) :
    outDegIn T B₁ v ≤ outDegIn T B₂ v :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)

/-- In a finite tournament `T`, for any vertex `v ∉ B`, `inDegIn T B v + outDegIn T B v = B.ncard`.
-/
theorem inDegIn_add_outDegIn_of_notMem [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {B : Set V} {v : V} (hv : v ∉ B) :
    inDegIn T B v + outDegIn T B v = B.ncard := by
  have hdisj : Disjoint (B ∩ T.inNeighborSet v) (B ∩ T.outNeighborSet v) :=
    Set.disjoint_left.mpr fun b hb₁ hb₂ ↦ hT.isOriented.not_adj_symm hb₁.2 hb₂.2
  have hunion : (B ∩ T.inNeighborSet v) ∪ (B ∩ T.outNeighborSet v) = B := by
    ext b
    simp only [Set.mem_union, Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff,
      Digraph.mem_outNeighborSet_iff]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hb ↦ ?_⟩
    have hne : b ≠ v := fun heq ↦ hv (heq ▸ hb)
    exact (hT.adj_or_adj hne).imp (fun h ↦ ⟨hb, h⟩) (fun h ↦ ⟨hb, h⟩)
  rw [inDegIn_def, outDegIn_def, ← Set.ncard_union_eq hdisj, hunion]

/-- **Tournament Bounded In-Degree Bound** (`\label{lem:bounded_deg_vertices}`,
`main.tex:1023-1034`):
in any finite tournament `T`, at most `2 * d + 1` vertices have in-degree at most `d`. -/
theorem ncard_inDegree_le_bound [Fintype V] {T : Digraph V} (hT : T.IsTournament) (d : ℕ) :
    {v : V | T.inDegree v ≤ d}.ncard ≤ 2 * d + 1 := by
  classical
  let Y : Set V := {v : V | T.inDegree v ≤ d}
  let TY := T.induce Y
  have hTY : TY.IsTournament := hT.induce Y
  have hdeg_le : ∀ y : Y, TY.inDegree y ≤ d := by
    intro y
    have hle : TY.inDegree y ≤ T.inDegree y.1 := by
      rw [Digraph.inDegree_eq_ncard, Digraph.inDegree_eq_ncard]
      exact Set.ncard_le_ncard_of_injOn Subtype.val
        (fun u hu ↦ Digraph.induce_adj.mp hu) Subtype.val_injective.injOn
    exact hle.trans y.2
  have hsum : Fintype.card Y * (Fintype.card Y - 1) / 2 ≤ Fintype.card Y * d := by
    rw [← Nat.choose_two_right, ← hTY.arcCount_eq_choose_two, ← Digraph.sum_inDegree_eq_arcCount]
    calc ∑ y : Y, TY.inDegree y
        ≤ ∑ _y : Y, d := Finset.sum_le_sum fun y _ ↦ hdeg_le y
      _ = Fintype.card Y * d := by simp
  have hc_eq : Y.ncard = Fintype.card Y := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hc_eq]
  set c := Fintype.card Y
  by_contra hgt
  have hc2 : 2 * d + 2 ≤ c := by omega
  have hmul : c * (2 * d + 1) ≤ c * (c - 1) := Nat.mul_le_mul_left c (by omega)
  have hexp : c * (2 * d + 1) = 2 * (c * d) + c := by ring
  omega

/-- **Tournament Bounded Out-Degree Bound** (`\label{lem:bounded_deg_vertices}`,
`main.tex:1023-1034`):
in any finite tournament `T`, at most `2 * d + 1` vertices have out-degree at most `d`. -/
theorem ncard_outDegree_le_bound [Fintype V] {T : Digraph V} (hT : T.IsTournament) (d : ℕ) :
    {v : V | T.outDegree v ≤ d}.ncard ≤ 2 * d + 1 := by
  simpa only [Digraph.inDegree_reverse] using
    ncard_inDegree_le_bound (Digraph.isTournament_reverse_iff.mpr hT) d

/-- Subset-restricted form of `\label{lem:bounded_deg_vertices}` (in-degree): for any subset
`Z : Set V` of a finite tournament `T`, at most `2 * d + 1` vertices in `Z` have at most `d`
in-neighbors in `Z`. -/
theorem ncard_inDegIn_le_bound [Finite V] {T : Digraph V} (hT : T.IsTournament) (Z : Set V)
    (d : ℕ) : {v ∈ Z | (Z ∩ T.inNeighborSet v).ncard ≤ d}.ncard ≤ 2 * d + 1 := by
  cases nonempty_fintype V
  classical
  let TZ := T.induce Z
  have hTZ : TZ.IsTournament := hT.induce Z
  have hind_deg : ∀ z : Z, TZ.inDegree z = (Z ∩ T.inNeighborSet z.1).ncard := by
    intro z
    rw [Digraph.inDegree_eq_ncard]
    have himg : Subtype.val '' TZ.inNeighborSet z = Z ∩ T.inNeighborSet z.1 := by
      ext u; simp [TZ, and_comm]
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have himg_set : Subtype.val '' {z : Z | TZ.inDegree z ≤ d} =
      {v ∈ Z | (Z ∩ T.inNeighborSet v).ncard ≤ d} := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    refine ⟨fun ⟨u, huZ, hdeg, huv⟩ ↦ ?_, fun ⟨hvZ, hdeg⟩ ↦ ⟨v, hvZ, ?_, rfl⟩⟩
    · subst huv; exact ⟨huZ, hind_deg ⟨u, huZ⟩ ▸ hdeg⟩
    · rwa [hind_deg ⟨v, hvZ⟩]
  rw [← himg_set, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact ncard_inDegree_le_bound hTZ d

/-- Subset-restricted form of `\label{lem:bounded_deg_vertices}` (out-degree): for any subset
`Z : Set V` of a finite tournament `T`, at most `2 * d + 1` vertices in `Z` have at most `d`
out-neighbors in `Z`. -/
theorem ncard_outDegIn_le_bound [Finite V] {T : Digraph V} (hT : T.IsTournament) (Z : Set V)
    (d : ℕ) : {v ∈ Z | (Z ∩ T.outNeighborSet v).ncard ≤ d}.ncard ≤ 2 * d + 1 := by
  simpa only [Digraph.inNeighborSet_reverse] using
    ncard_inDegIn_le_bound (Digraph.isTournament_reverse_iff.mpr hT) Z d

/-- High-degree core `Z' = {v ∈ Z | inDegIn ≥ k + 1 ∧ outDegIn ≥ k + 1}` of `Z` (`main.tex:1203`).
-/
def coreZ (T : Digraph V) (Z : Set V) (k : ℤ) : Set V :=
  {v ∈ Z | k + 1 ≤ (inDegIn T Z v : ℤ) ∧ k + 1 ≤ (outDegIn T Z v : ℤ)}

lemma coreZ_def (T : Digraph V) (Z : Set V) (k : ℤ) :
    coreZ T Z k = {v ∈ Z | k + 1 ≤ (inDegIn T Z v : ℤ) ∧ k + 1 ≤ (outDegIn T Z v : ℤ)} := rfl

@[simp, grind =] theorem mem_coreZ_iff {T : Digraph V} {Z : Set V} {k : ℤ} {v : V} :
    v ∈ coreZ T Z k ↔ v ∈ Z ∧ k + 1 ≤ (inDegIn T Z v : ℤ) ∧ k + 1 ≤ (outDegIn T Z v : ℤ) := .rfl

theorem coreZ_subset (T : Digraph V) (Z : Set V) (k : ℤ) : coreZ T Z k ⊆ Z :=
  fun _ h ↦ h.1

/-- Low-degree boundary `\widetilde{Z} = Z \ Z'` (`main.tex:983, 1205`). -/
def tildeZ (T : Digraph V) (Z : Set V) (k : ℤ) : Set V :=
  Z \ coreZ T Z k

lemma tildeZ_def (T : Digraph V) (Z : Set V) (k : ℤ) :
    tildeZ T Z k = Z \ coreZ T Z k := rfl

@[simp, grind =] theorem mem_tildeZ_iff {T : Digraph V} {Z : Set V} {k : ℤ} {v : V} :
    v ∈ tildeZ T Z k ↔ v ∈ Z ∧ v ∉ coreZ T Z k := .rfl

/-- Low-in-degree subset `\widetilde{Z}_- = {v ∈ Z | inDegIn ≤ k}` (`main.tex:1208`). -/
def tildeZMinus (T : Digraph V) (Z : Set V) (k : ℤ) : Set V :=
  {v ∈ Z | (inDegIn T Z v : ℤ) ≤ k}

lemma tildeZMinus_def (T : Digraph V) (Z : Set V) (k : ℤ) :
    tildeZMinus T Z k = {v ∈ Z | (inDegIn T Z v : ℤ) ≤ k} := rfl

@[simp, grind =] theorem mem_tildeZMinus_iff {T : Digraph V} {Z : Set V} {k : ℤ} {v : V} :
    v ∈ tildeZMinus T Z k ↔ v ∈ Z ∧ (inDegIn T Z v : ℤ) ≤ k := .rfl

/-- Low-out-degree subset `\widetilde{Z}_+ = {v ∈ Z | outDegIn ≤ k}` (`main.tex:1210`). -/
def tildeZPlus (T : Digraph V) (Z : Set V) (k : ℤ) : Set V :=
  {v ∈ Z | (outDegIn T Z v : ℤ) ≤ k}

lemma tildeZPlus_def (T : Digraph V) (Z : Set V) (k : ℤ) :
    tildeZPlus T Z k = {v ∈ Z | (outDegIn T Z v : ℤ) ≤ k} := rfl

@[simp, grind =] theorem mem_tildeZPlus_iff {T : Digraph V} {Z : Set V} {k : ℤ} {v : V} :
    v ∈ tildeZPlus T Z k ↔ v ∈ Z ∧ (outDegIn T Z v : ℤ) ≤ k := .rfl

/-- Decomposition `\widetilde{Z} = \widetilde{Z}_- ∪ \widetilde{Z}_+` (`main.tex:1042, 1205`). -/
theorem tildeZ_eq_union (T : Digraph V) (Z : Set V) (k : ℤ) :
    tildeZ T Z k = tildeZMinus T Z k ∪ tildeZPlus T Z k := by
  ext v
  simp only [mem_tildeZ_iff, mem_coreZ_iff, Set.mem_union, mem_tildeZMinus_iff, mem_tildeZPlus_iff]
  constructor
  · rintro ⟨hvZ, hnot⟩
    by_cases h1 : (inDegIn T Z v : ℤ) ≤ k
    · exact .inl ⟨hvZ, h1⟩
    · refine .inr ⟨hvZ, ?_⟩
      by_contra h2
      exact hnot ⟨hvZ, by omega, by omega⟩
  · rintro (⟨hvZ, h1⟩ | ⟨hvZ, h2⟩) <;> exact ⟨hvZ, fun ⟨_, _, _⟩ ↦ by omega⟩

theorem ncard_tildeZMinus_le [Finite V] {T : Digraph V} (hT : T.IsTournament) (Z : Set V)
    {k : ℤ} (hk : 0 ≤ k) : (tildeZMinus T Z k).ncard ≤ 2 * k.toNat + 1 := by
  have heq : tildeZMinus T Z k = {v ∈ Z | (Z ∩ T.inNeighborSet v).ncard ≤ k.toNat} := by
    ext v
    simp only [mem_tildeZMinus_iff, inDegIn_def, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (Int.le_toNat hk).mpr h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, (Int.le_toNat hk).mp h2⟩⟩
  rw [heq]
  exact ncard_inDegIn_le_bound hT Z k.toNat

theorem ncard_tildeZPlus_le [Finite V] {T : Digraph V} (hT : T.IsTournament) (Z : Set V)
    {k : ℤ} (hk : 0 ≤ k) : (tildeZPlus T Z k).ncard ≤ 2 * k.toNat + 1 := by
  have heq : tildeZPlus T Z k = {v ∈ Z | (Z ∩ T.outNeighborSet v).ncard ≤ k.toNat} := by
    ext v
    simp only [mem_tildeZPlus_iff, outDegIn_def, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (Int.le_toNat hk).mpr h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, (Int.le_toNat hk).mp h2⟩⟩
  rw [heq]
  exact ncard_outDegIn_le_bound hT Z k.toNat

/-- **Boundary `4 * k + 2` Cardinality Bound** (`\label{lem:bounded_deg_vertices1}`,
`main.tex:1038-1040`):
for `0 ≤ k` in any finite tournament `T`, `((tildeZ T Z k).ncard : ℤ) ≤ 4 * k + 2`. -/
theorem ncard_tildeZ_le [Finite V] {T : Digraph V} (hT : T.IsTournament) (Z : Set V)
    {k : ℤ} (hk : 0 ≤ k) : ((tildeZ T Z k).ncard : ℤ) ≤ 4 * k + 2 := by
  have hun : (tildeZ T Z k).ncard ≤ (tildeZMinus T Z k).ncard + (tildeZPlus T Z k).ncard := by
    rw [tildeZ_eq_union]; exact Set.ncard_union_le _ _
  have h1 := ncard_tildeZMinus_le hT Z hk
  have h2 := ncard_tildeZPlus_le hT Z hk
  have hd : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  have hnat : (tildeZ T Z k).ncard ≤ 4 * k.toNat + 2 := by omega
  have hint : ((tildeZ T Z k).ncard : ℤ) ≤ 4 * (k.toNat : ℤ) + 2 := by exact_mod_cast hnat
  omega

/-- Lower bound on `(coreZ T Z k).ncard` deduced from `\label{lem:bounded_deg_vertices1}`
(`main.tex:1151`). -/
theorem ncard_coreZ_ge_of_ncard_ge [Finite V] {T : Digraph V} (hT : T.IsTournament) (Z : Set V)
    {k : ℤ} (hk : 0 ≤ k) :
    (Z.ncard : ℤ) - (4 * k + 2) ≤ ((coreZ T Z k).ncard : ℤ) := by
  have hpart : coreZ T Z k ∪ tildeZ T Z k = Z := by
    ext x
    simp only [Set.mem_union, tildeZ_def, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hc ↦ coreZ_subset T Z k hc) And.left,
      fun hx ↦ (em (x ∈ coreZ T Z k)).imp id fun hn ↦ ⟨hx, hn⟩⟩
  have hdisj : Disjoint (coreZ T Z k) (tildeZ T Z k) := disjoint_sdiff_self_right
  have hsum : (coreZ T Z k).ncard + (tildeZ T Z k).ncard = Z.ncard := by
    rw [← Set.ncard_union_eq hdisj, hpart]
  have ht := ncard_tildeZ_le hT Z hk
  omega

end BoundedDegreesAndCoreZ

end Papers.arxiv_2503_07208
