module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Tight analysis of the
   primal-dual method for edge-covering pliable set families", arXiv:2504.03910,
   https://arxiv.org/abs/2504.03910. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03910.ShortcutTree
public import Papers.arxiv_2504_03910.WGMV
public import Papers.arxiv_2504_03910.WhiteChain

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Shortcut Tree Construction, Lemma `l:pliable`, Lemma `l:2C`, and Theorem `t:1`

Formalization of the shortcut black-white tree construction (`main.tex:438-464`), Lemma `l:pliable`
(`main.tex:513-521`, proved at `main.tex:670-679`), Lemma `l:2C` (`main.tex:359-365`), and
Theorem `t:1` (`main.tex:164-167`) of `arXiv:2504.03910`.

* `shortcutTree`: black-white rooted tree obtained from `augLaminar ℒ₀` by shortcutting every
  maximal white chain into a single weighted edge.
* `shortcutTree_badPair_properties`: Lemma `l:pliable` (`main.tex:513-521`).
* `core_degree_sum_le_seven_mul_card_sub_two` & `core_degree_sum_le_seven_mul_card`:
  Lemma `l:2C` (`main.tex:359-365`).
* `theorem_1_gammaPliable_seven_approx`: Theorem `t:1` (`main.tex:164-167`), establishing the
  7-approximation ratio of the WGMV algorithm for $\gamma$-pliable set families.
-/

public section

namespace Papers.arxiv_2504_03910

open Finset

variable {V E : Type*}

section SetEdgeWeight

/-- Auxiliary weight of a set `S` in `ℒ₀` (`0` outside `ℒ₀`), avoiding `.attach` in sums. -/
noncomputable def setEdgeWeight [DecidableEq V] {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)} (hwit : IsWitnessFamily ends I ℱ ℒ₀) (S : Finset V) : ℕ := by
  classical
  exact if h : S ∈ ℒ₀ then edgeWeight ends (cores ℱ) (edgeOfSet hwit S h) else 0

/-- Evaluation of `setEdgeWeight` on `S ∈ ℒ₀`. -/
theorem setEdgeWeight_of_mem [DecidableEq V] {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)} (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    {S : Finset V} (hS : S ∈ ℒ₀) :
    setEdgeWeight hwit S = edgeWeight ends (cores ℱ) (edgeOfSet hwit S hS) := by
  classical
  simp [setEdgeWeight, hS]

/-- Sum of `setEdgeWeight` over `ℒ₀` equals the total core degree sum. -/
theorem sum_setEdgeWeight_eq_sum_cutDeg [DecidableEq V] {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)} (hwit : IsWitnessFamily ends I ℱ ℒ₀) :
    ∑ S ∈ ℒ₀, setEdgeWeight hwit S = ∑ C ∈ cores ℱ, cutDeg ends I C := by
  rw [sum_cutDeg_eq_sum_edgeWeight, sum_edges_eq_sum_laminar hwit (edgeWeight ends (cores ℱ))]
  rw [← Finset.sum_attach ℒ₀ (setEdgeWeight hwit)]
  refine Finset.sum_congr rfl fun S _ ↦ setEdgeWeight_of_mem hwit S.2

end SetEdgeWeight

section ShortcutConstruction

variable [Fintype V] [DecidableEq V]

/-- A set `S` is a **chain node** if it lies in `ℒ₀`, is white in `augLaminar ℒ₀`, and has
exactly one child in `augLaminar ℒ₀` (`main.tex:438-445`). -/
def IsChainNode (ℱ ℒ₀ : Finset (Finset V)) (S : Finset V) : Prop :=
  S ∈ ℒ₀ ∧ IsWhiteSet ℱ (augLaminar ℒ₀) S ∧ #(laminarChildren (augLaminar ℒ₀) S) = 1

/-- Semantic characterization of `IsChainNode`. -/
theorem isChainNode_iff {ℱ ℒ₀ : Finset (Finset V)} {S : Finset V} :
    IsChainNode ℱ ℒ₀ S ↔
      S ∈ ℒ₀ ∧ IsWhiteSet ℱ (augLaminar ℒ₀) S ∧ #(laminarChildren (augLaminar ℒ₀) S) = 1 := by rfl

/-- The nodes of the shortcut tree: all sets in `augLaminar ℒ₀` except chain nodes. -/
noncomputable def shortcutNodes (ℱ ℒ₀ : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact (augLaminar ℒ₀).filter fun S ↦ ¬ IsChainNode ℱ ℒ₀ S

/-- Membership in `shortcutNodes`. -/
theorem mem_shortcutNodes {ℱ ℒ₀ : Finset (Finset V)} {S : Finset V} :
    S ∈ shortcutNodes ℱ ℒ₀ ↔ S ∈ augLaminar ℒ₀ ∧ ¬ IsChainNode ℱ ℒ₀ S := by
  classical
  simp [shortcutNodes]

/-- `shortcutNodes ℱ ℒ₀ ⊆ augLaminar ℒ₀`. -/
theorem shortcutNodes_subset_augLaminar (ℱ ℒ₀ : Finset (Finset V)) :
    shortcutNodes ℱ ℒ₀ ⊆ augLaminar ℒ₀ := by
  intro S hS
  exact (mem_shortcutNodes.mp hS).1

/-- `Finset.univ ∈ shortcutNodes ℱ ℒ₀` whenever `univ ∉ ℒ₀`. -/
theorem univ_mem_shortcutNodes (ℱ : Finset (Finset V)) {ℒ₀ : Finset (Finset V)}
    (hnu : Finset.univ ∉ ℒ₀) :
    Finset.univ ∈ shortcutNodes ℱ ℒ₀ :=
  mem_shortcutNodes.mpr ⟨univ_mem_augLaminar ℒ₀, fun h ↦ hnu (isChainNode_iff.mp h).1⟩

/-- `shortcutNodes ℱ ℒ₀` is laminar whenever `ℒ₀` is laminar. -/
theorem isLaminar_shortcutNodes (ℱ : Finset (Finset V)) {ℒ₀ : Finset (Finset V)}
    (hlam : IsLaminar ℒ₀) :
    IsLaminar (shortcutNodes ℱ ℒ₀) :=
  isLaminar_iff.mpr fun _ hA _ hB ↦
    hlam.of_augLaminar.nestedOrDisjoint
      (shortcutNodes_subset_augLaminar ℱ ℒ₀ hA)
      (shortcutNodes_subset_augLaminar ℱ ℒ₀ hB)

/-- Every leaf of `augLaminar ℒ₀` is black when `ℱ` is nonempty and `ℒ₀ ⊆ ℱ` with `ℱ` pliable. -/
theorem augLaminar_leaf_isBlack {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    {S : Finset V} (hS : S ∈ augLaminar ℒ₀) (hleaf : laminarChildren (augLaminar ℒ₀) S = ∅) :
    IsBlackSet ℱ (augLaminar ℒ₀) S := by
  have hne_all : ∀ T ∈ augLaminar ℒ₀, T ≠ Finset.univ → T.Nonempty := by
    intro T hT hTnu
    rcases mem_augLaminar.mp hT with h | h
    · exact False.elim (hTnu h)
    · exact hℱ.nonempty_of_mem (hsub h)
  have hcore_in : ∃ C ∈ cores ℱ, C ⊆ S := by
    rcases mem_augLaminar.mp hS with rfl | hS₀
    · obtain ⟨C, hC⟩ := cores_nonempty_iff.mpr hℱne
      exact ⟨C, hC, Finset.subset_univ C⟩
    · exact exists_core_subset (hsub hS₀)
  obtain ⟨C, hC, hCS⟩ := hcore_in
  have hCne := hℱ.nonempty_of_mem (cores_subset ℱ hC)
  have hOspec := owner_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hCne
  have hO_le : owner (augLaminar ℒ₀) C ⊆ S := hOspec.2.2 S hS hCS
  have hO_eq : owner (augLaminar ℒ₀) C = S := by
    by_contra hne
    have hlt : owner (augLaminar ℒ₀) C ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hO_le, hne⟩
    obtain ⟨ch, hch, _⟩ :=
      exists_child_superset hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hne_all hS hOspec.1 hlt
    rw [hleaf] at hch
    exact Finset.notMem_empty ch hch
  exact isBlackSet_iff.mpr ⟨hS, C, hC, hO_eq⟩

/-- The set of laminar sets `X ∈ ℒ₀` belonging to the shortcut edge starting at `S₀`:
all `X ∈ ℒ₀` with `S₀ ⊆ X ⊂ laminarParent (shortcutNodes ℱ ℒ₀) S₀`. -/
noncomputable def edgeChainSets (ℱ ℒ₀ : Finset (Finset V)) (S₀ : Finset V) :
    Finset (Finset V) := by
  classical
  exact ℒ₀.filter fun X ↦ S₀ ⊆ X ∧ X ⊂ laminarParent (shortcutNodes ℱ ℒ₀) S₀

/-- Membership in `edgeChainSets`. -/
theorem mem_edgeChainSets {ℱ ℒ₀ : Finset (Finset V)} {S₀ X : Finset V} :
    X ∈ edgeChainSets ℱ ℒ₀ S₀ ↔
      X ∈ ℒ₀ ∧ S₀ ⊆ X ∧ X ⊂ laminarParent (shortcutNodes ℱ ℒ₀) S₀ := by
  classical
  simp [edgeChainSets]

/-- `edgeChainSets ℱ ℒ₀ S₀ ⊆ ℒ₀`. -/
theorem edgeChainSets_subset {ℱ ℒ₀ : Finset (Finset V)} {S₀ : Finset V} :
    edgeChainSets ℱ ℒ₀ S₀ ⊆ ℒ₀ := fun _ hX ↦ (mem_edgeChainSets.mp hX).1

/-- Every `X ∈ edgeChainSets ℱ ℒ₀ S₀` with `X ≠ S₀` is a chain node. -/
theorem isChainNode_of_mem_edgeChainSets_ne {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    {S₀ X : Finset V} (hS₀ : S₀ ∈ shortcutNodes ℱ ℒ₀) (hS₀nu : S₀ ≠ Finset.univ)
    (hX : X ∈ edgeChainSets ℱ ℒ₀ S₀) (hXne : X ≠ S₀) :
    IsChainNode ℱ ℒ₀ X := by
  obtain ⟨hX₀, hS₀X, hXP⟩ := mem_edgeChainSets.mp hX
  have hS₀₀ : S₀ ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hS₀).1).resolve_left hS₀nu
  have hS₀ne : S₀.Nonempty := hℱ.nonempty_of_mem (hsub hS₀₀)
  have hnu : Finset.univ ∉ ℒ₀ := fun h ↦ hℱ.univ_notMem (hsub h)
  have hpar := laminarParent_spec (isLaminar_shortcutNodes ℱ hlam)
    (univ_mem_shortcutNodes ℱ hnu) hS₀ne hS₀nu
  by_contra hnot
  have hXsh : X ∈ shortcutNodes ℱ ℒ₀ :=
    mem_shortcutNodes.mpr ⟨mem_augLaminar.mpr (Or.inr hX₀), hnot⟩
  have hS₀ltX : S₀ ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨hS₀X, Ne.symm hXne⟩
  have hPleX : laminarParent (shortcutNodes ℱ ℒ₀) S₀ ⊆ X := hpar.2.2 X hXsh hS₀ltX
  exact (Finset.ssubset_iff_subset_ne.mp hXP).2 (Finset.Subset.antisymm hXP.subset hPleX)

/-- Any shortcut node contained in `X ∈ edgeChainSets ℱ ℒ₀ S₀` must be contained in `S₀`. -/
private theorem shortcut_subset_of_subset_edgeChainSets {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    {S₀ : Finset V} (hS₀ : S₀ ∈ shortcutNodes ℱ ℒ₀) (hS₀nu : S₀ ≠ Finset.univ) :
    ∀ n : ℕ, ∀ X ∈ edgeChainSets ℱ ℒ₀ S₀, #X ≤ n →
      ∀ S' ∈ shortcutNodes ℱ ℒ₀, S' ⊆ X → S' ⊆ S₀ := by
  have hne_all : ∀ T ∈ augLaminar ℒ₀, T ≠ Finset.univ → T.Nonempty := by
    intro T hT hTnu
    rcases mem_augLaminar.mp hT with h | h
    · exact False.elim (hTnu h)
    · exact hℱ.nonempty_of_mem (hsub h)
  intro n
  induction n with
  | zero =>
    intro X hX h0
    have hXne : X.Nonempty := hℱ.nonempty_of_mem (hsub (mem_edgeChainSets.mp hX).1)
    have hpos : 0 < #X := Finset.card_pos.mpr hXne
    omega
  | succ n ih =>
    intro X hX hcard S' hS' hS'X
    by_cases hXS₀ : X = S₀
    · exact hXS₀ ▸ hS'X
    · have hchN := isChainNode_of_mem_edgeChainSets_ne hℱ hlam hsub hS₀ hS₀nu hX hXS₀
      obtain ⟨hX₀, _, hch1⟩ := isChainNode_iff.mp hchN
      obtain ⟨ch, huniq⟩ := Finset.card_eq_one.mp hch1
      have hS₀ltX : S₀ ⊂ X :=
        Finset.ssubset_iff_subset_ne.mpr ⟨(mem_edgeChainSets.mp hX).2.1, Ne.symm hXS₀⟩
      obtain ⟨ch₁, hch₁, hS₀ch₁⟩ :=
        exists_child_superset hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hne_all
          (mem_augLaminar.mpr (Or.inr hX₀)) (mem_shortcutNodes.mp hS₀).1 hS₀ltX
      rw [huniq, mem_singleton] at hch₁
      rw [hch₁] at hS₀ch₁
      have hch_mem : ch ∈ laminarChildren (augLaminar ℒ₀) X :=
        huniq.symm ▸ mem_singleton_self ch
      obtain ⟨hch_aug, hchnu, hchpar⟩ := mem_laminarChildren.mp hch_mem
      have hch₀ : ch ∈ ℒ₀ := (mem_augLaminar.mp hch_aug).resolve_left hchnu
      have hch_lt_X : ch ⊂ X :=
        hchpar ▸ (laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
          (hℱ.nonempty_of_mem (hsub hch₀)) hchnu).2.1
      have hch_ec : ch ∈ edgeChainSets ℱ ℒ₀ S₀ :=
        mem_edgeChainSets.mpr ⟨hch₀, hS₀ch₁, hch_lt_X.trans (mem_edgeChainSets.mp hX).2.2⟩
      have hS'neX : S' ≠ X := fun h ↦ (mem_shortcutNodes.mp hS').2 (h ▸ hchN)
      have hS'ltX : S' ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨hS'X, hS'neX⟩
      obtain ⟨ch₂, hch₂, hS'ch₂⟩ :=
        exists_child_superset hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hne_all
          (mem_augLaminar.mpr (Or.inr hX₀)) (mem_shortcutNodes.mp hS').1 hS'ltX
      rw [huniq, mem_singleton] at hch₂
      rw [hch₂] at hS'ch₂
      have hcard_lt : #ch < #X := Finset.card_lt_card hch_lt_X
      exact ih ch hch_ec (by omega) S' hS' hS'ch₂

/-- Any shortcut node contained in `X ∈ edgeChainSets ℱ ℒ₀ S₀` is contained in `S₀`. -/
theorem shortcut_subset_of_mem_edgeChainSets {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    {S₀ X S' : Finset V} (hS₀ : S₀ ∈ shortcutNodes ℱ ℒ₀) (hS₀nu : S₀ ≠ Finset.univ)
    (hX : X ∈ edgeChainSets ℱ ℒ₀ S₀) (hS' : S' ∈ shortcutNodes ℱ ℒ₀) (hS'X : S' ⊆ X) :
    S' ⊆ S₀ :=
  shortcut_subset_of_subset_edgeChainSets hℱ hlam hsub hS₀ hS₀nu #X X hX le_rfl S' hS' hS'X

/-- Distinct shortcut edges have disjoint `edgeChainSets`. -/
theorem edgeChainSets_disjoint {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    {S₁ S₂ : Finset V} (hS₁ : S₁ ∈ shortcutNodes ℱ ℒ₀) (hS₁nu : S₁ ≠ Finset.univ)
    (hS₂ : S₂ ∈ shortcutNodes ℱ ℒ₀) (hS₂nu : S₂ ≠ Finset.univ) (hne : S₁ ≠ S₂) :
    Disjoint (edgeChainSets ℱ ℒ₀ S₁) (edgeChainSets ℱ ℒ₀ S₂) := by
  rw [Finset.disjoint_left]
  intro X hX₁ hX₂
  have h12 : S₂ ⊆ S₁ :=
    shortcut_subset_of_subset_edgeChainSets hℱ hlam hsub hS₁ hS₁nu #X X hX₁ le_rfl S₂ hS₂
      (mem_edgeChainSets.mp hX₂).2.1
  have h21 : S₁ ⊆ S₂ :=
    shortcut_subset_of_subset_edgeChainSets hℱ hlam hsub hS₂ hS₂nu #X X hX₂ le_rfl S₁ hS₁
      (mem_edgeChainSets.mp hX₁).2.1
  exact hne (Finset.Subset.antisymm h21 h12)

/-- Every set `X ∈ ℒ₀` belongs to `edgeChainSets ℱ ℒ₀ S₀` for some non-root shortcut node `S₀`. -/
theorem exists_edgeChainSets_mem {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ) :
    ∀ X ∈ ℒ₀, ∃ S₀ ∈ shortcutNodes ℱ ℒ₀, S₀ ≠ Finset.univ ∧ X ∈ edgeChainSets ℱ ℒ₀ S₀ := by
  have hnu : Finset.univ ∉ ℒ₀ := fun h ↦ hℱ.univ_notMem (hsub h)
  suffices ∀ n : ℕ, ∀ X ∈ ℒ₀, #X ≤ n →
      ∃ S₀ ∈ shortcutNodes ℱ ℒ₀, S₀ ≠ Finset.univ ∧ X ∈ edgeChainSets ℱ ℒ₀ S₀ from
    fun X hX ↦ this #X X hX le_rfl
  intro n
  induction n with
  | zero =>
    intro X hX h0
    have hpos : 0 < #X := Finset.card_pos.mpr (hℱ.nonempty_of_mem (hsub hX))
    omega
  | succ n ih =>
    intro X hX hcard
    have hXnu : X ≠ Finset.univ := fun h ↦ hnu (h ▸ hX)
    by_cases hchN : IsChainNode ℱ ℒ₀ X
    · obtain ⟨_, _, hch1⟩ := isChainNode_iff.mp hchN
      obtain ⟨ch, huniq⟩ := Finset.card_eq_one.mp hch1
      have hch_mem : ch ∈ laminarChildren (augLaminar ℒ₀) X :=
        huniq.symm ▸ mem_singleton_self ch
      obtain ⟨hch_aug, hchnu, hchpar⟩ := mem_laminarChildren.mp hch_mem
      have hch₀ : ch ∈ ℒ₀ := (mem_augLaminar.mp hch_aug).resolve_left hchnu
      have hchne : ch.Nonempty := hℱ.nonempty_of_mem (hsub hch₀)
      have hch_lt_X : ch ⊂ X :=
        hchpar ▸ (laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hchne hchnu).2.1
      have hcard_lt : #ch < #X := Finset.card_lt_card hch_lt_X
      obtain ⟨S₀, hS₀, hS₀nu, hch_ec⟩ := ih ch hch₀ (by omega)
      obtain ⟨_, hS₀ch, hchP⟩ := mem_edgeChainSets.mp hch_ec
      have hS₀₀ : S₀ ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hS₀).1).resolve_left hS₀nu
      have hpar := laminarParent_spec (isLaminar_shortcutNodes ℱ hlam)
        (univ_mem_shortcutNodes ℱ hnu) (hℱ.nonempty_of_mem (hsub hS₀₀)) hS₀nu
      let P := laminarParent (shortcutNodes ℱ ℒ₀) S₀
      have hP_aug : P ∈ augLaminar ℒ₀ := (mem_shortcutNodes.mp hpar.1).1
      have hX_aug : X ∈ augLaminar ℒ₀ := mem_augLaminar.mpr (Or.inr hX)
      have hnod := hlam.of_augLaminar.nestedOrDisjoint hX_aug hP_aug
      rw [Finset.nestedOrDisjoint_def] at hnod
      have hXP : X ⊂ P := by
        have hXneP : X ≠ P := fun h ↦ by
          rw [h] at hchN
          exact (mem_shortcutNodes.mp hpar.1).2 hchN
        rcases hnod with h1 | h2 | h3
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, hXneP⟩
        · exfalso
          have hPltX : P ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨h2, Ne.symm hXneP⟩
          have hne_all : ∀ T ∈ augLaminar ℒ₀, T ≠ Finset.univ → T.Nonempty := by
            intro T hT hTnu
            rcases mem_augLaminar.mp hT with h | h
            · exact False.elim (hTnu h)
            · exact hℱ.nonempty_of_mem (hsub h)
          obtain ⟨ch', hch', hPch'⟩ :=
            exists_child_superset hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hne_all
              hX_aug hP_aug hPltX
          rw [huniq, mem_singleton] at hch'
          rw [hch'] at hPch'
          exact (Finset.ssubset_iff_subset_ne.mp hchP).2 (Finset.Subset.antisymm hchP.subset hPch')
        · exfalso
          obtain ⟨v, hv⟩ := hchne
          exact Finset.disjoint_left.mp h3 (hch_lt_X.subset hv) (hchP.subset hv)
      exact ⟨S₀, hS₀, hS₀nu, mem_edgeChainSets.mpr ⟨hX, hS₀ch.trans hch_lt_X.subset, hXP⟩⟩
    · have hXsh : X ∈ shortcutNodes ℱ ℒ₀ :=
        mem_shortcutNodes.mpr ⟨mem_augLaminar.mpr (Or.inr hX), hchN⟩
      have hpar := laminarParent_spec (isLaminar_shortcutNodes ℱ hlam)
        (univ_mem_shortcutNodes ℱ hnu) (hℱ.nonempty_of_mem (hsub hX)) hXnu
      exact ⟨X, hXsh, hXnu, mem_edgeChainSets.mpr ⟨hX, Subset.rfl, hpar.2.1⟩⟩

/-- Underlying rooted tree of `shortcutTree` on `shortcutNodes ℱ ℒ₀`. -/
private noncomputable def shortcutRootedTree {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ) : RootedTree (Finset V) where
  nodes := shortcutNodes ℱ ℒ₀
  root := Finset.univ
  parent := laminarParent (shortcutNodes ℱ ℒ₀)
  depth S := Fintype.card V - #S
  root_mem := univ_mem_shortcutNodes ℱ (fun h ↦ hℱ.univ_notMem (hsub h))
  parent_mem := by
    intro S hS hSnu
    have hS₀ : S ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hS).1).resolve_left hSnu
    have hnu : Finset.univ ∉ ℒ₀ := fun h ↦ hℱ.univ_notMem (hsub h)
    exact (laminarParent_spec (isLaminar_shortcutNodes ℱ hlam) (univ_mem_shortcutNodes ℱ hnu)
      (hℱ.nonempty_of_mem (hsub hS₀)) hSnu).1
  depth_parent_lt := by
    intro S hS hSnu
    have hS₀ : S ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hS).1).resolve_left hSnu
    have hnu : Finset.univ ∉ ℒ₀ := fun h ↦ hℱ.univ_notMem (hsub h)
    have hlt := (laminarParent_spec (isLaminar_shortcutNodes ℱ hlam) (univ_mem_shortcutNodes ℱ hnu)
      (hℱ.nonempty_of_mem (hsub hS₀)) hSnu).2.1
    have hcard_lt : #S < #(laminarParent (shortcutNodes ℱ ℒ₀) S) := Finset.card_lt_card hlt
    have hcard_le : #(laminarParent (shortcutNodes ℱ ℒ₀) S) ≤ Fintype.card V :=
      Finset.card_le_univ _
    omega

/-- The shortcut `BlackWhiteTree` constructed from a laminar witness family `ℒ₀` of a nonempty
pliable family `ℱ` (`main.tex:438-454`). -/
noncomputable def shortcutTree {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) : BlackWhiteTree (Finset V) where
  toRootedTree := shortcutRootedTree hℱ hlam hwit.subset
  isBlack := { S | IsBlackSet ℱ (augLaminar ℒ₀) S }
  weight S₀ := ∑ S ∈ edgeChainSets ℱ ℒ₀ S₀, setEdgeWeight hwit S
  leaf_black := by
    intro P hPleaf
    obtain ⟨hPsh, hPch⟩ := RootedTree.mem_leaves.mp hPleaf
    have hPaug : P ∈ augLaminar ℒ₀ := (mem_shortcutNodes.mp hPsh).1
    have haug_leaf : laminarChildren (augLaminar ℒ₀) P = ∅ := by
      by_contra hne
      obtain ⟨ch, hch⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨hch_aug, hchnu, hchpar⟩ := mem_laminarChildren.mp hch
      have hch₀ : ch ∈ ℒ₀ := (mem_augLaminar.mp hch_aug).resolve_left hchnu
      have hch_lt_P : ch ⊂ P :=
        hchpar ▸ (laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
          (hℱ.nonempty_of_mem (hwit.subset hch₀)) hchnu).2.1
      obtain ⟨S₀, hS₀, hS₀nu, hch_ec⟩ := exists_edgeChainSets_mem hℱ hlam hwit.subset ch hch₀
      have hS₀_lt_P : S₀ ⊂ P :=
        Finset.ssubset_of_subset_of_ssubset (mem_edgeChainSets.mp hch_ec).2.1 hch_lt_P
      have hnu : Finset.univ ∉ ℒ₀ := fun h ↦ hℱ.univ_notMem (hwit.subset h)
      have hne_sh : ∀ T ∈ shortcutNodes ℱ ℒ₀, T ≠ Finset.univ → T.Nonempty := by
        intro T hT hTnu
        have hT₀ : T ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hT).1).resolve_left hTnu
        exact hℱ.nonempty_of_mem (hwit.subset hT₀)
      obtain ⟨C, hC, _⟩ :=
        exists_child_superset (isLaminar_shortcutNodes ℱ hlam) (univ_mem_shortcutNodes ℱ hnu) hne_sh
          hPsh hS₀ hS₀_lt_P
      obtain ⟨hCsh, hCnu, hCpar⟩ := mem_laminarChildren.mp hC
      have hCin : C ∈ (shortcutRootedTree hℱ hlam hwit.subset).children P :=
        RootedTree.mem_children.mpr ⟨hCsh, hCnu, hCpar⟩
      rw [hPch] at hCin
      exact Finset.notMem_empty C hCin
    exact augLaminar_leaf_isBlack hℱ hℱne hlam hwit.subset hPaug haug_leaf
  one_child_black := by
    intro P hPsh hPnu hch1
    by_contra hPnotB
    have hPaug : P ∈ augLaminar ℒ₀ := (mem_shortcutNodes.mp hPsh).1
    have hP₀ : P ∈ ℒ₀ := (mem_augLaminar.mp hPaug).resolve_left hPnu
    have hPw : IsWhiteSet ℱ (augLaminar ℒ₀) P := isWhiteSet_iff.mpr ⟨hPaug, hPnotB⟩
    have hne1 : #(laminarChildren (augLaminar ℒ₀) P) ≠ 1 :=
      fun h1 ↦ (mem_shortcutNodes.mp hPsh).2 (isChainNode_iff.mpr ⟨hP₀, hPw, h1⟩)
    have hne0 : #(laminarChildren (augLaminar ℒ₀) P) ≠ 0 := by
      intro h0
      exact hPnotB (augLaminar_leaf_isBlack hℱ hℱne hlam hwit.subset hPaug
        (Finset.card_eq_zero.mp h0))
    have hge2 : 1 < #(laminarChildren (augLaminar ℒ₀) P) := by omega
    obtain ⟨ch₁, hch₁, ch₂, hch₂, hne_ch⟩ := Finset.one_lt_card.mp hge2
    have hchild_to_sh : ∀ ch ∈ laminarChildren (augLaminar ℒ₀) P,
        ∃ S ∈ shortcutNodes ℱ ℒ₀, S ≠ Finset.univ ∧ S ⊆ ch ∧
          laminarParent (shortcutNodes ℱ ℒ₀) S = P := by
      intro ch hch
      obtain ⟨hch_aug, hchnu, hchpar⟩ := mem_laminarChildren.mp hch
      have hch₀ : ch ∈ ℒ₀ := (mem_augLaminar.mp hch_aug).resolve_left hchnu
      have hch_lt_P : ch ⊂ P :=
        hchpar ▸ (laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
          (hℱ.nonempty_of_mem (hwit.subset hch₀)) hchnu).2.1
      obtain ⟨S, hS, hSnu, hch_ec⟩ := exists_edgeChainSets_mem hℱ hlam hwit.subset ch hch₀
      have hS₀ : S ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hS).1).resolve_left hSnu
      have hnu : Finset.univ ∉ ℒ₀ := fun h ↦ hℱ.univ_notMem (hwit.subset h)
      have hSpar := laminarParent_spec (isLaminar_shortcutNodes ℱ hlam)
        (univ_mem_shortcutNodes ℱ hnu) (hℱ.nonempty_of_mem (hwit.subset hS₀)) hSnu
      have hS_lt_P : S ⊂ P :=
        Finset.ssubset_of_subset_of_ssubset (mem_edgeChainSets.mp hch_ec).2.1 hch_lt_P
      have hQ_le_P : laminarParent (shortcutNodes ℱ ℒ₀) S ⊆ P := hSpar.2.2 P hPsh hS_lt_P
      have hQ_ge_P : P ⊆ laminarParent (shortcutNodes ℱ ℒ₀) S := by
        have hchpar_spec := laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
          (hℱ.nonempty_of_mem (hwit.subset hch₀)) hchnu
        rw [hchpar] at hchpar_spec
        exact hchpar_spec.2.2 _ (mem_shortcutNodes.mp hSpar.1).1 (mem_edgeChainSets.mp hch_ec).2.2
      exact ⟨S, hS, hSnu, (mem_edgeChainSets.mp hch_ec).2.1,
        Finset.Subset.antisymm hQ_le_P hQ_ge_P⟩
    obtain ⟨S₁, hS₁, hS₁nu, hS₁ch₁, hS₁par⟩ := hchild_to_sh ch₁ hch₁
    obtain ⟨S₂, hS₂, hS₂nu, hS₂ch₂, hS₂par⟩ := hchild_to_sh ch₂ hch₂
    have hdisj : Disjoint ch₁ ch₂ := by
      obtain ⟨hch₁_aug, hch₁nu, hch₁par⟩ := mem_laminarChildren.mp hch₁
      obtain ⟨hch₂_aug, hch₂nu, hch₂par⟩ := mem_laminarChildren.mp hch₂
      have hch₁₀ : ch₁ ∈ ℒ₀ := (mem_augLaminar.mp hch₁_aug).resolve_left hch₁nu
      have hch₂₀ : ch₂ ∈ ℒ₀ := (mem_augLaminar.mp hch₂_aug).resolve_left hch₂nu
      have hnod := hlam.nestedOrDisjoint hch₁₀ hch₂₀
      rw [Finset.nestedOrDisjoint_def] at hnod
      rcases hnod with h12 | h21 | h3
      · exfalso
        have hlt : ch₁ ⊂ ch₂ := Finset.ssubset_iff_subset_ne.mpr ⟨h12, hne_ch⟩
        have hch₁par_spec := laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
          (hℱ.nonempty_of_mem (hwit.subset hch₁₀)) hch₁nu
        rw [hch₁par] at hch₁par_spec
        have hPle := hch₁par_spec.2.2 ch₂ hch₂_aug hlt
        have hch₂ltP := hch₂par ▸ (laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
          (hℱ.nonempty_of_mem (hwit.subset hch₂₀)) hch₂nu).2.1
        exact (Finset.ssubset_iff_subset_ne.mp hch₂ltP).2
          (Finset.Subset.antisymm hch₂ltP.subset hPle)
      · exfalso
        have hlt : ch₂ ⊂ ch₁ := Finset.ssubset_iff_subset_ne.mpr ⟨h21, Ne.symm hne_ch⟩
        have hch₂par_spec := laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
          (hℱ.nonempty_of_mem (hwit.subset hch₂₀)) hch₂nu
        rw [hch₂par] at hch₂par_spec
        have hPle := hch₂par_spec.2.2 ch₁ hch₁_aug hlt
        have hch₁ltP := hch₁par ▸ (laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
          (hℱ.nonempty_of_mem (hwit.subset hch₁₀)) hch₁nu).2.1
        exact (Finset.ssubset_iff_subset_ne.mp hch₁ltP).2
          (Finset.Subset.antisymm hch₁ltP.subset hPle)
      · exact h3
    have hS₁neS₂ : S₁ ≠ S₂ := by
      intro heq
      subst heq
      have hS₁₀ : S₁ ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hS₁).1).resolve_left hS₁nu
      obtain ⟨v, hv⟩ := hℱ.nonempty_of_mem (hwit.subset hS₁₀)
      exact Finset.disjoint_left.mp hdisj (hS₁ch₁ hv) (hS₂ch₂ hv)
    have h1lt : 1 < #((shortcutRootedTree hℱ hlam hwit.subset).children P) :=
      Finset.one_lt_card.mpr ⟨S₁, RootedTree.mem_children.mpr ⟨hS₁, hS₁nu, hS₁par⟩,
        S₂, RootedTree.mem_children.mpr ⟨hS₂, hS₂nu, hS₂par⟩, hS₁neS₂⟩
    omega

/-- Basic projection lemmas for `shortcutTree`. -/
theorem shortcutTree_nodes {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) :
    (shortcutTree hℱ hℱne hlam hwit).nodes = shortcutNodes ℱ ℒ₀ := by rfl

/-- `shortcutTree` root is `Finset.univ`. -/
theorem shortcutTree_root {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) :
    (shortcutTree hℱ hℱne hlam hwit).root = Finset.univ := by rfl

/-- `shortcutTree` parent is `laminarParent (shortcutNodes ℱ ℒ₀)`. -/
theorem shortcutTree_parent {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) :
    (shortcutTree hℱ hℱne hlam hwit).parent = laminarParent (shortcutNodes ℱ ℒ₀) := by rfl

/-- `shortcutTree` blackness set is `{ S | IsBlackSet ℱ (augLaminar ℒ₀) S }`. -/
theorem shortcutTree_mem_isBlack {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) {S : Finset V} :
    S ∈ (shortcutTree hℱ hℱne hlam hwit).isBlack ↔ IsBlackSet ℱ (augLaminar ℒ₀) S := by rfl

/-- `shortcutTree` edge weight is the sum of `setEdgeWeight` over `edgeChainSets`. -/
theorem shortcutTree_weight {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (S₀ : Finset V) :
    (shortcutTree hℱ hℱne hlam hwit).weight S₀ =
      ∑ S ∈ edgeChainSets ℱ ℒ₀ S₀, setEdgeWeight hwit S := by rfl

/-- Descendant relation in `shortcutTree` coincides with set inclusion among shortcut nodes. -/
theorem shortcutTree_isDesc_iff {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) {A B : Finset V} :
    (shortcutTree hℱ hℱne hlam hwit).IsDesc A B ↔
      A ∈ shortcutNodes ℱ ℒ₀ ∧ B ∈ shortcutNodes ℱ ℒ₀ ∧ A ⊆ B := by
  let T := shortcutTree hℱ hℱne hlam hwit
  have hnu : Finset.univ ∉ ℒ₀ := fun h ↦ hℱ.univ_notMem (hwit.subset h)
  constructor
  · intro h
    refine ⟨h.mem_left, h.mem_right, ?_⟩
    induction h with
    | refl _ _ => exact Subset.rfl
    | @step v u hv hnr _ ih =>
      have hv₀ : v ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hv).1).resolve_left hnr
      have hlt := (laminarParent_spec (isLaminar_shortcutNodes ℱ hlam)
        (univ_mem_shortcutNodes ℱ hnu) (hℱ.nonempty_of_mem (hwit.subset hv₀)) hnr).2.1
      exact hlt.subset.trans ih
  · rintro ⟨hA, hB, hAB⟩
    suffices ∀ d : ℕ, ∀ X ∈ shortcutNodes ℱ ℒ₀, Fintype.card V - #X ≤ d → X ⊆ B → T.IsDesc X B from
      this (Fintype.card V - #A) A hA le_rfl hAB
    intro d
    induction d with
    | zero =>
      intro X hX hd hXB
      have hX_univ : X = Finset.univ := by
        have hle : #X ≤ Fintype.card V := Finset.card_le_univ X
        exact Finset.eq_univ_of_card X (by omega)
      have hB_univ : B = Finset.univ :=
        Finset.Subset.antisymm (Finset.subset_univ B) (hX_univ ▸ hXB)
      rw [hX_univ, hB_univ]
      exact .refl _ T.root_mem
    | succ d ih =>
      intro X hX hd hXB
      by_cases hEq : X = B
      · subst hEq; exact .refl X hX
      · have hXltB : X ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hXB, hEq⟩
        have hXnu : X ≠ Finset.univ := fun h ↦
          (Finset.ssubset_iff_subset_ne.mp hXltB).2
            (Finset.Subset.antisymm hXB (h ▸ Finset.subset_univ B))
        have hX₀ : X ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hX).1).resolve_left hXnu
        have hpar := laminarParent_spec (isLaminar_shortcutNodes ℱ hlam)
          (univ_mem_shortcutNodes ℱ hnu) (hℱ.nonempty_of_mem (hwit.subset hX₀)) hXnu
        have hcard_lt : #X < #(laminarParent (shortcutNodes ℱ ℒ₀) X) := Finset.card_lt_card hpar.2.1
        have hcard_le : #(laminarParent (shortcutNodes ℱ ℒ₀) X) ≤ Fintype.card V :=
          Finset.card_le_univ _
        have hpar_eq : T.parent X = laminarParent (shortcutNodes ℱ ℒ₀) X := rfl
        exact .step hX hXnu
          (hpar_eq ▸ ih (laminarParent (shortcutNodes ℱ ℒ₀) X) hpar.1 (by omega)
            (hpar.2.2 B hB hXltB))

/-- Total weight of `shortcutTree` equals $\sum_{C \in \mathcal{C}} d_I(C)$ (`main.tex:445`). -/
theorem shortcutTree_totalWeight_eq {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) :
    (shortcutTree hℱ hℱne hlam hwit).totalWeight = ∑ C ∈ cores ℱ, cutDeg ends I C := by
  let T := shortcutTree hℱ hℱne hlam hwit
  have hpart : T.edges.biUnion (edgeChainSets ℱ ℒ₀) = ℒ₀ := by
    ext X
    simp only [mem_biUnion, RootedTree.mem_edges]
    constructor
    · rintro ⟨S₀, _, hX⟩
      exact edgeChainSets_subset hX
    · intro hX
      obtain ⟨S₀, hS₀, hS₀nu, hXec⟩ := exists_edgeChainSets_mem hℱ hlam hwit.subset X hX
      exact ⟨S₀, ⟨hS₀nu, hS₀⟩, hXec⟩
  have hdisj : Set.PairwiseDisjoint (T.edges : Set (Finset V)) (edgeChainSets ℱ ℒ₀) := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_coe, RootedTree.mem_edges] at hS₁ hS₂
    exact edgeChainSets_disjoint hℱ hlam hwit.subset hS₁.2 hS₁.1 hS₂.2 hS₂.1 hne
  have hsum : ∑ S ∈ ℒ₀, setEdgeWeight hwit S =
      ∑ S ∈ T.edges.biUnion (edgeChainSets ℱ ℒ₀), setEdgeWeight hwit S :=
    Finset.sum_congr hpart.symm fun _ _ ↦ rfl
  rw [← sum_setEdgeWeight_eq_sum_cutDeg hwit, hsum, Finset.sum_biUnion hdisj,
    BlackWhiteTree.totalWeight_eq]
  rfl

/-- Number of black nodes in `shortcutTree` is at most $|\mathcal{C}|$ (`main.tex:447, 853`). -/
theorem shortcutTree_card_blackNodes_le {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) :
    #(shortcutTree hℱ hℱne hlam hwit).blackNodes ≤ #(cores ℱ) := by
  classical
  have hsub : (shortcutTree hℱ hℱne hlam hwit).blackNodes ⊆
      (cores ℱ).image (owner (augLaminar ℒ₀)) := by
    intro S hS
    obtain ⟨_, hSb⟩ := (shortcutTree hℱ hℱne hlam hwit).mem_blackNodes.mp hS
    obtain ⟨_, C, hC, hOw⟩ := isBlackSet_iff.mp hSb
    exact mem_image.mpr ⟨C, hC, hOw⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Every leaf of `shortcutTree` owns a core `C` with `C ⊆ leaf`. -/
theorem shortcutTree_leaf_subset_core {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) {v : Finset V}
    (hv : v ∈ (shortcutTree hℱ hℱne hlam hwit).leaves) :
    ∃ C ∈ cores ℱ, owner (augLaminar ℒ₀) C = v ∧ C ⊆ v := by
  have hb := (shortcutTree hℱ hℱne hlam hwit).leaf_black v hv
  obtain ⟨_, C, hC, hOw⟩ := isBlackSet_iff.mp hb
  have hCne := hℱ.nonempty_of_mem (cores_subset ℱ hC)
  have hOspec := owner_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hCne
  exact ⟨C, hC, hOw, hOw ▸ hOspec.2.1⟩

end ShortcutConstruction

section ShortcutEdgeChain

variable [Fintype V] [DecidableEq V]

/-- Lifting a shortcut edge `S₀` with `#(edgeChainSets ℱ ℒ₀ S₀) ≥ 2` to a `WhiteChain ℱ ℒ₀`
covering the exact sets in `edgeChainSets ℱ ℒ₀ S₀` via iteration of `laminarParent`. -/
theorem shortcutTree_edge_eq_one_or_whiteChain {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    {S₀ : Finset V} (hS₀E : S₀ ∈ (shortcutTree hℱ hℱne hlam hwit).edges) :
    (edgeChainSets ℱ ℒ₀ S₀ = {S₀} ∧
      (shortcutTree hℱ hℱne hlam hwit).weight S₀ = setEdgeWeight hwit S₀) ∨
    ∃ 𝒮 : WhiteChain ℱ ℒ₀,
      𝒮.bottom = S₀ ∧
      laminarParent (augLaminar ℒ₀) 𝒮.top = (shortcutTree hℱ hℱne hlam hwit).parent S₀ ∧
      𝒮.weight hwit = (shortcutTree hℱ hℱne hlam hwit).weight S₀ := by
  classical
  obtain ⟨hS₀nu, hS₀sh⟩ := RootedTree.mem_edges.mp hS₀E
  have hS₀₀ : S₀ ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hS₀sh).1).resolve_left hS₀nu
  have hnu : Finset.univ ∉ ℒ₀ := fun h ↦ hℱ.univ_notMem (hwit.subset h)
  have hS₀ne : S₀.Nonempty := hℱ.nonempty_of_mem (hwit.subset hS₀₀)
  have hparS₀ := laminarParent_spec (isLaminar_shortcutNodes ℱ hlam)
    (univ_mem_shortcutNodes ℱ hnu) hS₀ne hS₀nu
  let P := laminarParent (shortcutNodes ℱ ℒ₀) S₀
  let E₀ := edgeChainSets ℱ ℒ₀ S₀
  have hS₀inE : S₀ ∈ E₀ := mem_edgeChainSets.mpr ⟨hS₀₀, Subset.rfl, hparS₀.2.1⟩
  have hcard_pos : 1 ≤ #E₀ := Finset.one_le_card.mpr ⟨S₀, hS₀inE⟩
  by_cases h1 : #E₀ = 1
  · left
    obtain ⟨A, hAeq⟩ := Finset.card_eq_one.mp h1
    have hAS₀ : A = S₀ := by
      have hm := hS₀inE
      rw [hAeq, mem_singleton] at hm
      exact hm.symm
    have hEeq : E₀ = {S₀} := hAS₀ ▸ hAeq
    refine ⟨hEeq, ?_⟩
    rw [shortcutTree_weight]
    change ∑ S ∈ E₀, setEdgeWeight hwit S = setEdgeWeight hwit S₀
    rw [hEeq, Finset.sum_singleton]
  · right
    have hge2 : 2 ≤ #E₀ := by omega
    let step : Finset V → Finset V := laminarParent (augLaminar ℒ₀)
    have hstep_props : ∀ X ∈ E₀,
        let above := E₀.filter fun Y ↦ X ⊂ Y
        (above = ∅ → step X = P) ∧
        (above.Nonempty → step X ∈ E₀ ∧ X ⊂ step X ∧
          #(E₀.filter fun Y ↦ step X ⊂ Y) + 1 = #above) := by
      intro X hX above
      obtain ⟨hX₀, hS₀X, hXP⟩ := mem_edgeChainSets.mp hX
      have hXnu : X ≠ Finset.univ := fun h ↦ hnu (h ▸ hX₀)
      have hXpar := laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
        (hℱ.nonempty_of_mem (hwit.subset hX₀)) hXnu
      have hst_le_P : step X ⊆ P := hXpar.2.2 P (mem_shortcutNodes.mp hparS₀.1).1 hXP
      constructor
      · intro hemp
        by_contra hne
        have hst_lt_P : step X ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hst_le_P, hne⟩
        have hst_nu : step X ≠ Finset.univ := fun h ↦
          (Finset.ssubset_iff_subset_ne.mp hst_lt_P).2
            (Finset.Subset.antisymm hst_lt_P.subset (h ▸ Finset.subset_univ P))
        have hst₀ : step X ∈ ℒ₀ := (mem_augLaminar.mp hXpar.1).resolve_left hst_nu
        have hstE : step X ∈ E₀ :=
          mem_edgeChainSets.mpr ⟨hst₀, hS₀X.trans hXpar.2.1.subset, hst_lt_P⟩
        have hmem : step X ∈ above := mem_filter.mpr ⟨hstE, hXpar.2.1⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      · rintro ⟨Y₀, hY₀ab⟩
        obtain ⟨hY₀E, hXY₀⟩ := mem_filter.mp hY₀ab
        have hst_le_Y₀ : step X ⊆ Y₀ :=
          hXpar.2.2 Y₀ (mem_augLaminar.mpr (Or.inr (mem_edgeChainSets.mp hY₀E).1)) hXY₀
        have hst_lt_P : step X ⊂ P :=
          Finset.ssubset_of_subset_of_ssubset hst_le_Y₀ (mem_edgeChainSets.mp hY₀E).2.2
        have hst_nu : step X ≠ Finset.univ := fun h ↦
          (Finset.ssubset_iff_subset_ne.mp hst_lt_P).2
            (Finset.Subset.antisymm hst_lt_P.subset (h ▸ Finset.subset_univ P))
        have hst₀ : step X ∈ ℒ₀ := (mem_augLaminar.mp hXpar.1).resolve_left hst_nu
        have hstE : step X ∈ E₀ :=
          mem_edgeChainSets.mpr ⟨hst₀, hS₀X.trans hXpar.2.1.subset, hst_lt_P⟩
        refine ⟨hstE, hXpar.2.1, ?_⟩
        have heq : above = insert (step X) (E₀.filter fun Y ↦ step X ⊂ Y) := by
          ext Y
          simp only [above, mem_filter, mem_insert]
          constructor
          · rintro ⟨hYE, hXY⟩
            have hstY : step X ⊆ Y :=
              hXpar.2.2 Y (mem_augLaminar.mpr (Or.inr (mem_edgeChainSets.mp hYE).1)) hXY
            by_cases he : Y = step X
            · exact Or.inl he
            · exact Or.inr ⟨hYE, Finset.ssubset_iff_subset_ne.mpr ⟨hstY, Ne.symm he⟩⟩
          · rintro (rfl | ⟨hYE, hstY⟩)
            · exact ⟨hstE, hXpar.2.1⟩
            · exact ⟨hYE, hXpar.2.1.trans hstY⟩
        have hnot : step X ∉ E₀.filter fun Y ↦ step X ⊂ Y := by
          simp
        rw [heq, Finset.card_insert_of_notMem hnot]
    let ℓ : ℕ := #E₀ - 1
    have habove_S₀ : #(E₀.filter fun Y ↦ S₀ ⊂ Y) = ℓ := by
      have heq : E₀ = insert S₀ (E₀.filter fun Y ↦ S₀ ⊂ Y) := by
        ext Y
        simp only [mem_insert, mem_filter]
        constructor
        · intro hY
          by_cases hYS₀ : Y = S₀
          · exact Or.inl hYS₀
          · exact Or.inr ⟨hY, Finset.ssubset_iff_subset_ne.mpr
              ⟨(mem_edgeChainSets.mp hY).2.1, Ne.symm hYS₀⟩⟩
        · rintro (rfl | ⟨hY, _⟩)
          · exact hS₀inE
          · exact hY
      have hnot : S₀ ∉ E₀.filter fun Y ↦ S₀ ⊂ Y := by simp
      have hcard := congrArg Finset.card heq
      rw [Finset.card_insert_of_notMem hnot] at hcard
      omega
    have hiter : ∀ k : ℕ, k ≤ ℓ →
        step^[k] S₀ ∈ E₀ ∧ #(E₀.filter fun Y ↦ step^[k] S₀ ⊂ Y) = ℓ - k := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa [Function.iterate_zero] using ⟨hS₀inE, habove_S₀⟩
      | succ k ih =>
        intro hk
        obtain ⟨hkE, hkab⟩ := ih (by omega)
        have hne : (E₀.filter fun Y ↦ step^[k] S₀ ⊂ Y).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨hstE, _, hdrop⟩ := (hstep_props (step^[k] S₀) hkE).2 hne
        rw [Function.iterate_succ_apply']
        exact ⟨hstE, by omega⟩
    have hstrict : ∀ k : ℕ, k < ℓ → step^[k] S₀ ⊂ step^[k + 1] S₀ := by
      intro k hk
      obtain ⟨hkE, hkab⟩ := hiter k (by omega)
      have hne : (E₀.filter fun Y ↦ step^[k] S₀ ⊂ Y).Nonempty :=
        Finset.card_pos.mp (by omega)
      rw [Function.iterate_succ_apply']
      exact ((hstep_props (step^[k] S₀) hkE).2 hne).2.1
    have hmono : ∀ a b : ℕ, a ≤ b → b ≤ ℓ → step^[a] S₀ ⊆ step^[b] S₀ := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; exact Subset.rfl
      | succ b ih =>
        by_cases hEq : a = b + 1
        · subst hEq; exact Subset.rfl
        · exact (ih (by omega) (by omega)).trans (hstrict b (by omega)).subset
    have hne_S₀ : ∀ i : Fin ℓ, step^[i.1 + 1] S₀ ≠ S₀ := by
      intro i heq
      have hle : S₀ ⊆ step^[i.1] S₀ := by simpa using hmono 0 i.1 (Nat.zero_le _) (by omega)
      have hlt : step^[i.1] S₀ ⊂ step^[i.1 + 1] S₀ := hstrict i.1 i.2
      rw [heq] at hlt
      exact (Finset.ssubset_iff_subset_ne.mp hlt).2 (Finset.Subset.antisymm hlt.subset hle)
    let 𝒮 : WhiteChain ℱ ℒ₀ :=
      { len := ℓ
        len_pos := by omega
        sets := fun i ↦ step^[i.1] S₀
        bottom_mem := by simpa using hS₀₀
        chain_mem := fun i ↦ (mem_edgeChainSets.mp (hiter (i.1 + 1) (by omega)).1).1
        chain_white := fun i ↦
          (isChainNode_iff.mp (isChainNode_of_mem_edgeChainSets_ne hℱ hlam hwit.subset hS₀sh hS₀nu
            (hiter (i.1 + 1) (by omega)).1 (hne_S₀ i))).2.1
        chain_uniqueChild := fun i ↦ by
          have hchN := isChainNode_of_mem_edgeChainSets_ne hℱ hlam hwit.subset hS₀sh hS₀nu
            (hiter (i.1 + 1) (by omega)).1 (hne_S₀ i)
          obtain ⟨ch, huniq⟩ := Finset.card_eq_one.mp (isChainNode_iff.mp hchN).2.2
          have hprev₀ : step^[i.1] S₀ ∈ ℒ₀ := (mem_edgeChainSets.mp (hiter i.1 (by omega)).1).1
          have hprev_nu : step^[i.1] S₀ ≠ Finset.univ := fun h ↦ hnu (h ▸ hprev₀)
          have hmem : step^[i.1] S₀ ∈ laminarChildren (augLaminar ℒ₀) (step^[i.1 + 1] S₀) :=
            mem_laminarChildren.mpr ⟨mem_augLaminar.mpr (Or.inr hprev₀), hprev_nu,
              (Function.iterate_succ_apply' step i.1 S₀).symm⟩
          have hch_eq : step^[i.1] S₀ = ch := by
            rw [huniq, mem_singleton] at hmem
            exact hmem
          simpa [Fin.val_succ, Fin.val_castSucc, hch_eq] using huniq }
    have htop_par : laminarParent (augLaminar ℒ₀) 𝒮.top = P := by
      have hlast := hiter ℓ le_rfl
      have hemp : (E₀.filter fun Y ↦ step^[ℓ] S₀ ⊂ Y) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      rw [𝒮.top_eq]
      exact (hstep_props (step^[ℓ] S₀) hlast.1).1 hemp
    have hlen_eq : 𝒮.len = ℓ := rfl
    have hinj : Function.Injective 𝒮.sets := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 : step^[i.1] S₀ ⊂ step^[i.1 + 1] S₀ := hstrict i.1 (by omega)
        have h2 : step^[i.1 + 1] S₀ ⊆ step^[j.1] S₀ := hmono (i.1 + 1) j.1 (by omega) (by omega)
        have hltS : 𝒮.sets i ⊂ 𝒮.sets j := Finset.ssubset_of_ssubset_of_subset h1 h2
        rw [hij] at hltS
        exact lt_irrefl _ hltS
      · have h1 : step^[j.1] S₀ ⊂ step^[j.1 + 1] S₀ := hstrict j.1 (by omega)
        have h2 : step^[j.1 + 1] S₀ ⊆ step^[i.1] S₀ := hmono (j.1 + 1) i.1 (by omega) (by omega)
        have hltS : 𝒮.sets j ⊂ 𝒮.sets i := Finset.ssubset_of_ssubset_of_subset h1 h2
        rw [hij] at hltS
        exact lt_irrefl _ hltS
    have himg : Finset.univ.image 𝒮.sets = E₀ := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro X hX
        obtain ⟨i, _, rfl⟩ := mem_image.mp hX
        exact (hiter i.1 (by omega)).1
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        omega
    have hw_eq : 𝒮.weight hwit = (shortcutTree hℱ hℱne hlam hwit).weight S₀ := by
      rw [shortcutTree_weight]
      change 𝒮.weight hwit = ∑ S ∈ E₀, setEdgeWeight hwit S
      rw [← himg, Finset.sum_image (fun i _ j _ h ↦ hinj h), 𝒮.weight_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [𝒮.edge_eq]
      exact (setEdgeWeight_of_mem hwit (𝒮.mem_laminar i)).symm
    exact ⟨𝒮, by rw [𝒮.bottom_eq]; simp [𝒮], htop_par, hw_eq⟩

/-- Every heavy edge of `shortcutTree` corresponds to a `WhiteChain ℱ ℒ₀` of the same weight. -/
theorem shortcutTree_heavy_has_whiteChain {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    {e : Finset V} (hheavy : (shortcutTree hℱ hℱne hlam hwit).IsHeavy e) :
    ∃ 𝒮 : WhiteChain ℱ ℒ₀,
      𝒮.bottom = e ∧
      laminarParent (augLaminar ℒ₀) 𝒮.top = (shortcutTree hℱ hℱne hlam hwit).parent e ∧
      𝒮.weight hwit = (shortcutTree hℱ hℱne hlam hwit).weight e := by
  obtain ⟨heE, hge3⟩ := BlackWhiteTree.isHeavy_iff.mp hheavy
  rcases shortcutTree_edge_eq_one_or_whiteChain hℱ hℱne hlam hwit heE with ⟨_, hw1⟩ | hchain
  · exfalso
    obtain ⟨hnu, hsh⟩ := RootedTree.mem_edges.mp heE
    have he₀ : e ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hsh).1).resolve_left hnu
    have hspec := edgeOfSet_ends_spec hwit he₀
    have hind := (edgeWeight_eq_indicators hℱ hspec.2.2.2.2 (hI_core _ hspec.1)).2.2
    have hwle2 : (shortcutTree hℱ hℱne hlam hwit).weight e ≤ 2 := by
      rw [hw1, setEdgeWeight_of_mem hwit he₀, hind]
      split_ifs <;> omega
    omega
  · exact hchain

/-- Every edge of `shortcutTree` has weight at most `5` (from Lemma `l:9`, `main.tex:462-464`). -/
theorem shortcutTree_weight_le_five {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    {e : Finset V} (he : e ∈ (shortcutTree hℱ.pliable hℱne hlam hwit).edges) :
    (shortcutTree hℱ.pliable hℱne hlam hwit).weight e ≤ 5 := by
  rcases shortcutTree_edge_eq_one_or_whiteChain hℱ.pliable hℱne hlam hwit he with
    ⟨_, hw1⟩ | ⟨𝒮, _, _, hw⟩
  · obtain ⟨hnu, hsh⟩ := RootedTree.mem_edges.mp he
    have he₀ : e ∈ ℒ₀ := (mem_augLaminar.mp (mem_shortcutNodes.mp hsh).1).resolve_left hnu
    have hspec := edgeOfSet_ends_spec hwit he₀
    have hind := (edgeWeight_eq_indicators hℱ.pliable hspec.2.2.2.2 (hI_core _ hspec.1)).2.2
    rw [hw1, setEdgeWeight_of_mem hwit he₀, hind]
    split_ifs <;> omega
  · rw [← hw]
    exact (whiteChain_weight_le_five hℱ hlam hwit hI_core 𝒮).1

/-- Translation of a bad pair `(e, e')` in `shortcutTree` to the hypotheses of Lemma `l:12`. -/
theorem shortcutTree_badPair_whiteChains {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    {e e' : Finset V}
    (hbad : (shortcutTree hℱ hℱne hlam hwit).IsBadPair e e')
    {𝒮 𝒮' : WhiteChain ℱ ℒ₀}
    (h𝒮_par : laminarParent (augLaminar ℒ₀) 𝒮.top = (shortcutTree hℱ hℱne hlam hwit).parent e)
    (h𝒮'_bot : 𝒮'.bottom = e') :
    𝒮.top ⊂ 𝒮'.bottom ∧
    ∀ X ∈ augLaminar ℒ₀, 𝒮.top ⊂ X → X ⊆ 𝒮'.bottom → IsWhiteSet ℱ (augLaminar ℒ₀) X := by
  let T := shortcutTree hℱ hℱne hlam hwit
  obtain ⟨heH, he'H, hbel, hwb⟩ := BlackWhiteTree.isBadPair_iff.mp hbad
  obtain ⟨heE, _⟩ := BlackWhiteTree.isHeavy_iff.mp heH
  obtain ⟨he'E, _⟩ := BlackWhiteTree.isHeavy_iff.mp he'H
  obtain ⟨_, _, hdesc_pe⟩ := BlackWhiteTree.edgeBelow_iff.mp hbel
  have hpe_sub_e' : T.parent e ⊆ e' :=
    ((shortcutTree_isDesc_iff hℱ hℱne hlam hwit).mp hdesc_pe).2.2
  have htop_ne := hℱ.nonempty_of_mem (hwit.subset 𝒮.top_mem)
  have htop_nu : 𝒮.top ≠ Finset.univ := fun h ↦ hℱ.univ_notMem (h ▸ hwit.subset 𝒮.top_mem)
  have htop_par := laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) htop_ne htop_nu
  have hbelow : 𝒮.top ⊂ 𝒮'.bottom := by
    rw [h𝒮'_bot]
    exact Finset.ssubset_of_ssubset_of_subset (h𝒮_par ▸ htop_par.2.1) hpe_sub_e'
  refine ⟨hbelow, fun X hX hlt hle ↦ ?_⟩
  by_cases hXsh : X ∈ shortcutNodes ℱ ℒ₀
  · have hpe_le_X : T.parent e ⊆ X := h𝒮_par ▸ htop_par.2.2 X hX hlt
    have hpe_mem : T.parent e ∈ shortcutNodes ℱ ℒ₀ :=
      T.parent_mem e (RootedTree.mem_edges.mp heE).2 (RootedTree.mem_edges.mp heE).1
    have he'_mem : e' ∈ shortcutNodes ℱ ℒ₀ := (RootedTree.mem_edges.mp he'E).2
    have hdesc1 : T.IsDesc (T.parent e) X :=
      (shortcutTree_isDesc_iff hℱ hℱne hlam hwit).mpr ⟨hpe_mem, hXsh, hpe_le_X⟩
    have hdesc2 : T.IsDesc X e' :=
      (shortcutTree_isDesc_iff hℱ hℱne hlam hwit).mpr ⟨hXsh, he'_mem, h𝒮'_bot ▸ hle⟩
    exact isWhiteSet_iff.mpr ⟨hX, hwb X hXsh hdesc1 hdesc2⟩
  · have hchN : IsChainNode ℱ ℒ₀ X := by
      by_contra hnot
      exact hXsh (mem_shortcutNodes.mpr ⟨hX, hnot⟩)
    exact (isChainNode_iff.mp hchN).2.1

end ShortcutEdgeChain

section LemmaPliableAndTwoC

variable [Fintype V] [DecidableEq V]

/-- Lemma `l:pliable` (`main.tex:513-521`, proved at `main.tex:670-679`): in the shortcut tree
of a $\gamma$-pliable family, every bad pair `(e, e')` satisfies:
1. $w(e) \le 4$ and $w(e') = 3$, hence $w(e) + w(e') \le 7$;
2. there is no heavy edge `m` strictly between `e` and `e'`. -/
theorem shortcutTree_badPair_properties {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hℱne : ℱ.Nonempty) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    {e e' : Finset V}
    (hbad : (shortcutTree hℱ.pliable hℱne hlam hwit).IsBadPair e e') :
    let T := shortcutTree hℱ.pliable hℱne hlam hwit
    (T.weight e ≤ 4 ∧ T.weight e' = 3 ∧ T.weight e + T.weight e' ≤ 7) ∧
    (∀ m, T.IsHeavy m → T.EdgeBelow e m → T.EdgeBelow m e' → False) := by
  intro T
  obtain ⟨heH, he'H, _, hwb_orig⟩ := BlackWhiteTree.isBadPair_iff.mp hbad
  obtain ⟨_, he_w3⟩ := BlackWhiteTree.isHeavy_iff.mp heH
  obtain ⟨_, he'_w3⟩ := BlackWhiteTree.isHeavy_iff.mp he'H
  obtain ⟨𝒮, _, h𝒮_par, h𝒮_w⟩ :=
    shortcutTree_heavy_has_whiteChain hℱ.pliable hℱne hlam hwit hI_core heH
  obtain ⟨𝒮', h𝒮'_bot, _, h𝒮'_w⟩ :=
    shortcutTree_heavy_has_whiteChain hℱ.pliable hℱne hlam hwit hI_core he'H
  obtain ⟨hbelow, hwb⟩ :=
    shortcutTree_badPair_whiteChains hℱ.pliable hℱne hlam hwit hbad h𝒮_par h𝒮'_bot
  have h12 := badPair_whiteChains_upper_and_lower hℱ hlam hwit hI_core 𝒮 𝒮'
    (h𝒮_w.symm ▸ he_w3) (h𝒮'_w.symm ▸ he'_w3) hbelow hwb
  have hwe : T.weight e ≤ 4 := h𝒮_w ▸ h12.2.1
  have hwe' : T.weight e' = 3 := h𝒮'_w ▸ h12.1.1
  refine ⟨⟨hwe, hwe', by omega⟩, fun m hm hem hme' ↦ ?_⟩
  obtain ⟨hmE, hm_w3⟩ := BlackWhiteTree.isHeavy_iff.mp hm
  obtain ⟨_, _, hem_desc⟩ := BlackWhiteTree.edgeBelow_iff.mp hem
  obtain ⟨_, _, hme'_desc⟩ := BlackWhiteTree.edgeBelow_iff.mp hme'
  have hbad1 : T.IsBadPair e m := by
    refine BlackWhiteTree.isBadPair_iff.mpr ⟨heH, hm, hem, fun x hxn hpx hxm ↦ ?_⟩
    have hm_le_e' : T.IsDesc m e' :=
      .step (RootedTree.mem_edges.mp hmE).2 (RootedTree.mem_edges.mp hmE).1 hme'_desc
    exact hwb_orig x hxn hpx (hxm.trans hm_le_e')
  have hbad2 : T.IsBadPair m e' := by
    refine BlackWhiteTree.isBadPair_iff.mpr ⟨hm, he'H, hme', fun x hxn hpmx hxe' ↦ ?_⟩
    have hpe_le_pm : T.IsDesc (T.parent e) (T.parent m) :=
      hem_desc.trans (.step (RootedTree.mem_edges.mp hmE).2 (RootedTree.mem_edges.mp hmE).1
        (.refl _ (T.parent_mem m (RootedTree.mem_edges.mp hmE).2 (RootedTree.mem_edges.mp hmE).1)))
    exact hwb_orig x hxn (hpe_le_pm.trans hpmx) hxe'
  obtain ⟨𝒮m, h𝒮m_bot, h𝒮m_par, h𝒮m_w⟩ :=
    shortcutTree_heavy_has_whiteChain hℱ.pliable hℱne hlam hwit hI_core hm
  obtain ⟨hbel1, hwb1⟩ :=
    shortcutTree_badPair_whiteChains hℱ.pliable hℱne hlam hwit hbad1 h𝒮_par h𝒮m_bot
  obtain ⟨hbel2, hwb2⟩ :=
    shortcutTree_badPair_whiteChains hℱ.pliable hℱne hlam hwit hbad2 h𝒮m_par h𝒮'_bot
  have h1 := badPair_whiteChains_upper_and_lower hℱ hlam hwit hI_core 𝒮 𝒮m
    (h𝒮_w.symm ▸ he_w3) (h𝒮m_w.symm ▸ hm_w3) hbel1 hwb1
  have h2 := badPair_whiteChains_upper_and_lower hℱ hlam hwit hI_core 𝒮m 𝒮'
    (h𝒮m_w.symm ▸ hm_w3) (h𝒮'_w.symm ▸ he'_w3) hbel2 hwb2
  exact h1.1.2.2.1 (h2.2.2 h1.1.2.1)

/-- Lemma `l:2C` (`main.tex:359-365`, sharp form for nonempty `ℱ`): if `ℱ` is $\gamma$-pliable
and nonempty, `I` is an inclusion-minimal cover of `ℱ`, and every edge in `I` covers some core
of `ℱ`, then $\sum_{C \in \mathcal{C}} d_I(C) + 2 \le 7 |\mathcal{C}|$. -/
theorem core_degree_sum_le_seven_mul_card_sub_two {ends : E → Sym2 V} {I : Finset E}
    {ℱ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hℱne : ℱ.Nonempty)
    (hmin : IsMinimalCover ends I ℱ)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V)) :
    (∑ C ∈ cores ℱ, cutDeg ends I C) + 2 ≤ 7 * #(cores ℱ) := by
  obtain ⟨ℒ₀, hlam, hwit⟩ := exists_laminar_witnessFamily hℱ.pliable hmin
  let T := shortcutTree hℱ.pliable hℱne hlam hwit
  have htot := shortcutTree_totalWeight_eq hℱ.pliable hℱne hlam hwit
  have hB := shortcutTree_card_blackNodes_le hℱ.pliable hℱne hlam hwit
  have hw5 : ∀ e ∈ T.edges, T.weight e ≤ 5 :=
    fun _ he ↦ shortcutTree_weight_le_five hℱ hℱne hlam hwit hI_core he
  have hbad_sum : ∀ e e', T.IsBadPair e e' → T.weight e + T.weight e' ≤ 7 :=
    fun _ _ hbad ↦ (shortcutTree_badPair_properties hℱ hℱne hlam hwit hI_core hbad).1.2.2
  have hbad_mid : ∀ e e', T.IsBadPair e e' →
      ∀ m, T.IsHeavy m → T.EdgeBelow e m → T.EdgeBelow m e' → False :=
    fun _ _ hbad ↦ (shortcutTree_badPair_properties hℱ hℱne hlam hwit hI_core hbad).2
  have hbound := T.totalWeight_le_seven_mul_black_sub_two_of_badPair_bounds hw5 hbad_sum hbad_mid
  dsimp only [T] at hbound
  rw [htot] at hbound
  omega

/-- Lemma `l:2C` (`main.tex:359-365`, unconditional form): for any $\gamma$-pliable family `ℱ`,
inclusion-minimal cover `I` of `ℱ` whose edges each cover some core,
$\sum_{C \in \mathcal{C}} d_I(C) \le 7 |\mathcal{C}|$. -/
theorem core_degree_sum_le_seven_mul_card {ends : E → Sym2 V} {I : Finset E}
    {ℱ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ)
    (hmin : IsMinimalCover ends I ℱ)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V)) :
    ∑ C ∈ cores ℱ, cutDeg ends I C ≤ 7 * #(cores ℱ) := by
  by_cases hℱne : ℱ.Nonempty
  · have h := core_degree_sum_le_seven_mul_card_sub_two hℱ hℱne hmin hI_core
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hℱne
    subst hℱne
    have hc : cores (∅ : Finset (Finset V)) = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty, cores_nonempty_iff]
      exact Finset.not_nonempty_empty
    simp [hc]

/-- Theorem `t:1` (`main.tex:164-167`): for any $\gamma$-pliable set family `ℱ` and any execution
`run` of the WGMV primal-dual algorithm, the returned edge cover `run.output` has cost at most
$7$ times the dual objective (hence at most $7$ times any integral cover or fractional primal
LP solution). -/
theorem theorem_1_gammaPliable_seven_approx [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ}
    (hℱ : IsGammaPliable ℱ) (run : WGMVRun ends ℱ c) :
    ∑ e ∈ run.output, c e ≤ 7 * ∑ S ∈ ℱ, run.dual S := by
  refine run.cost_le_mul_dual fun K I hmin hI_core ↦ ?_
  have hnat := core_degree_sum_le_seven_mul_card (hℱ.of_residual ends K) hmin hI_core
  have hreal : ((∑ C ∈ cores (residual ends ℱ K), cutDeg ends I C : ℕ) : ℝ) ≤
      ((7 * #(cores (residual ends ℱ K)) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  exact hreal

/-- Theorem `t:1` (`main.tex:164-167`) against any integral cover `J*` of `ℱ`. -/
theorem theorem_1_gammaPliable_seven_approx_cover [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ}
    (hℱ : IsGammaPliable ℱ) (run : WGMVRun ends ℱ c)
    {Jstar : Finset E} (hJstar : CoversFamily ends Jstar ℱ) :
    ∑ e ∈ run.output, c e ≤ 7 * ∑ e ∈ Jstar, c e :=
  (theorem_1_gammaPliable_seven_approx hℱ run).trans
    (mul_le_mul_of_nonneg_left (weak_duality_cover hJstar run.isDualFeasible) (by norm_num))

/-- Theorem `t:1` (`main.tex:164-167`) against any fractional primal LP solution `x`. -/
theorem theorem_1_gammaPliable_seven_approx_primal [Fintype E] [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ}
    (hℱ : IsGammaPliable ℱ) (run : WGMVRun ends ℱ c)
    {x : E → ℝ} (hx : IsPrimalFeasible ends ℱ x) :
    ∑ e ∈ run.output, c e ≤ 7 * ∑ e : E, c e * x e :=
  (theorem_1_gammaPliable_seven_approx hℱ run).trans
    (mul_le_mul_of_nonneg_left (weak_duality_primal hx run.isDualFeasible) (by norm_num))

/-- Existential form of Theorem `t:1` (`main.tex:164-167`): whenever `Finset.univ` covers a
$\gamma$-pliable family `ℱ` and edge costs are nonnegative, there exists a WGMV execution
producing a 7-approximate cover relative to the LP relaxation. -/
theorem theorem_1_exists_wgmv_seven_approx [Fintype E] [DecidableEq E] {ends : E → Sym2 V}
    {ℱ : Finset (Finset V)} {c : E → ℝ}
    (hℱ : IsGammaPliable ℱ)
    (hcov : CoversFamily ends Finset.univ ℱ)
    (hc : ∀ e : E, 0 ≤ c e) :
    ∃ run : WGMVRun ends ℱ c,
      CoversFamily ends run.output ℱ ∧
      ∑ e ∈ run.output, c e ≤ 7 * ∑ S ∈ ℱ, run.dual S ∧
      ∀ x : E → ℝ, IsPrimalFeasible ends ℱ x →
        ∑ e ∈ run.output, c e ≤ 7 * ∑ e : E, c e * x e := by
  obtain ⟨run⟩ := wgmvRun_exists hcov hc
  exact ⟨run, run.output_coversFamily, theorem_1_gammaPliable_seven_approx hℱ run,
    fun _ hx ↦ theorem_1_gammaPliable_seven_approx_primal hℱ run hx⟩

end LemmaPliableAndTwoC

end Papers.arxiv_2504_03910
