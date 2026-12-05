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

public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2504_03910.SparseApprox
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut

/-!
# Small Cuts Cover, Corollary `c:be`, and Joint Non-Vacuity Witnesses

Formalization of the `Small Cuts Cover` application (`main.tex:171-181`, `203-222`) and
Corollary `c:be` (`main.tex:218-222`) of `arXiv:2504.03910`, together with unconditional
non-degenerate joint-hypothesis non-vacuity witnesses:

* `smallCuts` / `smallCutsSimple`: the family $\{\emptyset \ne S \subset V : d_H(S) < k\}$ of
  small cuts of a finite multigraph (`Cslib.Multigraph.edgeCut`) or `SimpleGraph`.
* `smallCuts_isGammaPliable`, `smallCuts_isSparse`, `smallCuts_isBetaCrossing`:
  `smallCuts` is $\gamma$-pliable, sparse, and $\beta$-crossing with
  $\beta = \lfloor (k - 1) / \lceil (\lambda + 1) / 2 \rceil \rfloor$ for any
  $\lambda$-edge-connected graph $H$.
* `corollary_smallCutsCover_approx` and `corollary_smallCutsCover_simpleGraph_approx`:
  Corollary `c:be` (`main.tex:218-222`), yielding approximation ratio
  $6 - \frac{1}{\beta + 1}$ via Theorem `t:2`.
* Non-degenerate witnesses on the $4$-cycle $C_4$ (with $k = 3$, $\lambda = 2$, $\beta = 1$)
  and on a $6$-node weighted black-white tree containing a bad pair.
-/

public section

namespace Papers.arxiv_2504_03910

open Finset

section CutSubmodularity

variable {V E : Type*}

/-- Submodularity of `cutDeg`: $d_J(A \cap B) + d_J(A \cup B) \le d_J(A) + d_J(B)$. -/
theorem cutDeg_submodular [DecidableEq V] (ends : E → Sym2 V) (J : Finset E) (A B : Finset V) :
    cutDeg ends J (A ∩ B) + cutDeg ends J (A ∪ B) ≤ cutDeg ends J A + cutDeg ends J B := by
  classical
  have hpoint : ∀ e ∈ J,
      (if (ends e).Crosses ((A ∩ B : Finset V) : Set V) then (1 : ℕ) else 0) +
      (if (ends e).Crosses ((A ∪ B : Finset V) : Set V) then 1 else 0) ≤
      (if (ends e).Crosses (A : Set V) then 1 else 0) +
      (if (ends e).Crosses (B : Set V) then 1 else 0) := by
    intro e _
    induction ends e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.crosses_mk_iff, Finset.mem_coe, mem_inter, mem_union]
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
        by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;> simp [huA, hvA, huB, hvB]
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  simpa only [cutDeg_eq_card, cutEdges_eq_filter] using hsum

/-- Posi-modularity of `cutDeg`: $d_J(A \setminus B) + d_J(B \setminus A) \le d_J(A) + d_J(B)$. -/
theorem cutDeg_posimodular [DecidableEq V] (ends : E → Sym2 V) (J : Finset E) (A B : Finset V) :
    cutDeg ends J (A \ B) + cutDeg ends J (B \ A) ≤ cutDeg ends J A + cutDeg ends J B := by
  classical
  have hpoint : ∀ e ∈ J,
      (if (ends e).Crosses ((A \ B : Finset V) : Set V) then (1 : ℕ) else 0) +
      (if (ends e).Crosses ((B \ A : Finset V) : Set V) then 1 else 0) ≤
      (if (ends e).Crosses (A : Set V) then 1 else 0) +
      (if (ends e).Crosses (B : Set V) then 1 else 0) := by
    intro e _
    induction ends e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.crosses_mk_iff, Finset.mem_coe, mem_sdiff]
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
        by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;> simp [huA, hvA, huB, hvB]
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  simpa only [cutDeg_eq_card, cutEdges_eq_filter] using hsum

/-- Edges between `S ∩ A` and `S \ A` form a subset of `cutEdges ends J A`. -/
private theorem betweenEdges_inter_sdiff_subset_cutEdges [DecidableEq V]
    (ends : E → Sym2 V) (J : Finset E) (S A : Finset V) :
    betweenEdges ends J (S ∩ A) (S \ A) ⊆ cutEdges ends J A := by
  intro e he
  obtain ⟨heJ, hbet⟩ := mem_betweenEdges.mp he
  refine mem_cutEdges.mpr ⟨heJ, ?_⟩
  induction hp : ends e using Sym2.ind with
  | _ u v =>
    rw [hp] at hbet
    rw [pairBetween_mk_iff] at hbet
    rw [Sym2.crosses_mk_iff]
    simp only [Finset.mem_coe, mem_inter, mem_sdiff] at hbet ⊢
    tauto

/-- For disjoint sets `S₁, S₂`, the edge sets `betweenEdges ends J (S₁ ∩ A) (S₁ \ A)` and
`betweenEdges ends J (S₂ ∩ A) (S₂ \ A)` are disjoint. -/
private theorem betweenEdges_inter_sdiff_disjoint [DecidableEq V]
    (ends : E → Sym2 V) (J : Finset E) (A : Finset V) {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) :
    Disjoint (betweenEdges ends J (S₁ ∩ A) (S₁ \ A)) (betweenEdges ends J (S₂ ∩ A) (S₂ \ A)) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  have hb1 := (mem_betweenEdges.mp h1).2
  have hb2 := (mem_betweenEdges.mp h2).2
  induction hp : ends e using Sym2.ind with
  | _ u v =>
    rw [hp, pairBetween_mk_iff] at hb1 hb2
    simp only [mem_inter, mem_sdiff] at hb1 hb2
    have hu1 : u ∈ S₁ := by tauto
    have hu2 : u ∈ S₂ := by tauto
    exact Finset.disjoint_left.mp hdisj hu1 hu2

/-- For any pairwise disjoint family `𝒜`, the sum of `betweenDeg ends J (S ∩ A) (S \ A)` over
`S ∈ 𝒜` is at most `cutDeg ends J A`. -/
private theorem sum_betweenDeg_le_cutDeg [DecidableEq V] (ends : E → Sym2 V) (J : Finset E)
    (A : Finset V) {𝒜 : Finset (Finset V)} (hdisj : (𝒜 : Set (Finset V)).PairwiseDisjoint id) :
    ∑ S ∈ 𝒜, betweenDeg ends J (S ∩ A) (S \ A) ≤ cutDeg ends J A := by
  classical
  have hpd : Set.PairwiseDisjoint (𝒜 : Set (Finset V))
      (fun S ↦ betweenEdges ends J (S ∩ A) (S \ A)) := by
    intro S₁ hS₁ S₂ hS₂ hne
    exact betweenEdges_inter_sdiff_disjoint ends J A (hdisj hS₁ hS₂ hne)
  have hsub : 𝒜.biUnion (fun S ↦ betweenEdges ends J (S ∩ A) (S \ A)) ⊆ cutEdges ends J A := by
    intro e he
    obtain ⟨S, _, hSe⟩ := mem_biUnion.mp he
    exact betweenEdges_inter_sdiff_subset_cutEdges ends J S A hSe
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hpd] at hcard
  simpa only [cutDeg_eq_card, betweenDeg_eq_card] using hcard

/-- Helper: a proper subset of `Finset.univ` has nonempty complement. -/
private theorem nonempty_compl_of_ne_univ [Fintype V] [DecidableEq V] {S : Finset V}
    (hnu : S ≠ Finset.univ) : Sᶜ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
  exact hnu h

/-- Helper: the complement of a nonempty finset is not `Finset.univ`. -/
private theorem compl_ne_univ_of_nonempty [Fintype V] [DecidableEq V] {S : Finset V}
    (hne : S.Nonempty) : Sᶜ ≠ Finset.univ := by
  intro h
  obtain ⟨v, hv⟩ := hne
  have hvc : v ∈ Sᶜ := h ▸ mem_univ v
  exact (mem_compl.mp hvc) hv

end CutSubmodularity

section AugCutCapHelpers

variable {V E_H : Type*} [DecidableEq V]

/-- Augmented capacity function $f_J(S) = d_H(S) + k \cdot d_J(S)$ capturing the residual family
`(smallCuts ends_H k)^J`. -/
private noncomputable def augCutCap [Fintype E_H] (ends_H : E_H → Sym2 V)
    (J : Finset (Sym2 V)) (k : ℕ) (S : Finset V) : ℕ :=
  cutDeg ends_H Finset.univ S + k * cutDeg id J S

/-- Augmented cross-edge capacity between disjoint `X, Y`. -/
private noncomputable def augBetweenCap [Fintype E_H] (ends_H : E_H → Sym2 V)
    (J : Finset (Sym2 V)) (k : ℕ) (X Y : Finset V) : ℕ :=
  betweenDeg ends_H Finset.univ X Y + k * betweenDeg id J X Y

/-- Submodularity of `augCutCap`. -/
private theorem augCutCap_submodular [Fintype E_H] (ends_H : E_H → Sym2 V)
    (J : Finset (Sym2 V)) (k : ℕ) (A B : Finset V) :
    augCutCap ends_H J k (A ∩ B) + augCutCap ends_H J k (A ∪ B) ≤
      augCutCap ends_H J k A + augCutCap ends_H J k B := by
  unfold augCutCap
  have h1 := cutDeg_submodular ends_H Finset.univ A B
  have h2 := cutDeg_submodular id J A B
  have h2k : k * (cutDeg id J (A ∩ B) + cutDeg id J (A ∪ B)) ≤
      k * (cutDeg id J A + cutDeg id J B) := Nat.mul_le_mul_left k h2
  linarith

/-- Posi-modularity of `augCutCap`. -/
private theorem augCutCap_posimodular [Fintype E_H] (ends_H : E_H → Sym2 V)
    (J : Finset (Sym2 V)) (k : ℕ) (A B : Finset V) :
    augCutCap ends_H J k (A \ B) + augCutCap ends_H J k (B \ A) ≤
      augCutCap ends_H J k A + augCutCap ends_H J k B := by
  unfold augCutCap
  have h1 := cutDeg_posimodular ends_H Finset.univ A B
  have h2 := cutDeg_posimodular id J A B
  have h2k : k * (cutDeg id J (A \ B) + cutDeg id J (B \ A)) ≤
      k * (cutDeg id J A + cutDeg id J B) := Nat.mul_le_mul_left k h2
  linarith

/-- Disjoint-union identity for `augCutCap`. -/
private theorem augCutCap_disjoint_union [Fintype E_H] (ends_H : E_H → Sym2 V)
    (J : Finset (Sym2 V)) (k : ℕ) {X Y : Finset V} (hXY : Disjoint X Y) :
    augCutCap ends_H J k X + augCutCap ends_H J k Y =
      augCutCap ends_H J k (X ∪ Y) + 2 * augBetweenCap ends_H J k X Y := by
  unfold augCutCap augBetweenCap
  have h1 := cutDeg_add_cutDeg_eq_union_add_two_mul_betweenDeg ends_H Finset.univ hXY
  have h2 := cutDeg_add_cutDeg_eq_union_add_two_mul_betweenDeg id J hXY
  have h2k : k * (cutDeg id J X + cutDeg id J Y) =
      k * (cutDeg id J (X ∪ Y) + 2 * betweenDeg id J X Y) := congrArg (k * ·) h2
  linarith

/-- Sum of `augBetweenCap` over a pairwise disjoint family is at most `augCutCap`. -/
private theorem sum_augBetweenCap_le_augCutCap [Fintype E_H] (ends_H : E_H → Sym2 V)
    (J : Finset (Sym2 V)) (k : ℕ) (A : Finset V) {𝒜 : Finset (Finset V)}
    (hdisj : (𝒜 : Set (Finset V)).PairwiseDisjoint id) :
    ∑ S ∈ 𝒜, augBetweenCap ends_H J k (S ∩ A) (S \ A) ≤ augCutCap ends_H J k A := by
  unfold augBetweenCap augCutCap
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := sum_betweenDeg_le_cutDeg ends_H Finset.univ A hdisj
  have h2 := sum_betweenDeg_le_cutDeg id J A hdisj
  have h2k : k * ∑ S ∈ 𝒜, betweenDeg id J (S ∩ A) (S \ A) ≤ k * cutDeg id J A :=
    Nat.mul_le_mul_left k h2
  omega

end AugCutCapHelpers

section SmallCutsFamily

variable {V E_H E : Type*} [Fintype V] [DecidableEq V]

/-- The **Small Cuts** family $\mathcal{F} = \{\emptyset \ne S \subset V : d_H(S) < k\}$ of a
finite multigraph `ends_H : E_H → Sym2 V` (`main.tex:172-173`), defined directly via
`Cslib.Multigraph.edgeCut`. -/
noncomputable def smallCuts [Fintype E_H] (ends_H : E_H → Sym2 V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S : Finset V ↦
    S.Nonempty ∧ S ≠ Finset.univ ∧ #(Cslib.Multigraph.edgeCut ends_H S) < k

/-- Membership characterization for `smallCuts`. -/
theorem mem_smallCuts [Fintype E_H] {ends_H : E_H → Sym2 V} {k : ℕ} {S : Finset V} :
    S ∈ smallCuts ends_H k ↔
      S.Nonempty ∧ S ≠ Finset.univ ∧ #(Cslib.Multigraph.edgeCut ends_H S) < k := by
  classical
  simp [smallCuts]

/-- Membership characterization for `smallCuts` expressed via `cutDeg`. -/
theorem mem_smallCuts_iff_cutDeg [Fintype E_H] {ends_H : E_H → Sym2 V} {k : ℕ} {S : Finset V} :
    S ∈ smallCuts ends_H k ↔
      S.Nonempty ∧ S ≠ Finset.univ ∧ cutDeg ends_H Finset.univ S < k := by
  rw [mem_smallCuts, cutDeg_eq_card, cutEdges_univ_eq_edgeCut]

/-- Residual membership characterization: `S ∈ (smallCuts ends_H k)^J` iff `S` is nonempty proper
and `augCutCap ends_H J k S < k`. -/
private theorem mem_residualPairs_smallCuts [Fintype E_H] {ends_H : E_H → Sym2 V}
    {J : Finset (Sym2 V)} {k : ℕ} {S : Finset V} :
    S ∈ residualPairs (smallCuts ends_H k) J ↔
      S.Nonempty ∧ S ≠ Finset.univ ∧ augCutCap ends_H J k S < k := by
  rw [mem_residualPairs, mem_smallCuts_iff_cutDeg]
  unfold augCutCap
  have hzero : cutDeg id J S = 0 ↔ ∀ p ∈ J, ¬ p.Crosses (S : Set V) := by
    rw [← not_covers_iff_cutDeg_eq_zero, covers_iff]
    simp
  constructor
  · rintro ⟨⟨hne, hnu, hlt⟩, hno⟩
    rw [hzero.mpr hno]
    exact ⟨hne, hnu, by omega⟩
  · rintro ⟨hne, hnu, hlt⟩
    have hd0 : cutDeg id J S = 0 := by
      by_contra hne0
      have h1 : 1 ≤ cutDeg id J S := Nat.pos_of_ne_zero hne0
      have hk : k ≤ k * cutDeg id J S := Nat.le_mul_of_pos_right k h1
      omega
    exact ⟨⟨hne, hnu, by omega⟩, hzero.mp hd0⟩

/-- `smallCuts ends_H k` is $\gamma$-pliable (`main.tex:171-173`). -/
theorem smallCuts_isGammaPliable [Fintype E_H] (ends_H : E_H → Sym2 V) (k : ℕ) :
    IsGammaPliable (smallCuts ends_H k) where
  pliable :=
    { empty_notMem := fun h ↦ Finset.not_nonempty_empty (mem_smallCuts.mp h).1
      univ_notMem := fun h ↦ (mem_smallCuts.mp h).2.1 rfl
      two_of_four := by
        intro A hA B hB
        obtain ⟨hAne, hAnu, hAlt⟩ := mem_smallCuts_iff_cutDeg.mp hA
        obtain ⟨hBne, hBnu, hBlt⟩ := mem_smallCuts_iff_cutDeg.mp hB
        rw [atLeastTwoOfFour_iff]
        by_cases hAB : A ⊆ B
        · left
          rw [Finset.inter_eq_left.mpr hAB, Finset.union_eq_right.mpr hAB]
          exact ⟨hA, hB⟩
        · by_cases hBA : B ⊆ A
          · left
            rw [Finset.inter_eq_right.mpr hBA, Finset.union_eq_left.mpr hBA]
            exact ⟨hB, hA⟩
          · by_cases hinter : A ∩ B = ∅
            · right; right; right; right; right
              have hd : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hinter
              rw [Finset.sdiff_eq_self_of_disjoint hd, Finset.sdiff_eq_self_of_disjoint hd.symm]
              exact ⟨hA, hB⟩
            · by_cases hunion : A ∪ B = Finset.univ
              · right; right; right; right; right
                have hAB_eq : A \ B = Bᶜ := by
                  ext x
                  have hxu : x ∈ A ∪ B := hunion ▸ mem_univ x
                  simp only [mem_sdiff, mem_compl, mem_union] at hxu ⊢
                  tauto
                have hBA_eq : B \ A = Aᶜ := by
                  ext x
                  have hxu : x ∈ A ∪ B := hunion ▸ mem_univ x
                  simp only [mem_sdiff, mem_compl, mem_union] at hxu ⊢
                  tauto
                have hBc_mem : Bᶜ ∈ smallCuts ends_H k := by
                  rw [mem_smallCuts_iff_cutDeg, cutDeg_compl]
                  exact ⟨nonempty_compl_of_ne_univ hBnu, compl_ne_univ_of_nonempty hBne, hBlt⟩
                have hAc_mem : Aᶜ ∈ smallCuts ends_H k := by
                  rw [mem_smallCuts_iff_cutDeg, cutDeg_compl]
                  exact ⟨nonempty_compl_of_ne_univ hAnu, compl_ne_univ_of_nonempty hAne, hAlt⟩
                rw [hAB_eq, hBA_eq]
                exact ⟨hBc_mem, hAc_mem⟩
              · have h1ne : (A ∩ B).Nonempty := Finset.nonempty_iff_ne_empty.mpr hinter
                have h1nu : A ∩ B ≠ Finset.univ := fun h ↦
                  hAnu (Finset.Subset.antisymm (Finset.subset_univ A) (h ▸ inter_subset_left))
                have h2ne : (A ∪ B).Nonempty := hAne.mono subset_union_left
                have h3ne : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr hAB
                have h3nu : A \ B ≠ Finset.univ := fun h ↦
                  hAnu (Finset.Subset.antisymm (Finset.subset_univ A) (h ▸ sdiff_subset))
                have h4ne : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr hBA
                have h4nu : B \ A ≠ Finset.univ := fun h ↦
                  hBnu (Finset.Subset.antisymm (Finset.subset_univ B) (h ▸ sdiff_subset))
                have hsub := cutDeg_submodular ends_H Finset.univ A B
                have hpos := cutDeg_posimodular ends_H Finset.univ A B
                have h12 : A ∩ B ∈ smallCuts ends_H k ∨ A ∪ B ∈ smallCuts ends_H k := by
                  by_cases hlt : cutDeg ends_H Finset.univ (A ∩ B) < k
                  · exact Or.inl (mem_smallCuts_iff_cutDeg.mpr ⟨h1ne, h1nu, hlt⟩)
                  · exact Or.inr (mem_smallCuts_iff_cutDeg.mpr ⟨h2ne, hunion, by omega⟩)
                have h34 : A \ B ∈ smallCuts ends_H k ∨ B \ A ∈ smallCuts ends_H k := by
                  by_cases hlt : cutDeg ends_H Finset.univ (A \ B) < k
                  · exact Or.inl (mem_smallCuts_iff_cutDeg.mpr ⟨h3ne, h3nu, hlt⟩)
                  · exact Or.inr (mem_smallCuts_iff_cutDeg.mpr ⟨h4ne, h4nu, by omega⟩)
                tauto }
  propertyGamma := by
    rw [hasPropertyGamma_iff]
    intro J S₁ S₂ C hS₁ hS₂ hsub hC hcr₁ hcr₂
    by_cases hemp : S₂ \ (S₁ ∪ C) = ∅
    · exact Or.inl hemp
    · right
      obtain ⟨_, _, hS₁lt⟩ := mem_residualPairs_smallCuts.mp hS₁
      obtain ⟨_, hS₂nu, hS₂lt⟩ := mem_residualPairs_smallCuts.mp hS₂
      obtain ⟨_, hCnu, hClt⟩ := mem_residualPairs_smallCuts.mp (cores_subset _ hC)
      obtain ⟨hinter₁, hdiff₁, _, _⟩ := Finset.crosses_iff.mp hcr₁
      obtain ⟨hinter₂, hdiff₂, _, _⟩ := Finset.crosses_iff.mp hcr₂
      have hcap_not : S₁ ∩ C ∉ residualPairs (smallCuts ends_H k) J := by
        intro hmem
        have heq := (mem_cores.mp hC).2 (S₁ ∩ C) hmem inter_subset_right
        obtain ⟨v, hv⟩ := hdiff₁
        have hvC : v ∈ C := (mem_sdiff.mp hv).1
        rw [← heq] at hvC
        exact (mem_sdiff.mp hv).2 (mem_inter.mp hvC).1
      have hcap_ge : k ≤ augCutCap ends_H J k (S₁ ∩ C) := by
        by_contra hlt
        have hne : (S₁ ∩ C).Nonempty := Finset.inter_comm C S₁ ▸ hinter₁
        have hnu : S₁ ∩ C ≠ Finset.univ := fun h ↦
          hCnu (Finset.Subset.antisymm (Finset.subset_univ C) (h ▸ inter_subset_right))
        exact hcap_not (mem_residualPairs_smallCuts.mpr ⟨hne, hnu, by omega⟩)
      have hcs_not : C \ S₂ ∉ residualPairs (smallCuts ends_H k) J := by
        intro hmem
        have heq := (mem_cores.mp hC).2 (C \ S₂) hmem sdiff_subset
        obtain ⟨v, hv⟩ := hinter₂
        have hvC : v ∈ C := (mem_inter.mp hv).1
        rw [← heq] at hvC
        exact (mem_sdiff.mp hvC).2 (mem_inter.mp hv).2
      have hcs_ge : k ≤ augCutCap ends_H J k (C \ S₂) := by
        by_contra hlt
        have hnu : C \ S₂ ≠ Finset.univ := fun h ↦
          hCnu (Finset.Subset.antisymm (Finset.subset_univ C) (h ▸ sdiff_subset))
        exact hcs_not (mem_residualPairs_smallCuts.mpr ⟨hdiff₂, hnu, by omega⟩)
      have h1 := augCutCap_submodular ends_H J k S₁ C
      have h2 := augCutCap_posimodular ends_H J k S₂ (S₁ ∪ C)
      have hdiff_eq : (S₁ ∪ C) \ S₂ = C \ S₂ := by
        ext x
        simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hns⟩ ↦ ⟨h.resolve_left fun hx ↦ hns (hsub.subset hx), hns⟩,
          fun ⟨hx, hns⟩ ↦ ⟨Or.inr hx, hns⟩⟩
      rw [hdiff_eq] at h2
      have hDne : (S₂ \ (S₁ ∪ C)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have hDnu : S₂ \ (S₁ ∪ C) ≠ Finset.univ := fun h ↦
        hS₂nu (Finset.Subset.antisymm (Finset.subset_univ S₂) (h ▸ sdiff_subset))
      exact mem_residualPairs_smallCuts.mpr ⟨hDne, hDnu, by omega⟩

/-- Bansal's sparsity observation (`main.tex:174-181`): `smallCuts ends_H k` is sparse. -/
theorem smallCuts_isSparse [Fintype E_H] (ends_H : E_H → Sym2 V) (k : ℕ) :
    IsSparse (smallCuts ends_H k) := by
  rw [isSparse_iff]
  intro J S C₁ C₂ hS hC₁ hC₂ hcr₁ hcr₂
  by_contra hne
  have hpl := (smallCuts_isGammaPliable ends_H k).pliable.of_residualPairs J
  have hdisj : Disjoint C₁ C₂ := hpl.cores_pairwise_disjoint hC₁ hC₂ hne
  obtain ⟨_, _, hSlt⟩ := mem_residualPairs_smallCuts.mp hS
  have hstep : ∀ C ∈ cores (residualPairs (smallCuts ends_H k) J), S.Crosses C →
      k + 1 ≤ 2 * augBetweenCap ends_H J k (C ∩ S) (C \ S) := by
    intro C hC hcr
    obtain ⟨_, hCnu, hClt⟩ := mem_residualPairs_smallCuts.mp (cores_subset _ hC)
    obtain ⟨hinter, _, hdiff, _⟩ := Finset.crosses_iff.mp hcr
    have hcap_ge : k ≤ augCutCap ends_H J k (C ∩ S) := by
      by_contra hlt
      have hne' : (C ∩ S).Nonempty := Finset.inter_comm S C ▸ hinter
      have hnu' : C ∩ S ≠ Finset.univ := fun h ↦
        hCnu (Finset.Subset.antisymm (Finset.subset_univ C) (h ▸ inter_subset_left))
      have hmem : C ∩ S ∈ residualPairs (smallCuts ends_H k) J :=
        mem_residualPairs_smallCuts.mpr ⟨hne', hnu', by omega⟩
      have heq := (mem_cores.mp hC).2 (C ∩ S) hmem inter_subset_left
      obtain ⟨v, hv⟩ := hdiff
      have hvC : v ∈ C := (mem_sdiff.mp hv).1
      rw [← heq] at hvC
      exact (mem_sdiff.mp hv).2 (mem_inter.mp hvC).2
    have hdiff_ge : k ≤ augCutCap ends_H J k (C \ S) := by
      by_contra hlt
      have hnu' : C \ S ≠ Finset.univ := fun h ↦
        hCnu (Finset.Subset.antisymm (Finset.subset_univ C) (h ▸ sdiff_subset))
      have hmem : C \ S ∈ residualPairs (smallCuts ends_H k) J :=
        mem_residualPairs_smallCuts.mpr ⟨hdiff, hnu', by omega⟩
      have heq := (mem_cores.mp hC).2 (C \ S) hmem sdiff_subset
      obtain ⟨v, hv⟩ := hinter
      have hvC : v ∈ C := (mem_inter.mp hv).2
      rw [← heq] at hvC
      exact (mem_sdiff.mp hvC).2 (mem_inter.mp hv).1
    have hdisj_CS : Disjoint (C ∩ S) (C \ S) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
    have hunion_CS : (C ∩ S) ∪ (C \ S) = C := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      by_cases hx : x ∈ S <;> tauto
    have hdu := augCutCap_disjoint_union ends_H J k hdisj_CS
    rw [hunion_CS] at hdu
    omega
  have hb1 := hstep C₁ hC₁ hcr₁
  have hb2 := hstep C₂ hC₂ hcr₂
  let 𝒜 : Finset (Finset V) := {C₁, C₂}
  have hpd : (𝒜 : Set (Finset V)).PairwiseDisjoint id := by
    intro X hX Y hY hXY
    simp only [𝒜, mem_coe, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact False.elim (hXY rfl)
    · exact hdisj
    · exact hdisj.symm
    · exact False.elim (hXY rfl)
  have hsum := sum_augBetweenCap_le_augCutCap ends_H J k S hpd
  have h𝒜sum : ∑ C ∈ 𝒜, augBetweenCap ends_H J k (C ∩ S) (C \ S) =
      augBetweenCap ends_H J k (C₁ ∩ S) (C₁ \ S) + augBetweenCap ends_H J k (C₂ ∩ S) (C₂ \ S) := by
    simp only [𝒜]
    rw [Finset.sum_pair hne]
  rw [h𝒜sum] at hsum
  omega

/-- Every nonempty proper cut in a `lam`-edge-connected multigraph `Cslib.Multigraph.toGraph ends_H`
has size at least `lam`. -/
theorem edgeCut_ge_of_isEdgeConnected [Fintype E_H] {ends_H : E_H → Sym2 V} {lam : ℕ}
    (hconn : (Cslib.Multigraph.toGraph ends_H).IsEdgeConnected lam)
    {S : Finset V} (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    lam ≤ #(Cslib.Multigraph.edgeCut ends_H S) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hxS⟩ := hSne
  obtain ⟨y, hySc⟩ := nonempty_compl_of_ne_univ hSnu
  have hreach := hconn.isEdgeReachable (x := x) (Set.mem_univ x) (y := y) (Set.mem_univ y)
  let F : Set E_H := (Cslib.Multigraph.edgeCut ends_H S : Set E_H)
  have hFcard : F.encard < (lam : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hlt
  have hr : ((Cslib.Multigraph.toGraph ends_H).deleteEdges F).Reachable x y :=
    Graph.isEdgeReachable_def.mp hreach hFcard
  have hcut_empty : ((Cslib.Multigraph.toGraph ends_H).deleteEdges F).edgeCut (S : Set V) = ∅ := by
    rw [Graph.edgeCut_deleteEdges, ← Cslib.Multigraph.coe_edgeCut_eq_toGraph_edgeCut ends_H S]
    exact Set.sdiff_self
  have hyS : y ∈ (S : Set V) := hr.mem_of_edgeCut_eq_empty hcut_empty (Finset.mem_coe.mpr hxS)
  exact (Finset.mem_compl.mp hySc) (Finset.mem_coe.mp hyS)

/-- `smallCuts ends_H k` is $\beta$-crossing with
$\beta = \lfloor (k - 1) / \lceil (\lambda + 1) / 2 \rceil \rfloor$
whenever every nonempty proper cut has size at least $\lambda$ (`main.tex:203-216`). -/
theorem smallCuts_isBetaCrossing_of_cut_lower [Fintype E_H] {ends_H : E_H → Sym2 V} {k lam : ℕ}
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      lam ≤ #(Cslib.Multigraph.edgeCut ends_H S)) :
    IsBetaCrossing ((k - 1) / ((lam + 2) / 2)) (smallCuts ends_H k) := by
  rw [isBetaCrossing_iff]
  intro J C 𝒜 hC h𝒜 hdisj hcross
  obtain ⟨_, hCnu, hClt⟩ := mem_residualPairs_smallCuts.mp (cores_subset _ hC)
  have hstep : ∀ S ∈ 𝒜, (lam + 2) / 2 ≤ augBetweenCap ends_H J k (S ∩ C) (S \ C) := by
    intro S hS
    obtain ⟨_, hSnu, hSlt⟩ := mem_residualPairs_smallCuts.mp (h𝒜 hS)
    obtain ⟨hinter, _, hdiff, _⟩ := Finset.crosses_iff.mp (hcross S hS)
    have hcap_ge : k ≤ augCutCap ends_H J k (S ∩ C) := by
      by_contra hlt
      have hne' : (S ∩ C).Nonempty := Finset.inter_comm C S ▸ hinter
      have hnu' : S ∩ C ≠ Finset.univ := fun h ↦
        hCnu (Finset.Subset.antisymm (Finset.subset_univ C) (h ▸ inter_subset_right))
      have hmem : S ∩ C ∈ residualPairs (smallCuts ends_H k) J :=
        mem_residualPairs_smallCuts.mpr ⟨hne', hnu', by omega⟩
      have heq := (mem_cores.mp hC).2 (S ∩ C) hmem inter_subset_right
      obtain ⟨v, hv⟩ := (Finset.crosses_iff.mp (hcross S hS)).2.1
      have hvC : v ∈ C := (mem_sdiff.mp hv).1
      rw [← heq] at hvC
      exact (mem_sdiff.mp hv).2 (mem_inter.mp hvC).1
    have hsc_nu : S \ C ≠ Finset.univ := fun h ↦
      hSnu (Finset.Subset.antisymm (Finset.subset_univ S) (h ▸ sdiff_subset))
    have hsc_ge : lam ≤ augCutCap ends_H J k (S \ C) := by
      have h1 := hcut (S \ C) hdiff hsc_nu
      rw [← cutEdges_univ_eq_edgeCut, ← cutDeg_eq_card] at h1
      unfold augCutCap
      omega
    have hdisj_SC : Disjoint (S ∩ C) (S \ C) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
    have hunion_SC : (S ∩ C) ∪ (S \ C) = S := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      by_cases hx : x ∈ C <;> tauto
    have hdu := augCutCap_disjoint_union ends_H J k hdisj_SC
    rw [hunion_SC] at hdu
    omega
  have hsum_ge : #𝒜 * ((lam + 2) / 2) ≤ ∑ S ∈ 𝒜, augBetweenCap ends_H J k (S ∩ C) (S \ C) := by
    calc
      #𝒜 * ((lam + 2) / 2) = ∑ _S ∈ 𝒜, (lam + 2) / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ ∑ S ∈ 𝒜, augBetweenCap ends_H J k (S ∩ C) (S \ C) :=
        Finset.sum_le_sum hstep
  have hsum_le : ∑ S ∈ 𝒜, augBetweenCap ends_H J k (S ∩ C) (S \ C) ≤ augCutCap ends_H J k C :=
    sum_augBetweenCap_le_augCutCap ends_H J k C hdisj
  have hmul_le : #𝒜 * ((lam + 2) / 2) ≤ k - 1 := by omega
  have hpos : 0 < (lam + 2) / 2 := by omega
  exact (Nat.le_div_iff_mul_le hpos).mpr hmul_le

/-- `smallCuts ends_H k` is $\beta$-crossing for any $\lambda$-edge-connected multigraph
`Cslib.Multigraph.toGraph ends_H` (`main.tex:203-216`). -/
theorem smallCuts_isBetaCrossing [Fintype E_H] {ends_H : E_H → Sym2 V} {k lam : ℕ}
    (hconn : (Cslib.Multigraph.toGraph ends_H).IsEdgeConnected lam) :
    IsBetaCrossing ((k - 1) / ((lam + 2) / 2)) (smallCuts ends_H k) :=
  smallCuts_isBetaCrossing_of_cut_lower fun _ hne hnu ↦
    edgeCut_ge_of_isEdgeConnected hconn hne hnu

/-- Corollary `c:be` (`main.tex:218-222`) for finite multigraphs: for a $\lambda$-edge-connected
multigraph `ends_H`, any WGMV execution for `Small Cuts Cover` on `smallCuts ends_H k` achieves
approximation ratio $6 - \frac{1}{\beta + 1}$ with
$\beta = \lfloor (k - 1) / \lceil (\lambda + 1) / 2 \rceil \rfloor$. -/
theorem corollary_smallCutsCover_approx [Fintype E_H] [DecidableEq E]
    {ends_H : E_H → Sym2 V} {ends : E → Sym2 V} {c : E → ℝ} {k lam : ℕ}
    (hconn : (Cslib.Multigraph.toGraph ends_H).IsEdgeConnected lam)
    (run : WGMVRun ends (smallCuts ends_H k) c) :
    let β := (k - 1) / ((lam + 2) / 2)
    ∑ e ∈ run.output, c e ≤ (6 - 1 / ((β : ℝ) + 1)) * ∑ S ∈ smallCuts ends_H k, run.dual S :=
  theorem_2_sparse_betaCrossing_approx
    (smallCuts_isGammaPliable ends_H k)
    (smallCuts_isSparse ends_H k)
    (smallCuts_isBetaCrossing hconn)
    run

/-- Corollary `c:be` (`main.tex:218-222`) against any integral cover `J*` of `smallCuts`. -/
theorem corollary_smallCutsCover_approx_cover [Fintype E_H] [DecidableEq E]
    {ends_H : E_H → Sym2 V} {ends : E → Sym2 V} {c : E → ℝ} {k lam : ℕ}
    (hconn : (Cslib.Multigraph.toGraph ends_H).IsEdgeConnected lam)
    (run : WGMVRun ends (smallCuts ends_H k) c)
    {Jstar : Finset E} (hJstar : CoversFamily ends Jstar (smallCuts ends_H k)) :
    let β := (k - 1) / ((lam + 2) / 2)
    ∑ e ∈ run.output, c e ≤ (6 - 1 / ((β : ℝ) + 1)) * ∑ e ∈ Jstar, c e :=
  theorem_2_sparse_betaCrossing_approx_cover
    (smallCuts_isGammaPliable ends_H k)
    (smallCuts_isSparse ends_H k)
    (smallCuts_isBetaCrossing hconn)
    run hJstar

/-- Corollary `c:be` (`main.tex:218-222`) against any fractional primal LP solution `x`. -/
theorem corollary_smallCutsCover_approx_primal [Fintype E_H] [Fintype E] [DecidableEq E]
    {ends_H : E_H → Sym2 V} {ends : E → Sym2 V} {c : E → ℝ} {k lam : ℕ}
    (hconn : (Cslib.Multigraph.toGraph ends_H).IsEdgeConnected lam)
    (run : WGMVRun ends (smallCuts ends_H k) c)
    {x : E → ℝ} (hx : IsPrimalFeasible ends (smallCuts ends_H k) x) :
    let β := (k - 1) / ((lam + 2) / 2)
    ∑ e ∈ run.output, c e ≤ (6 - 1 / ((β : ℝ) + 1)) * ∑ e : E, c e * x e :=
  theorem_2_sparse_betaCrossing_approx_primal
    (smallCuts_isGammaPliable ends_H k)
    (smallCuts_isSparse ends_H k)
    (smallCuts_isBetaCrossing hconn)
    run hx

/-- The small-cuts family of a finite `SimpleGraph V`, defined via its edge multigraph
`Subtype.val : H.edgeFinset → Sym2 V`. -/
noncomputable def smallCutsSimple (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) :
    Finset (Finset V) :=
  smallCuts (Subtype.val : H.edgeFinset → Sym2 V) k

/-- Every nonempty proper cut in a `lam`-edge-connected `SimpleGraph V` has size at least `lam`. -/
theorem simpleGraph_edgeCut_ge_of_isEdgeConnected {H : SimpleGraph V} [DecidableRel H.Adj] {lam : ℕ}
    (hconn : H.IsEdgeConnected lam)
    {S : Finset V} (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    lam ≤ #(Cslib.Multigraph.edgeCut (Subtype.val : H.edgeFinset → Sym2 V) S) := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hxS⟩ := hSne
  obtain ⟨y, hySc⟩ := nonempty_compl_of_ne_univ hSnu
  have hGconn : (Graph.ofSimpleGraph H).IsEdgeConnected lam :=
    (Graph.isEdgeConnected_ofSimpleGraph_iff H lam).mpr hconn
  have hreach := hGconn.isEdgeReachable (x := x) (Set.mem_univ x) (y := y) (Set.mem_univ y)
  let ec := Cslib.Multigraph.edgeCut (Subtype.val : H.edgeFinset → Sym2 V) S
  let F : Set (Sym2 V) := (ec.image Subtype.val : Finset (Sym2 V))
  have hF_eq : F = (Graph.ofSimpleGraph H).edgeCut (S : Set V) := by
    ext p
    simp only [F, ec, Finset.mem_coe, mem_image, Cslib.Multigraph.mem_edgeCut]
    constructor
    · rintro ⟨⟨q, hq⟩, ⟨v, hv, w, hw, hpq⟩, rfl⟩
      rw [Graph.mem_edgeCut_iff]
      refine ⟨v, w, ?_, Finset.mem_coe.mpr hv, Finset.mem_coe.not.mpr (Finset.mem_compl.mp hw)⟩
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨hpq, SimpleGraph.mem_edgeFinset.mp hq⟩
    · intro hp
      rw [Graph.mem_edgeCut_iff] at hp
      obtain ⟨v, w, hlink, hv, hw⟩ := hp
      rw [Graph.ofSimpleGraph_isLink] at hlink
      have hmem : p ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hlink.2
      refine ⟨⟨p, hmem⟩, ⟨v, Finset.mem_coe.mp hv, w,
        Finset.mem_compl.mpr (Finset.mem_coe.not.mp hw), hlink.1⟩, rfl⟩
  have hFcard : F.encard < (lam : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    have hle : #(ec.image Subtype.val) ≤ #ec := Finset.card_image_le
    exact_mod_cast (lt_of_le_of_lt hle hlt)
  have hr : ((Graph.ofSimpleGraph H).deleteEdges F).Reachable x y :=
    Graph.isEdgeReachable_def.mp hreach hFcard
  have hcut_empty : ((Graph.ofSimpleGraph H).deleteEdges F).edgeCut (S : Set V) = ∅ := by
    rw [Graph.edgeCut_deleteEdges, ← hF_eq]
    exact Set.sdiff_self
  have hyS : y ∈ (S : Set V) := hr.mem_of_edgeCut_eq_empty hcut_empty (Finset.mem_coe.mpr hxS)
  exact (Finset.mem_compl.mp hySc) (Finset.mem_coe.mp hyS)

/-- Corollary `c:be` (`main.tex:218-222`) for `SimpleGraph V`: for a $\lambda$-edge-connected
finite simple graph `H`, the WGMV algorithm for `Small Cuts Cover` on `smallCutsSimple H k`
achieves approximation ratio $6 - \frac{1}{\beta + 1}$ with
$\beta = \lfloor (k - 1) / \lceil (\lambda + 1) / 2 \rceil \rfloor$. -/
theorem corollary_smallCutsCover_simpleGraph_approx [DecidableEq E]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ends : E → Sym2 V} {c : E → ℝ} {k lam : ℕ}
    (hconn : H.IsEdgeConnected lam)
    (run : WGMVRun ends (smallCutsSimple H k) c) :
    let β := (k - 1) / ((lam + 2) / 2)
    ∑ e ∈ run.output, c e ≤ (6 - 1 / ((β : ℝ) + 1)) * ∑ S ∈ smallCutsSimple H k, run.dual S :=
  theorem_2_sparse_betaCrossing_approx
    (smallCuts_isGammaPliable _ k)
    (smallCuts_isSparse _ k)
    (smallCuts_isBetaCrossing_of_cut_lower fun _ hne hnu ↦
      simpleGraph_edgeCut_ge_of_isEdgeConnected hconn hne hnu)
    run

end SmallCutsFamily

section NonVacuityWitnesses

/-- The $4$-cycle $C_4$ on `Fin 4` as a finite multigraph with `4` edges. -/
def cycle4Ends : Fin 4 → Sym2 (Fin 4)
  | ⟨0, _⟩ => s(0, 1)
  | ⟨1, _⟩ => s(1, 2)
  | ⟨2, _⟩ => s(2, 3)
  | ⟨3, _⟩ => s(3, 0)

/-- The complete graph $K_4$ (augmenting edges) on `Fin 4` with `6` edges. -/
def complete4Ends : Fin 6 → Sym2 (Fin 4)
  | ⟨0, _⟩ => s(0, 1)
  | ⟨1, _⟩ => s(1, 2)
  | ⟨2, _⟩ => s(2, 3)
  | ⟨3, _⟩ => s(3, 0)
  | ⟨4, _⟩ => s(0, 2)
  | ⟨5, _⟩ => s(1, 3)

/-- Every nonempty proper cut of $C_4$ has size at least $2$. -/
private theorem cycle4_cut_ge_two :
    ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      2 ≤ #(Cslib.Multigraph.edgeCut cycle4Ends S) := by
  decide

/-- Every distinct pair of vertices in `Fin 4` is joined by an edge of `complete4Ends`. -/
private theorem complete4_has_edge :
    ∀ u v : Fin 4, u ≠ v → ∃ e : Fin 6, complete4Ends e = s(u, v) := by
  decide

/-- Every nonempty proper subset of `Fin 4` is crossed by some edge of $K_4$. -/
private theorem complete4_covers_smallCuts :
    CoversFamily complete4Ends Finset.univ (smallCuts cycle4Ends 3) := by
  rw [coversFamily_iff]
  intro S hS
  obtain ⟨hSne, hSnu, _⟩ := mem_smallCuts.mp hS
  obtain ⟨u, huS⟩ := hSne
  obtain ⟨v, hvSc⟩ := nonempty_compl_of_ne_univ hSnu
  have hvS : v ∉ S := Finset.mem_compl.mp hvSc
  have hne : u ≠ v := fun h ↦ hvS (h ▸ huS)
  obtain ⟨e, he⟩ := complete4_has_edge u v hne
  refine covers_iff.mpr ⟨e, mem_univ e, ?_⟩
  rw [he, Sym2.crosses_mk_iff]
  exact Or.inl ⟨Finset.mem_coe.mpr huS, Finset.mem_coe.not.mpr hvS⟩

/-- Joint non-degenerate non-vacuity witness for Theorems `t:1`, `t:2`, and Corollary `c:be`:
on the $4$-cycle $C_4$ with $k = 3$ and $\lambda = 2$ ($\beta = 1$), `smallCuts cycle4Ends 3`
is $\gamma$-pliable, sparse, and $1$-crossing with $4$ disjoint cores, and admits a nontrivial
unit-cost WGMV execution covering all $12$ small cuts with approximation ratio $6 - 1/2 = 11/2$. -/
theorem witness_smallCuts_cycle4 :
    ∃ (ℱ : Finset (Finset (Fin 4))) (run : WGMVRun complete4Ends ℱ (fun _ ↦ (1 : ℝ))),
      IsGammaPliable ℱ ∧
      IsSparse ℱ ∧
      IsBetaCrossing 1 ℱ ∧
      4 ≤ #(cores ℱ) ∧
      CoversFamily complete4Ends run.output ℱ ∧
      run.output.Nonempty ∧
      ∑ _e ∈ run.output, (1 : ℝ) ≤ (6 - 1 / ((1 : ℝ) + 1)) * ∑ S ∈ ℱ, run.dual S := by
  let ℱ := smallCuts cycle4Ends 3
  have hgp : IsGammaPliable ℱ := smallCuts_isGammaPliable cycle4Ends 3
  have hsp : IsSparse ℱ := smallCuts_isSparse cycle4Ends 3
  have hβ : IsBetaCrossing 1 ℱ :=
    smallCuts_isBetaCrossing_of_cut_lower (k := 3) cycle4_cut_ge_two
  have hsing : ∀ v : Fin 4, ({v} : Finset (Fin 4)) ∈ cores ℱ := by
    intro v
    have hmem : ({v} : Finset (Fin 4)) ∈ ℱ := by
      rw [mem_smallCuts]
      refine ⟨Finset.singleton_nonempty v, ?_, ?_⟩
      · fin_cases v <;> decide
      · fin_cases v <;> decide
    refine mem_cores.mpr ⟨hmem, fun T hT hTv ↦ ?_⟩
    have hTne := hgp.pliable.nonempty_of_mem hT
    obtain ⟨w, hwT⟩ := hTne
    have hwv : w = v := mem_singleton.mp (hTv hwT)
    exact Finset.Subset.antisymm hTv (Finset.singleton_subset_iff.mpr (hwv ▸ hwT))
  have hcores4 : 4 ≤ #(cores ℱ) := by
    have hsub : (Finset.univ.image fun v : Fin 4 ↦ ({v} : Finset (Fin 4))) ⊆ cores ℱ := by
      intro S hS
      obtain ⟨v, _, rfl⟩ := mem_image.mp hS
      exact hsing v
    have hinj : Function.Injective (fun v : Fin 4 ↦ ({v} : Finset (Fin 4))) :=
      Finset.singleton_injective
    have hcard : #(Finset.univ.image fun v : Fin 4 ↦ ({v} : Finset (Fin 4))) = 4 := by
      rw [Finset.card_image_of_injective _ hinj]
      decide
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨run⟩ :=
    wgmvRun_exists complete4_covers_smallCuts (c := fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
  have hout_ne : run.output.Nonempty := by
    have h0 : ({(0 : Fin 4)} : Finset (Fin 4)) ∈ ℱ := cores_subset ℱ (hsing 0)
    obtain ⟨e, he, _⟩ := covers_iff.mp (coversFamily_iff.mp run.output_coversFamily _ h0)
    exact ⟨e, he⟩
  have hratio := theorem_2_sparse_betaCrossing_approx hgp hsp hβ run
  exact ⟨ℱ, run, hgp, hsp, hβ, hcores4, run.output_coversFamily, hout_ne,
    by simpa only [Nat.cast_one] using hratio⟩

/-- Parent map for the $6$-node witness black-white tree. -/
private def bwParent : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 1

/-- Depth function for the $6$-node witness black-white tree. -/
private def bwDepth : Fin 6 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 2

/-- Black-node set (`0, 3, 4, 5` black; `1, 2` white) for the witness tree. -/
private def bwIsBlack : Set (Fin 6) := {0, 3, 4, 5}

/-- Edge weights (`w(1) = 3`, `w(3) = 4`, other edges `2`) for the witness tree. -/
private def bwWeight : Fin 6 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2

/-- Underlying `RootedTree` of the $6$-node witness tree. -/
private def bwRootedTree : RootedTree (Fin 6) where
  nodes := Finset.univ
  root := 0
  parent := bwParent
  depth := bwDepth
  root_mem := mem_univ 0
  parent_mem _ _ _ := mem_univ _
  depth_parent_lt := by
    intro v _ hne
    fin_cases v
    · exact False.elim (hne rfl)
    · decide
    · decide
    · decide
    · decide
    · decide

private theorem bwRootedTree_children_1 : bwRootedTree.children 1 = {2, 5} := by
  ext v
  rw [RootedTree.mem_children]
  fin_cases v <;> simp [bwRootedTree, bwParent]

private theorem bwRootedTree_children_2 : bwRootedTree.children 2 = {3, 4} := by
  ext v
  rw [RootedTree.mem_children]
  fin_cases v <;> simp [bwRootedTree, bwParent]

/-- Concrete $6$-node `BlackWhiteTree` witness with a bad pair `(3, 1)`. -/
private def bwTree : BlackWhiteTree (Fin 6) where
  toRootedTree := bwRootedTree
  isBlack := bwIsBlack
  weight := bwWeight
  leaf_black := by
    intro v hv
    have hemp := (RootedTree.mem_leaves.mp hv).2
    fin_cases v
    · simp [bwIsBlack]
    · exfalso
      change bwRootedTree.children 1 = ∅ at hemp
      have h2 : (2 : Fin 6) ∈ bwRootedTree.children 1 := by
        rw [bwRootedTree_children_1]; simp
      rw [hemp] at h2
      exact Finset.notMem_empty _ h2
    · exfalso
      change bwRootedTree.children 2 = ∅ at hemp
      have h3 : (3 : Fin 6) ∈ bwRootedTree.children 2 := by
        rw [bwRootedTree_children_2]; simp
      rw [hemp] at h3
      exact Finset.notMem_empty _ h3
    · simp [bwIsBlack]
    · simp [bwIsBlack]
    · simp [bwIsBlack]
  one_child_black := by
    intro v _ hne h1
    fin_cases v
    · exact False.elim (hne rfl)
    · exfalso
      have hc : #(bwRootedTree.children 1) = 2 := by rw [bwRootedTree_children_1]; decide
      change #(bwRootedTree.children 1) = 1 at h1
      omega
    · exfalso
      have hc : #(bwRootedTree.children 2) = 2 := by rw [bwRootedTree_children_2]; decide
      change #(bwRootedTree.children 2) = 1 at h1
      omega
    · simp [bwIsBlack]
    · simp [bwIsBlack]
    · simp [bwIsBlack]

/-- Joint non-degenerate non-vacuity witness for `BlackWhiteTree` (`ShortcutTree.lean`):
a $6$-node tree on `Fin 6` with $3$ black leaves (`3, 4, 5`), $2$ white internal branching nodes
(`1, 2`), a black root (`0`), and a bad pair `(3, 1)` of heavy edges with weights $4$ and $3$. -/
theorem witness_blackWhiteTree_badPair :
    ∃ T : BlackWhiteTree (Fin 6),
      #T.blackNodes = 4 ∧
      #T.whiteNodes = 2 ∧
      T.IsBadPair 3 1 ∧
      T.totalWeight + 2 ≤ 7 * #T.blackNodes := by
  have hB : #bwTree.blackNodes = 4 := by
    have heq : bwTree.blackNodes = {0, 3, 4, 5} := by
      ext v
      rw [bwTree.mem_blackNodes]
      fin_cases v <;> simp [bwTree, bwRootedTree, bwIsBlack]
    rw [heq]; decide
  have hW : #bwTree.whiteNodes = 2 := by
    have heq : bwTree.whiteNodes = {1, 2} := by
      ext v
      rw [bwTree.mem_whiteNodes]
      fin_cases v <;> simp [bwTree, bwRootedTree, bwIsBlack]
    rw [heq]; decide
  have hheavy_cases : ∀ e : Fin 6, bwTree.IsHeavy e → e = 1 ∨ e = 3 := by
    intro e he
    have h3 : 3 ≤ bwWeight e := (BlackWhiteTree.isHeavy_iff.mp he).2
    fin_cases e
    · simp [bwWeight] at h3
    · exact Or.inl rfl
    · simp [bwWeight] at h3
    · exact Or.inr rfl
    · simp [bwWeight] at h3
    · simp [bwWeight] at h3
  have hbad : bwTree.IsBadPair 3 1 := by
    rw [BlackWhiteTree.isBadPair_iff]
    have h3E : (3 : Fin 6) ∈ bwTree.edges := RootedTree.mem_edges.mpr ⟨by decide, mem_univ _⟩
    have h1E : (1 : Fin 6) ∈ bwTree.edges := RootedTree.mem_edges.mpr ⟨by decide, mem_univ _⟩
    have hdesc : bwTree.IsDesc (bwTree.parent 3) 1 :=
      .step (mem_univ 2) (by decide) (.refl 1 (mem_univ 1))
    refine ⟨BlackWhiteTree.isHeavy_iff.mpr ⟨h3E, by decide⟩,
      BlackWhiteTree.isHeavy_iff.mpr ⟨h1E, by decide⟩,
      BlackWhiteTree.edgeBelow_iff.mpr ⟨h3E, h1E, hdesc⟩, ?_⟩
    intro x _ h2x hx1
    have hd1 : bwDepth x ≤ 2 := h2x.depth_le
    have hd2 : 1 ≤ bwDepth x := hx1.depth_le
    fin_cases x
    · simp [bwDepth] at hd2
    · simp [bwTree, bwIsBlack]
    · simp [bwTree, bwIsBlack]
    · simp [bwDepth] at hd1
    · simp [bwDepth] at hd1
    · exfalso
      cases h2x with
      | step _ _ h' =>
        have hd5 : 2 ≤ bwDepth 1 := h'.depth_le
        simp [bwDepth] at hd5
  have hw5 : ∀ e ∈ bwTree.edges, bwTree.weight e ≤ 5 := by
    intro e _
    fin_cases e <;> decide
  have hbad_sum : ∀ e e', bwTree.IsBadPair e e' → bwTree.weight e + bwTree.weight e' ≤ 7 := by
    intro e e' hb
    obtain ⟨heH, he'H, hbel, _⟩ := BlackWhiteTree.isBadPair_iff.mp hb
    have hde : bwDepth e' ≤ bwDepth (bwParent e) :=
      (BlackWhiteTree.edgeBelow_iff.mp hbel).2.2.depth_le
    rcases hheavy_cases e heH with rfl | rfl <;> rcases hheavy_cases e' he'H with rfl | rfl
    · simp [bwParent, bwDepth] at hde
    · simp [bwParent, bwDepth] at hde
    · decide
    · simp [bwParent, bwDepth] at hde
  have hbad_mid : ∀ e e', bwTree.IsBadPair e e' →
      ∀ m, bwTree.IsHeavy m → bwTree.EdgeBelow e m → bwTree.EdgeBelow m e' → False := by
    intro e e' hb m hm hem hme'
    obtain ⟨heH, he'H, _, _⟩ := BlackWhiteTree.isBadPair_iff.mp hb
    have hde1 : bwDepth m ≤ bwDepth (bwParent e) :=
      (BlackWhiteTree.edgeBelow_iff.mp hem).2.2.depth_le
    have hde2 : bwDepth e' ≤ bwDepth (bwParent m) :=
      (BlackWhiteTree.edgeBelow_iff.mp hme').2.2.depth_le
    rcases hheavy_cases e heH with rfl | rfl <;>
      rcases hheavy_cases m hm with rfl | rfl <;>
      rcases hheavy_cases e' he'H with rfl | rfl <;>
      simp [bwParent, bwDepth] at hde1 hde2
  exact ⟨bwTree, hB, hW, hbad,
    bwTree.totalWeight_le_seven_mul_black_sub_two_of_badPair_bounds hw5 hbad_sum hbad_mid⟩

end NonVacuityWitnesses

end Papers.arxiv_2504_03910
