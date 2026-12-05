module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Blažej, Michał Dębski, Zbigniew
   Lonc, Marta Piecyk, Paweł Rzążewski, "On Approximate MMS Allocations on Restricted Graph
   Classes", arXiv:2508.06343, https://arxiv.org/abs/2508.06343. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06343.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2508_06343.Preliminaries

/-!
# Section 4: Complete Multipartite Graphs

This module formalizes Section 4 (`Complete multipartite graphs`) of Blažej, Dębski, Lonc, Piecyk,
and Rzążewski, *On Approximate MMS Allocations on Restricted Graph Classes* (`arXiv:2508.06343`):

- `exists_quarter_mmsAllocation_of_isCompleteMultipartite_connected`: every connected complete
  multipartite graph and every nonempty set of agents with nonnegative utilities admits a
  `(1 / 4)`-mms-allocation.
- `exists_quarter_mmsAllocation_of_isCompleteMultipartite` (**Theorem 3**,
  `\label{thm:multipartiteintro}` & `main.tex:564-566`): every complete multipartite graph with at
  least two parts and every nonempty set of agents admits a `(1 / 4)`-mms-allocation.
-/

public section

namespace Papers.arxiv_2508_06343

open Finset

section CompleteMultipartiteProof

variable {V : Type*}

/-- Any bundle of cardinality at least `2` cannot be contained in an independent set `X`. -/
private lemma exists_mem_sdiff_of_isBundle_of_two_le_card [DecidableEq V]
    {G : SimpleGraph V} {S X : Finset V} (hS : IsBundle G S) (hcard : 2 ≤ S.card)
    (hX : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) :
    (S \ X).Nonempty := by
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnot
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨p⟩ := ((isBundle_iff S).mp hS) ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact hxy rfl
  | @cons _ z _ hadj _ =>
    exact hX x (hnot hx) z.1 (hnot z.2) hadj

/-- A set `insert w A` is a bundle whenever `w` is adjacent to every vertex of `A`. -/
private lemma isBundle_insert_of_forall_adj [DecidableEq V]
    {G : SimpleGraph V} {A : Finset V} {w : V} (hadj : ∀ x ∈ A, G.Adj x w) :
    IsBundle G (insert w A) := by
  rw [isBundle_iff]
  intro a b
  have hreach : ∀ x : ((insert w A : Finset V) : Set V),
      (G.induce ((insert w A : Finset V) : Set V)).Reachable x
        ⟨w, Finset.mem_insert_self w A⟩ := by
    intro ⟨x, hx⟩
    have hx' : x ∈ insert w A := Finset.mem_coe.mp hx
    rcases Finset.mem_insert.mp hx' with rfl | hxA
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (hadj x hxA)
  exact (hreach a).trans (hreach b).symm

/-- For a `(1 / 4)`-mms-bounded agent on a connected graph `G`, `mms` is strictly positive and
every bundle of any mms-partition has cardinality at least `5`. -/
private lemma five_le_card_bundle_of_quarter_bounded [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {n : ℕ} (hn : 0 < n)
    {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) (hb : IsMMSBounded G hn u (1 / 4)) :
    0 < mms G hn u ∧
      ∃ P : GraphPartition G n, ∀ j : Fin n, 5 ≤ (P.bundle j).card := by
  have hP_ex : Nonempty (GraphPartition G n) := nonempty_graphPartition_of_connected hconn hn
  obtain ⟨v₀⟩ := hconn.nonempty
  have hmms_pos : 0 < mms G hn u := by
    have h1 : 0 ≤ u v₀ := hu v₀
    have h2 : u v₀ < (1 / 4) * mms G hn u := (isMMSBounded_iff.mp hb) v₀
    linarith
  obtain ⟨P, hP⟩ := exists_mmsPartition G hn u hP_ex
  refine ⟨hmms_pos, P, fun j ↦ ?_⟩
  by_contra hlt
  have hle4 : (P.bundle j).card ≤ 4 := by omega
  have hge : mms G hn u ≤ bundleUtility u (P.bundle j) := by
    rw [← hP]
    exact minBundleUtility_le hn P.toGraphPacking u j
  by_cases hemp : P.bundle j = ∅
  · rw [hemp, bundleUtility_empty] at hge
    linarith
  · have hne : (P.bundle j).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hlt_sum : bundleUtility u (P.bundle j) <
        ((P.bundle j).card : ℝ) * ((1 / 4) * mms G hn u) := by
      rw [bundleUtility_eq_sum]
      calc ∑ v ∈ P.bundle j, u v
          < ∑ _v ∈ P.bundle j, ((1 / 4) * mms G hn u) :=
            Finset.sum_lt_sum_of_nonempty hne fun v _ ↦ (isMMSBounded_iff.mp hb) v
        _ = ((P.bundle j).card : ℝ) * ((1 / 4) * mms G hn u) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : ((P.bundle j).card : ℝ) ≤ 4 := by exact_mod_cast hle4
    have hle_mms : ((P.bundle j).card : ℝ) * ((1 / 4) * mms G hn u) ≤ mms G hn u := by
      nlinarith
    linarith

/-- Balanced bipartition of a connected complete multipartite graph when a `(1 / 4)`-mms-bounded
agent exists: `V` splits into `V₁, V₂` with every edge between `V₁` and `V₂` present and
`n ≤ V₁.card`, `n ≤ V₂.card`. -/
private lemma exists_balanced_bipartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) (hconn : G.Connected)
    {n : ℕ} (hn : 0 < n) {u₀ : V → ℝ} (hu₀ : ∀ v, 0 ≤ u₀ v)
    (hb₀ : IsMMSBounded G hn u₀ (1 / 4)) :
    ∃ V₁ V₂ : Finset V,
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Finset.univ ∧
      n ≤ V₁.card ∧ n ≤ V₂.card ∧
      (∀ x ∈ V₁, ∀ y ∈ V₂, G.Adj x y) := by
  classical
  obtain ⟨_, P, hP5⟩ := five_le_card_bundle_of_quarter_bounded hconn hn hu₀ hb₀
  have h5n : 5 * n ≤ Fintype.card V := by
    have hsum : 5 * n ≤ ∑ j : Fin n, (P.bundle j).card := by
      calc 5 * n = ∑ _j : Fin n, 5 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ j : Fin n, (P.bundle j).card := Finset.sum_le_sum fun j _ ↦ hP5 j
    have hcard_bi : (Finset.univ.biUnion P.bundle).card = ∑ j : Fin n, (P.bundle j).card :=
      Finset.card_biUnion fun a _ b _ hab ↦ P.pairwiseDisjoint hab
    calc 5 * n ≤ (Finset.univ.biUnion P.bundle).card := hcard_bi ▸ hsum
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  let Q := Quotient hG.setoid
  have : Finite Q := Quotient.finite _
  let _ := Fintype.ofFinite Q
  let k := Fintype.card Q
  let part : Q → Finset V := fun c ↦ Finset.univ.filter fun v : V ↦ (⟦v⟧ : Q) = c
  let eQ : Fin k ≃ Q := (Fintype.equivFin Q).symm
  let f : Fin k → ℕ := fun r ↦ (part (eQ r)).card
  let σ : Equiv.Perm (Fin k) := Tuple.sort f
  let X : Fin k → Finset V := fun r ↦ part (eQ (σ r))
  have hX_mono : Monotone fun r : Fin k ↦ (X r).card := Tuple.monotone_sort f
  have hX_disj : ∀ a b : Fin k, a ≠ b → Disjoint (X a) (X b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    have ha : (⟦v⟧ : Q) = eQ (σ a) := (Finset.mem_filter.mp hva).2
    have hb : (⟦v⟧ : Q) = eQ (σ b) := (Finset.mem_filter.mp hvb).2
    exact hab (σ.injective (eQ.injective (ha.symm.trans hb)))
  have hX_cov : Finset.univ.biUnion X = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    refine ⟨σ.symm (eQ.symm (⟦v⟧ : Q)), ?_⟩
    simp [X, part]
  have hX_indep : ∀ r : Fin k, ∀ a ∈ X r, ∀ b ∈ X r, ¬ G.Adj a b := by
    intro r a ha b hb
    have ha' : (⟦a⟧ : Q) = eQ (σ r) := (Finset.mem_filter.mp ha).2
    have hb' : (⟦b⟧ : Q) = eQ (σ r) := (Finset.mem_filter.mp hb).2
    exact Quotient.exact (ha'.trans hb'.symm)
  have hX_adj : ∀ a b : Fin k, a ≠ b → ∀ x ∈ X a, ∀ y ∈ X b, G.Adj x y := by
    intro a b hab x hx y hy
    by_contra hnot
    have hx' : (⟦x⟧ : Q) = eQ (σ a) := (Finset.mem_filter.mp hx).2
    have hy' : (⟦y⟧ : Q) = eQ (σ b) := (Finset.mem_filter.mp hy).2
    have heq : (⟦x⟧ : Q) = ⟦y⟧ := Quotient.sound hnot
    exact hab (σ.injective (eQ.injective (hx'.symm.trans (heq.trans hy'))))
  have hcompl_ge_n : ∀ r : Fin k, n ≤ (Finset.univ \ X r).card := by
    intro r
    have heach : ∀ j : Fin n, 1 ≤ (P.bundle j \ X r).card := fun j ↦
      Finset.one_le_card.mpr (exists_mem_sdiff_of_isBundle_of_two_le_card (P.isBundle j)
        (by have := hP5 j; omega) (hX_indep r))
    have hdisj_s : ∀ a b : Fin n, a ≠ b → Disjoint (P.bundle a \ X r) (P.bundle b \ X r) :=
      fun a b hab ↦ (P.pairwiseDisjoint hab).mono Finset.sdiff_subset Finset.sdiff_subset
    have hsub_s : (Finset.univ.biUnion fun j : Fin n ↦ P.bundle j \ X r) ⊆ Finset.univ \ X r := by
      intro v hv
      obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hvj).2⟩
    calc n = ∑ _j : Fin n, 1 := by simp
      _ ≤ ∑ j : Fin n, (P.bundle j \ X r).card := Finset.sum_le_sum fun j _ ↦ heach j
      _ = (Finset.univ.biUnion fun j : Fin n ↦ P.bundle j \ X r).card :=
            (Finset.card_biUnion fun a _ b _ hab ↦ hdisj_s a b hab).symm
      _ ≤ (Finset.univ \ X r).card := Finset.card_le_card hsub_s
  have hk_pos : 0 < k := by
    obtain ⟨v₀⟩ := hconn.nonempty
    exact Fintype.card_pos_iff.mpr ⟨⟦v₀⟧⟩
  have hk2 : 2 ≤ k := by
    by_contra hk1
    have hkeq : k = 1 := by omega
    let r0 : Fin k := ⟨0, hk_pos⟩
    have hX_univ : X r0 = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      have hv : v ∈ Finset.univ.biUnion X := hX_cov ▸ Finset.mem_univ v
      obtain ⟨r, _, hvr⟩ := Finset.mem_biUnion.mp hv
      have hr : r = r0 := Fin.ext (by have := r.isLt; dsimp [r0]; omega)
      exact hr ▸ hvr
    have h0 := hcompl_ge_n r0
    rw [hX_univ, Finset.sdiff_self, Finset.card_empty] at h0
    omega
  let prefIdx : Fin k → Finset (Fin k) := fun r ↦ Finset.univ.filter fun i : Fin k ↦ i ≤ r
  let pref : Fin k → ℕ := fun r ↦ ∑ i ∈ prefIdx r, (X i).card
  have hpref_last : pref ⟨k - 1, by omega⟩ = Fintype.card V := by
    have hIic : prefIdx ⟨k - 1, by omega⟩ = Finset.univ := by
      ext i
      simp only [prefIdx, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      omega
    dsimp only [pref]
    rw [hIic, ← Finset.card_biUnion (fun a _ b _ hab ↦ hX_disj a b hab), hX_cov, Finset.card_univ]
  let S_ge : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ n ≤ pref r
  have hS_ge_ne : S_ge.Nonempty :=
    ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpref_last]; omega⟩⟩
  let ℓ : Fin k := S_ge.min' hS_ge_ne
  have hℓ_ge : n ≤ pref ℓ := (Finset.mem_filter.mp (Finset.min'_mem S_ge hS_ge_ne)).2
  have hℓ_min : ∀ r : Fin k, r < ℓ → pref r < n := by
    intro r hr
    by_contra hnot
    have hr_mem : r ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ r, not_lt.mp hnot⟩
    have hle : ℓ ≤ r := Finset.min'_le S_ge r hr_mem
    exact not_le_of_gt hr hle
  have hℓ_lt : ℓ.val < k - 1 := by
    by_contra hnot
    have hℓ_eq : ℓ.val = k - 1 := by have := ℓ.isLt; omega
    let r_prev : Fin k := ⟨k - 2, by omega⟩
    have hlt_r : r_prev < ℓ := by
      change r_prev.val < ℓ.val
      dsimp [r_prev]
      omega
    have hprev_lt : pref r_prev < n := hℓ_min r_prev hlt_r
    have hcompl_eq : Finset.univ \ X ⟨k - 1, by omega⟩ = (prefIdx r_prev).biUnion X := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, prefIdx,
        Finset.mem_filter]
      constructor
      · intro hvnot
        have hv : v ∈ Finset.univ.biUnion X := hX_cov ▸ Finset.mem_univ v
        obtain ⟨r, _, hvr⟩ := Finset.mem_biUnion.mp hv
        refine ⟨r, ?_, hvr⟩
        have hne : r ≠ ⟨k - 1, by omega⟩ := fun h ↦ hvnot (h ▸ hvr)
        have hr_ne : r.val ≠ k - 1 := fun h ↦ hne (Fin.ext h)
        change r.val ≤ r_prev.val
        dsimp [r_prev]
        have := r.isLt
        omega
      · rintro ⟨r, hr, hvr⟩ hvlast
        have hne : r ≠ ⟨k - 1, by omega⟩ := by
          intro h
          have : r.val = k - 1 := congrArg Fin.val h
          have hle : r.val ≤ k - 2 := hr
          omega
        exact Finset.disjoint_left.mp (hX_disj r ⟨k - 1, by omega⟩ hne) hvr hvlast
    have hcard_compl : (Finset.univ \ X ⟨k - 1, by omega⟩).card = pref r_prev := by
      rw [hcompl_eq, Finset.card_biUnion (fun a _ b _ hab ↦ hX_disj a b hab)]
    have hge := hcompl_ge_n ⟨k - 1, by omega⟩
    rw [hcard_compl] at hge
    omega
  let I₁ : Finset (Fin k) := prefIdx ℓ
  let I₂ : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ ℓ < r
  let V₁ : Finset V := I₁.biUnion X
  let V₂ : Finset V := I₂.biUnion X
  have hV₁_card : V₁.card = pref ℓ :=
    Finset.card_biUnion fun a _ b _ hab ↦ hX_disj a b hab
  have hV_disj : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv2
    have ha' : a ≤ ℓ := (Finset.mem_filter.mp ha).2
    have hb' : ℓ < b := (Finset.mem_filter.mp hb).2
    exact Finset.disjoint_left.mp (hX_disj a b (ne_of_lt (lt_of_le_of_lt ha' hb'))) hva hvb
  have hV_union : V₁ ∪ V₂ = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hv : v ∈ Finset.univ.biUnion X := hX_cov ▸ Finset.mem_univ v
    obtain ⟨r, _, hvr⟩ := Finset.mem_biUnion.mp hv
    by_cases hr : r ≤ ℓ
    · exact Or.inl (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, hvr⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r,
        lt_of_not_ge hr⟩, hvr⟩)
  have hV_adj : ∀ x ∈ V₁, ∀ y ∈ V₂, G.Adj x y := by
    intro x hx y hy
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hy
    have ha' : a ≤ ℓ := (Finset.mem_filter.mp ha).2
    have hb' : ℓ < b := (Finset.mem_filter.mp hb).2
    exact hX_adj a b (ne_of_lt (lt_of_le_of_lt ha' hb')) x hxa y hyb
  have hV₂_ge : n ≤ V₂.card := by
    let ℓ' : Fin k := ⟨ℓ.val + 1, by omega⟩
    have hℓ'_gt : ℓ < ℓ' := by change ℓ.val < ℓ.val + 1; omega
    by_cases hbig : n ≤ (X ℓ').card
    · have hsub : X ℓ' ⊆ V₂ :=
        Finset.subset_biUnion_of_mem X (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ', hℓ'_gt⟩)
      exact hbig.trans (Finset.card_le_card hsub)
    · have hXℓ_lt : (X ℓ).card < n := by
        have hle : (X ℓ).card ≤ (X ℓ').card := hX_mono hℓ'_gt.le
        omega
      let ltIdx : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i < ℓ
      have hIio_lt : ∑ i ∈ ltIdx, (X i).card < n := by
        by_cases h0 : ℓ.val = 0
        · have hemp : ltIdx = ∅ := by
            ext i
            simp only [ltIdx, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, Fin.lt_def]
            omega
          rw [hemp, Finset.sum_empty]
          exact hn
        · let r_prev : Fin k := ⟨ℓ.val - 1, by omega⟩
          have hEq : ltIdx = prefIdx r_prev := by
            ext i
            simp only [ltIdx, prefIdx, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.lt_def, Fin.le_def]
            dsimp [r_prev]
            omega
          rw [hEq]
          exact hℓ_min r_prev (by change ℓ.val - 1 < ℓ.val; omega)
      have hpref_split : pref ℓ = (∑ i ∈ ltIdx, (X i).card) + (X ℓ).card := by
        dsimp only [pref]
        have hIic_eq : prefIdx ℓ = insert ℓ ltIdx := by
          ext i
          simp only [prefIdx, ltIdx, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          exact le_iff_eq_or_lt
        have hnotmem : ℓ ∉ ltIdx := by simp [ltIdx]
        rw [hIic_eq, Finset.sum_insert hnotmem, add_comm]
      have hcard_sum : V₁.card + V₂.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hV_disj, hV_union, Finset.card_univ]
      omega
  exact ⟨V₁, V₂, hV_disj, hV_union, by omega, hV₂_ge, hV_adj⟩

/-- Greedy prefix-slicing procedure on a subset `S ⊆ Finset.univ` for an agent subset `M ⊆ Fin n`:
assigns disjoint subsets `A i ⊆ S` of value at least `(1 / 4) * mms_i` to every `i ∈ M`, while
leaving at least `n - M.card` unassigned vertices in `S`. -/
private lemma greedy_prefix_slice [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ}
    (hmms_pos : ∀ i : Fin n, 0 < mms G hn (u i))
    (hb : ∀ i : Fin n, IsMMSBounded G hn (u i) (1 / 4))
    {S : Finset V} (hS_card : n ≤ S.card) {M : Finset (Fin n)}
    (hS_val : ∀ i ∈ M, ((n : ℝ) / 2) * mms G hn (u i) ≤ bundleUtility (u i) S) :
    ∃ A : Fin n → Finset V,
      (∀ i ∈ M, A i ⊆ S) ∧
      (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i ∈ M, (1 / 4) * mms G hn (u i) ≤ bundleUtility (u i) (A i)) ∧
      n - M.card ≤ (S \ M.biUnion A).card := by
  classical
  by_cases hM_emp : M = ∅
  · refine ⟨fun _ ↦ ∅, ?_, ?_, ?_, ?_⟩
    · intro i hi; rw [hM_emp] at hi; exact absurd hi (Finset.notMem_empty i)
    · intro i hi; rw [hM_emp] at hi; exact absurd hi (Finset.notMem_empty i)
    · intro i hi; rw [hM_emp] at hi; exact absurd hi (Finset.notMem_empty i)
    · rw [hM_emp, Finset.card_empty, Nat.sub_zero, Finset.biUnion_empty, Finset.sdiff_empty]
      exact hS_card
  let m := S.card
  let e : Fin m ≃ S := S.equivFin.symm
  let prefSet : ℕ → Finset V := fun p ↦
    (Finset.univ.filter fun t : Fin m ↦ t.val < p).image fun t ↦ (e t).1
  let sliceSet : ℕ → ℕ → Finset V := fun a b ↦
    (Finset.univ.filter fun t : Fin m ↦ a ≤ t.val ∧ t.val < b).image fun t ↦ (e t).1
  have hpref_sub : ∀ p, prefSet p ⊆ S := by
    intro p v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact (e t).2
  have hpref_zero : prefSet 0 = ∅ := by
    ext v; simp [prefSet]
  have hpref_m : prefSet m = S := by
    ext v
    simp only [prefSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, _, rfl⟩; exact (e t).2
    · intro hv
      refine ⟨e.symm ⟨v, hv⟩, (e.symm ⟨v, hv⟩).isLt, ?_⟩
      simp
  have hpref_union : ∀ a b, a ≤ b → prefSet a ∪ sliceSet a b = prefSet b := by
    intro a b hab
    ext v
    simp only [prefSet, sliceSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨t, ht.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases h : t.val < a
      · exact Or.inl ⟨t, h, rfl⟩
      · exact Or.inr ⟨t, ⟨by omega, ht⟩, rfl⟩
  have hpref_disj : ∀ a b, Disjoint (prefSet a) (sliceSet a b) := by
    intro a b
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hv2
    have h1 : t₁.val < a := (Finset.mem_filter.mp ht₁).2
    have h2 : a ≤ t₂.val := (Finset.mem_filter.mp ht₂).2.1
    have ht_eq : t₁ = t₂ := e.injective (Subtype.ext heq.symm)
    subst ht_eq
    omega
  have hslice_empty : ∀ a, sliceSet a a = ∅ := by
    intro a
    ext v
    simp only [sliceSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    rintro ⟨t, ⟨h1, h2⟩, _⟩
    omega
  have hslice_step : ∀ a b (hb_lt : b < m), a ≤ b →
      sliceSet a (b + 1) = insert (e ⟨b, hb_lt⟩).1 (sliceSet a b) := by
    intro a b hb_lt hab
    ext v
    simp only [sliceSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      by_cases ht : t.val = b
      · left
        have : t = ⟨b, hb_lt⟩ := Fin.ext ht
        rw [this]
      · right
        exact ⟨t, ⟨h1, by omega⟩, rfl⟩
    · rintro (rfl | ⟨t, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨⟨b, hb_lt⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
      · exact ⟨t, ⟨h1, by omega⟩, rfl⟩
  have hstep : ∀ k : ℕ, k ≤ M.card →
      ∃ (done : Finset (Fin n)) (pos : ℕ) (A : Fin n → Finset V),
        done ⊆ M ∧ done.card = k ∧ pos ≤ m ∧
        (∀ i ∈ done, A i ⊆ prefSet pos) ∧
        (∀ i ∈ done, ∀ j ∈ done, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i ∈ done, (1 / 4) * mms G hn (u i) ≤ bundleUtility (u i) (A i)) ∧
        (∀ j ∈ M \ done, bundleUtility (u j) (prefSet pos) ≤ ((k : ℝ) / 2) * mms G hn (u j)) ∧
        (0 < k → ∃ i₀ ∈ done,
          bundleUtility (u i₀) (prefSet pos) < ((k : ℝ) / 2) * mms G hn (u i₀)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, 0, fun _ ↦ ∅, Finset.empty_subset M, rfl, Nat.zero_le m,
        fun _ hi ↦ absurd hi (Finset.notMem_empty _),
        fun _ hi ↦ absurd hi (Finset.notMem_empty _),
        fun _ hi ↦ absurd hi (Finset.notMem_empty _),
        fun j _ ↦ by rw [hpref_zero, bundleUtility_empty]; simp,
        fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨done, pos, A, hdone_sub, hdone_card, hpos_le, hA_pref, hA_disj, hA_val,
        hrem_ub, _⟩ := ih (Nat.le_of_succ_le hk_le)
      have hrem_ne : (M \ done).Nonempty := by
        have hcard : (M \ done).card = M.card - done.card := Finset.card_sdiff_of_subset hdone_sub
        exact Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀⟩ := hrem_ne
      have hj₀M : j₀ ∈ M := (Finset.mem_sdiff.mp hj₀).1
      have hM_le_n : M.card ≤ n := by
        calc M.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ M)
          _ = n := by simp
      have hj₀_slice_m : (1 / 4) * mms G hn (u j₀) ≤ bundleUtility (u j₀) (sliceSet pos m) := by
        have hsplit : bundleUtility (u j₀) S =
            bundleUtility (u j₀) (prefSet pos) + bundleUtility (u j₀) (sliceSet pos m) := by
          rw [← hpref_m, ← hpref_union pos m hpos_le,
            bundleUtility_union_of_disjoint (u j₀) (hpref_disj pos m)]
        have h1 := hS_val j₀ hj₀M
        have h2 := hrem_ub j₀ hj₀
        have hk1_le_n : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
        have hmms0 := hmms_pos j₀
        nlinarith
      let cand : Finset ℕ := (Finset.Icc pos m).filter fun p ↦
        ∃ i ∈ M \ done, (1 / 4) * mms G hn (u i) ≤ bundleUtility (u i) (sliceSet pos p)
      have hcand_ne : cand.Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos_le, le_refl m⟩, ⟨j₀, hj₀, hj₀_slice_m⟩⟩⟩
      let p : ℕ := cand.min' hcand_ne
      have hp_mem : p ∈ cand := Finset.min'_mem cand hcand_ne
      have hp_pos : pos ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
      have hp_le : p ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
      obtain ⟨i_new, hi_rem, hi_val⟩ := (Finset.mem_filter.mp hp_mem).2
      have hi_M : i_new ∈ M := (Finset.mem_sdiff.mp hi_rem).1
      have hi_not_done : i_new ∉ done := (Finset.mem_sdiff.mp hi_rem).2
      have hp_gt : pos < p := by
        by_contra hle
        have hpeq : p = pos := by omega
        rw [hpeq, hslice_empty, bundleUtility_empty] at hi_val
        linarith [hmms_pos i_new]
      have hslice_lt : ∀ j ∈ M \ done,
          bundleUtility (u j) (sliceSet pos p) < (1 / 2) * mms G hn (u j) := by
        intro j hj
        have hp1_not : p - 1 ∉ cand := by
          intro hmem
          have hle := Finset.min'_le cand (p - 1) hmem
          omega
        have hp1_lt : bundleUtility (u j) (sliceSet pos (p - 1)) < (1 / 4) * mms G hn (u j) := by
          by_contra hge
          apply hp1_not
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            ⟨j, hj, not_lt.mp hge⟩⟩
        have hstep_eq : sliceSet pos p =
            insert (e ⟨p - 1, by omega⟩).1 (sliceSet pos (p - 1)) := by
          have : p = (p - 1) + 1 := by omega
          conv_lhs => rw [this]
          exact hslice_step pos (p - 1) (by omega) (by omega)
        have hnotmem : (e ⟨p - 1, by omega⟩).1 ∉ sliceSet pos (p - 1) := by
          intro hmem
          obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
          have htlt : t.val < p - 1 := (Finset.mem_filter.mp ht).2.2
          have hteq : t = ⟨p - 1, by omega⟩ := e.injective (Subtype.ext heq)
          have : t.val = p - 1 := congrArg Fin.val hteq
          omega
        rw [hstep_eq, bundleUtility_insert (u j) hnotmem]
        have hv_lt : u j (e ⟨p - 1, by omega⟩).1 < (1 / 4) * mms G hn (u j) :=
          (isMMSBounded_iff.mp (hb j)) _
        linarith
      have hpref_p_lt : ∀ j ∈ M \ done,
          bundleUtility (u j) (prefSet p) < (((k + 1 : ℕ) : ℝ) / 2) * mms G hn (u j) := by
        intro j hj
        rw [← hpref_union pos p hp_pos, bundleUtility_union_of_disjoint (u j) (hpref_disj pos p)]
        have h1 := hrem_ub j hj
        have h2 := hslice_lt j hj
        push_cast
        linarith
      let A' : Fin n → Finset V := fun i ↦ if i = i_new then sliceSet pos p else A i
      refine ⟨insert i_new done, p, A',
        Finset.insert_subset_iff.mpr ⟨hi_M, hdone_sub⟩,
        by rw [Finset.card_insert_of_notMem hi_not_done, hdone_card],
        hp_le, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        dsimp only [A']
        rcases Finset.mem_insert.mp hi with rfl | hid
        · rw [ite_eq_left rfl, ← hpref_union pos p hp_pos]
          exact Finset.subset_union_right
        · have hne : i ≠ i_new := fun h ↦ hi_not_done (h ▸ hid)
          rw [ite_eq_right hne, ← hpref_union pos p hp_pos]
          exact (hA_pref i hid).trans Finset.subset_union_left
      · intro a ha b hb hab
        dsimp only [A']
        rcases Finset.mem_insert.mp ha with rfl | had <;>
          rcases Finset.mem_insert.mp hb with rfl | hbd
        · exact absurd rfl hab
        · rw [ite_eq_left rfl, ite_eq_right hab.symm]
          exact (hpref_disj pos p).symm.mono_right (hA_pref b hbd)
        · rw [ite_eq_right hab, ite_eq_left rfl]
          exact (hpref_disj pos p).mono_left (hA_pref a had)
        · have hna : a ≠ i_new := fun h ↦ hi_not_done (h ▸ had)
          have hnb : b ≠ i_new := fun h ↦ hi_not_done (h ▸ hbd)
          rw [ite_eq_right hna, ite_eq_right hnb]
          exact hA_disj a had b hbd hab
      · intro i hi
        dsimp only [A']
        rcases Finset.mem_insert.mp hi with rfl | hid
        · rw [ite_eq_left rfl]; exact hi_val
        · have hne : i ≠ i_new := fun h ↦ hi_not_done (h ▸ hid)
          rw [ite_eq_right hne]; exact hA_val i hid
      · intro j hj
        have hj_rem : j ∈ M \ done := by
          rw [Finset.mem_sdiff] at hj ⊢
          exact ⟨hj.1, fun h ↦ hj.2 (Finset.mem_insert_of_mem h)⟩
        exact (hpref_p_lt j hj_rem).le
      · intro _
        exact ⟨i_new, Finset.mem_insert_self i_new done, hpref_p_lt i_new hi_rem⟩
  obtain ⟨done, pos, A, hdone_sub, hdone_card, hpos_le, hA_pref, hA_disj, hA_val, _, hlast⟩ :=
    hstep M.card (le_refl M.card)
  have hdone_eq : done = M := Finset.eq_of_subset_of_card_le hdone_sub hdone_card.ge
  rw [hdone_eq] at hA_pref hA_disj hA_val hlast
  have hM_pos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM_emp)
  obtain ⟨i₀, hi₀, hi₀_lt⟩ := hlast hM_pos
  have hbi_sub : M.biUnion A ⊆ prefSet pos := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    exact hA_pref i hi hvi
  refine ⟨A, fun i hi ↦ (hA_pref i hi).trans (hpref_sub pos), hA_disj, hA_val, ?_⟩
  by_cases hMn : n ≤ M.card
  · have : n - M.card = 0 := Nat.sub_eq_zero_of_le hMn
    rw [this]
    exact Nat.zero_le _
  · have hrem_gt : (((n - M.card : ℕ) : ℝ) / 2) * mms G hn (u i₀) <
        bundleUtility (u i₀) (S \ prefSet pos) := by
      have hsplit : bundleUtility (u i₀) S =
          bundleUtility (u i₀) (prefSet pos) + bundleUtility (u i₀) (S \ prefSet pos) := by
        rw [← bundleUtility_union_of_disjoint (u i₀) Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (hpref_sub pos)]
      have hS0 := hS_val i₀ hi₀
      have hsub_cast : ((n - M.card : ℕ) : ℝ) = (n : ℝ) - (M.card : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub_cast]
      linarith
    have hrem_ub_card : bundleUtility (u i₀) (S \ prefSet pos) ≤
        ((S \ prefSet pos).card : ℝ) * ((1 / 4) * mms G hn (u i₀)) := by
      rw [bundleUtility_eq_sum]
      calc ∑ v ∈ S \ prefSet pos, u i₀ v
          ≤ ∑ _v ∈ S \ prefSet pos, ((1 / 4) * mms G hn (u i₀)) :=
            Finset.sum_le_sum fun v _ ↦ ((isMMSBounded_iff.mp (hb i₀)) v).le
        _ = ((S \ prefSet pos).card : ℝ) * ((1 / 4) * mms G hn (u i₀)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (n - M.card : ℕ) ≤ (S \ prefSet pos).card := by
      have hmms0 := hmms_pos i₀
      have h1 : (((n - M.card : ℕ) : ℝ)) < ((S \ prefSet pos).card : ℝ) := by nlinarith
      exact_mod_cast h1.le
    exact hcard_r.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hbi_sub))

/-- Core bounded case of **Theorem 3**: every connected complete multipartite graph admits a
`(1 / 4)`-mms-allocation for every nonempty set of `(1 / 4)`-mms-bounded agents. -/
private theorem exists_quarter_mmsAllocation_of_isCompleteMultipartite_bounded
    [Finite V] {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) (hconn : G.Connected)
    {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v)
    (hb : ∀ i : Fin n, IsMMSBounded G hn (u i) (1 / 4)) :
    ∃ A : GraphPartition G n, IsApproxMMSAllocation G hn u (1 / 4) A := by
  classical
  let _ := Fintype.ofFinite V
  have hP_ex : Nonempty (GraphPartition G n) := nonempty_graphPartition_of_connected hconn hn
  have hmms_pos : ∀ i : Fin n, 0 < mms G hn (u i) := fun i ↦
    (five_le_card_bundle_of_quarter_bounded hconn hn (hu i) (hb i)).1
  obtain ⟨V₁, V₂, hV_disj, hV_union, hV₁_card, hV₂_card, hV_adj⟩ :=
    exists_balanced_bipartition hG hconn hn (hu ⟨0, hn⟩) (hb ⟨0, hn⟩)
  let N₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    bundleUtility (u i) V₂ ≤ bundleUtility (u i) V₁
  let N₂ : Finset (Fin n) := Finset.univ \ N₁
  have hN_card : N₁.card + N₂.card = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N₁)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    change N₁.card + (Finset.univ \ N₁).card = n
    omega
  have hval_sum : ∀ i : Fin n,
      (n : ℝ) * mms G hn (u i) ≤ bundleUtility (u i) V₁ + bundleUtility (u i) V₂ := by
    intro i
    rw [← bundleUtility_union_of_disjoint (u i) hV_disj, hV_union]
    exact mul_mms_le_totalUtility G hn (hu i) hP_ex
  have hN₁_val : ∀ i ∈ N₁, ((n : ℝ) / 2) * mms G hn (u i) ≤ bundleUtility (u i) V₁ := by
    intro i hi
    have hle : bundleUtility (u i) V₂ ≤ bundleUtility (u i) V₁ := (Finset.mem_filter.mp hi).2
    linarith [hval_sum i]
  have hN₂_val : ∀ i ∈ N₂, ((n : ℝ) / 2) * mms G hn (u i) ≤ bundleUtility (u i) V₂ := by
    intro i hi
    have hnot : ¬ bundleUtility (u i) V₂ ≤ bundleUtility (u i) V₁ := by
      intro h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    linarith [hval_sum i]
  obtain ⟨A₁, hA₁_sub, hA₁_disj, hA₁_val, hR₁_card⟩ :=
    greedy_prefix_slice hn hmms_pos hb hV₁_card hN₁_val
  obtain ⟨A₂, hA₂_sub, hA₂_disj, hA₂_val, hR₂_card⟩ :=
    greedy_prefix_slice hn hmms_pos hb hV₂_card hN₂_val
  let R₁ : Finset V := V₁ \ N₁.biUnion A₁
  let R₂ : Finset V := V₂ \ N₂.biUnion A₂
  have hN₂_le_R₁ : N₂.card ≤ R₁.card := by
    change N₂.card ≤ (V₁ \ N₁.biUnion A₁).card
    omega
  have hN₁_le_R₂ : N₁.card ≤ R₂.card := by
    change N₁.card ≤ (V₂ \ N₂.biUnion A₂).card
    omega
  let f₁ : N₁ → R₂ := fun x ↦ R₂.equivFin.symm (Fin.castLE hN₁_le_R₂ (N₁.equivFin x))
  let f₂ : N₂ → R₁ := fun x ↦ R₁.equivFin.symm (Fin.castLE hN₂_le_R₁ (N₂.equivFin x))
  have hf₁_inj : Function.Injective f₁ :=
    R₂.equivFin.symm.injective.comp ((Fin.castLE_injective hN₁_le_R₂).comp N₁.equivFin.injective)
  have hf₂_inj : Function.Injective f₂ :=
    R₁.equivFin.symm.injective.comp ((Fin.castLE_injective hN₂_le_R₁).comp N₂.equivFin.injective)
  let B : Fin n → Finset V := fun i ↦
    if hi : i ∈ N₁ then insert (f₁ ⟨i, hi⟩).1 (A₁ i)
    else insert (f₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1 (A₂ i)
  let hpack : GraphPacking G n :=
    { bundle := B
      isBundle := fun i ↦ by
        dsimp only [B]
        by_cases hi : i ∈ N₁
        · rw [dite_eq_left hi]
          refine isBundle_insert_of_forall_adj fun x hx ↦ ?_
          exact hV_adj x (hA₁_sub i hi hx) (f₁ ⟨i, hi⟩).1 (Finset.mem_sdiff.mp (f₁ ⟨i, hi⟩).2).1
        · rw [dite_eq_right hi]
          have hi₂ : i ∈ N₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          refine isBundle_insert_of_forall_adj fun x hx ↦ ?_
          exact (hV_adj (f₂ ⟨i, hi₂⟩).1 (Finset.mem_sdiff.mp (f₂ ⟨i, hi₂⟩).2).1
            x (hA₂_sub i hi₂ hx)).symm
      pairwiseDisjoint := fun i j hij ↦ by
        dsimp only [B]
        by_cases hi : i ∈ N₁ <;> by_cases hj : j ∈ N₁
        · rw [dite_eq_left hi, dite_eq_left hj, Finset.disjoint_insert_left]
          refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨?_, hA₁_disj i hi j hj hij⟩⟩
          · intro hmem
            rcases Finset.mem_insert.mp hmem with heq | hA
            · exact hij (congrArg Subtype.val (hf₁_inj (Subtype.ext heq)))
            · exact Finset.disjoint_left.mp hV_disj (hA₁_sub j hj hA)
                (Finset.mem_sdiff.mp (f₁ ⟨i, hi⟩).2).1
          · intro hA
            exact Finset.disjoint_left.mp hV_disj (hA₁_sub i hi hA)
              (Finset.mem_sdiff.mp (f₁ ⟨j, hj⟩).2).1
        · have hj₂ : j ∈ N₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
          rw [dite_eq_left hi, dite_eq_right hj, Finset.disjoint_insert_left]
          refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨?_, ?_⟩⟩
          · intro hmem
            rcases Finset.mem_insert.mp hmem with heq | hA
            · exact Finset.disjoint_left.mp hV_disj
                (Finset.mem_sdiff.mp (f₂ ⟨j, hj₂⟩).2).1
                (heq ▸ (Finset.mem_sdiff.mp (f₁ ⟨i, hi⟩).2).1)
            · exact (Finset.mem_sdiff.mp (f₁ ⟨i, hi⟩).2).2
                (Finset.mem_biUnion.mpr ⟨j, hj₂, hA⟩)
          · intro hA
            exact (Finset.mem_sdiff.mp (f₂ ⟨j, hj₂⟩).2).2
              (Finset.mem_biUnion.mpr ⟨i, hi, hA⟩)
          · exact hV_disj.mono (hA₁_sub i hi) (hA₂_sub j hj₂)
        · have hi₂ : i ∈ N₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          rw [dite_eq_right hi, dite_eq_left hj, Finset.disjoint_insert_left]
          refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨?_, ?_⟩⟩
          · intro hmem
            rcases Finset.mem_insert.mp hmem with heq | hA
            · exact Finset.disjoint_left.mp hV_disj
                (Finset.mem_sdiff.mp (f₂ ⟨i, hi₂⟩).2).1
                (heq.symm ▸ (Finset.mem_sdiff.mp (f₁ ⟨j, hj⟩).2).1)
            · exact (Finset.mem_sdiff.mp (f₂ ⟨i, hi₂⟩).2).2
                (Finset.mem_biUnion.mpr ⟨j, hj, hA⟩)
          · intro hA
            exact (Finset.mem_sdiff.mp (f₁ ⟨j, hj⟩).2).2
              (Finset.mem_biUnion.mpr ⟨i, hi₂, hA⟩)
          · exact hV_disj.symm.mono (hA₂_sub i hi₂) (hA₁_sub j hj)
        · have hi₂ : i ∈ N₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          have hj₂ : j ∈ N₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
          rw [dite_eq_right hi, dite_eq_right hj, Finset.disjoint_insert_left]
          refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨?_, hA₂_disj i hi₂ j hj₂ hij⟩⟩
          · intro hmem
            rcases Finset.mem_insert.mp hmem with heq | hA
            · exact hij (congrArg Subtype.val (hf₂_inj (Subtype.ext heq)))
            · exact Finset.disjoint_left.mp hV_disj
                (Finset.mem_sdiff.mp (f₂ ⟨i, hi₂⟩).2).1 (hA₂_sub j hj₂ hA)
          · intro hA
            exact Finset.disjoint_left.mp hV_disj
              (Finset.mem_sdiff.mp (f₂ ⟨j, hj₂⟩).2).1 (hA₂_sub i hi₂ hA) }
  rw [exists_approxMMSAllocation_iff_approxPMMSAllocation hconn hn hu (1 / 4)]
  refine ⟨hpack, isApproxPMMSAllocation_iff.mpr fun i ↦ ?_⟩
  rw [pmms_eq_mms_of_connected hconn hn (hu i)]
  change (1 / 4) * mms G hn (u i) ≤ bundleUtility (u i) (B i)
  dsimp only [B]
  by_cases hi : i ∈ N₁
  · rw [dite_eq_left hi]
    exact (hA₁_val i hi).trans (bundleUtility_mono (hu i) (Finset.subset_insert _ _))
  · rw [dite_eq_right hi]
    have hi₂ : i ∈ N₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    exact (hA₂_val i hi₂).trans (bundleUtility_mono (hu i) (Finset.subset_insert _ _))

/-- Every connected complete multipartite graph and every nonempty set of agents with nonnegative
additive utilities admits a `(1 / 4)`-mms-allocation. -/
theorem exists_quarter_mmsAllocation_of_isCompleteMultipartite_connected
    [Finite V] {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) (hconn : G.Connected)
    {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v) :
    ∃ A : GraphPartition G n, IsApproxMMSAllocation G hn u (1 / 4) A :=
  exists_approxMMSAllocation_of_bounded hconn (by norm_num : (0 : ℝ) < 1 / 4)
    (fun S hS {_m} hm _v hv hb ↦
      exists_quarter_mmsAllocation_of_isCompleteMultipartite_bounded hG.induce hS hm hv hb)
    hn hu

/-- **Theorem 3** (`\label{thm:multipartiteintro}` & `main.tex:564-566`): for every complete
multipartite graph with at least two parts and any nonempty set of agents with nonnegative
additive utilities, a `(1 / 4)`-mms-allocation exists. -/
theorem exists_quarter_mmsAllocation_of_isCompleteMultipartite
    [Finite V] {G : SimpleGraph V} (hG : G.IsCompleteMultipartite)
    (hparts : 2 ≤ Nat.card (Quotient hG.setoid))
    {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v) :
    ∃ A : GraphPartition G n, IsApproxMMSAllocation G hn u (1 / 4) A :=
  exists_quarter_mmsAllocation_of_isCompleteMultipartite_connected hG
    (connected_of_isCompleteMultipartite hG hparts) hn hu

end CompleteMultipartiteProof

end Papers.arxiv_2508_06343
