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
import Papers.arxiv_2508_06343.Preliminaries

/-!
# Ordered-Instance and Valid Reductions for `3/4`-MMS on Complete Graphs

This module provides the first half of the unconditional proof of `(3 / 4)`-MMS existence on
complete graphs (`⊤ : SimpleGraph V`) under standard Lean axioms:

- **Ordered-instance reduction** (`exists_approxMMSAllocation_top_of_ordered`): reduces `α`-MMS
  existence on `⊤ : SimpleGraph V` to ordered instances (`Antitone (w i)` on `Fin m`).
- **Valid reductions `R₁, R₂, R₃, R₄`** (`pigeonhole_reduction`, `r4_reduction`): removing a
  reduction bundle preserves `1 ≤ mms^{(n - 1)}(⊤, v)` for every remaining agent.
- **Minimum item count** (`two_mul_add_one_le_of_not_r1_r2`): when neither `R₁` nor `R₂`
  applies and `1 ≤ mms^{(n)}(⊤, v)`, there are at least `2n + 1` goods.
-/

public section

namespace Papers.arxiv_2508_06343

open Finset

section BasicHelpers

/-- Graph isomorphism between complete graphs induced by a vertex bijection. -/
@[expose] def completeGraphIso {V W : Type*} (e : V ≃ W) :
    (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph W) where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.top_adj]

/-- The complete graph on any nonempty type is connected. -/
theorem connected_top_of_nonempty {V : Type*} [Nonempty V] :
    (⊤ : SimpleGraph V).Connected :=
  { preconnected := fun u v ↦ by
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h
    nonempty := ‹Nonempty V› }

/-- On any finite vertex set (even empty), `⊤` admits a `(⊤, n)`-partition for every `n > 0`. -/
theorem nonempty_graphPartition_top {V : Type*} [Finite V] {n : ℕ} (hn : 0 < n) :
    Nonempty (GraphPartition (⊤ : SimpleGraph V) n) := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨{
    bundle := fun j ↦ if j = ⟨0, hn⟩ then Finset.univ else ∅
    isBundle := fun _ ↦ isBundle_top _
    pairwiseDisjoint := fun a b hab ↦ by
      dsimp only
      by_cases ha : a = ⟨0, hn⟩
      · have hb : b ≠ ⟨0, hn⟩ := fun h ↦ hab (ha.trans h.symm)
        rw [ite_eq_left ha, ite_eq_right hb]
        exact Finset.disjoint_empty_right _
      · rw [ite_eq_right ha]
        exact Finset.disjoint_empty_left _
    covers := fun v ↦ ⟨⟨0, hn⟩, by simp⟩
  }⟩

end BasicHelpers

section OrderedReduction

/-- Step-by-step un-ordering of an allocation on `Fin m` into an allocation on `V` when each
agent's valuation on `Fin m` is `u i ∘ π i` in non-increasing order. -/
private lemma unorder_allocation {V : Type*} [Fintype V]
    {m n : ℕ} (hm : Fintype.card V = m)
    (u : Fin n → V → ℝ) (π : Fin n → Fin m ≃ V)
    (hanti : ∀ i : Fin n, Antitone (fun k : Fin m ↦ u i (π i k)))
    (B : GraphPartition (⊤ : SimpleGraph (Fin m)) n) :
    ∃ A : GraphPartition (⊤ : SimpleGraph V) n,
      ∀ i : Fin n,
        bundleUtility (fun k ↦ u i (π i k)) (B.bundle i) ≤ bundleUtility (u i) (A.bundle i) := by
  classical
  suffices ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (taken : Finset V) (A : Fin n → Finset V),
        taken.card = k ∧
        Finset.univ.biUnion A = taken ∧
        Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        ∀ i : Fin n,
          bundleUtility (fun t ↦ u i (π i t))
            ((B.bundle i).filter fun t : Fin m ↦ t.val < k) ≤
          bundleUtility (u i) (A i) by
    obtain ⟨taken, A, hcard, hbiU, hdisj, hval⟩ := this m le_rfl
    have htaken_univ : taken = Finset.univ :=
      Finset.eq_univ_of_card taken (by rw [hcard, hm])
    refine ⟨{
      bundle := A
      isBundle := fun _ ↦ isBundle_top _
      pairwiseDisjoint := hdisj
      covers := fun v ↦ by
        have hv : v ∈ Finset.univ.biUnion A := by rw [hbiU, htaken_univ]; exact Finset.mem_univ v
        simpa using hv
    }, fun i ↦ ?_⟩
    have hfilt : ((B.bundle i).filter fun t : Fin m ↦ t.val < m) = B.bundle i :=
      Finset.filter_true_of_mem fun t _ ↦ t.isLt
    rw [← hfilt]
    exact hval i
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, fun _ ↦ ∅, by simp, by ext; simp, fun _ _ _ ↦ Finset.disjoint_empty_left _,
      fun i ↦ ?_⟩
    have hemp : ((B.bundle i).filter fun t : Fin m ↦ t.val < 0) = ∅ := by
      ext t; simp
    rw [hemp, bundleUtility_empty, bundleUtility_empty]
  | succ k ih =>
    intro hk
    obtain ⟨taken, A, hcard, hbiU, hdisj, hval⟩ := ih (Nat.le_of_succ_le hk)
    let idx : Fin m := ⟨k, hk⟩
    obtain ⟨i₀, hi₀⟩ := B.covers idx
    have hrem_ne : (Finset.univ \ taken).Nonempty := by
      have hlt : taken.card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ, hm, hcard]; omega
      obtain ⟨v, hv1, hv2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hv1, hv2⟩⟩
    obtain ⟨g, hg_mem, hg_max⟩ := Finset.exists_max_image (Finset.univ \ taken) (u i₀) hrem_ne
    have hg_not : g ∉ taken := (Finset.mem_sdiff.mp hg_mem).2
    have hle_g : u i₀ (π i₀ idx) ≤ u i₀ g := by
      let topK : Finset V :=
        (Finset.univ.filter fun t : Fin m ↦ t.val ≤ k).image (π i₀)
      have htop_card : topK.card = k + 1 := by
        rw [Finset.card_image_of_injective _ (π i₀).injective]
        have hEq : (Finset.univ.filter fun t : Fin m ↦ t.val ≤ k) =
            (Finset.range (k + 1)).attach.image fun j ↦
              ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩ := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach]
          constructor
          · intro ht
            exact ⟨⟨t.val, Finset.mem_range.mpr (by omega)⟩, rfl⟩
          · rintro ⟨⟨j, hj⟩, rfl⟩
            have hjlt := Finset.mem_range.mp hj
            dsimp only
            omega
        rw [hEq, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
      have hlt : taken.card < topK.card := by omega
      obtain ⟨v, hv_top, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨t, ht_filt, rfl⟩ := Finset.mem_image.mp hv_top
      have ht_le : t ≤ idx := Fin.mk_le_mk.mpr (Finset.mem_filter.mp ht_filt).2
      have h1 : u i₀ (π i₀ idx) ≤ u i₀ (π i₀ t) := hanti i₀ ht_le
      have h2 : u i₀ (π i₀ t) ≤ u i₀ g :=
        hg_max (π i₀ t) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_not⟩)
      exact h1.trans h2
    have hg_not_A : ∀ j : Fin n, g ∉ A j := fun j hj ↦
      hg_not (hbiU ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
    let A' : Fin n → Finset V := fun i ↦ if i = i₀ then insert g (A i₀) else A i
    refine ⟨insert g taken, A', ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hg_not, hcard]
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, A']
      constructor
      · rintro ⟨j, hj⟩
        split_ifs at hj with h
        · rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Or.inl rfl
          · exact Or.inr (hbiU ▸ Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, hj'⟩)
        · exact Or.inr (hbiU ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
      · rintro (rfl | hv)
        · exact ⟨i₀, by simp⟩
        · rw [← hbiU] at hv
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
          by_cases h : j = i₀
          · exact ⟨i₀, by simp [h ▸ hj]⟩
          · exact ⟨j, by simp [h, hj]⟩
    · intro a b hab
      dsimp only [A']
      by_cases ha : a = i₀ <;> by_cases hb : b = i₀
      · exact absurd (ha.trans hb.symm) hab
      · rw [ite_eq_left ha, ite_eq_right hb]
        exact Finset.disjoint_insert_left.mpr ⟨hg_not_A b, ha ▸ hdisj hab⟩
      · rw [ite_eq_right ha, ite_eq_left hb]
        exact Finset.disjoint_insert_right.mpr ⟨hg_not_A a, hb ▸ hdisj hab⟩
      · rw [ite_eq_right ha, ite_eq_right hb]
        exact hdisj hab
    · intro i
      dsimp only [A']
      by_cases hi : i = i₀
      · subst hi
        rw [ite_eq_left rfl]
        have hsplit : ((B.bundle i).filter fun t : Fin m ↦ t.val < k + 1) =
            insert idx ((B.bundle i).filter fun t : Fin m ↦ t.val < k) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨htB, htk⟩
            by_cases htk' : t.val < k
            · exact Or.inr ⟨htB, htk'⟩
            · left; exact Fin.ext (by dsimp only [idx]; omega)
          · rintro (rfl | ⟨htB, htk⟩)
            · exact ⟨hi₀, by dsimp only [idx]; omega⟩
            · exact ⟨htB, by omega⟩
        have hnot_idx : idx ∉ (B.bundle i).filter fun t : Fin m ↦ t.val < k := by
          simp [idx]
        rw [hsplit, bundleUtility_insert _ hnot_idx, bundleUtility_insert _ (hg_not_A i)]
        linarith [hval i]
      · rw [ite_eq_right hi]
        have hnot_idx : idx ∉ B.bundle i := fun hmem ↦ hi (B.eq_of_mem_bundle hmem hi₀)
        have hsame : ((B.bundle i).filter fun t : Fin m ↦ t.val < k + 1) =
            (B.bundle i).filter fun t : Fin m ↦ t.val < k := by
          ext t
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨htB, htk⟩
            refine ⟨htB, ?_⟩
            by_contra hge
            have : t = idx := Fin.ext (by dsimp only [idx]; omega)
            exact hnot_idx (this ▸ htB)
          · rintro ⟨htB, htk⟩
            exact ⟨htB, by omega⟩
        rw [hsame]
        exact hval i

/-- Reducing `α`-MMS existence on a complete graph `⊤` to ordered instances on `Fin m`. -/
theorem exists_approxMMSAllocation_top_of_ordered {α : ℝ}
    (hord : ∀ {m n : ℕ} (hn : 0 < n) (w : Fin n → Fin m → ℝ),
      (∀ i g, 0 ≤ w i g) → (∀ i, Antitone (w i)) →
      ∃ B : GraphPartition (⊤ : SimpleGraph (Fin m)) n,
        IsApproxMMSAllocation (⊤ : SimpleGraph (Fin m)) hn w α B)
    {V : Type*} [Finite V] {n : ℕ} (hn : 0 < n)
    {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v) :
    ∃ A : GraphPartition (⊤ : SimpleGraph V) n,
      IsApproxMMSAllocation (⊤ : SimpleGraph V) hn u α A := by
  classical
  let _ := Fintype.ofFinite V
  let m := Fintype.card V
  let e0 : Fin m ≃ V := (Fintype.equivFin V).symm
  let π : Fin n → Fin m ≃ V := fun i ↦
    (Tuple.sort (fun k : Fin m ↦ -(u i (e0 k)))).trans e0
  have hanti : ∀ i : Fin n, Antitone (fun k : Fin m ↦ u i (π i k)) := by
    intro i a b hab
    have hmono := Tuple.monotone_sort (fun k : Fin m ↦ -(u i (e0 k))) hab
    dsimp only [Function.comp_apply, π, Equiv.trans_apply] at hmono ⊢
    linarith
  let w : Fin n → Fin m → ℝ := fun i k ↦ u i (π i k)
  obtain ⟨B, hB⟩ := hord hn w (fun i k ↦ hu i (π i k)) hanti
  obtain ⟨A, hA⟩ := unorder_allocation rfl u π hanti B
  refine ⟨A, isApproxMMSAllocation_iff.mpr fun i ↦ ?_⟩
  have hP_fin : Nonempty (GraphPartition (⊤ : SimpleGraph (Fin m)) n) :=
    nonempty_graphPartition_top hn
  have hmms_eq : mms (⊤ : SimpleGraph (Fin m)) hn (w i) = mms (⊤ : SimpleGraph V) hn (u i) :=
    mms_congr_iso (completeGraphIso (π i)) hn (u i) hP_fin
  rw [← hmms_eq]
  exact (isApproxMMSAllocation_iff.mp hB i).trans (hA i)

end OrderedReduction

section ValidReductions

/-- **Unified Pigeonhole Reduction (`R₁`, `R₂`, `R₃`)**: on an ordered instance `Fin m` with
`n ≥ 2` agents and `k ≥ 1`, let `t = (k - 1) * n + 1 ≤ m` (`k ≤ t`), and let
`S = {t - k, ..., t - 1}`. If `v` is nonnegative, antitone, and satisfies `1 ≤ mms^{(n)}(⊤, v)`,
then deleting `S` leaves `1 ≤ mms^{(n - 1)}(⊤, v|_{Sᶜ})`. -/
theorem pigeonhole_reduction {m n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (ht : (k - 1) * n + 1 ≤ m) (hkt : k ≤ (k - 1) * n + 1)
    {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g) (hanti : Antitone v)
    (hmms : 1 ≤ mms (⊤ : SimpleGraph (Fin m)) (by omega : 0 < n) v) :
    let t := (k - 1) * n + 1
    let S : Finset (Fin m) := Finset.univ.filter fun g ↦ t - k ≤ g.val ∧ g.val < t
    1 ≤ mms (⊤ : SimpleGraph {g : Fin m // g ∉ S}) (by omega : 0 < n - 1) (fun g ↦ v g.1) := by
  classical
  intro t S
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n - 1 := by omega
  obtain ⟨P, hP_eq⟩ := exists_mmsPartition (⊤ : SimpleGraph (Fin m)) hn0 v
    (nonempty_graphPartition_top hn0)
  have hP_ge : ∀ r : Fin n, 1 ≤ bundleUtility v (P.bundle r) := fun r ↦
    hmms.trans (hP_eq ▸ minBundleUtility_le hn0 P.toGraphPacking v r)
  let T : Finset (Fin m) := Finset.univ.filter fun g ↦ g.val < t
  have hS_sub_T : S ⊆ T := fun g hg ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ g, (Finset.mem_filter.mp hg).2.2⟩
  have hT_card : T.card = t := by
    have hEq : T = (Finset.range t).attach.image fun j ↦
        ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) ht⟩ := by
      ext g
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · intro hg; exact ⟨⟨g.val, Finset.mem_range.mpr hg⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩; exact Finset.mem_range.mp hj
    rw [hEq, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hS_card : S.card = k := by
    have hEq : S = (Finset.Ico (t - k) t).attach.image fun j ↦
        ⟨j.1, lt_of_lt_of_le (Finset.mem_Ico.mp j.2).2 ht⟩ := by
      ext g
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · intro hg; exact ⟨⟨g.val, Finset.mem_Ico.mpr hg⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩; exact Finset.mem_Ico.mp hj
    rw [hEq, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]; omega
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hex_c : ∃ c : Fin n, k ≤ (P.bundle c ∩ T).card := by
    by_contra hlt
    push Not at hlt
    have hsum_eq : ∑ r : Fin n, (P.bundle r ∩ T).card = T.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, hgT⟩; exact hgT
        · intro hgT; obtain ⟨r, hr⟩ := P.covers g; exact ⟨r, hr, hgT⟩
      · intro r₁ _ r₂ _ hr
        exact (P.pairwiseDisjoint hr).mono Finset.inter_subset_left Finset.inter_subset_left
    have hsum_le : ∑ r : Fin n, (P.bundle r ∩ T).card ≤ ∑ _r : Fin n, (k - 1) :=
      Finset.sum_le_sum fun r _ ↦ by have := hlt r; omega
    rw [hsum_eq, hT_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_le
    have : t = (k - 1) * n + 1 := rfl
    nlinarith
  obtain ⟨c, hc⟩ := hex_c
  let D : Finset (Fin m) := S \ P.bundle c
  let E : Finset (Fin m) := P.bundle c ∩ (T \ S)
  have hDE_card : D.card ≤ E.card := by
    have h1 : (P.bundle c ∩ T).card = E.card + (P.bundle c ∩ S).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext g
        simp only [E, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      · refine Finset.disjoint_left.mpr fun g hg1 hg2 ↦ ?_
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hg1).2).2 (Finset.mem_inter.mp hg2).2
    have h2 : S.card = D.card + (P.bundle c ∩ S).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext g
        simp only [D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      · refine Finset.disjoint_left.mpr fun g hg1 hg2 ↦ ?_
        exact (Finset.mem_sdiff.mp hg1).2 (Finset.mem_inter.mp hg2).1
    omega
  obtain ⟨E', hE'_sub, hE'_card⟩ := Finset.exists_subset_card_eq hDE_card
  let φ : D ≃ E' :=
    (D.equivFin).trans ((Fin.castOrderIso hE'_card.symm).toEquiv.trans E'.equivFin.symm)
  have hSc_nonempty : Nonempty {g : Fin m // g ∉ S} := by
    let r₀ : Fin n := if c = ⟨0, hn0⟩ then ⟨1, by omega⟩ else ⟨0, hn0⟩
    have hr₀_ne : r₀ ≠ c := by
      dsimp only [r₀]; split_ifs with h <;> intro heq <;> simp_all [Fin.ext_iff]
    by_cases hD_ne : D.Nonempty
    · obtain ⟨d, hd⟩ := hD_ne
      have heE : (φ ⟨d, hd⟩).1 ∈ E := hE'_sub (φ ⟨d, hd⟩).2
      exact ⟨⟨(φ ⟨d, hd⟩).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp heE).2).2⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hD_ne
      have hS_sub_c : S ⊆ P.bundle c := Finset.sdiff_eq_empty_iff_subset.mp hD_ne
      have hr₀_ne_empty : (P.bundle r₀).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have := hP_ge r₀; rw [hemp, bundleUtility_empty] at this; linarith
      obtain ⟨g, hg⟩ := hr₀_ne_empty
      have hgS : g ∉ S := fun h ↦
        Finset.disjoint_left.mp (P.pairwiseDisjoint hr₀_ne) hg (hS_sub_c h)
      exact ⟨⟨g, hgS⟩⟩
  let otherSlots : Finset (Fin n) := Finset.univ.erase c
  have hother_card : otherSlots.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
  let eSlot : Fin (n - 1) ≃ otherSlots :=
    (Fin.castOrderIso hother_card.symm).toEquiv.trans otherSlots.equivFin.symm
  let newSet (r : Fin n) : Finset (Fin m) :=
    (P.bundle r \ S) ∪ (D.attach.filter fun d ↦ d.1 ∈ P.bundle r).image (fun d ↦ (φ d).1)
  have hnew_disj_S : ∀ r : Fin n, ∀ g ∈ newSet r, g ∉ S := by
    intro r g hg
    rcases Finset.mem_union.mp hg with hg1 | hg2
    · exact (Finset.mem_sdiff.mp hg1).2
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hg2
      have heE : (φ d).1 ∈ E := hE'_sub (φ d).2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp heE).2).2
  have hnew_val : ∀ r : Fin n, r ≠ c → 1 ≤ bundleUtility v (newSet r) := by
    intro r hrc
    have hdisj_parts : Disjoint (P.bundle r \ S)
        ((D.attach.filter fun d ↦ d.1 ∈ P.bundle r).image (fun d ↦ (φ d).1)) := by
      refine Finset.disjoint_left.mpr fun g hg1 hg2 ↦ ?_
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hg2
      have hePc : (φ d).1 ∈ P.bundle c := (Finset.mem_inter.mp (hE'_sub (φ d).2)).1
      exact Finset.disjoint_left.mp (P.pairwiseDisjoint hrc) (Finset.mem_sdiff.mp hg1).1 hePc
    rw [bundleUtility_union_of_disjoint v hdisj_parts]
    have hsplit_r : P.bundle r = (P.bundle r \ S) ∪ (P.bundle r ∩ S) := by
      ext g; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hPr_eq : bundleUtility v (P.bundle r) =
        bundleUtility v (P.bundle r \ S) + bundleUtility v (P.bundle r ∩ S) := by
      conv_lhs => rw [hsplit_r]
      exact bundleUtility_union_of_disjoint v (Finset.disjoint_sdiff_inter (P.bundle r) S)
    have hinter_eq : P.bundle r ∩ S =
        (D.attach.filter fun d ↦ d.1 ∈ P.bundle r).image Subtype.val := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
        true_and]
      constructor
      · rintro ⟨hgr, hgS⟩
        have hgc : g ∉ P.bundle c := fun h ↦ Finset.disjoint_left.mp (P.pairwiseDisjoint hrc) hgr h
        exact ⟨⟨g, Finset.mem_sdiff.mpr ⟨hgS, hgc⟩⟩, hgr, rfl⟩
      · rintro ⟨⟨g, hgD⟩, hgr, rfl⟩
        exact ⟨hgr, (Finset.mem_sdiff.mp hgD).1⟩
    have hrep_ge : bundleUtility v (P.bundle r ∩ S) ≤
        bundleUtility v ((D.attach.filter fun d ↦ d.1 ∈ P.bundle r).image (fun d ↦ (φ d).1)) := by
      rw [hinter_eq, bundleUtility_eq_sum, bundleUtility_eq_sum]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      rw [Finset.sum_image (fun a _ b _ h ↦ φ.injective (Subtype.ext h))]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      have hdS : d.1 ∈ S := (Finset.mem_sdiff.mp d.2).1
      have heTS : (φ d).1 ∈ T \ S := (Finset.mem_inter.mp (hE'_sub (φ d).2)).2
      have h1 : t - k ≤ d.1.val := (Finset.mem_filter.mp hdS).2.1
      have h2 : (φ d).1.val < t := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heTS).1).2
      have h3 : ¬ (t - k ≤ (φ d).1.val ∧ (φ d).1.val < t) := by
        intro hmem
        exact (Finset.mem_sdiff.mp heTS).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      have hle_val : (φ d).1.val ≤ d.1.val := by omega
      exact hanti (Fin.mk_le_mk.mpr hle_val)
    linarith [hP_ge r]
  have hnew_disj : ∀ r₁ r₂ : Fin n, r₁ ≠ c → r₂ ≠ c → r₁ ≠ r₂ →
      Disjoint (newSet r₁) (newSet r₂) := by
    intro r₁ r₂ hr₁ hr₂ hne
    refine Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_
    rcases Finset.mem_union.mp hg₁ with h1 | h1 <;>
      rcases Finset.mem_union.mp hg₂ with h2 | h2
    · exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne)
        (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h2
      have hePc : (φ d).1 ∈ P.bundle c := (Finset.mem_inter.mp (hE'_sub (φ d).2)).1
      exact Finset.disjoint_left.mp (P.pairwiseDisjoint hr₁) (Finset.mem_sdiff.mp h1).1 hePc
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h1
      have hePc : (φ d).1 ∈ P.bundle c := (Finset.mem_inter.mp (hE'_sub (φ d).2)).1
      exact Finset.disjoint_left.mp (P.pairwiseDisjoint hr₂) (Finset.mem_sdiff.mp h2).1 hePc
    · obtain ⟨d₁, hd₁, heq₁⟩ := Finset.mem_image.mp h1
      obtain ⟨d₂, hd₂, heq₂⟩ := Finset.mem_image.mp h2
      have hd_eq : d₁ = d₂ := φ.injective (Subtype.ext (heq₁.trans heq₂.symm))
      have hmem1 : d₁.1 ∈ P.bundle r₁ := (Finset.mem_filter.mp hd₁).2
      have hmem2 : d₁.1 ∈ P.bundle r₂ := hd_eq ▸ (Finset.mem_filter.mp hd₂).2
      exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) hmem1 hmem2
  let Q : GraphPacking (⊤ : SimpleGraph {g : Fin m // g ∉ S}) (n - 1) :=
    { bundle := fun j ↦
        (newSet (eSlot j).1).preimage (Subtype.val : {g : Fin m // g ∉ S} → Fin m)
          (Set.injOn_of_injective Subtype.val_injective)
      isBundle := fun _ ↦ isBundle_top _
      pairwiseDisjoint := fun j₁ j₂ hj ↦ by
        have hne : (eSlot j₁).1 ≠ (eSlot j₂).1 := fun h ↦ hj (eSlot.injective (Subtype.ext h))
        have hr₁ : (eSlot j₁).1 ≠ c := (Finset.mem_erase.mp (eSlot j₁).2).1
        have hr₂ : (eSlot j₂).1 ≠ c := (Finset.mem_erase.mp (eSlot j₂).2).1
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        exact Finset.disjoint_left.mp (hnew_disj _ _ hr₁ hr₂ hne)
          (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂) }
  have hQ_ge : 1 ≤ minBundleUtility hn1 Q (fun g ↦ v g.1) := by
    rw [le_minBundleUtility_iff]
    intro j
    have hrj : (eSlot j).1 ≠ c := (Finset.mem_erase.mp (eSlot j).2).1
    have hmap_eq : (Q.bundle j).map ⟨Subtype.val, Subtype.val_injective⟩ = newSet (eSlot j).1 := by
      ext g
      simp only [Q, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
      · intro hg; exact ⟨⟨g, hnew_disj_S _ g hg⟩, hg, rfl⟩
    have hutil : bundleUtility (fun g : {g : Fin m // g ∉ S} ↦ v g.1) (Q.bundle j) =
        bundleUtility v (newSet (eSlot j).1) := by
      rw [← hmap_eq, bundleUtility_map]
      rfl
    rw [hutil]
    exact hnew_val _ hrj
  have hpeq := pmms_eq_mms_of_connected (V := {g : Fin m // g ∉ S})
    connected_top_of_nonempty hn1 (fun g ↦ hv g.1)
  have hle_p : 1 ≤ pmms (⊤ : SimpleGraph {g : Fin m // g ∉ S}) hn1 (fun g ↦ v g.1) :=
    hQ_ge.trans (le_pmms_of_packing hn1 _ Q)
  simpa only [← hpeq] using hle_p

/-- **Reduction `R₄`**: if `n ≥ 2`, `2n + 1 ≤ m`, `v 0 < 3 / 4`, `v (2n) < 1 / 4`, and
`1 ≤ mms^{(n)}(⊤, v)`, then removing `S = {0, 2n}` leaves `1 ≤ mms^{(n - 1)}(⊤, v|_{Sᶜ})`. -/
theorem r4_reduction {m n : ℕ} (hn : 2 ≤ n) (hm : 2 * n + 1 ≤ m)
    {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g)
    (hv0 : v ⟨0, by omega⟩ < 3 / 4) (hv2n : v ⟨2 * n, by omega⟩ < 1 / 4)
    (hmms : 1 ≤ mms (⊤ : SimpleGraph (Fin m)) (by omega : 0 < n) v) :
    let S : Finset (Fin m) := {⟨0, by omega⟩, ⟨2 * n, by omega⟩}
    1 ≤ mms (⊤ : SimpleGraph {g : Fin m // g ∉ S}) (by omega : 0 < n - 1) (fun g ↦ v g.1) := by
  classical
  intro S
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n - 1 := by omega
  let g0 : Fin m := ⟨0, by omega⟩
  let g2n : Fin m := ⟨2 * n, by omega⟩
  obtain ⟨P, hP_eq⟩ := exists_mmsPartition (⊤ : SimpleGraph (Fin m)) hn0 v
    (nonempty_graphPartition_top hn0)
  have hP_ge : ∀ r : Fin n, 1 ≤ bundleUtility v (P.bundle r) := fun r ↦
    hmms.trans (hP_eq ▸ minBundleUtility_le hn0 P.toGraphPacking v r)
  obtain ⟨a, ha⟩ := P.covers g0
  obtain ⟨b, hb⟩ := P.covers g2n
  have hSc_ne : Nonempty {g : Fin m // g ∉ S} :=
    ⟨⟨⟨1, by omega⟩, by simp [S, Fin.ext_iff]; omega⟩⟩
  let otherSlots : Finset (Fin n) := Finset.univ.erase a
  have hother_card : otherSlots.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  let eSlot : Fin (n - 1) ≃ otherSlots :=
    (Fin.castOrderIso hother_card.symm).toEquiv.trans otherSlots.equivFin.symm
  let newSet (r : Fin n) : Finset (Fin m) :=
    if r = b then (P.bundle b \ {g2n}) ∪ (P.bundle a \ {g0}) else P.bundle r
  have hnew_disj_S : ∀ r : Fin n, r ≠ a → ∀ g ∈ newSet r, g ∉ S := by
    intro r hra g hg
    dsimp only [newSet] at hg
    by_cases hrb : r = b
    · rw [ite_eq_left hrb] at hg
      rcases Finset.mem_union.mp hg with hg1 | hg2
      · have hgb : g ∈ P.bundle b := (Finset.mem_sdiff.mp hg1).1
        have hg_ne2n : g ≠ g2n := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hg1).2
        have hg_ne0 : g ≠ g0 := fun heq ↦ by
          have : b = a := P.eq_of_mem_bundle (heq ▸ hgb) ha
          exact hra (hrb.trans this)
        simp [S, g0, g2n, hg_ne0, hg_ne2n]
      · have hga : g ∈ P.bundle a := (Finset.mem_sdiff.mp hg2).1
        have hg_ne0 : g ≠ g0 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hg2).2
        have hg_ne2n : g ≠ g2n := fun heq ↦ by
          have : a = b := P.eq_of_mem_bundle (heq ▸ hga) hb
          exact hra (hrb.trans this.symm)
        simp [S, g0, g2n, hg_ne0, hg_ne2n]
    · rw [ite_eq_right hrb] at hg
      have hg_ne0 : g ≠ g0 := fun heq ↦ hra (P.eq_of_mem_bundle (heq ▸ hg) ha)
      have hg_ne2n : g ≠ g2n := fun heq ↦ hrb (P.eq_of_mem_bundle (heq ▸ hg) hb)
      simp [S, g0, g2n, hg_ne0, hg_ne2n]
  have hnew_val : ∀ r : Fin n, r ≠ a → 1 ≤ bundleUtility v (newSet r) := by
    intro r hra
    dsimp only [newSet]
    by_cases hrb : r = b
    · rw [ite_eq_left hrb]
      have hba : b ≠ a := hrb ▸ hra
      have hdisj : Disjoint (P.bundle b \ {g2n}) (P.bundle a \ {g0}) :=
        (P.pairwiseDisjoint hba).mono Finset.sdiff_subset Finset.sdiff_subset
      rw [bundleUtility_union_of_disjoint v hdisj]
      rw [bundleUtility_sdiff v (Finset.singleton_subset_iff.mpr hb), bundleUtility_singleton]
      rw [bundleUtility_sdiff v (Finset.singleton_subset_iff.mpr ha), bundleUtility_singleton]
      linarith [hP_ge a, hP_ge b]
    · rw [ite_eq_right hrb]
      exact hP_ge r
  have hnew_disj : ∀ r₁ r₂ : Fin n, r₁ ≠ a → r₂ ≠ a → r₁ ≠ r₂ →
      Disjoint (newSet r₁) (newSet r₂) := by
    intro r₁ r₂ hr₁ hr₂ hne
    dsimp only [newSet]
    by_cases h1b : r₁ = b <;> by_cases h2b : r₂ = b
    · exact absurd (h1b.trans h2b.symm) hne
    · rw [ite_eq_left h1b, ite_eq_right h2b]
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact (P.pairwiseDisjoint (h1b ▸ hne)).mono_left Finset.sdiff_subset
      · exact (P.pairwiseDisjoint hr₂.symm).mono_left Finset.sdiff_subset
    · rw [ite_eq_right h1b, ite_eq_left h2b]
      refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact (P.pairwiseDisjoint (h2b ▸ hne)).mono_right Finset.sdiff_subset
      · exact (P.pairwiseDisjoint hr₁).mono_right Finset.sdiff_subset
    · rw [ite_eq_right h1b, ite_eq_right h2b]
      exact P.pairwiseDisjoint hne
  let Q : GraphPacking (⊤ : SimpleGraph {g : Fin m // g ∉ S}) (n - 1) :=
    { bundle := fun j ↦
        (newSet (eSlot j).1).preimage (Subtype.val : {g : Fin m // g ∉ S} → Fin m)
          (Set.injOn_of_injective Subtype.val_injective)
      isBundle := fun _ ↦ isBundle_top _
      pairwiseDisjoint := fun j₁ j₂ hj ↦ by
        have hne : (eSlot j₁).1 ≠ (eSlot j₂).1 := fun h ↦ hj (eSlot.injective (Subtype.ext h))
        have hr₁ : (eSlot j₁).1 ≠ a := (Finset.mem_erase.mp (eSlot j₁).2).1
        have hr₂ : (eSlot j₂).1 ≠ a := (Finset.mem_erase.mp (eSlot j₂).2).1
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        exact Finset.disjoint_left.mp (hnew_disj _ _ hr₁ hr₂ hne)
          (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂) }
  have hQ_ge : 1 ≤ minBundleUtility hn1 Q (fun g ↦ v g.1) := by
    rw [le_minBundleUtility_iff]
    intro j
    have hrj : (eSlot j).1 ≠ a := (Finset.mem_erase.mp (eSlot j).2).1
    have hmap_eq : (Q.bundle j).map ⟨Subtype.val, Subtype.val_injective⟩ = newSet (eSlot j).1 := by
      ext g
      simp only [Q, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
      · intro hg; exact ⟨⟨g, hnew_disj_S _ hrj g hg⟩, hg, rfl⟩
    have hutil : bundleUtility (fun g : {g : Fin m // g ∉ S} ↦ v g.1) (Q.bundle j) =
        bundleUtility v (newSet (eSlot j).1) := by
      rw [← hmap_eq, bundleUtility_map]
      rfl
    rw [hutil]
    exact hnew_val _ hrj
  have hpeq := pmms_eq_mms_of_connected (V := {g : Fin m // g ∉ S})
    connected_top_of_nonempty hn1 (fun g ↦ hv g.1)
  have hle_p : 1 ≤ pmms (⊤ : SimpleGraph {g : Fin m // g ∉ S}) hn1 (fun g ↦ v g.1) :=
    hQ_ge.trans (le_pmms_of_packing hn1 _ Q)
  simpa only [← hpeq] using hle_p

/-- If `n ≥ 1`, `v` is antitone with `1 ≤ mms^{(n)}(⊤, v)`, and neither `R₁` nor `R₂` applies
(`v 0 < 3 / 4` and `v (n - 1) + v n < 3 / 4`), then `2 * n + 1 ≤ m`. -/
theorem two_mul_add_one_le_of_not_r1_r2 {m n : ℕ} (hn : 0 < n)
    {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g) (hanti : Antitone v)
    (hmms : 1 ≤ mms (⊤ : SimpleGraph (Fin m)) hn v)
    (hr1 : ∀ h : 0 < m, v ⟨0, h⟩ < 3 / 4)
    (hr2 : ∀ h : n + 1 ≤ m, v ⟨n - 1, by omega⟩ + v ⟨n, by omega⟩ < 3 / 4) :
    2 * n + 1 ≤ m := by
  classical
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hsum := mul_pmms_le_totalUtility (⊤ : SimpleGraph (Fin 0)) hn hv
    have hle : mms (⊤ : SimpleGraph (Fin 0)) hn v ≤ pmms (⊤ : SimpleGraph (Fin 0)) hn v :=
      mms_le_pmms _ hn v (nonempty_graphPartition_top hn)
    have htot : bundleUtility v (Finset.univ : Finset (Fin 0)) = 0 := by simp [bundleUtility_eq_sum]
    rw [htot] at hsum
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    nlinarith
  obtain ⟨P, hP_eq⟩ := exists_mmsPartition (⊤ : SimpleGraph (Fin m)) hn v
    (nonempty_graphPartition_top hn)
  have hP_ge : ∀ r : Fin n, 1 ≤ bundleUtility v (P.bundle r) := fun r ↦
    hmms.trans (hP_eq ▸ minBundleUtility_le hn P.toGraphPacking v r)
  have hv_all : ∀ g : Fin m, v g < 3 / 4 := fun g ↦
    (hanti (Fin.mk_le_mk.mpr (Nat.zero_le g.val))).trans_lt (hr1 hm_pos)
  have hcard_ge2 : ∀ r : Fin n, 2 ≤ (P.bundle r).card := by
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    intro r
    by_contra hlt
    have hle1 : (P.bundle r).card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨g, hsub⟩
    have h1 := hP_ge r
    have h2 : bundleUtility v (P.bundle r) ≤ bundleUtility v {g} := bundleUtility_mono hv hsub
    rw [bundleUtility_singleton] at h2
    linarith [hv_all g]
  have h2n_le : 2 * n ≤ m := by
    have hsum : ∑ r : Fin n, (P.bundle r).card = m := by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ P.pairwiseDisjoint hij)]
      have huniv : Finset.univ.biUnion P.bundle = Finset.univ := by
        ext g; simp [P.covers g]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hlow : ∑ _r : Fin n, 2 ≤ ∑ r : Fin n, (P.bundle r).card :=
      Finset.sum_le_sum fun r _ ↦ hcard_ge2 r
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlow
    omega
  by_contra hlt
  have hm_eq : m = 2 * n := by omega
  have hcard_eq2 : ∀ r : Fin n, (P.bundle r).card = 2 := by
    have hsum : ∑ r : Fin n, (P.bundle r).card = ∑ _r : Fin n, 2 := by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ P.pairwiseDisjoint hij)]
      have huniv : Finset.univ.biUnion P.bundle = Finset.univ := by
        ext g; simp [P.covers g]
      rw [huniv, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      omega
    intro r
    by_contra hne
    have hgt : 2 < (P.bundle r).card := lt_of_le_of_ne (hcard_ge2 r) (Ne.symm hne)
    have hstrict : ∑ _j : Fin n, 2 < ∑ j : Fin n, (P.bundle j).card :=
      Finset.sum_lt_sum (fun j _ ↦ hcard_ge2 j) ⟨r, Finset.mem_univ r, hgt⟩
    omega
  let tail : Finset (Fin m) := Finset.univ.filter fun g ↦ n - 1 ≤ g.val
  have htail_card : tail.card = n + 1 := by
    have hEq : tail = (Finset.Ico (n - 1) m).attach.image fun j ↦
        ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ := by
      ext g
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · intro hg; exact ⟨⟨g.val, Finset.mem_Ico.mpr ⟨hg, g.isLt⟩⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩; exact (Finset.mem_Ico.mp hj).1
    rw [hEq, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]; omega
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hex_c : ∃ c : Fin n, 2 ≤ (P.bundle c ∩ tail).card := by
    by_contra h1
    push Not at h1
    have hsum_eq : ∑ r : Fin n, (P.bundle r ∩ tail).card = tail.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, hgt⟩; exact hgt
        · intro hgt; obtain ⟨r, hr⟩ := P.covers g; exact ⟨r, hr, hgt⟩
      · intro r₁ _ r₂ _ hr
        exact (P.pairwiseDisjoint hr).mono Finset.inter_subset_left Finset.inter_subset_left
    have hsum_le : ∑ r : Fin n, (P.bundle r ∩ tail).card ≤ ∑ _r : Fin n, 1 :=
      Finset.sum_le_sum fun r _ ↦ by have := h1 r; omega
    rw [hsum_eq, htail_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_le
    omega
  obtain ⟨c, hc⟩ := hex_c
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.bundle c ∩ tail).card)
  have hsub_eq : P.bundle c = {x, y} := by
    have hsub : ({x, y} : Finset (Fin m)) ⊆ P.bundle c := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (Finset.mem_inter.mp hx).1
      · exact (Finset.mem_singleton.mp hz' ▸ (Finset.mem_inter.mp hy).1)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy, hcard_eq2 c])).symm
  have hx_ge : n - 1 ≤ x.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have hy_ge : n - 1 ≤ y.val := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
  have hval_le : v x + v y ≤ v ⟨n - 1, by omega⟩ + v ⟨n, by omega⟩ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt' | hgt'
    · have h1 : v x ≤ v ⟨n - 1, by omega⟩ := hanti (Fin.mk_le_mk.mpr hx_ge)
      have h2 : v y ≤ v ⟨n, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
      linarith
    · have h1 : v y ≤ v ⟨n - 1, by omega⟩ := hanti (Fin.mk_le_mk.mpr hy_ge)
      have h2 : v x ≤ v ⟨n, by omega⟩ := hanti (Fin.mk_le_mk.mpr (by omega))
      linarith
  have hPc_val : bundleUtility v (P.bundle c) = v x + v y := by
    rw [hsub_eq, bundleUtility_eq_sum, Finset.sum_pair hxy]
  linarith [hP_ge c, hr2 (by omega)]

end ValidReductions

end Papers.arxiv_2508_06343
