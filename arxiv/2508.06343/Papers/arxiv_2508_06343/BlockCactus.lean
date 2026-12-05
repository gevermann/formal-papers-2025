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
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_06343.BlockCactusHelpers
import Papers.arxiv_2508_06343.Preliminaries
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

/-!
# Section 3: Block Graphs and Cactus Graphs

This module formalizes Section 3 (`Block graphs and cactus graphs`) of Blažej, Dębski, Lonc,
Piecyk, and Rzążewski, *On Approximate MMS Allocations on Restricted Graph Classes*
(`arXiv:2508.06343`):

- `exists_half_mmsAllocation_of_isBlockCactus` (**Theorem 2**, `\label{thm:block-cacti}` &
  `\label{thm:blockcactusintro}`): every connected block-cactus graph and every nonempty set of
  agents with nonnegative additive utilities admits a `(1 / 2)`-mms-allocation.
-/

public section

namespace Papers.arxiv_2508_06343

open Finset

section MainInduction

/-- Core induction of **Theorem 2**: every connected block-cactus graph on `N` vertices admits a
`(1 / 2)`-mms-allocation for every nonempty set of `(1 / 2)`-mms-bounded agents. -/
private theorem exists_half_mmsAllocation_of_isBlockCactus_bounded_aux.{u} :
    ∀ N : ℕ, ∀ {V : Type u} [Finite V], Nat.card V = N →
      ∀ {G : SimpleGraph V}, G.Connected → IsBlockCactus G →
        ∀ {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ},
          (∀ i v, 0 ≤ u i v) →
          (∀ i : Fin n, IsMMSBounded G hn (u i) (1 / 2)) →
          ∃ A : GraphPartition G n, IsApproxMMSAllocation G hn u (1 / 2) A := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V _ hcard G hconn hBC n hn u hu hb
    classical
    let _ := Fintype.ofFinite V
    have hP_ex : Nonempty (GraphPartition G n) := nonempty_graphPartition_of_connected hconn hn
    obtain ⟨v₀⟩ := hconn.nonempty
    have hmms_pos : ∀ i : Fin n, 0 < mms G hn (u i) := fun i ↦ by
      have h1 := hu i v₀
      have h2 := (isMMSBounded_iff.mp (hb i)) v₀
      linarith
    -- Base case: `G` has no cut-vertex (so `Set.univ` is a block: clique or cycle).
    by_cases hcut : ∃ v : V, G.IsCutVertex v
    · -- Inductive step: extract a terminal block `B` with unique cut-vertex `v`.
      obtain ⟨B, v, hB, hvB, _, _, hB'_ne, _, hsep⟩ := exists_terminal_block hconn hcut
      have : Finite B := inferInstance
      let _ := Fintype.ofFinite B
      let Bf : Finset V := B.toFinset
      let B'f : Finset V := Bf.erase v
      have hB'f : ∀ w, w ∈ B'f ↔ w ∈ B ∧ w ≠ v := by
        intro w
        simp [B'f, Bf, and_comm]
      have hB'f_ne : B'f.Nonempty := by
        obtain ⟨x, hxB, hxv⟩ := hB'_ne
        exact ⟨x, (hB'f x).mpr ⟨hxB, fun h ↦ hxv (Set.mem_singleton_iff.mpr h)⟩⟩
      have hvBf : v ∈ Bf := Set.mem_toFinset.mpr hvB
      have hBf_bundle : IsBundle G Bf := by
        rw [isBundle_iff]
        have hconnB := hB.connected
        intro ⟨a, ha⟩ ⟨b, hb⟩
        have haB : a ∈ B := Set.mem_toFinset.mp (Finset.mem_coe.mp ha)
        have hbB : b ∈ B := Set.mem_toFinset.mp (Finset.mem_coe.mp hb)
        obtain ⟨p⟩ := hconnB ⟨a, haB⟩ ⟨b, hbB⟩
        let f : G.induce B →g G.induce (Bf : Set V) :=
          { toFun := fun z ↦ ⟨z.1, Finset.mem_coe.mpr (Set.mem_toFinset.mpr z.2)⟩
            map_rel' := fun h ↦ h }
        exact ⟨p.map f⟩
      -- Case 1 vs Case 2 on `B'`.
      by_cases hcase1 : ∀ i : Fin n, bundleUtility (u i) B'f < mms G hn (u i)
      · -- **Case 1**: `∀ i, u_i(B') < mms_i`. Contract `B'` into `v`.
        let S : Set V := (B'f : Set V)ᶜ
        let G' : SimpleGraph S := G.induce S
        have hvS : v ∈ S := fun h ↦ ((hB'f v).mp h).2 rfl
        have hG'_conn : G'.Connected := by
          have hb_univ : IsBundle G (Finset.univ \ B'f) :=
            isBundle_sdiff_of_sep hB'f hsep (isBundle_univ_of_connected hconn) (Finset.mem_univ v)
          refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨v, hvS⟩⟩ }
          have ha' : a ∈ Finset.univ \ B'f := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
          have hb' : b ∈ Finset.univ \ B'f := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
          obtain ⟨p⟩ := ((isBundle_iff _).mp hb_univ) ⟨a, ha'⟩ ⟨b, hb'⟩
          let f : G.induce ((Finset.univ \ B'f : Finset V) : Set V) →g G' :=
            { toFun := fun z ↦ ⟨z.1, (Finset.mem_sdiff.mp (Finset.mem_coe.mp z.2)).2⟩
              map_rel' := fun h ↦ h }
          exact ⟨p.map f⟩
        have hG'_BC : IsBlockCactus G' := hBC.induce S
        have hS_lt : Nat.card S < N := by
          rw [← hcard]
          let _ : Fintype S := Fintype.ofFinite S
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          have hcardS : Fintype.card S = (Finset.univ \ B'f).card := by
            rw [← Finset.card_univ]
            refine Finset.card_bij (fun (x : S) _ ↦ x.1) ?_ ?_ ?_
            · intro x _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩
            · intro a _ b _ h; exact Subtype.ext h
            · intro y hy
              exact ⟨⟨y, (Finset.mem_sdiff.mp hy).2⟩, Finset.mem_univ _, rfl⟩
          have hsub := Finset.card_sdiff_of_subset (Finset.subset_univ B'f)
          have hle := Finset.card_le_univ B'f
          have hpos := Finset.card_pos.mpr hB'f_ne
          rw [Finset.card_univ] at hsub
          rw [hcardS, hsub]
          omega
        let u' : Fin n → S → ℝ := fun i x ↦ if x.1 = v then bundleUtility (u i) Bf else u i x.1
        have hu' : ∀ i x, 0 ≤ u' i x := fun i x ↦ by
          dsimp only [u']
          split_ifs
          · exact bundleUtility_nonneg (hu i) Bf
          · exact hu i x.1
        -- Apply Lemmas 1 & 2 on `G'` using the IH on all connected induced subgraphs of `G'`.
        have hG'_alloc : ∃ A' : GraphPartition G' n,
            IsApproxMMSAllocation G' hn u' (1 / 2) A' := by
          refine exists_approxMMSAllocation_of_bounded hG'_conn (by norm_num : (0 : ℝ) < 1 / 2)
            (fun T hT {_m} hm w hw hwb ↦ ?_) hn hu'
          have hT_le : Nat.card T ≤ Nat.card S := Nat.card_le_card_of_injective Subtype.val
            Subtype.val_injective
          exact ih (Nat.card T) (lt_of_le_of_lt hT_le hS_lt) rfl hT (hG'_BC.induce T) hm hw hwb
        obtain ⟨A', hA'⟩ := hG'_alloc
        -- Show `mms G hn (u i) ≤ mms G' hn (u' i)` for every `i`.
        have hmms_le : ∀ i : Fin n, mms G hn (u i) ≤ mms G' hn (u' i) := by
          intro i
          obtain ⟨P, hP⟩ := exists_mmsPartition G hn (u i) hP_ex
          obtain ⟨j₀, hvj₀⟩ := P.covers v
          have hnot_sub : ∀ j : Fin n, ¬ P.bundle j ⊆ B'f := by
            intro j hsub
            have h1 : mms G hn (u i) ≤ bundleUtility (u i) (P.bundle j) := by
              rw [← hP]; exact minBundleUtility_le hn P.toGraphPacking (u i) j
            have h2 := bundleUtility_mono (hu i) hsub
            linarith [hcase1 i]
          have hdisj_ne : ∀ j : Fin n, j ≠ j₀ → Disjoint (P.bundle j) B'f := by
            intro j hj
            rw [Finset.disjoint_left]
            intro x hxj hxB'
            have hvj : v ∈ P.bundle j :=
              mem_of_inter_of_not_subset_of_sep hB'f hsep (P.isBundle j)
                ⟨x, Finset.mem_inter.mpr ⟨hxj, hxB'⟩⟩ (hnot_sub j)
            exact hj (P.toGraphPacking.eq_of_mem_bundle hvj hvj₀)
          have hBf_sub : Bf ⊆ P.bundle j₀ := by
            intro x hxBf
            by_cases hxv : x = v
            · exact hxv ▸ hvj₀
            · obtain ⟨j, hxj⟩ := P.covers x
              have hxB' : x ∈ B'f := Finset.mem_erase.mpr ⟨hxv, hxBf⟩
              by_cases hj : j = j₀
              · exact hj ▸ hxj
              · exact absurd hxB' (Finset.disjoint_left.mp (hdisj_ne j hj) hxj)
          let Q_b : Fin n → Finset S := fun j ↦
            (P.bundle j \ B'f).preimage Subtype.val Subtype.val_injective.injOn
          have hQ_sub : ∀ j : Fin n, ∀ w ∈ P.bundle j \ B'f, w ∈ S := fun _ _ hw ↦
            (Finset.mem_sdiff.mp hw).2
          let Q : GraphPartition G' n :=
            { bundle := Q_b
              isBundle := fun j ↦ by
                refine isBundle_preimage_val ?_ (hQ_sub j)
                by_cases hj : j = j₀
                · subst hj; exact isBundle_sdiff_of_sep hB'f hsep (P.isBundle j) hvj₀
                · rw [Finset.sdiff_eq_self_of_disjoint (hdisj_ne j hj)]
                  exact P.isBundle j
              pairwiseDisjoint := fun a b hab ↦ by
                change Disjoint (Q_b a) (Q_b b)
                rw [Finset.disjoint_left]
                intro x hxa hxb
                exact Finset.disjoint_left.mp (P.pairwiseDisjoint hab)
                  (Finset.mem_sdiff.mp (Finset.mem_preimage.mp hxa)).1
                  (Finset.mem_sdiff.mp (Finset.mem_preimage.mp hxb)).1
              covers := fun x ↦ by
                obtain ⟨j, hxj⟩ := P.covers x.1
                exact ⟨j, Finset.mem_preimage.mpr (Finset.mem_sdiff.mpr ⟨hxj, x.2⟩)⟩ }
          have hQ_val : ∀ j : Fin n, mms G hn (u i) ≤ bundleUtility (u' i) (Q.bundle j) := by
            intro j
            have hP_ge : mms G hn (u i) ≤ bundleUtility (u i) (P.bundle j) := by
              rw [← hP]; exact minBundleUtility_le hn P.toGraphPacking (u i) j
            have hQ_eq : bundleUtility (u' i) (Q.bundle j) = bundleUtility (u i) (P.bundle j) := by
              by_cases hj : j = j₀
              · subst hj
                have hvQ : ⟨v, hvS⟩ ∈ Q.bundle j := by
                  change ⟨v, hvS⟩ ∈ (P.bundle j \ B'f).preimage Subtype.val
                    Subtype.val_injective.injOn
                  exact Finset.mem_preimage.mpr (Finset.mem_sdiff.mpr ⟨hvj₀, hvS⟩)
                have hQ_ins : Q.bundle j = insert ⟨v, hvS⟩ ((Q.bundle j).erase ⟨v, hvS⟩) :=
                  (Finset.insert_erase hvQ).symm
                rw [hQ_ins, bundleUtility_insert (u' i) (Finset.notMem_erase _ _)]
                have huv : u' i ⟨v, hvS⟩ = bundleUtility (u i) Bf := by
                  dsimp only [u']; rw [ite_eq_left rfl]
                rw [huv]
                have hrest : bundleUtility (u' i) ((Q.bundle j).erase ⟨v, hvS⟩) =
                    bundleUtility (u i) (P.bundle j \ Bf) := by
                  rw [bundleUtility_eq_sum, bundleUtility_eq_sum]
                  refine Finset.sum_bij (fun (x : S) _ ↦ x.1) ?_ ?_ ?_ ?_
                  · intro x hx
                    have hne : x ≠ ⟨v, hvS⟩ := (Finset.mem_erase.mp hx).1
                    have hxQ : x ∈ Q_b j := (Finset.mem_erase.mp hx).2
                    have hx' := Finset.mem_sdiff.mp (Finset.mem_preimage.mp hxQ)
                    refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hxBf ↦ ?_⟩
                    by_cases hxv : x.1 = v
                    · exact hne (Subtype.ext hxv)
                    · exact hx'.2 (Finset.mem_erase.mpr ⟨hxv, hxBf⟩)
                  · intro a _ b _ h; exact Subtype.ext h
                  · intro w hw
                    have hw' := Finset.mem_sdiff.mp hw
                    have hwS : w ∈ S := fun h ↦ hw'.2 (Finset.mem_of_mem_erase h)
                    have hwne : (⟨w, hwS⟩ : S) ≠ ⟨v, hvS⟩ := fun h ↦ by
                      have hEq : w = v := congrArg Subtype.val h
                      exact hw'.2 (hEq ▸ hvBf)
                    have hwQ : (⟨w, hwS⟩ : S) ∈ Q.bundle j := by
                      change (⟨w, hwS⟩ : S) ∈ (P.bundle j \ B'f).preimage Subtype.val
                        Subtype.val_injective.injOn
                      exact Finset.mem_preimage.mpr (Finset.mem_sdiff.mpr ⟨hw'.1, hwS⟩)
                    exact ⟨⟨w, hwS⟩, Finset.mem_erase.mpr ⟨hwne, hwQ⟩, rfl⟩
                  · intro x hx
                    have hne : x.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
                    dsimp only [u']
                    rw [ite_eq_right hne]
                rw [hrest, ← bundleUtility_union_of_disjoint (u i) Finset.disjoint_sdiff,
                  Finset.union_sdiff_of_subset hBf_sub]
              · have hmemQ : ∀ x : S, x ∈ Q.bundle j ↔ x.1 ∈ P.bundle j \ B'f := fun x ↦ by
                  change x ∈ (P.bundle j \ B'f).preimage Subtype.val Subtype.val_injective.injOn ↔ _
                  exact Finset.mem_preimage
                rw [bundleUtility_eq_sum, bundleUtility_eq_sum]
                refine Finset.sum_bij (fun (x : S) _ ↦ x.1) ?_ ?_ ?_ ?_
                · intro x hx; exact (Finset.mem_sdiff.mp ((hmemQ x).mp hx)).1
                · intro a _ b _ h; exact Subtype.ext h
                · intro w hw
                  have hwS : w ∈ S := Finset.disjoint_left.mp (hdisj_ne j hj) hw
                  exact ⟨⟨w, hwS⟩, (hmemQ ⟨w, hwS⟩).mpr (Finset.mem_sdiff.mpr ⟨hw, hwS⟩), rfl⟩
                · intro x hx
                  have hne : x.1 ≠ v := fun h ↦
                    hj (P.toGraphPacking.eq_of_mem_bundle
                      (h ▸ (Finset.mem_sdiff.mp ((hmemQ x).mp hx)).1) hvj₀)
                  dsimp only [u']
                  rw [ite_eq_right hne]
            rw [hQ_eq]
            exact hP_ge
          exact ((le_minBundleUtility_iff hn Q.toGraphPacking (u' i) _).mpr hQ_val).trans
            (le_mms_of_partition hn (u' i) Q)
        -- Lift `A'` from `G'` back to `G` by re-attaching `B'` to the bundle containing `v`.
        let liftB : Fin n → Finset V := fun i ↦
          if ⟨v, hvS⟩ ∈ A'.bundle i then (A'.bundle i).image Subtype.val ∪ B'f
          else (A'.bundle i).image Subtype.val
        let A : GraphPartition G n :=
          { bundle := liftB
            isBundle := fun i ↦ by
              dsimp only [liftB]
              by_cases hvA : ⟨v, hvS⟩ ∈ A'.bundle i
              · rw [ite_eq_left hvA]
                have hEq : (A'.bundle i).image Subtype.val ∪ B'f =
                    (A'.bundle i).image Subtype.val ∪ Bf := by
                  ext x
                  simp only [Finset.mem_union, Finset.mem_image, B'f, Finset.mem_erase]
                  constructor
                  · rintro (h | ⟨_, hBf⟩)
                    · exact Or.inl h
                    · exact Or.inr hBf
                  · rintro (h | hBf)
                    · exact Or.inl h
                    · by_cases hxv : x = v
                      · exact Or.inl ⟨⟨v, hvS⟩, hvA, hxv.symm⟩
                      · exact Or.inr ⟨hxv, hBf⟩
                rw [hEq]
                exact (isBundle_image_val (A'.isBundle i)).union_of_inter_nonempty hBf_bundle
                  ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨⟨v, hvS⟩, hvA, rfl⟩, hvBf⟩⟩
              · rw [ite_eq_right hvA]
                exact isBundle_image_val (A'.isBundle i)
            pairwiseDisjoint := fun a b hab ↦ by
              dsimp only [liftB]
              have himg_disj : Disjoint ((A'.bundle a).image Subtype.val)
                  ((A'.bundle b).image Subtype.val) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hx1
                obtain ⟨y2, hy2, hEq⟩ := Finset.mem_image.mp hx2
                exact Finset.disjoint_left.mp (A'.pairwiseDisjoint hab) hy1
                  (Subtype.ext hEq.symm ▸ hy2)
              have himg_B' : ∀ i : Fin n, Disjoint ((A'.bundle i).image Subtype.val) B'f := by
                intro i
                rw [Finset.disjoint_left]
                intro x hx hxB'
                obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
                exact y.2 hxB'
              by_cases ha : ⟨v, hvS⟩ ∈ A'.bundle a <;> by_cases hb : ⟨v, hvS⟩ ∈ A'.bundle b
              · exact absurd (A'.toGraphPacking.eq_of_mem_bundle ha hb) hab
              · rw [ite_eq_left ha, ite_eq_right hb, Finset.disjoint_union_left]
                exact ⟨himg_disj, (himg_B' b).symm⟩
              · rw [ite_eq_right ha, ite_eq_left hb, Finset.disjoint_union_right]
                exact ⟨himg_disj, himg_B' a⟩
              · rw [ite_eq_right ha, ite_eq_right hb]
                exact himg_disj
            covers := fun x ↦ by
              by_cases hxB' : x ∈ B'f
              · obtain ⟨i, hvi⟩ := A'.covers ⟨v, hvS⟩
                refine ⟨i, ?_⟩
                dsimp only [liftB]
                rw [ite_eq_left hvi]
                exact Finset.mem_union_right _ hxB'
              · obtain ⟨i, hxi⟩ := A'.covers ⟨x, hxB'⟩
                refine ⟨i, ?_⟩
                dsimp only [liftB]
                split_ifs
                · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨x, hxB'⟩, hxi, rfl⟩)
                · exact Finset.mem_image.mpr ⟨⟨x, hxB'⟩, hxi, rfl⟩ }
        refine ⟨A, isApproxMMSAllocation_iff.mpr fun i ↦ ?_⟩
        have hval_eq : bundleUtility (u i) (A.bundle i) = bundleUtility (u' i) (A'.bundle i) := by
          change bundleUtility (u i) (liftB i) = bundleUtility (u' i) (A'.bundle i)
          dsimp only [liftB]
          by_cases hvA : ⟨v, hvS⟩ ∈ A'.bundle i
          · rw [ite_eq_left hvA]
            have hdisjB' : Disjoint ((A'.bundle i).image Subtype.val) B'f := by
              rw [Finset.disjoint_left]
              intro x hx hxB'
              obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
              exact y.2 hxB'
            rw [bundleUtility_union_of_disjoint (u i) hdisjB']
            have hA'ins : A'.bundle i = insert ⟨v, hvS⟩ ((A'.bundle i).erase ⟨v, hvS⟩) :=
              (Finset.insert_erase hvA).symm
            conv_rhs => rw [hA'ins, bundleUtility_insert (u' i) (Finset.notMem_erase _ _)]
            have huv : u' i ⟨v, hvS⟩ = bundleUtility (u i) Bf := by
              dsimp only [u']; rw [ite_eq_left rfl]
            rw [huv]
            have hBf_ins : Bf = insert v B'f := (Finset.insert_erase hvBf).symm
            have hv_notB' : v ∉ B'f := Finset.notMem_erase v Bf
            rw [hBf_ins, bundleUtility_insert (u i) hv_notB']
            have himg_ins : (A'.bundle i).image Subtype.val =
                insert v (((A'.bundle i).erase ⟨v, hvS⟩).image Subtype.val) := by
              conv_lhs => rw [hA'ins]
              rw [Finset.image_insert]
            have hv_notimg : v ∉ ((A'.bundle i).erase ⟨v, hvS⟩).image Subtype.val := by
              intro hmem
              obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp hmem
              exact (Finset.mem_erase.mp hy).1 (Subtype.ext hyv)
            rw [himg_ins, bundleUtility_insert (u i) hv_notimg]
            have hrest : bundleUtility (u i) (((A'.bundle i).erase ⟨v, hvS⟩).image Subtype.val) =
                bundleUtility (u' i) ((A'.bundle i).erase ⟨v, hvS⟩) := by
              rw [bundleUtility_eq_sum, bundleUtility_eq_sum,
                Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hne : x.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
              dsimp only [u']
              rw [ite_eq_right hne]
            rw [hrest]
            ring
          · rw [ite_eq_right hvA, bundleUtility_eq_sum, bundleUtility_eq_sum,
              Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hne : x.1 ≠ v := fun h ↦ by
              have hxEq : x = ⟨v, hvS⟩ := Subtype.ext h
              exact hvA (hxEq ▸ hx)
            dsimp only [u']
            rw [ite_eq_right hne]
        rw [hval_eq]
        calc (1 / 2) * mms G hn (u i)
            ≤ (1 / 2) * mms G' hn (u' i) := by
              have := hmms_le i; linarith
          _ ≤ bundleUtility (u' i) (A'.bundle i) := isApproxMMSAllocation_iff.mp hA' i
      · -- **Case 2**: `∃ i', mms_{i'} ≤ u_{i'}(B')`. Greedily slice along `B`'s Hamiltonian path.
        push Not at hcase1
        obtain ⟨i_heavy, hi_heavy⟩ := hcase1
        have hB_struct : (G.induce B).IsClique Set.univ ∨
            ∃ c : ℕ, 3 ≤ c ∧ Nonempty (G.induce B ≃g SimpleGraph.cycleGraph c) := by
          rcases (isBlockCactus_iff.mp hBC) B hB with hcl | hcyc
          · left
            intro a _ b _ hab
            exact hcl a.2 b.2 (fun h ↦ hab (Subtype.ext h))
          · right; exact hcyc
        obtain ⟨m, hm_pos, eB, heB_last, heB_path⟩ :=
          exists_hamiltonianPath_ending_at hB_struct ⟨v, hvB⟩
        have hm2 : 2 ≤ m := by
          obtain ⟨x, hxB, hxv⟩ := hB'_ne
          have hne : (⟨x, hxB⟩ : B) ≠ ⟨v, hvB⟩ := fun h ↦
            hxv (Set.mem_singleton_iff.mpr (congrArg Subtype.val h))
          have h1 : 1 < Fintype.card B := Fintype.one_lt_card_iff.mpr ⟨⟨x, hxB⟩, ⟨v, hvB⟩, hne⟩
          have h2 : Fintype.card B = m := by
            rw [← Fintype.card_fin m]
            exact Fintype.card_congr eB.symm
          omega
        let e' : Fin m ≃ B := eB
        -- Intervals in `G` along the Hamiltonian path `eB` of `B`.
        let pInt : ℕ → ℕ → Finset V := fun a b ↦
          (Finset.univ.filter fun t : Fin m ↦ a ≤ t.val ∧ t.val < b).image fun t ↦ (e' t).1
        have hpInt_mem : ∀ a b w, w ∈ pInt a b ↔
            ∃ hw : w ∈ B, a ≤ (e'.symm ⟨w, hw⟩).val ∧ (e'.symm ⟨w, hw⟩).val < b := by
          intro a b w
          simp only [pInt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht, rfl⟩
            refine ⟨(e' t).2, ?_⟩
            simpa using ht
          · rintro ⟨hw, ht⟩
            refine ⟨e'.symm ⟨w, hw⟩, ht, ?_⟩
            exact congrArg Subtype.val (e'.apply_symm_apply ⟨w, hw⟩)
        have hpInt_B' : pInt 0 (m - 1) = B'f := by
          ext w
          rw [hpInt_mem, hB'f]
          constructor
          · rintro ⟨hwB, _, hlt⟩
            refine ⟨hwB, fun h ↦ ?_⟩
            have hwv : (⟨w, hwB⟩ : B) = ⟨v, hvB⟩ := Subtype.ext h
            have heq : e'.symm ⟨w, hwB⟩ = ⟨m - 1, by omega⟩ := by
              apply e'.injective
              rw [e'.apply_symm_apply, hwv, heB_last]
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega
          · rintro ⟨hwB, hwv⟩
            refine ⟨hwB, Nat.zero_le _, ?_⟩
            have hlt := (e'.symm ⟨w, hwB⟩).isLt
            have hne : (e'.symm ⟨w, hwB⟩).val ≠ m - 1 := fun h ↦ by
              have hfin : e'.symm ⟨w, hwB⟩ = ⟨m - 1, by omega⟩ := Fin.ext h
              have := congrArg (fun x : B ↦ x.1) (by rw [← hfin, e'.apply_symm_apply] :
                (⟨w, hwB⟩ : B) = e' ⟨m - 1, by omega⟩)
              rw [heB_last] at this
              exact hwv this
            omega
        have hpInt_empty : ∀ a b, b ≤ a → pInt a b = ∅ := by
          intro a b hab
          ext w
          simp only [hpInt_mem, Finset.notMem_empty, iff_false]
          rintro ⟨_, h1, h2⟩
          omega
        have hpInt_union : ∀ a b c, a ≤ b → b ≤ c → pInt a b ∪ pInt b c = pInt a c := by
          intro a b c hab hbc
          ext w
          simp only [Finset.mem_union, hpInt_mem]
          constructor
          · rintro (⟨hw, h1, h2⟩ | ⟨hw, h1, h2⟩) <;> exact ⟨hw, by omega, by omega⟩
          · rintro ⟨hw, h1, h2⟩
            by_cases h : (e'.symm ⟨w, hw⟩).val < b
            · exact Or.inl ⟨hw, h1, h⟩
            · exact Or.inr ⟨hw, by omega, h2⟩
        have hpInt_disj : ∀ a b c d, b ≤ c → Disjoint (pInt a b) (pInt c d) := by
          intro a b c d hbc
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          obtain ⟨hwB, _, h1⟩ := (hpInt_mem a b w).mp hw1
          obtain ⟨_, h2, _⟩ := (hpInt_mem c d w).mp hw2
          omega
        have hpInt_step : ∀ a b (hbm : b < m), a ≤ b →
            pInt a (b + 1) = insert (e' ⟨b, hbm⟩).1 (pInt a b) := by
          intro a b hbm hab
          ext w
          simp only [Finset.mem_insert, hpInt_mem]
          constructor
          · rintro ⟨hwB, h1, h2⟩
            by_cases h : (e'.symm ⟨w, hwB⟩).val = b
            · left
              have hfin : e'.symm ⟨w, hwB⟩ = ⟨b, hbm⟩ := Fin.ext h
              have := congrArg (fun x : B ↦ x.1) (by rw [← hfin, e'.apply_symm_apply] :
                (⟨w, hwB⟩ : B) = e' ⟨b, hbm⟩)
              exact this
            · right; exact ⟨hwB, h1, by omega⟩
          · rintro (rfl | ⟨hwB, h1, h2⟩)
            · refine ⟨(e' ⟨b, hbm⟩).2, ?_⟩
              rw [Subtype.eta, Equiv.symm_apply_apply]
              dsimp only
              omega
            · exact ⟨hwB, h1, by omega⟩
        have hpInt_notMem : ∀ a b (hbm : b < m), (e' ⟨b, hbm⟩).1 ∉ pInt a b := by
          intro a b hbm hmem
          obtain ⟨_, _, hlt⟩ := (hpInt_mem a b _).mp hmem
          rw [Subtype.eta, Equiv.symm_apply_apply] at hlt
          dsimp only at hlt
          omega
        have hpInt_bundle : ∀ a b, IsBundle G (pInt a b) := by
          intro a b
          have hsub : pInt a b = (pathInterval e' a b).image Subtype.val := by
            ext w
            rw [hpInt_mem, Finset.mem_image]
            constructor
            · rintro ⟨hwB, h1, h2⟩
              exact ⟨⟨w, hwB⟩, (mem_pathInterval e' a b).mpr ⟨h1, h2⟩, rfl⟩
            · rintro ⟨x, hx, rfl⟩
              exact ⟨x.2, (mem_pathInterval e' a b).mp hx⟩
          rw [hsub]
          exact isBundle_image_val (isBundle_pathInterval e' heB_path a b)
        -- Maximal greedy slicing along `0 .. m - 1` (which is `B'f`).
        let ValidState : ℕ → Prop := fun k ↦
          ∃ (done : Finset (Fin n)) (pos : ℕ) (L : Fin n → Finset V),
            done.card = k ∧ pos ≤ m - 1 ∧
            (k = 0 → pos = 0) ∧
            (0 < k → 0 < pos) ∧
            (∀ i ∈ done, L i ⊆ pInt 0 pos ∧ IsBundle G (L i) ∧
              (1 / 2) * mms G hn (u i) ≤ bundleUtility (u i) (L i)) ∧
            (∀ i ∈ done, ∀ j ∈ done, i ≠ j → Disjoint (L i) (L j)) ∧
            (0 < k → ∀ j ∉ done, bundleUtility (u j) (pInt 0 pos) < (k : ℝ) * mms G hn (u j))
        let Kset : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ ValidState k
        have hK0 : 0 ∈ Kset := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
          exact ⟨∅, 0, fun _ ↦ ∅, rfl, Nat.zero_le _, fun _ ↦ rfl, fun h ↦ absurd h (lt_irrefl 0),
            fun _ hi ↦ absurd hi (Finset.notMem_empty _),
            fun _ hi ↦ absurd hi (Finset.notMem_empty _),
            fun h ↦ absurd h (lt_irrefl 0)⟩
        let ℓ : ℕ := Kset.max' ⟨0, hK0⟩
        have hℓ_mem : ℓ ∈ Kset := Finset.max'_mem Kset ⟨0, hK0⟩
        have hℓ_le_n : ℓ ≤ n :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hℓ_mem).1)
        obtain ⟨done, pos, L, hdone_card, hpos_le, h0pos, hpos_pos, hL_ok, hL_disj, hL_ub⟩ :=
          (Finset.mem_filter.mp hℓ_mem).2
        -- Helper: if any `j₀ ∉ done` has `u_{j₀}(pInt pos (m - 1)) ≥ (1 / 2) * mms_{j₀}`,
        -- we can extend `ℓ` to `ℓ + 1`, contradicting maximality of `ℓ`.
        have hno_ext : ∀ j ∉ done,
            bundleUtility (u j) (pInt pos (m - 1)) < (1 / 2) * mms G hn (u j) := by
          intro j₀ hj₀
          by_contra hge
          have hge' : (1 / 2) * mms G hn (u j₀) ≤ bundleUtility (u j₀) (pInt pos (m - 1)) :=
            not_lt.mp hge
          have hℓ_lt_n : ℓ < n := by
            have hlt : done.card < Finset.univ.card := Finset.card_lt_card
              (Finset.ssubset_univ_iff.mpr fun h ↦ hj₀ (h ▸ Finset.mem_univ j₀))
            rw [Finset.card_univ, Fintype.card_fin] at hlt
            omega
          let cand : Finset ℕ := (Finset.Icc pos (m - 1)).filter fun p ↦
            ∃ i ∉ done, (1 / 2) * mms G hn (u i) ≤ bundleUtility (u i) (pInt pos p)
          have hcand_ne : cand.Nonempty :=
            ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos_le, le_refl _⟩,
              ⟨j₀, hj₀, hge'⟩⟩⟩
          let p : ℕ := cand.min' hcand_ne
          have hp_mem : p ∈ cand := Finset.min'_mem cand hcand_ne
          have hp_pos : pos ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
          have hp_le : p ≤ m - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
          obtain ⟨i_new, hi_not, hi_val⟩ := (Finset.mem_filter.mp hp_mem).2
          have hp_gt : pos < p := by
            by_contra hle
            rw [hpInt_empty pos p (by omega), bundleUtility_empty] at hi_val
            linarith [hmms_pos i_new]
          have hslice_lt : ∀ j ∉ done, bundleUtility (u j) (pInt pos p) < mms G hn (u j) := by
            intro j hj
            have hp1_not : p - 1 ∉ cand := fun hmem ↦ by
              have := Finset.min'_le cand (p - 1) hmem; omega
            have hp1_lt : bundleUtility (u j) (pInt pos (p - 1)) <
                (1 / 2) * mms G hn (u j) := by
              by_contra hge1
              exact hp1_not (Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, hj, not_lt.mp hge1⟩⟩)
            have hstep_eq : pInt pos p =
                insert (e' ⟨p - 1, by omega⟩).1 (pInt pos (p - 1)) := by
              have hpeq : p = (p - 1) + 1 := by omega
              conv_lhs => rw [hpeq]
              exact hpInt_step pos (p - 1) (by omega) (by omega)
            rw [hstep_eq, bundleUtility_insert (u j) (hpInt_notMem pos (p - 1) (by omega))]
            have hv_lt := (isMMSBounded_iff.mp (hb j)) (e' ⟨p - 1, by omega⟩).1
            linarith
          let L' : Fin n → Finset V := fun i ↦ if i = i_new then pInt pos p else L i
          have hvalid_succ : ValidState (ℓ + 1) := by
            refine ⟨insert i_new done, p, L',
              by rw [Finset.card_insert_of_notMem hi_not, hdone_card], hp_le,
              fun h ↦ absurd h (Nat.succ_ne_zero ℓ), fun _ ↦ by omega, ?_, ?_, ?_⟩
            · intro i hi
              dsimp only [L']
              rcases Finset.mem_insert.mp hi with rfl | hid
              · rw [ite_eq_left rfl]
                refine ⟨?_, hpInt_bundle pos p, hi_val⟩
                rw [← hpInt_union 0 pos p (Nat.zero_le pos) hp_pos]
                exact Finset.subset_union_right
              · have hne : i ≠ i_new := fun h ↦ hi_not (h ▸ hid)
                rw [ite_eq_right hne]
                refine ⟨?_, (hL_ok i hid).2.1, (hL_ok i hid).2.2⟩
                rw [← hpInt_union 0 pos p (Nat.zero_le pos) hp_pos]
                exact (hL_ok i hid).1.trans Finset.subset_union_left
            · intro a ha b hb hab
              dsimp only [L']
              rcases Finset.mem_insert.mp ha with rfl | had <;>
                rcases Finset.mem_insert.mp hb with rfl | hbd
              · exact absurd rfl hab
              · rw [ite_eq_left rfl, ite_eq_right hab.symm]
                exact (hpInt_disj 0 pos pos p (le_refl pos)).symm.mono_right (hL_ok b hbd).1
              · rw [ite_eq_right hab, ite_eq_left rfl]
                exact (hpInt_disj 0 pos pos p (le_refl pos)).mono_left (hL_ok a had).1
              · have hna : a ≠ i_new := fun h ↦ hi_not (h ▸ had)
                have hnb : b ≠ i_new := fun h ↦ hi_not (h ▸ hbd)
                rw [ite_eq_right hna, ite_eq_right hnb]
                exact hL_disj a had b hbd hab
            · intro _ j hj
              have hj_not : j ∉ done := fun h ↦ hj (Finset.mem_insert_of_mem h)
              rw [← hpInt_union 0 pos p (Nat.zero_le pos) hp_pos,
                bundleUtility_union_of_disjoint (u j) (hpInt_disj 0 pos pos p (le_refl pos))]
              have h2 := hslice_lt j hj_not
              by_cases hℓ0 : ℓ = 0
              · rw [h0pos hℓ0] at h2 ⊢
                rw [hpInt_empty 0 0 (le_refl 0), bundleUtility_empty, hℓ0]
                simpa using h2
              · have h1 := hL_ub (Nat.pos_of_ne_zero hℓ0) j hj_not
                push_cast
                linarith
          have hmem_succ : ℓ + 1 ∈ Kset :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hvalid_succ⟩
          have hle_max := Finset.le_max' Kset (ℓ + 1) hmem_succ
          omega
        have hℓ_pos : 0 < ℓ := by
          by_contra h0
          have hℓ0 : ℓ = 0 := by omega
          have hdone_emp : done = ∅ := Finset.card_eq_zero.mp (hdone_card.trans hℓ0)
          have hlt := hno_ext i_heavy (hdone_emp ▸ Finset.notMem_empty i_heavy)
          rw [h0pos hℓ0, hpInt_B'] at hlt
          linarith [hmms_pos i_heavy]
        have hpos_gt : 0 < pos := hpos_pos hℓ_pos
        -- Subcase: `ℓ = n` (all agents already satisfied!).
        by_cases hℓ_eq_n : ℓ = n
        · have hdone_univ : done = Finset.univ :=
            Finset.eq_univ_of_card done (by simpa [hℓ_eq_n] using hdone_card)
          rw [hdone_univ] at hL_ok hL_disj
          let pack : GraphPacking G n :=
            { bundle := L
              isBundle := fun i ↦ (hL_ok i (Finset.mem_univ i)).2.1
              pairwiseDisjoint := fun a b hab ↦
                hL_disj a (Finset.mem_univ a) b (Finset.mem_univ b) hab }
          rw [exists_approxMMSAllocation_iff_approxPMMSAllocation hconn hn hu (1 / 2)]
          refine ⟨pack, isApproxPMMSAllocation_iff.mpr fun i ↦ ?_⟩
          rw [pmms_eq_mms_of_connected hconn hn (hu i)]
          exact (hL_ok i (Finset.mem_univ i)).2.2
        · -- Subcase: `ℓ < n`. Recurse on `G' = G - L_tot` for remaining agents `N' = univ \ done`.
          let L_tot : Finset V := pInt 0 pos
          let R : Finset V := pInt pos (m - 1)
          have hL_tot_ne : L_tot.Nonempty :=
            ⟨(e' ⟨0, by omega⟩).1, (hpInt_mem 0 pos _).mpr
              ⟨(e' ⟨0, by omega⟩).2, by simp; omega⟩⟩
          have hLR_disj : Disjoint L_tot R := hpInt_disj 0 pos pos (m - 1) (le_refl pos)
          have hLR_union : L_tot ∪ R = B'f := by
            rw [hpInt_union 0 pos (m - 1) (Nat.zero_le pos) hpos_le, hpInt_B']
          have hL_sub_B' : L_tot ⊆ B'f := by rw [← hLR_union]; exact Finset.subset_union_left
          have hR_sub_B' : R ⊆ B'f := by rw [← hLR_union]; exact Finset.subset_union_right
          let S : Set V := (L_tot : Set V)ᶜ
          let G' : SimpleGraph S := G.induce S
          have hvS : v ∈ S := fun h ↦ ((hB'f v).mp (hL_sub_B' h)).2 rfl
          have hR_sub_S : ∀ w ∈ R, w ∈ S := fun w hwR hwL ↦
            Finset.disjoint_left.mp hLR_disj hwL hwR
          have hRv_eq : insert v R = pInt pos m := by
            have hstep' := hpInt_step pos (m - 1) (by omega) hpos_le
            have hm1 : m - 1 + 1 = m := by omega
            rw [hm1, heB_last] at hstep'
            exact hstep'.symm
          have hRv_bundle : IsBundle G (insert v R) := hRv_eq ▸ hpInt_bundle pos m
          have hG'_conn : G'.Connected := by
            have hb_out : IsBundle G (Finset.univ \ B'f) :=
              isBundle_sdiff_of_sep hB'f hsep (isBundle_univ_of_connected hconn) (Finset.mem_univ v)
            have hb_S : IsBundle G (Finset.univ \ L_tot) := by
              have hEq : Finset.univ \ L_tot = (Finset.univ \ B'f) ∪ insert v R := by
                ext w
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
                  Finset.mem_insert]
                constructor
                · intro hwL
                  by_cases hwB' : w ∈ B'f
                  · rw [← hLR_union, Finset.mem_union] at hwB'
                    exact Or.inr (Or.inr (hwB'.resolve_left hwL))
                  · exact Or.inl hwB'
                · rintro (hwB' | rfl | hwR)
                  · exact fun h ↦ hwB' (hL_sub_B' h)
                  · exact hvS
                  · exact hR_sub_S w hwR
              rw [hEq]
              exact hb_out.union_of_inter_nonempty hRv_bundle
                ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ v, fun h ↦ ((hB'f v).mp h).2 rfl⟩,
                  Finset.mem_insert_self v R⟩⟩
            refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨v, hvS⟩⟩ }
            have ha' : a ∈ Finset.univ \ L_tot := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
            have hb' : b ∈ Finset.univ \ L_tot := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
            obtain ⟨p⟩ := ((isBundle_iff _).mp hb_S) ⟨a, ha'⟩ ⟨b, hb'⟩
            let f : G.induce ((Finset.univ \ L_tot : Finset V) : Set V) →g G' :=
              { toFun := fun z ↦ ⟨z.1, (Finset.mem_sdiff.mp (Finset.mem_coe.mp z.2)).2⟩
                map_rel' := fun h ↦ h }
            exact ⟨p.map f⟩
          have hS_lt : Nat.card S < N := by
            rw [← hcard]
            let _ : Fintype S := Fintype.ofFinite S
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            have hcardS : Fintype.card S = (Finset.univ \ L_tot).card := by
              rw [← Finset.card_univ]
              refine Finset.card_bij (fun (x : S) _ ↦ x.1) ?_ ?_ ?_
              · intro x _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro y hy; exact ⟨⟨y, (Finset.mem_sdiff.mp hy).2⟩, Finset.mem_univ _, rfl⟩
            have hsub := Finset.card_sdiff_of_subset (Finset.subset_univ L_tot)
            have hle := Finset.card_le_univ L_tot
            have hpos := Finset.card_pos.mpr hL_tot_ne
            rw [Finset.card_univ] at hsub
            rw [hcardS, hsub]
            omega
          let N' : Finset (Fin n) := Finset.univ \ done
          have hN'_card : N'.card = n - ℓ := by
            have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ done)
            rw [Finset.card_univ, Fintype.card_fin] at h1
            change (Finset.univ \ done).card = n - ℓ
            omega
          let n' := n - ℓ
          have hn' : 0 < n' := by omega
          let eN' : Fin n' ≃ N' := (Fin.castOrderIso hN'_card.symm).toEquiv.trans N'.equivFin.symm
          let u' : Fin n' → S → ℝ := fun a x ↦ u (eN' a).1 x.1
          -- Key inequality (\ref{eq3}): `mms G hn (u i) ≤ mms G' hn' (u_i|_S)` for every `i ∈ N'`.
          have hmms_le : ∀ a : Fin n', mms G hn (u (eN' a).1) ≤ mms G' hn' (u' a) := by
            intro a
            let i := (eN' a).1
            have hi_not : i ∉ done := (Finset.mem_sdiff.mp (eN' a).2).2
            have hi_L : bundleUtility (u i) L_tot < (ℓ : ℝ) * mms G hn (u i) :=
              hL_ub hℓ_pos i hi_not
            have hi_R : bundleUtility (u i) R < (1 / 2) * mms G hn (u i) := hno_ext i hi_not
            obtain ⟨P, hP⟩ := exists_mmsPartition G hn (u i) hP_ex
            have hP_ge : ∀ r : Fin n, mms G hn (u i) ≤ bundleUtility (u i) (P.bundle r) := by
              intro r
              rw [← hP]; exact minBundleUtility_le hn P.toGraphPacking (u i) r
            let H_hit : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦
              (P.bundle r ∩ L_tot).Nonempty
            let H_in : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ P.bundle r ⊆ B'f
            have hHin_le : H_in.card ≤ ℓ := by
              have hsum_ge : (H_in.card : ℝ) * mms G hn (u i) ≤ bundleUtility (u i) B'f := by
                have hbi_sub : H_in.biUnion P.bundle ⊆ B'f := by
                  intro w hw
                  obtain ⟨r, hr, hwr⟩ := Finset.mem_biUnion.mp hw
                  exact (Finset.mem_filter.mp hr).2 hwr
                calc (H_in.card : ℝ) * mms G hn (u i)
                    = ∑ _r ∈ H_in, mms G hn (u i) := by rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ r ∈ H_in, bundleUtility (u i) (P.bundle r) :=
                      Finset.sum_le_sum fun r _ ↦ hP_ge r
                  _ = bundleUtility (u i) (H_in.biUnion P.bundle) :=
                      (bundleUtility_biUnion (u i) H_in P.bundle
                        (fun x _ y _ h ↦ P.pairwiseDisjoint h)).symm
                  _ ≤ bundleUtility (u i) B'f := bundleUtility_mono (hu i) hbi_sub
              have hB'_val : bundleUtility (u i) B'f =
                  bundleUtility (u i) L_tot + bundleUtility (u i) R := by
                rw [← hLR_union, bundleUtility_union_of_disjoint (u i) hLR_disj]
              have hm0 := hmms_pos i
              have hlt_r : (H_in.card : ℝ) < (ℓ : ℝ) + 1 := by nlinarith
              have hlt_n : H_in.card < ℓ + 1 := by exact_mod_cast hlt_r
              omega
            obtain ⟨r_v, hvr_v⟩ := P.covers v
            have hhit_sub : H_hit ⊆ insert r_v H_in := by
              intro r hr
              by_cases hrin : r ∈ H_in
              · exact Finset.mem_insert_of_mem hrin
              · have hnot : ¬ P.bundle r ⊆ B'f := fun h ↦
                  hrin (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
                have hinter : (P.bundle r ∩ B'f).Nonempty :=
                  ((Finset.mem_filter.mp hr).2).mono
                    (Finset.inter_subset_inter Subset.rfl hL_sub_B')
                have hvr : v ∈ P.bundle r :=
                  mem_of_inter_of_not_subset_of_sep hB'f hsep (P.isBundle r) hinter hnot
                exact Finset.mem_insert.mpr (Or.inl (P.toGraphPacking.eq_of_mem_bundle hvr hvr_v))
            have hHhit_le : H_hit.card ≤ ℓ + 1 := by
              calc H_hit.card ≤ (insert r_v H_in).card := Finset.card_le_card hhit_sub
                _ ≤ H_in.card + 1 := Finset.card_insert_le r_v H_in
                _ ≤ ℓ + 1 := by omega
            have hdisj_of_not_hit : ∀ r ∉ H_hit, ∀ w ∈ P.bundle r, w ∈ S := by
              intro r hr w hwr hwL
              exact hr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ r, ⟨w, Finset.mem_inter.mpr ⟨hwr, hwL⟩⟩⟩)
            rw [← pmms_eq_mms_of_connected hG'_conn hn' (fun x ↦ hu i x.1)]
            by_cases hle_ℓ : H_hit.card ≤ ℓ
            · -- Subcase 2a: `≤ ℓ` bundles hit `L_tot`, so `≥ n'` bundles lie in `S`.
              let Free := Finset.univ \ H_hit
              have hFree_ge : n' ≤ Free.card := by
                have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ H_hit)
                rw [Finset.card_univ, Fintype.card_fin] at h1
                change n - ℓ ≤ (Finset.univ \ H_hit).card
                omega
              let fFree : Fin n' → Fin n := fun k ↦
                (Free.equivFin.symm (Fin.castLE hFree_ge k)).1
              have hfFree_inj : Function.Injective fFree := fun x y hxy ↦
                Fin.castLE_injective hFree_ge (Free.equivFin.symm.injective (Subtype.ext hxy))
              have hfFree_not : ∀ k : Fin n', fFree k ∉ H_hit := fun k ↦
                (Finset.mem_sdiff.mp (Free.equivFin.symm (Fin.castLE hFree_ge k)).2).2
              let Q : GraphPacking G' n' :=
                { bundle := fun k ↦ (P.bundle (fFree k)).preimage Subtype.val
                    Subtype.val_injective.injOn
                  isBundle := fun k ↦
                    isBundle_preimage_val (P.isBundle (fFree k))
                      (hdisj_of_not_hit (fFree k) (hfFree_not k))
                  pairwiseDisjoint := fun x y hxy ↦ by
                    change Disjoint _ _
                    rw [Finset.disjoint_left]
                    intro z hzx hzy
                    exact Finset.disjoint_left.mp (P.pairwiseDisjoint (hfFree_inj.ne hxy))
                      (Finset.mem_preimage.mp hzx) (Finset.mem_preimage.mp hzy) }
              have hQ_ge : ∀ k : Fin n', mms G hn (u i) ≤ bundleUtility (u' a) (Q.bundle k) := by
                intro k
                have hmemQ : ∀ x : S, x ∈ Q.bundle k ↔ x.1 ∈ P.bundle (fFree k) := fun x ↦ by
                  change x ∈ (P.bundle (fFree k)).preimage Subtype.val
                    Subtype.val_injective.injOn ↔ _
                  exact Finset.mem_preimage
                have hEq : bundleUtility (u' a) (Q.bundle k) =
                    bundleUtility (u i) (P.bundle (fFree k)) := by
                  rw [bundleUtility_eq_sum, bundleUtility_eq_sum]
                  refine Finset.sum_bij (fun (x : S) _ ↦ x.1) ?_ ?_ ?_ ?_
                  · intro x hx; exact (hmemQ x).mp hx
                  · intro x _ y _ h; exact Subtype.ext h
                  · intro w hw
                    exact ⟨⟨w, hdisj_of_not_hit (fFree k) (hfFree_not k) w hw⟩,
                      (hmemQ _).mpr hw, rfl⟩
                  · intro _ _; rfl
                rw [hEq]
                exact hP_ge (fFree k)
              exact ((le_minBundleUtility_iff hn' Q (u' a) _).mpr hQ_ge).trans
                (le_pmms_of_packing hn' (u' a) Q)
            · -- Subcase 2b: `H_hit.card = ℓ + 1`. Replace `P.bundle r_v ∩ B'f` with `R`.
              have hHhit_eq : H_hit.card = ℓ + 1 := by omega
              have hHin_eq : H_in.card = ℓ := by
                have h1 := Finset.card_le_card hhit_sub
                have h2 := Finset.card_insert_le r_v H_in
                omega
              have hrv_not_in : r_v ∉ H_in := by
                intro hmem
                have h1 : (insert r_v H_in).card = H_in.card := by
                  rw [Finset.insert_eq_of_mem hmem]
                have h2 := Finset.card_le_card hhit_sub
                omega
              have hHhit_eq_set : H_hit = insert r_v H_in := by
                refine Finset.eq_of_subset_of_card_le hhit_sub ?_
                rw [Finset.card_insert_of_notMem hrv_not_in]
                omega
              -- `B'f` is partitioned by `H_in.biUnion P.bundle` and `P.bundle r_v ∩ B'f`.
              have hB'_part : B'f = H_in.biUnion P.bundle ∪ (P.bundle r_v ∩ B'f) := by
                ext w
                simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter]
                constructor
                · intro hwB'
                  obtain ⟨r, hwr⟩ := P.covers w
                  by_cases hsub : P.bundle r ⊆ B'f
                  · exact Or.inl ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hsub⟩, hwr⟩
                  · have hvr : v ∈ P.bundle r :=
                      mem_of_inter_of_not_subset_of_sep hB'f hsep (P.isBundle r)
                        ⟨w, Finset.mem_inter.mpr ⟨hwr, hwB'⟩⟩ hsub
                    have hreq : r = r_v := P.toGraphPacking.eq_of_mem_bundle hvr hvr_v
                    exact Or.inr ⟨hreq ▸ hwr, hwB'⟩
                · rintro (⟨r, hr, hwr⟩ | ⟨_, hwB'⟩)
                  · exact (Finset.mem_filter.mp hr).2 hwr
                  · exact hwB'
              have hB'_part_disj : Disjoint (H_in.biUnion P.bundle) (P.bundle r_v ∩ B'f) := by
                rw [Finset.disjoint_left]
                intro w hw1 hw2
                obtain ⟨r, hr, hwr⟩ := Finset.mem_biUnion.mp hw1
                have hreq : r = r_v :=
                  P.toGraphPacking.eq_of_mem_bundle hwr (Finset.mem_inter.mp hw2).1
                exact hrv_not_in (hreq ▸ hr)
              have hR_gt : bundleUtility (u i) (P.bundle r_v ∩ B'f) < bundleUtility (u i) R := by
                have hB'_eq1 : bundleUtility (u i) B'f =
                    bundleUtility (u i) L_tot + bundleUtility (u i) R := by
                  rw [← hLR_union, bundleUtility_union_of_disjoint (u i) hLR_disj]
                have hB'_eq2 : bundleUtility (u i) B'f =
                    ∑ r ∈ H_in, bundleUtility (u i) (P.bundle r) +
                      bundleUtility (u i) (P.bundle r_v ∩ B'f) := by
                  conv_lhs => rw [hB'_part]
                  rw [bundleUtility_union_of_disjoint (u i) hB'_part_disj,
                    bundleUtility_biUnion (u i) H_in P.bundle
                      (fun x _ y _ h ↦ P.pairwiseDisjoint h)]
                have hHin_sum : (ℓ : ℝ) * mms G hn (u i) ≤
                    ∑ r ∈ H_in, bundleUtility (u i) (P.bundle r) := by
                  calc (ℓ : ℝ) * mms G hn (u i)
                      = ∑ _r ∈ H_in, mms G hn (u i) := by
                          rw [Finset.sum_const, hHin_eq, nsmul_eq_mul]
                    _ ≤ ∑ r ∈ H_in, bundleUtility (u i) (P.bundle r) :=
                        Finset.sum_le_sum fun r _ ↦ hP_ge r
                linarith
              -- Build `Q_v = (P.bundle r_v \ B'f) ∪ R` inside `S`.
              let Qv : Finset V := (P.bundle r_v \ B'f) ∪ R
              have hQv_sub_S : ∀ w ∈ Qv, w ∈ S := by
                intro w hw
                rcases Finset.mem_union.mp hw with hw1 | hw2
                · exact fun hL ↦ (Finset.mem_sdiff.mp hw1).2 (hL_sub_B' hL)
                · exact hR_sub_S w hw2
              have hQv_bundle : IsBundle G Qv := by
                have hEq : Qv = (P.bundle r_v \ B'f) ∪ insert v R := by
                  ext w
                  simp only [Qv, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
                  constructor
                  · rintro (h | h)
                    · exact Or.inl h
                    · exact Or.inr (Or.inr h)
                  · rintro (h | hwv | h)
                    · exact Or.inl h
                    · exact Or.inl ⟨hwv ▸ hvr_v, fun hB' ↦ ((hB'f w).mp hB').2 hwv⟩
                    · exact Or.inr h
                rw [hEq]
                have hleft := isBundle_sdiff_of_sep hB'f hsep (P.isBundle r_v) hvr_v
                exact hleft.union_of_inter_nonempty hRv_bundle ⟨v, Finset.mem_inter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hvr_v, fun hB' ↦ ((hB'f v).mp hB').2 rfl⟩,
                    Finset.mem_insert_self v R⟩⟩
              have hQv_val : mms G hn (u i) ≤ bundleUtility (u i) Qv := by
                have hdisj_Qv : Disjoint (P.bundle r_v \ B'f) R :=
                  Finset.sdiff_disjoint.mono_right hR_sub_B'
                have hsplit_Prv : bundleUtility (u i) (P.bundle r_v) =
                    bundleUtility (u i) (P.bundle r_v \ B'f) +
                      bundleUtility (u i) (P.bundle r_v ∩ B'f) := by
                  rw [← bundleUtility_union_of_disjoint (u i) (Finset.disjoint_sdiff_inter _ _),
                    Finset.sdiff_union_inter]
                rw [bundleUtility_union_of_disjoint (u i) hdisj_Qv]
                linarith [hP_ge r_v]
              -- Remaining `n' - 1` bundles in `Free = univ \ H_hit` are disjoint from all of `B'f`.
              let Free := Finset.univ \ H_hit
              have hFree_card : Free.card = n' - 1 := by
                have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ H_hit)
                rw [Finset.card_univ, Fintype.card_fin] at h1
                change (Finset.univ \ H_hit).card = n - ℓ - 1
                omega
              have hFree_disj_B' : ∀ r ∈ Free, Disjoint (P.bundle r) B'f := by
                intro r hr
                rw [Finset.disjoint_left]
                intro w hwr hwB'
                rw [hB'_part] at hwB'
                rcases Finset.mem_union.mp hwB' with hw1 | hw2
                · obtain ⟨r', hr', hwr'⟩ := Finset.mem_biUnion.mp hw1
                  have hreq : r = r' := P.toGraphPacking.eq_of_mem_bundle hwr hwr'
                  exact (Finset.mem_sdiff.mp hr).2
                    (hHhit_eq_set ▸ Finset.mem_insert_of_mem (hreq ▸ hr'))
                · have hreq : r = r_v :=
                    P.toGraphPacking.eq_of_mem_bundle hwr (Finset.mem_inter.mp hw2).1
                  have hr_hit : r ∈ H_hit := by
                    rw [hHhit_eq_set, hreq]; exact Finset.mem_insert_self r_v H_in
                  exact (Finset.mem_sdiff.mp hr).2 hr_hit
              let eFree : Fin (n' - 1) ≃ Free :=
                (Fin.castOrderIso hFree_card.symm).toEquiv.trans Free.equivFin.symm
              let Q_base : Fin n' → Finset V := fun k ↦
                if hk : k.val = 0 then Qv else P.bundle (eFree ⟨k.val - 1, by omega⟩).1
              have hQ_base_sub : ∀ k : Fin n', ∀ w ∈ Q_base k, w ∈ S := by
                intro k w hw
                dsimp only [Q_base] at hw
                by_cases hk : k.val = 0
                · rw [dite_eq_left hk] at hw; exact hQv_sub_S w hw
                · rw [dite_eq_right hk] at hw
                  exact hdisj_of_not_hit _ (Finset.mem_sdiff.mp (eFree ⟨k.val - 1, by omega⟩).2).2
                    w hw
              let Q : GraphPacking G' n' :=
                { bundle := fun k ↦ (Q_base k).preimage Subtype.val Subtype.val_injective.injOn
                  isBundle := fun k ↦ by
                    refine isBundle_preimage_val ?_ (hQ_base_sub k)
                    dsimp only [Q_base]
                    by_cases hk : k.val = 0
                    · rw [dite_eq_left hk]; exact hQv_bundle
                    · rw [dite_eq_right hk]; exact P.isBundle _
                  pairwiseDisjoint := fun x y hxy ↦ by
                    change Disjoint _ _
                    rw [Finset.disjoint_left]
                    intro z hzx hzy
                    have hx' := Finset.mem_preimage.mp hzx
                    have hy' := Finset.mem_preimage.mp hzy
                    dsimp only [Q_base] at hx' hy'
                    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
                    · exact hxy (Fin.ext (hx0.trans hy0.symm))
                    · rw [dite_eq_left hx0] at hx'
                      rw [dite_eq_right hy0] at hy'
                      let ry := eFree ⟨y.val - 1, by omega⟩
                      have hry_ne : ry.1 ≠ r_v := fun h ↦
                        (Finset.mem_sdiff.mp ry.2).2
                          (hHhit_eq_set ▸ h.symm ▸ Finset.mem_insert_self r_v H_in)
                      rcases Finset.mem_union.mp hx' with hz1 | hz2
                      · exact Finset.disjoint_left.mp (P.pairwiseDisjoint hry_ne)
                          hy' (Finset.mem_sdiff.mp hz1).1
                      · exact Finset.disjoint_left.mp (hFree_disj_B' ry.1 ry.2)
                          hy' (hR_sub_B' hz2)
                    · rw [dite_eq_right hx0] at hx'
                      rw [dite_eq_left hy0] at hy'
                      let rx := eFree ⟨x.val - 1, by omega⟩
                      have hrx_ne : rx.1 ≠ r_v := fun h ↦
                        (Finset.mem_sdiff.mp rx.2).2
                          (hHhit_eq_set ▸ h.symm ▸ Finset.mem_insert_self r_v H_in)
                      rcases Finset.mem_union.mp hy' with hz1 | hz2
                      · exact Finset.disjoint_left.mp (P.pairwiseDisjoint hrx_ne)
                          hx' (Finset.mem_sdiff.mp hz1).1
                      · exact Finset.disjoint_left.mp (hFree_disj_B' rx.1 rx.2)
                          hx' (hR_sub_B' hz2)
                    · rw [dite_eq_right hx0] at hx'
                      rw [dite_eq_right hy0] at hy'
                      have hne_idx : (⟨x.val - 1, by omega⟩ : Fin (n' - 1)) ≠
                          ⟨y.val - 1, by omega⟩ := fun h ↦ by
                        have hv' := congrArg Fin.val h; dsimp only at hv'
                        exact hxy (Fin.ext (by omega))
                      have hne_r : (eFree ⟨x.val - 1, by omega⟩).1 ≠
                          (eFree ⟨y.val - 1, by omega⟩).1 := fun h ↦
                        hne_idx (eFree.injective (Subtype.ext h))
                      exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne_r) hx' hy' }
              have hQ_ge : ∀ k : Fin n', mms G hn (u i) ≤ bundleUtility (u' a) (Q.bundle k) := by
                intro k
                have hmemQ : ∀ x : S, x ∈ Q.bundle k ↔ x.1 ∈ Q_base k := fun x ↦ by
                  change x ∈ (Q_base k).preimage Subtype.val Subtype.val_injective.injOn ↔ _
                  exact Finset.mem_preimage
                have hEq : bundleUtility (u' a) (Q.bundle k) = bundleUtility (u i) (Q_base k) := by
                  rw [bundleUtility_eq_sum, bundleUtility_eq_sum]
                  refine Finset.sum_bij (fun (x : S) _ ↦ x.1) ?_ ?_ ?_ ?_
                  · intro x hx; exact (hmemQ x).mp hx
                  · intro x _ y _ h; exact Subtype.ext h
                  · intro w hw
                    exact ⟨⟨w, hQ_base_sub k w hw⟩, (hmemQ _).mpr hw, rfl⟩
                  · intro _ _; rfl
                rw [hEq]
                dsimp only [Q_base]
                by_cases hk : k.val = 0
                · rw [dite_eq_left hk]; exact hQv_val
                · rw [dite_eq_right hk]; exact hP_ge _
              exact ((le_minBundleUtility_iff hn' Q (u' a) _).mpr hQ_ge).trans
                (le_pmms_of_packing hn' (u' a) Q)
          -- Apply the IH on `G'` for the `(1 / 2)`-mms-bounded remaining agents `N'`.
          have hu'_nonneg : ∀ a x, 0 ≤ u' a x := fun a x ↦ hu (eN' a).1 x.1
          have hu'_bd : ∀ a : Fin n', IsMMSBounded G' hn' (u' a) (1 / 2) := fun a ↦
            isMMSBounded_iff.mpr fun x ↦ by
              calc u' a x = u (eN' a).1 x.1 := rfl
                _ < (1 / 2) * mms G hn (u (eN' a).1) := (isMMSBounded_iff.mp (hb (eN' a).1)) x.1
                _ ≤ (1 / 2) * mms G' hn' (u' a) := by linarith [hmms_le a]
          obtain ⟨A', hA'⟩ :=
            ih (Nat.card S) hS_lt rfl hG'_conn (hBC.induce S) hn' hu'_nonneg hu'_bd
          -- Combine `L` (on `done`, inside `L_tot`) with `A'` (on `N'`, inside `S = L_totᶜ`).
          let combB : Fin n → Finset V := fun i ↦
            if hi : i ∈ done then L i
            else (A'.bundle (eN'.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)).image
              Subtype.val
          let pack : GraphPacking G n :=
            { bundle := combB
              isBundle := fun i ↦ by
                dsimp only [combB]
                by_cases hi : i ∈ done
                · rw [dite_eq_left hi]; exact (hL_ok i hi).2.1
                · rw [dite_eq_right hi]; exact isBundle_image_val (A'.isBundle _)
              pairwiseDisjoint := fun a b hab ↦ by
                dsimp only [combB]
                by_cases ha : a ∈ done <;> by_cases hb : b ∈ done
                · rw [dite_eq_left ha, dite_eq_left hb]; exact hL_disj a ha b hb hab
                · rw [dite_eq_left ha, dite_eq_right hb, Finset.disjoint_left]
                  intro w hwa hwb
                  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hwb
                  exact x.2 ((hL_ok a ha).1 hwa)
                · rw [dite_eq_right ha, dite_eq_left hb, Finset.disjoint_left]
                  intro w hwa hwb
                  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hwa
                  exact x.2 ((hL_ok b hb).1 hwb)
                · rw [dite_eq_right ha, dite_eq_right hb]
                  have hne_a : eN'.symm ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩ ≠
                      eN'.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩ := fun h ↦
                    hab (congrArg Subtype.val (eN'.symm.injective h))
                  rw [Finset.disjoint_left]
                  intro w hw1 hw2
                  obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hw1
                  obtain ⟨x2, hx2, hEq⟩ := Finset.mem_image.mp hw2
                  exact Finset.disjoint_left.mp (A'.pairwiseDisjoint hne_a) hx1
                    (Subtype.ext hEq.symm ▸ hx2) }
          rw [exists_approxMMSAllocation_iff_approxPMMSAllocation hconn hn hu (1 / 2)]
          refine ⟨pack, isApproxPMMSAllocation_iff.mpr fun i ↦ ?_⟩
          rw [pmms_eq_mms_of_connected hconn hn (hu i)]
          change (1 / 2) * mms G hn (u i) ≤ bundleUtility (u i) (combB i)
          dsimp only [combB]
          by_cases hi : i ∈ done
          · rw [dite_eq_left hi]; exact (hL_ok i hi).2.2
          · rw [dite_eq_right hi]
            let a := eN'.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
            have ha_eq : (eN' a).1 = i := congrArg Subtype.val (eN'.apply_symm_apply _)
            have hval_eq : bundleUtility (u i) ((A'.bundle a).image Subtype.val) =
                bundleUtility (u' a) (A'.bundle a) := by
              rw [bundleUtility_eq_sum, bundleUtility_eq_sum,
                Finset.sum_image (fun x _ y _ h ↦ Subtype.ext h)]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              change u i x.1 = u (eN' a).1 x.1
              rw [ha_eq]
            rw [hval_eq]
            have h1 := hmms_le a
            rw [ha_eq] at h1
            have h2 := isApproxMMSAllocation_iff.mp hA' a
            linarith
    · -- Base case: `G` has no cut-vertex (`∀ v, ¬ G.IsCutVertex v`), so `Set.univ` is a block.
      push Not at hcut
      let eUniv : G ≃g G.induce (Set.univ : Set V) :=
        { toFun := fun x ↦ ⟨x, Set.mem_univ x⟩
          invFun := fun x ↦ x.1
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hUniv_block : G.IsBlock (Set.univ : Set V) := by
        rw [SimpleGraph.isBlock_iff]
        refine ⟨hconn.map eUniv.toHom eUniv.surjective, fun x hx ↦ ?_,
          fun C _ _ hC ↦ Set.Subset.antisymm hC (Set.subset_univ C)⟩
        exact hcut x.1 ((eUniv.isCutVertex_iff (v := x.1)).mp hx)
      have hG_struct : G.IsClique Set.univ ∨
          ∃ c : ℕ, 3 ≤ c ∧ Nonempty (G ≃g SimpleGraph.cycleGraph c) := by
        rcases (isBlockCactus_iff.mp hBC) Set.univ hUniv_block with hcl | ⟨c, hc3, ⟨iso⟩⟩
        · exact Or.inl hcl
        · exact Or.inr ⟨c, hc3, ⟨eUniv.trans iso⟩⟩
      obtain ⟨m, _, e, _, he_path⟩ := exists_hamiltonianPath_ending_at hG_struct v₀
      exact exists_half_mmsAllocation_of_hamiltonianPath hconn e he_path hn hu hb

/-- **Theorem 2** (`\label{thm:block-cacti}` & `\label{thm:blockcactusintro}`): for every connected
block-cactus graph and any nonempty set of agents with nonnegative additive utilities, there exists
a `(1 / 2)`-mms-allocation. -/
theorem exists_half_mmsAllocation_of_isBlockCactus {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hBC : IsBlockCactus G)
    {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v) :
    ∃ A : GraphPartition G n, IsApproxMMSAllocation G hn u (1 / 2) A :=
  exists_approxMMSAllocation_of_bounded hconn (by norm_num : (0 : ℝ) < 1 / 2)
    (fun S hS {_m} hm _v hv hb ↦
      exists_half_mmsAllocation_of_isBlockCactus_bounded_aux (Nat.card S) rfl hS (hBC.induce S)
        hm hv hb)
    hn hu

end MainInduction

end Papers.arxiv_2508_06343
