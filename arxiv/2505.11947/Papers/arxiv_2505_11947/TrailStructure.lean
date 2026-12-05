module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.TrailTypes

/-!
# Internal Vertex Distinctness and Crown-vs-Fence Inequality

Pairwise distinctness of internal vertices on fences and vertices on crowns, and the global
crown-versus-fence bound (`arXiv:2505.11947v1`).

## Main declarations

- `IsRootedBinaryPhylogeneticNetwork.distinct_internal_verts_of_mFence`,
  `IsRootedBinaryPhylogeneticNetwork.distinct_internal_verts_of_nwFence`,
  `IsRootedBinaryPhylogeneticNetwork.distinct_verts_of_crown`,
  `IsRootedBinaryPhylogeneticNetwork.card_crowns_le_card_fences`

## Source correspondence

- `takatora-counting.tex`: Appendix A.1–A.2 internal vertex
  distinctness (`mFence`, `nFence`, `wFence`, `crown`) and crown-vs-fence terminal matching.
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation SimpleGraph

section TrailStructure
variable {V : Type*} [Fintype V] {N : Digraph V}
namespace IsRootedBinaryPhylogeneticNetwork

/-- Internal-vertex pairwise distinctness `v₁, ..., v_{m-1}` on any `M`-fence representation. -/
theorem distinct_internal_verts_of_mFence (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} {e : Fin Z.edgeCount ≃ Z.edgeSet} {v : Fin (Z.edgeCount + 1) → V}
    (he0 : ∀ k, (hk : 2 * k < Z.edgeCount) →
      (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k, by omega⟩))
    (he1 : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
      (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k + 2, by omega⟩))
    {i j : ℕ} (hi0 : 1 ≤ i) (hi : i < Z.edgeCount) (hj0 : 1 ≤ j) (hj : j < Z.edgeCount)
    (hij : v ⟨i, by omega⟩ = v ⟨j, by omega⟩) : i = j := by
  let ea : Fin Z.edgeCount → N.arcSet := fun r ↦ ⟨(e r).1, Z.edgeSet_subset_arcSet (e r).2⟩
  have hinj : ∀ r₁ r₂ : Fin Z.edgeCount, ea r₁ = ea r₂ → r₁.1 = r₂.1 := fun _ _ h ↦
    congrArg Fin.val (e.injective (Subtype.ext (congrArg (fun x : N.arcSet ↦ x.1) h)))
  have hodd_out :
      ∀ k, (hk : 2 * k + 1 < Z.edgeCount) → N.outDegree (v ⟨2 * k + 1, by omega⟩) = 2 :=
    fun k hk ↦ by
      have ha : (ea ⟨2 * k, by omega⟩).1.1 = v ⟨2 * k + 1, by omega⟩ := by
        dsimp [ea]; rw [he0 k (by omega)]
      rw [← ha]; exact (hN.exists_tailMate_iff _).mp ⟨ea ⟨2 * k + 1, hk⟩,
        fun h ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
        by dsimp [ea]; rw [he1 k hk, he0 k (by omega)]⟩
  have hev_in : ∀ k, 1 ≤ k → (hk : 2 * k < Z.edgeCount) → N.inDegree (v ⟨2 * k, by omega⟩) = 2 :=
    fun k hk1 hk ↦ by
      have ha : (ea ⟨2 * k, hk⟩).1.2 = v ⟨2 * k, by omega⟩ := by dsimp [ea]; rw [he0 k hk]
      rw [← ha]; exact (hN.exists_headMate_iff _).mp ⟨ea ⟨2 * (k - 1) + 1, by omega⟩,
        fun h ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
        by dsimp [ea]; rw [he1 (k - 1) (by omega), he0 k hk]; dsimp
           exact congrArg v (Fin.ext (by dsimp; omega))⟩
  rcases Nat.even_or_odd i with ⟨ki, rfl⟩ | ⟨ki, rfl⟩ <;>
    rcases Nat.even_or_odd j with ⟨kj, rfl⟩ | ⟨kj, rfl⟩
  · by_contra hne
    have ha : (ea ⟨2 * ki, by omega⟩).1.2 = v ⟨ki + ki, by omega⟩ := by
      dsimp [ea]; rw [he0 ki (by omega)]; dsimp; exact congrArg v (Fin.ext (by dsimp; omega))
    have heq := hN.subsingleton_headMate (ea ⟨2 * ki, by omega⟩)
      ⟨fun h : ea ⟨2 * kj, by omega⟩ = _ ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
       by rw [ha, hij]; dsimp [ea]; rw [he0 kj (by omega)]; dsimp
          exact congrArg v (Fin.ext (by dsimp; omega))⟩
      ⟨fun h : ea ⟨2 * (ki - 1) + 1, by omega⟩ = _ ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
       by rw [ha]; dsimp [ea]; rw [he1 (ki - 1) (by omega)]; dsimp
          exact congrArg v (Fin.ext (by dsimp; omega))⟩
    have hv := hinj _ _ heq; dsimp at hv; omega
  · have hout1 := (isReticulation_iff.mp (hN.isReticulation_iff_inDegree_eq_two.mpr
      (hev_in ki (by omega) (by omega)))).2
    have hout2 := hodd_out kj hj
    have hv_eq : v ⟨2 * ki, by omega⟩ = v ⟨ki + ki, by omega⟩ :=
      congrArg v (Fin.ext (by dsimp; omega))
    rw [hv_eq, hij] at hout1; omega
  · have hout1 := (isReticulation_iff.mp (hN.isReticulation_iff_inDegree_eq_two.mpr
      (hev_in kj (by omega) (by omega)))).2
    have hout2 := hodd_out ki hi
    have hv_eq : v ⟨2 * kj, by omega⟩ = v ⟨kj + kj, by omega⟩ :=
      congrArg v (Fin.ext (by dsimp; omega))
    rw [hv_eq, ← hij] at hout1; omega
  · by_contra hne
    have ha : (ea ⟨2 * ki, by omega⟩).1.1 = v ⟨2 * ki + 1, by omega⟩ := by
      dsimp [ea]; rw [he0 ki (by omega)]
    have heq := hN.subsingleton_tailMate (ea ⟨2 * ki, by omega⟩)
      ⟨fun h : ea ⟨2 * kj, by omega⟩ = _ ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
       by rw [ha, hij]; dsimp [ea]; rw [he0 kj (by omega)]⟩
      ⟨fun h : ea ⟨2 * ki + 1, hi⟩ = _ ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
       by rw [ha]; dsimp [ea]; rw [he1 ki hi]⟩
    have hv := hinj _ _ heq; dsimp at hv; omega

/-- Internal-vertex pairwise distinctness `v₁, ..., v_{m-1}` on any `N`- or `W`-fence. -/
theorem distinct_internal_verts_of_nwFence (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} {e : Fin Z.edgeCount ≃ Z.edgeSet} {v : Fin (Z.edgeCount + 1) → V}
    (he0 : ∀ k, (hk : 2 * k < Z.edgeCount) →
      (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k, by omega⟩, v ⟨2 * k + 1, by omega⟩))
    (he1 : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
      (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 2, by omega⟩, v ⟨2 * k + 1, by omega⟩))
    {i j : ℕ} (hi0 : 1 ≤ i) (hi : i < Z.edgeCount) (hj0 : 1 ≤ j) (hj : j < Z.edgeCount)
    (hij : v ⟨i, by omega⟩ = v ⟨j, by omega⟩) : i = j := by
  let ea : Fin Z.edgeCount → N.arcSet := fun r ↦ ⟨(e r).1, Z.edgeSet_subset_arcSet (e r).2⟩
  have hinj : ∀ r₁ r₂ : Fin Z.edgeCount, ea r₁ = ea r₂ → r₁.1 = r₂.1 := fun _ _ h ↦
    congrArg Fin.val (e.injective (Subtype.ext (congrArg (fun x : N.arcSet ↦ x.1) h)))
  have hodd_in : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) → N.inDegree (v ⟨2 * k + 1, by omega⟩) = 2 :=
    fun k hk ↦ by
      have ha : (ea ⟨2 * k, by omega⟩).1.2 = v ⟨2 * k + 1, by omega⟩ := by
        dsimp [ea]; rw [he0 k (by omega)]
      rw [← ha]; exact (hN.exists_headMate_iff _).mp ⟨ea ⟨2 * k + 1, hk⟩,
        fun h ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
        by dsimp [ea]; rw [he1 k hk, he0 k (by omega)]⟩
  have hev_out :
      ∀ k, 1 ≤ k → (hk : 2 * k < Z.edgeCount) → N.outDegree (v ⟨2 * k, by omega⟩) = 2 :=
    fun k hk1 hk ↦ by
      have ha : (ea ⟨2 * k, hk⟩).1.1 = v ⟨2 * k, by omega⟩ := by dsimp [ea]; rw [he0 k hk]
      rw [← ha]; exact (hN.exists_tailMate_iff _).mp ⟨ea ⟨2 * (k - 1) + 1, by omega⟩,
        fun h ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
        by dsimp [ea]; rw [he1 (k - 1) (by omega), he0 k hk]; dsimp
           exact congrArg v (Fin.ext (by dsimp; omega))⟩
  rcases Nat.even_or_odd i with ⟨ki, rfl⟩ | ⟨ki, rfl⟩ <;>
    rcases Nat.even_or_odd j with ⟨kj, rfl⟩ | ⟨kj, rfl⟩
  · by_contra hne
    have ha : (ea ⟨2 * ki, by omega⟩).1.1 = v ⟨ki + ki, by omega⟩ := by
      dsimp [ea]; rw [he0 ki (by omega)]; dsimp; exact congrArg v (Fin.ext (by dsimp; omega))
    have heq := hN.subsingleton_tailMate (ea ⟨2 * ki, by omega⟩)
      ⟨fun h : ea ⟨2 * kj, by omega⟩ = _ ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
       by rw [ha, hij]; dsimp [ea]; rw [he0 kj (by omega)]; dsimp
          exact congrArg v (Fin.ext (by dsimp; omega))⟩
      ⟨fun h : ea ⟨2 * (ki - 1) + 1, by omega⟩ = _ ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
       by rw [ha]; dsimp [ea]; rw [he1 (ki - 1) (by omega)]; dsimp
          exact congrArg v (Fin.ext (by dsimp; omega))⟩
    have hv := hinj _ _ heq; dsimp at hv; omega
  · have hout2 := hev_out ki (by omega) (by omega)
    have hout1 := (isReticulation_iff.mp (hN.isReticulation_iff_inDegree_eq_two.mpr
      (hodd_in kj hj))).2
    have hv_eq : v ⟨2 * ki, by omega⟩ = v ⟨ki + ki, by omega⟩ :=
      congrArg v (Fin.ext (by dsimp; omega))
    rw [hv_eq, hij] at hout2; omega
  · have hout2 := hev_out kj (by omega) (by omega)
    have hout1 := (isReticulation_iff.mp (hN.isReticulation_iff_inDegree_eq_two.mpr
      (hodd_in ki hi))).2
    have hv_eq : v ⟨2 * kj, by omega⟩ = v ⟨kj + kj, by omega⟩ :=
      congrArg v (Fin.ext (by dsimp; omega))
    rw [hv_eq, ← hij] at hout2; omega
  · by_contra hne
    have ha : (ea ⟨2 * ki, by omega⟩).1.2 = v ⟨2 * ki + 1, by omega⟩ := by
      dsimp [ea]; rw [he0 ki (by omega)]
    have heq := hN.subsingleton_headMate (ea ⟨2 * ki, by omega⟩)
      ⟨fun h : ea ⟨2 * kj, by omega⟩ = _ ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
       by rw [ha, hij]; dsimp [ea]; rw [he0 kj (by omega)]⟩
      ⟨fun h : ea ⟨2 * ki + 1, hi⟩ = _ ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
       by rw [ha]; dsimp [ea]; rw [he1 ki hi]⟩
    have hv := hinj _ _ heq; dsimp at hv; omega

/-- All `m` cycle vertices `v₀, ..., v_{m-1}` of a crown are pairwise distinct. -/
theorem distinct_verts_of_crown (hN : IsRootedBinaryPhylogeneticNetwork N) {Z : Subdigraph N}
    (hev : Even Z.edgeCount) (hm4 : 4 ≤ Z.edgeCount) {e : Fin Z.edgeCount ≃ Z.edgeSet}
    {v : Fin (Z.edgeCount + 1) → V}
    (hclose : v ⟨Z.edgeCount, Nat.lt_succ_self _⟩ = v ⟨0, Nat.zero_lt_succ _⟩)
    (he0 : ∀ k, (hk : 2 * k < Z.edgeCount) →
      (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k, by omega⟩))
    (he1 : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
      (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k + 2, by omega⟩))
    {i j : ℕ} (hi : i < Z.edgeCount) (hj : j < Z.edgeCount)
    (hij : v ⟨i, by omega⟩ = v ⟨j, by omega⟩) : i = j := by
  have hne0 : ∀ t : ℕ, 1 ≤ t → (ht : t < Z.edgeCount) → v ⟨t, by omega⟩ ≠ v ⟨0, by omega⟩ := by
    intro t ht1 ht heqt; obtain ⟨r, hr⟩ := hev
    let ea : Fin Z.edgeCount → N.arcSet := fun s ↦ ⟨(e s).1, Z.edgeSet_subset_arcSet (e s).2⟩
    have hinj : ∀ s₁ s₂ : Fin Z.edgeCount, ea s₁ = ea s₂ → s₁.1 = s₂.1 := fun _ _ h ↦
      congrArg Fin.val (e.injective (Subtype.ext (congrArg (fun x : N.arcSet ↦ x.1) h)))
    let a₀ := ea ⟨0, by omega⟩; let aL := ea ⟨2 * (r - 1) + 1, by omega⟩
    have ha₀ : a₀.1.2 = v ⟨0, by omega⟩ := by dsimp [a₀, ea]; rw [he0 0 (by omega)]; dsimp
    have haL : aL.1.2 = a₀.1.2 := by
      rw [ha₀]; dsimp [aL, ea]; rw [he1 (r - 1) (by omega)]; dsimp
      exact (congrArg v (Fin.ext (by dsimp; omega) :
        (⟨2 * (r - 1) + 2, _⟩ : Fin (Z.edgeCount + 1)) = ⟨Z.edgeCount, _⟩)).trans hclose
    have haL_ne : aL ≠ a₀ := fun h ↦ by have hv := hinj _ _ h; dsimp at hv; omega
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have heq := hN.subsingleton_headMate a₀ ⟨haL_ne, haL⟩
        ⟨fun h : ea ⟨2 * k, by omega⟩ = _ ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
         by rw [ha₀, ← heqt]; dsimp [ea]; rw [he0 k (by omega)]; dsimp
            exact congrArg v (Fin.ext (by dsimp; omega))⟩
      have hv := hinj _ _ heq; dsimp at hv; omega
    · have hin2 : N.inDegree (v ⟨0, by omega⟩) = 2 := by
        rw [← ha₀]; exact (hN.exists_headMate_iff a₀).mp ⟨aL, haL_ne, haL⟩
      have hout1 := (isReticulation_iff.mp (hN.isReticulation_iff_inDegree_eq_two.mpr hin2)).2
      have hout2 : N.outDegree (v ⟨2 * k + 1, by omega⟩) = 2 := by
        have hb₀ : (ea ⟨2 * k, by omega⟩).1.1 = v ⟨2 * k + 1, by omega⟩ := by
          dsimp [ea]; rw [he0 k (by omega)]
        rw [← hb₀]; exact (hN.exists_tailMate_iff _).mp ⟨ea ⟨2 * k + 1, ht⟩,
          fun h ↦ by have hv := hinj _ _ h; dsimp at hv; omega,
          by dsimp [ea]; rw [he1 k ht, he0 k (by omega)]⟩
      rw [heqt] at hout2; omega
  by_cases hi0 : i = 0
  · by_cases hj0 : j = 0; · omega
    · exact absurd (hij.symm.trans (congrArg v (Fin.ext (by dsimp; omega))))
        (hne0 j (by omega) hj)
  · by_cases hj0 : j = 0
    · exact absurd (hij.trans (congrArg v (Fin.ext (by dsimp; omega)))) (hne0 i (by omega) hi)
    · exact hN.distinct_internal_verts_of_mFence he0 he1 (by omega) hi (by omega) hj hij

/-- The number of crowns in `zigZagDecomp N` does not exceed the number of fences. -/
theorem card_crowns_le_card_fences (hN : IsRootedBinaryPhylogeneticNetwork N)
    [dK : DecidablePred (IsCrown N)] [dF : DecidablePred (IsFence N)] :
    ((zigZagDecomp N).filter (IsCrown N)).card ≤ ((zigZagDecomp N).filter (IsFence N)).card := by
  let P : V × V → Prop := fun d ↦ N.outDegree d.1 = 1 ∨ N.inDegree d.2 = 1
  let dP : DecidablePred P := Classical.decPred P
  let Term := @Finset.filter (V × V) P dP (arcFinset N)
  let K := @Finset.filter (Subdigraph N) (IsCrown N) dK (zigZagDecomp N)
  let F := @Finset.filter (Subdigraph N) (IsFence N) dF (zigZagDecomp N)
  let fC : Subdigraph N → Finset (V × V) := fun C ↦
    @Finset.filter (V × V) (fun d ↦ ∃ x, (x, d.1) ∈ C.edgeSet ∧
      ∀ y, N.Adj y d.1 → (y, d.1) ∈ C.edgeSet) (Classical.decPred _) Term
  have hK_two : ∀ C ∈ K, 2 ≤ (fC C).card := fun C hC ↦ by
    obtain ⟨-, ⟨r, hr⟩, hm4, e, v, hcl, he0, he1⟩ := (@Finset.mem_filter _ _ dK _ _).mp hC |>.2
    have hret : ∀ k : ℕ, (hk : 2 * k < C.edgeCount) →
        (∃ x, (x, v ⟨2 * k, by omega⟩) ∈ C.edgeSet ∧
          ∀ y, N.Adj y (v ⟨2 * k, by omega⟩) → (y, v ⟨2 * k, by omega⟩) ∈ C.edgeSet) ∧
        N.outDegree (v ⟨2 * k, by omega⟩) = 1 := fun k hk ↦ by
      let a₀ : N.arcSet := ⟨(e ⟨2 * k, hk⟩).1, C.edgeSet_subset_arcSet (e _).2⟩
      let idx1 : Fin C.edgeCount :=
        ⟨if k = 0 then C.edgeCount - 1 else 2 * k - 1, by split_ifs <;> omega⟩
      let a₁ : N.arcSet := ⟨(e idx1).1, C.edgeSet_subset_arcSet (e _).2⟩
      have ha₀ : a₀.1.2 = v ⟨2 * k, by omega⟩ := by dsimp [a₀]; rw [he0 k hk]
      have ha₁ : a₁.1.2 = a₀.1.2 := by
        rw [ha₀]; dsimp [a₁, idx1]; split_ifs with hk0
        · have hl := he1 (r - 1) (by omega)
          rw [show (⟨2 * (r - 1) + 1, _⟩ : Fin C.edgeCount) = ⟨C.edgeCount - 1, by omega⟩ from
            Fin.ext (by dsimp; omega)] at hl
          rw [hl]; dsimp
          exact (congrArg v (Fin.ext (by dsimp; omega) :
            (⟨2 * (r - 1) + 2, _⟩ : Fin (C.edgeCount + 1)) = ⟨C.edgeCount, _⟩)).trans
            (hcl.trans (congrArg v (Fin.ext (by dsimp; omega))))
        · have hp := he1 (k - 1) (by omega)
          rw [show (⟨2 * (k - 1) + 1, _⟩ : Fin C.edgeCount) = ⟨2 * k - 1, by omega⟩ from
            Fin.ext (by dsimp; omega)] at hp
          rw [hp]; dsimp; exact congrArg v (Fin.ext (by dsimp; omega))
      have hne : a₁ ≠ a₀ := fun h ↦ by
        have hv := congrArg Fin.val
          (e.injective (Subtype.ext (congrArg (fun x : N.arcSet ↦ x.1) h)))
        dsimp [idx1] at hv; split_ifs at hv <;> omega
      have hin2 : N.inDegree (v ⟨2 * k, by omega⟩) = 2 := by
        rw [← ha₀]; exact (hN.exists_headMate_iff a₀).mp ⟨a₁, hne, ha₁⟩
      refine ⟨⟨a₀.1.1, by have h := (e ⟨2 * k, hk⟩).2; dsimp [a₀]; rw [he0 k hk] at h ⊢; exact h,
        fun y hy ↦ ?_⟩,
        (isReticulation_iff.mp (hN.isReticulation_iff_inDegree_eq_two.mpr hin2)).2⟩
      by_cases hy0 : (⟨(y, v ⟨2 * k, by omega⟩), hy⟩ : N.arcSet) = a₀
      · have hval : (y, v ⟨2 * k, by omega⟩) = (e ⟨2 * k, hk⟩).1 :=
          congrArg (fun z : N.arcSet ↦ z.1) hy0
        exact hval.symm ▸ (e ⟨2 * k, hk⟩).2
      · have hy1 := hN.subsingleton_headMate a₀ ⟨hy0, ha₀.symm⟩ ⟨hne, ha₁⟩
        have hval : (y, v ⟨2 * k, by omega⟩) = (e idx1).1 :=
          congrArg (fun z : N.arcSet ↦ z.1) hy1
        exact hval.symm ▸ (e idx1).2
    obtain ⟨h0_in, h0_out⟩ := hret 0 (by omega); obtain ⟨h1_in, h1_out⟩ := hret 1 (by omega)
    obtain ⟨w₀, hw₀⟩ := outDegree_pos_iff.mp (h0_out ▸ Nat.one_pos)
    obtain ⟨w₁, hw₁⟩ := outDegree_pos_iff.mp (h1_out ▸ Nat.one_pos)
    have hd_ne : (v ⟨0, by omega⟩, w₀) ≠ (v ⟨2, by omega⟩, w₁) := fun h ↦ by
      have := hN.distinct_verts_of_crown ⟨r, hr⟩ hm4 hcl he0 he1 (by omega) (by omega)
        (congrArg Prod.fst h)
      omega
    classical
    rw [← Finset.card_pair hd_ne]; refine Finset.card_le_card fun d hd ↦ ?_
    rcases Finset.mem_insert.mp hd with rfl | hd1
    · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨(@Finset.mem_filter _ _ dP _ _).mpr ⟨mem_arcFinset_iff.mpr hw₀, .inl h0_out⟩, h0_in⟩
    · rw [Finset.mem_singleton.mp hd1]
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨(@Finset.mem_filter _ _ dP _ _).mpr ⟨mem_arcFinset_iff.mpr hw₁, .inl h1_out⟩, h1_in⟩
  have hdisj_K : (K : Set (Subdigraph N)).PairwiseDisjoint fC :=
    fun C₁ h₁ C₂ h₂ hne ↦ Finset.disjoint_left.mpr fun d hd₁ hd₂ ↦ by
      obtain ⟨x, hx₁, -⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hd₁ |>.2
      obtain ⟨-, -, hall₂⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hd₂ |>.2
      exact Set.disjoint_left.mp (hN.isDecomposition_zigZagDecomp.pairwiseDisjoint_edgeSet
        ((@Finset.mem_filter _ _ dK _ _).mp h₁).1
        ((@Finset.mem_filter _ _ dK _ _).mp h₂).1 hne) hx₁
        (hall₂ x (C₁.edgeSet_subset_arcSet hx₁))
  have hK_le : 2 * K.card ≤ Term.card := by
    classical
    calc 2 * K.card = ∑ _C ∈ K, 2 := by simp [mul_comm]
      _ ≤ ∑ C ∈ K, (fC C).card := Finset.sum_le_sum hK_two
      _ = (K.biUnion fC).card := (Finset.card_biUnion hdisj_K).symm
      _ ≤ Term.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
          @Finset.filter_subset _ _ (Classical.decPred _) _)
  have hF_two : ∀ Z ∈ F, (@Finset.filter _ P dP Z.edgeFinset).card ≤ 2 := fun Z hZF ↦ by
    obtain ⟨hZ, hF⟩ := (@Finset.mem_filter _ _ dF _ _).mp hZF
    obtain ⟨c, rfl⟩ := hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mp hF.1
    have : Finite N.arcSet := Set.toFinite N.arcSet
    let _ : Fintype c.supp := Fintype.ofFinite c.supp
    let _ : ∀ x : c.supp, Fintype (c.toSimpleGraph.neighborSet x) := fun _ ↦ Fintype.ofFinite _
    have hdeg_c : ∀ x : c.supp, c.toSimpleGraph.degree x ≤ 2 := fun x ↦
      degree_connectedComponent_eq c x ▸ hN.degree_zigZagGraph_le_two x.1
    rcases connected_maxDegree_le_two_path_or_cycle (α := c.supp) c.toSimpleGraph
        c.connected_toSimpleGraph hdeg_c with ⟨-, a, hadj⟩ | ⟨hm3, -, a, hadj⟩
    · let m := Fintype.card c.supp; have hm_def : Fintype.card c.supp = m := rfl
      have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr c.connected_toSimpleGraph.nonempty
      have hedge : (edgeInduce N (Subtype.val '' c.supp)).edgeSet = Subtype.val '' c.supp :=
        edgeSet_edgeInduce_of_subset (supp_val_sub c)
      classical
      let f : Fin 2 → V × V :=
        fun t ↦ if t.1 = 0 then (a ⟨0, hm1⟩).1.1 else (a ⟨m - 1, by omega⟩).1.1
      refine (Finset.card_le_card
        (s := @Finset.filter _ P dP (edgeInduce N (Subtype.val '' c.supp)).edgeFinset)
        (t := Finset.univ.image f) fun d hd ↦ ?_).trans (Finset.card_image_le.trans (by simp))
      obtain ⟨hdZ, hdP⟩ := (@Finset.mem_filter _ _ dP _ _).mp hd
      have hd_mem : d ∈ Subtype.val '' c.supp :=
        hedge ▸ Subdigraph.mem_edgeSet_iff.mpr (Subdigraph.mem_edgeFinset_iff.mp hdZ)
      obtain ⟨y, hy, rfl⟩ := hd_mem; obtain ⟨i, hi⟩ := a.surjective ⟨y, hy⟩
      have hdeg1 : c.toSimpleGraph.degree (a i) ≤ 1 := by
        rw [degree_connectedComponent_eq, show (a i).1 = y from congrArg Subtype.val hi]
        exact (hN.degree_zigZagGraph_le_one_iff y).mpr hdP
      by_cases hi0 : i.1 = 0
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by
          dsimp [f]; rw [show (⟨0, hm1⟩ : Fin m) = i from Fin.ext hi0.symm, hi]⟩
      · by_cases hil : i.1 = m - 1
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by
            dsimp [f]; rw [show (⟨m - 1, _⟩ : Fin m) = i from Fin.ext hil.symm, hi]⟩
        · have h2 : 2 ≤ c.toSimpleGraph.degree (a i) := by
            rw [← c.toSimpleGraph.ncard_neighborSet]
            have hi_lt : i.1 < m := i.2
            have hne : a ⟨i.1 - 1, by omega⟩ ≠ a ⟨i.1 + 1, by omega⟩ := fun h ↦ by
              have hv := congrArg Fin.val (a.injective h); dsimp at hv; omega
            rw [← Set.ncard_pair hne]; refine Set.ncard_le_ncard (by
              rintro _ (rfl | rfl)
              · exact (c.toSimpleGraph.mem_neighborSet _ _).mpr
                  ((hadj i ⟨i.1 - 1, by omega⟩).mpr (.inr (by dsimp; omega)))
              · exact (c.toSimpleGraph.mem_neighborSet _ _).mpr
                  ((hadj i ⟨i.1 + 1, by omega⟩).mpr (.inl rfl))) (Set.toFinite _)
          omega
    · exact (hF.2 (hN.isCrown_of_cycle hm3 a hadj)).elim
  have hTerm_le : Term.card ≤ 2 * F.card := by
    classical
    have hTerm_sub : Term ⊆ F.biUnion fun Z ↦ @Finset.filter _ P dP Z.edgeFinset := fun d hd ↦ by
      obtain ⟨hd_arc, hdP⟩ := (@Finset.mem_filter _ _ dP _ _).mp hd
      obtain ⟨Z, ⟨hZ, hdZ⟩, -⟩ := hN.isDecomposition_zigZagDecomp.existsUnique_mem_edgeSet
        (mem_arcFinset_iff.mp hd_arc)
      refine Finset.mem_biUnion.mpr ⟨Z, (@Finset.mem_filter _ _ dF _ _).mpr ⟨hZ,
        ⟨mem_zigZagDecomp_iff.mp hZ, fun hC ↦ ?_⟩⟩, (@Finset.mem_filter _ _ dP _ _).mpr
          ⟨Z.mem_edgeFinset_iff.mpr (Z.mem_edgeSet_iff.mp hdZ), hdP⟩⟩
      have h2 := (hN.degree_eq_two_of_isCrown hC (a := ⟨d, mem_arcFinset_iff.mp hd_arc⟩) hdZ).2.2
      have hle1 := (hN.degree_zigZagGraph_le_one_iff ⟨d, mem_arcFinset_iff.mp hd_arc⟩).mpr hdP
      omega
    calc Term.card ≤ (F.biUnion fun Z ↦ @Finset.filter _ P dP Z.edgeFinset).card :=
          Finset.card_le_card hTerm_sub
      _ ≤ ∑ Z ∈ F, (@Finset.filter _ P dP Z.edgeFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _Z ∈ F, 2 := Finset.sum_le_sum hF_two
      _ = 2 * F.card := by simp [mul_comm]
  change K.card ≤ F.card; omega

end IsRootedBinaryPhylogeneticNetwork
end TrailStructure

end Papers.arxiv_2505_11947
