module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kalinowski, Monika Pilśniak,
   Magdalena Prorok, "Distinguishing symmetric digraphs by proper arc-colourings of type I",
   arXiv:2506.13979, https://arxiv.org/abs/2506.13979, DOI:
   https://doi.org/10.1016/j.disc.2025.114816. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13979.ListFramework

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Large-Degree Upper Bound (`Δ ≥ 7`)

This module proves the rooted BFS stage-extension step and the upper bound
`χ'_{D_{1,2}}(G.toDigraph) ≤ ⌈2 √Δ⌉` for all finite connected simple graphs of maximum degree
`Δ ≥ 7` (covering `Δ ≥ 13`, `Δ ∈ {7, 8, 10, 11, 12}`, and `Δ = 9`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2506_13979.BFSState.exists_step_of_ceil_eq`
- `Papers.arxiv_2506_13979.BFSState.exists_step_of_maxDegree_ge_seven`
- `Papers.arxiv_2506_13979.distTypeIArcColorable_ceil_two_sqrt_of_maxDegree_ge_seven`
- `Papers.arxiv_2506_13979.distTypeIArcChromaticIndex_le_of_maxDegree_ge_seven`
-/

public section

open Finset Function

namespace Papers.arxiv_2506_13979

private lemma dite_pos' {P : Prop} [Decidable P] {α : Sort*} {t : P → α} {e : ¬ P → α}
    (h : P) : dite P t e = t h := by
  split
  · rfl
  · contradiction

private lemma dite_neg' {P : Prop} [Decidable P] {α : Sort*} {t : P → α} {e : ¬ P → α}
    (h : ¬ P) : dite P t e = e h := by
  split
  · contradiction
  · rfl

private lemma swap_pair_for_admissible {m k : ℕ} {P_v : Finset (Fin k × Fin k)}
    (p : Fin (m + 1) → Fin k × Fin k)
    (hp_mem : ∀ idx, p idx ∈ P_v) (hp_inj : Function.Injective p)
    (j₀ : Fin m) {L_new : Finset (Fin k)}
    (hL_mem : L_new ∈ admissibleLists k (p j₀.castSucc).1 (p j₀.castSucc).2 ∪
      admissibleLists k (p (Fin.last m)).1 (p (Fin.last m)).2) :
    ∃ p' : Fin (m + 1) → Fin k × Fin k,
      (∀ idx, p' idx ∈ P_v) ∧
      Function.Injective p' ∧
      (∀ j : Fin m, j.1 < j₀.1 → p' j.castSucc = p j.castSucc) ∧
      L_new ∈ admissibleLists k (p' j₀.castSucc).1 (p' j₀.castSucc).2 := by
  by_cases hfirst : L_new ∈ admissibleLists k (p j₀.castSucc).1 (p j₀.castSucc).2
  · exact ⟨p, hp_mem, hp_inj, fun _ _ ↦ rfl, hfirst⟩
  · have hsecond : L_new ∈ admissibleLists k (p (Fin.last m)).1 (p (Fin.last m)).2 :=
      (Finset.mem_union.mp hL_mem).resolve_left hfirst
    refine ⟨p ∘ Equiv.swap j₀.castSucc (Fin.last m), fun idx ↦ hp_mem _,
      hp_inj.comp (Equiv.swap _ _).injective, ?_, ?_⟩
    · intro j hj
      change p (Equiv.swap j₀.castSucc (Fin.last m) j.castSucc) = p j.castSucc
      rw [Equiv.swap_apply_of_ne_of_ne]
      · simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc]; omega
      · simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]; omega
    · simpa [Function.comp_apply, Equiv.swap_apply_left] using hsecond

/-- Unified BFS stage-extension theorem for any `k` with `⌈2 * √(G.maxDegree)⌉₊ = k` and
`7 ≤ G.maxDegree`. -/
theorem BFSState.exists_step_of_ceil_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {w : V}
    (st : BFSState G k w) (hG : G.Connected) (hk : ⌈2 * Real.sqrt G.maxDegree⌉₊ = k)
    (hΔ : 7 ≤ G.maxDegree) (hS : st.S ≠ Finset.univ) :
    ∃ st' : BFSState G k w, #st.S < #st'.S := by
  classical
  let slice := st.nextSlice hG hS
  have hk_ge6 : 6 ≤ k := by rw [← hk, le_ceil_two_sqrt_iff (by omega)]; omega
  let m := #slice.A
  have hm_le : m ≤ G.maxDegree - 1 := slice.card_A_le
  let uOf : Fin m ≃ slice.A :=
    ((Fintype.equivFin slice.A).trans (finCongr (Fintype.card_coe slice.A))).symm
  let u : Fin m → V := fun j ↦ (uOf j).1
  let idxOf : ∀ x ∈ slice.A, Fin m := fun x hx ↦ uOf.symm ⟨x, hx⟩
  have hu_mem : ∀ j : Fin m, u j ∈ slice.A := fun j ↦ (uOf j).2
  have hu_notS : ∀ j : Fin m, u j ∉ st.S :=
    fun j ↦ Finset.disjoint_left.mp slice.disjoint_A_S (hu_mem j)
  have hu_inj : Function.Injective u := fun i j hij ↦ uOf.injective (Subtype.ext hij)
  have hu_idxOf : ∀ x (hx : x ∈ slice.A), u (idxOf x hx) = x :=
    fun x hx ↦ congrArg Subtype.val (uOf.apply_symm_apply ⟨x, hx⟩)
  let P_v : Finset (Fin k × Fin k) := (Finset.univ \ st.L slice.v) ×ˢ st.L slice.v
  have hLv_card : #(st.L slice.v) = k / 2 := st.card_L slice.v slice.v_mem
  have hPv_card : #(Finset.univ : Finset (Fin (m + 1))) ≤ #P_v := by
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_product, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hLv_card, Nat.mul_comm]
    have hprod : G.maxDegree ≤ (k / 2) * (k - k / 2) := by
      simpa [hk] using le_half_mul_compl_ceil_two_sqrt G.maxDegree
    omega
  let embP := finsetInjOfCardLe hPv_card
  let p₀ : Fin (m + 1) → Fin k × Fin k := fun idx ↦ (embP.1 ⟨idx, Finset.mem_univ idx⟩).1
  have hp₀_mem : ∀ idx, p₀ idx ∈ P_v := fun idx ↦ (embP.1 ⟨idx, Finset.mem_univ idx⟩).2
  have hp₀_inj : Function.Injective p₀ := fun a b hab ↦
    Subtype.ext_iff.mp (embP.2 (Subtype.ext hab))
  let prefixSet : ℕ → Finset V := fun t ↦
    (Finset.univ.filter (fun r : Fin m ↦ r.1 < t)).image u
  have hprefix_sub_A : ∀ t : ℕ, prefixSet t ⊆ slice.A := by
    intro t x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact hu_mem r
  have hu_notMem_S_prefix : ∀ {t : ℕ} {j : Fin m}, t ≤ j.1 → u j ∉ st.S ∪ prefixSet t := by
    intro t j htj hmem
    rcases Finset.mem_union.mp hmem with hS' | hp'
    · exact hu_notS j hS'
    · rcases Finset.mem_image.mp hp' with ⟨r, hr, hru⟩
      have hr_lt : r.1 < t := (Finset.mem_filter.mp hr).2
      have hrj : r = j := hu_inj hru
      omega
  have hNL_ne_root : ∀ z ∈ slice.NL, st.L z ≠ rootList k := by
    intro z hz hLz
    have hzS : z ∈ st.S := slice.NL_subset_S hz
    have hzw : z ≠ w := fun h ↦ slice.w_notMem_NL (h ▸ hz)
    obtain ⟨u₀, hu₀A⟩ := slice.A_nonempty
    have hz_inter : z ∈ G.neighborFinset u₀ ∩ st.S :=
      (slice.neighbors_inter_S_eq u₀ hu₀A).symm ▸ hz
    have hzu₀ : G.Adj z u₀ := ((G.mem_neighborFinset u₀ z).mp (Finset.mem_inter.mp hz_inter).1).symm
    have hsub := (st.root_unique z hzS hzw hLz).1
    exact Finset.disjoint_left.mp slice.disjoint_A_S hu₀A
      (hsub ((G.mem_neighborFinset z u₀).mpr hzu₀))
  have hseq : ∀ t : ℕ, t ≤ m →
      ∃ (p : Fin (m + 1) → Fin k × Fin k)
        (L' : V → Finset (Fin k))
        (y₁ y₂ : Fin m → V)
        (γ δ : Fin m → Fin k),
        (∀ idx, p idx ∈ P_v) ∧
        Function.Injective p ∧
        (∀ x ∈ st.S, L' x = st.L x) ∧
        (∀ j : Fin m, j.1 < t → #(L' (u j)) = k / 2) ∧
        (∀ j : Fin m, j.1 < t → L' (u j) ∈ admissibleLists k (p j.castSucc).1 (p j.castSucc).2) ∧
        (∀ z ∈ slice.NL, ∀ j : Fin m, j.1 < t → L' z ≠ L' (u j)) ∧
        (∀ i j : Fin m, i.1 < j.1 → j.1 < t → G.Adj (u i) (u j) → L' (u i) ≠ L' (u j)) ∧
        (∀ j : Fin m, j.1 < t → L' (u j) = rootList k →
          G.neighborFinset (u j) ⊆ st.S ∪ prefixSet j.1 ∧
          y₁ j ≠ y₂ j ∧ y₁ j ≠ slice.v ∧ y₂ j ≠ slice.v ∧
          G.Adj (u j) (y₁ j) ∧ G.Adj (u j) (y₂ j) ∧
          γ j ∈ L' (y₁ j) \ rootList k ∧ γ j ∈ L' (y₂ j) \ rootList k ∧
          δ j ∈ rootList k \ L' (y₁ j) ∧ δ j ∈ rootList k \ L' (y₂ j)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨p₀, st.L, fun _ ↦ w, fun _ ↦ w, fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, by omega⟩,
        hp₀_mem, hp₀_inj, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> intro <;> intros <;> omega
    | succ t ih =>
      intro ht1
      obtain ⟨p, L', y₁, y₂, γ, δ, hp_mem, hp_inj, hL_S, hcard, hadm, hne_NL, hne_AA, hroot⟩ :=
        ih (by omega)
      let j₀ : Fin m := ⟨t, ht1⟩
      have hj₀_val : j₀.1 = t := rfl
      let prevNbrs : Finset V := (prefixSet t).filter (fun x ↦ G.Adj x (u j₀))
      let M : Finset V := slice.NL ∪ prevNbrs
      have hM_sub_nbr : M ⊆ G.neighborFinset (u j₀) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxNL | hxPrev
        · have hx_inter : x ∈ G.neighborFinset (u j₀) ∩ st.S :=
            (slice.neighbors_inter_S_eq (u j₀) (hu_mem j₀)).symm ▸ hxNL
          exact (Finset.mem_inter.mp hx_inter).1
        · exact (G.mem_neighborFinset (u j₀) x).mpr (Finset.mem_filter.mp hxPrev).2.symm
      have hM_sub_Spref : M ⊆ st.S ∪ prefixSet t :=
        Finset.union_subset (slice.NL_subset_S.trans Finset.subset_union_left)
          ((Finset.filter_subset _ _).trans Finset.subset_union_right)
      have hv_mem_M : slice.v ∈ M := Finset.mem_union_left _ slice.v_mem_NL
      have hM_card_le_deg : #M ≤ G.degree (u j₀) := by
        simpa [G.card_neighborFinset_eq_degree] using Finset.card_le_card hM_sub_nbr
      have hdeg_le : G.degree (u j₀) ≤ G.maxDegree := G.degree_le_maxDegree (u j₀)
      have hM_card_le : #M ≤ G.maxDegree := hM_card_le_deg.trans hdeg_le
      have hM_pos : 1 ≤ #M := Finset.card_pos.mpr ⟨slice.v, hv_mem_M⟩
      have hM_ne_root : ∀ z ∈ M, L' z ≠ rootList k := by
        intro z hz hLz
        rcases Finset.mem_union.mp hz with hzNL | hzPrev
        · rw [hL_S z (slice.NL_subset_S hzNL)] at hLz
          exact hNL_ne_root z hzNL hLz
        · obtain ⟨hpref, hadj⟩ := Finset.mem_filter.mp hzPrev
          rcases Finset.mem_image.mp hpref with ⟨r, hr, rfl⟩
          have hr_lt : r.1 < t := (Finset.mem_filter.mp hr).2
          have hsub := (hroot r hr_lt hLz).1
          exact hu_notMem_S_prefix (by omega : r.1 ≤ j₀.1)
            (hsub ((G.mem_neighborFinset (u r) (u j₀)).mpr hadj))
      let q₁ := p j₀.castSucc
      let q₂ := p (Fin.last m)
      have hq_ne : q₁ ≠ q₂ := fun heq ↦ by
        have hidx := hp_inj heq
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at hidx
        omega
      have hq₁_P := Finset.mem_product.mp (hp_mem j₀.castSucc)
      have hq₂_P := Finset.mem_product.mp (hp_mem (Fin.last m))
      have hq₁_out : q₁.1 ∉ st.L slice.v := (Finset.mem_sdiff.mp hq₁_P.1).2
      have hq₁_in : q₁.2 ∈ st.L slice.v := hq₁_P.2
      have hq₂_out : q₂.1 ∉ st.L slice.v := (Finset.mem_sdiff.mp hq₂_P.1).2
      have hq₂_in : q₂.2 ∈ st.L slice.v := hq₂_P.2
      let U : Finset (Finset (Fin k)) := admissibleLists k q₁.1 q₁.2 ∪ admissibleLists k q₂.1 q₂.2
      let F : Finset (Finset (Fin k)) := insert (rootList k) (M.image L')
      have hLv_notMem_U : st.L slice.v ∉ U := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hq₁_out (mem_admissibleLists_iff.mp h1).2.1
        · exact hq₂_out (mem_admissibleLists_iff.mp h2).2.1
      have hU_inter_M_sub : U ∩ M.image L' ⊆ (M \ {slice.v}).image L' := by
        intro L hL
        obtain ⟨hLU, hLM⟩ := Finset.mem_inter.mp hL
        rcases Finset.mem_image.mp hLM with ⟨z, hzM, rfl⟩
        refine Finset.mem_image.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzM, ?_⟩, rfl⟩
        rw [Finset.mem_singleton]
        rintro rfl
        rw [hL_S slice.v slice.v_mem] at hLU
        exact hLv_notMem_U hLU
      have hcard_Msdiff : #(M \ {slice.v}) = #M - 1 := by
        rw [Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_mem_M),
          Finset.card_singleton]
      have hcard_U_inter_M : #(U ∩ M.image L') ≤ #M - 1 :=
        (Finset.card_le_card hU_inter_M_sub).trans
          (Finset.card_image_le.trans (le_of_eq hcard_Msdiff))
      have hU_inter_F_sub : U ∩ F ⊆ insert (rootList k) (U ∩ M.image L') := by
        intro L hL
        obtain ⟨hLU, hLF⟩ := Finset.mem_inter.mp hL
        rcases Finset.mem_insert.mp hLF with rfl | hLM
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hLU, hLM⟩)
      have hcard_UF : #(U ∩ F) ≤ #M := by
        have h1 := (Finset.card_le_card hU_inter_F_sub).trans (Finset.card_insert_le _ _)
        omega
      -- Helper preserving earlier `hroot` witnesses when updating at `j₀`
      have hpreserve_old_root : ∀ (L_new : Finset (Fin k))
          (y₁' y₂' : Fin m → V) (γ' δ' : Fin m → Fin k),
          (∀ j : Fin m, j.1 < t → y₁' j = y₁ j ∧ y₂' j = y₂ j ∧ γ' j = γ j ∧ δ' j = δ j) →
          ∀ j : Fin m, j.1 < t →
            (if u j = u j₀ then L_new else L' (u j)) = rootList k →
            G.neighborFinset (u j) ⊆ st.S ∪ prefixSet j.1 ∧
            y₁' j ≠ y₂' j ∧ y₁' j ≠ slice.v ∧ y₂' j ≠ slice.v ∧
            G.Adj (u j) (y₁' j) ∧ G.Adj (u j) (y₂' j) ∧
            γ' j ∈ (if y₁' j = u j₀ then L_new else L' (y₁' j)) \ rootList k ∧
            γ' j ∈ (if y₂' j = u j₀ then L_new else L' (y₂' j)) \ rootList k ∧
            δ' j ∈ rootList k \ (if y₁' j = u j₀ then L_new else L' (y₁' j)) ∧
            δ' j ∈ rootList k \ (if y₂' j = u j₀ then L_new else L' (y₂' j)) := by
        intro L_new y₁' y₂' γ' δ' hold j hj hLj
        have huj_ne : u j ≠ u j₀ := fun h ↦ by
          have := hu_inj h; simp only [j₀, Fin.ext_iff] at this; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h huj_ne] at hLj
        obtain ⟨hsub, hy_ne, hy₁v, hy₂v, hadj₁, hadj₂, hγ₁, hγ₂, hδ₁, hδ₂⟩ := hroot j hj hLj
        obtain ⟨hy₁_eq, hy₂_eq, hγ_eq, hδ_eq⟩ := hold j hj
        have hy₁_ne_u : y₁ j ≠ u j₀ := fun heq ↦
          hu_notMem_S_prefix (by omega : j.1 ≤ j₀.1)
            (heq ▸ hsub ((G.mem_neighborFinset (u j) (y₁ j)).mpr hadj₁))
        have hy₂_ne_u : y₂ j ≠ u j₀ := fun heq ↦
          hu_notMem_S_prefix (by omega : j.1 ≤ j₀.1)
            (heq ▸ hsub ((G.mem_neighborFinset (u j) (y₂ j)).mpr hadj₂))
        rw [hy₁_eq, hy₂_eq, hγ_eq, hδ_eq,
          ite_eq_right_iff.mpr fun h ↦ absurd h hy₁_ne_u,
          ite_eq_right_iff.mpr fun h ↦ absurd h hy₂_ne_u]
        exact ⟨hsub, hy_ne, hy₁v, hy₂v, hadj₁, hadj₂, hγ₁, hγ₂, hδ₁, hδ₂⟩
      by_cases hUF : (U \ F).Nonempty
      · -- Case A: free admissible list `L_new ∈ U \ F`
        let L_new := hUF.choose
        have hL_sdiff := Finset.mem_sdiff.mp hUF.choose_spec
        have hL_U : L_new ∈ U := hL_sdiff.1
        have hL_notF : L_new ∉ F := hL_sdiff.2
        obtain ⟨p', hp'_mem, hp'_inj, hp'_old, hL_adm⟩ :=
          swap_pair_for_admissible p hp_mem hp_inj j₀ hL_U
        let L'' : V → Finset (Fin k) := fun x ↦ if x = u j₀ then L_new else L' x
        refine ⟨p', L'', y₁, y₂, γ, δ, hp'_mem, hp'_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hxS
          exact (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hxS) (hu_notS j₀)).trans (hL_S x hxS)
        · intro j hj
          by_cases hjeq : j = j₀
          · subst hjeq
            simpa [L''] using (mem_admissibleLists_iff.mp hL_adm).1
          · have hne_u : u j ≠ u j₀ := fun h ↦ hjeq (hu_inj h)
            have hj_lt : j.1 < t := by simp only [j₀, Fin.ext_iff] at hjeq; omega
            simpa [L'', hne_u] using hcard j hj_lt
        · intro j hj
          by_cases hjeq : j = j₀
          · subst hjeq; simpa [L''] using hL_adm
          · have hne_u : u j ≠ u j₀ := fun h ↦ hjeq (hu_inj h)
            have hj_lt : j.1 < t := by simp only [j₀, Fin.ext_iff] at hjeq; omega
            rw [show L'' (u j) = L' (u j) from ite_eq_right_iff.mpr fun h ↦ absurd h hne_u,
              hp'_old j hj_lt]
            exact hadm j hj_lt
        · intro z hzNL j hj
          have hz_ne_u : z ≠ u j₀ := fun h ↦ hu_notS j₀ (h ▸ slice.NL_subset_S hzNL)
          have hLz_eq : L'' z = L' z := ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne_u
          rw [hLz_eq]
          by_cases hjeq : j = j₀
          · subst hjeq
            simp only [L'', ↓reduceIte]
            intro heq
            exact hL_notF (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨z, Finset.mem_union_left _ hzNL, heq⟩))
          · have hne_u : u j ≠ u j₀ := fun h ↦ hjeq (hu_inj h)
            have hj_lt : j.1 < t := by simp only [j₀, Fin.ext_iff] at hjeq; omega
            simpa [L'', hne_u] using hne_NL z hzNL j hj_lt
        · intro i j hij hj hadj
          have hi_lt : i.1 < t := by omega
          have hui_ne : u i ≠ u j₀ := fun h ↦ by
            have := hu_inj h; simp only [j₀, Fin.ext_iff] at this; omega
          have hLi_eq : L'' (u i) = L' (u i) := ite_eq_right_iff.mpr fun h ↦ absurd h hui_ne
          rw [hLi_eq]
          by_cases hjeq : j = j₀
          · subst hjeq
            simp only [L'', ↓reduceIte]
            intro heq
            have hui_prev : u i ∈ prevNbrs := Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩, rfl⟩,
                hadj⟩
            exact hL_notF (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨u i, Finset.mem_union_right _ hui_prev, heq⟩))
          · have hne_u : u j ≠ u j₀ := fun h ↦ hjeq (hu_inj h)
            have hj_lt : j.1 < t := by simp only [j₀, Fin.ext_iff] at hjeq; omega
            simpa [L'', hne_u] using hne_AA i j hij hj_lt hadj
        · intro j hj hLj
          by_cases hjeq : j = j₀
          · subst hjeq
            simp only [L'', ↓reduceIte] at hLj
            exact absurd (hLj ▸ Finset.mem_insert_self (rootList k) (M.image L')) hL_notF
          · have hj_lt : j.1 < t := by simp only [j₀, Fin.ext_iff] at hjeq; omega
            exact hpreserve_old_root L_new y₁ y₂ γ δ (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩) j hj_lt hLj
      · -- Case B: `U ⊆ F`, which forces `G.maxDegree = 9`, `k = 6`, `#U = 9`, `M = N_G(u j₀)`,
        -- and `rootList 6 ∈ U`
        have hU_sub_F : U ⊆ F :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hUF)
        have hU_eq_inter : U ∩ F = U := Finset.inter_eq_left.mpr hU_sub_F
        have hU_le_M : #U ≤ #M := hU_eq_inter ▸ hcard_UF
        have hΔ9 : G.maxDegree = 9 := by
          by_contra hne9
          have hge : G.maxDegree + 1 ≤ #U :=
            delta_add_one_le_card_union_of_ceil_eq hk hΔ hne9
              hq₁_out hq₁_in hq₂_out hq₂_in hq_ne
          have hU_le_Δ : #U ≤ G.maxDegree := hU_le_M.trans hM_card_le
          omega
        have hk6 : k = 6 := hk.symm.trans
          (by rw [hΔ9]; exact (ceil_two_sqrt_eq_iff (Δ := 9) (by omega)).mpr (by omega))
        subst hk6
        have h9_le_U : 9 ≤ #U :=
          nine_le_card_union_admissibleLists_six hq₁_out hq₁_in hq₂_out hq₂_in hq_ne
        have hU_card : #U = 9 := by omega
        have hM_card : #M = 9 := by omega
        have hM_eq_nbr : G.neighborFinset (u j₀) = M :=
          (Finset.eq_of_subset_of_card_le hM_sub_nbr
            (by rw [G.card_neighborFinset_eq_degree]; omega)).symm
        have hroot_mem_U : rootList 6 ∈ U := by
          by_contra hnot
          have hsub_M : U ⊆ U ∩ M.image L' := by
            intro L hLU
            refine Finset.mem_inter.mpr ⟨hLU, ?_⟩
            exact (Finset.mem_insert.mp (hU_sub_F hLU)).resolve_left fun h ↦ hnot (h ▸ hLU)
          have hle8 : #U ≤ 8 := (Finset.card_le_card hsub_M).trans
            (hcard_U_inter_M.trans (by omega))
          omega
        obtain ⟨L₁, hL₁_mem, L₂, hL₂_mem, hL₁₂_ne, γ₀, hγ₀, δ₀, hδ₀, _⟩ :=
          exists_duplicate_pair_of_union_eq_nine hLv_card
            (hp_mem j₀.castSucc) (hp_mem (Fin.last m)) hq_ne hU_card hroot_mem_U
        have hLift : ∀ L₀ ∈ U \ {rootList 6}, ∃ v₀ ∈ M \ {slice.v}, L' v₀ = L₀ := by
          intro L₀ hL₀
          obtain ⟨hL₀U, hL₀_ne⟩ := Finset.mem_sdiff.mp hL₀
          have hL₀_img : L₀ ∈ M.image L' :=
            (Finset.mem_insert.mp (hU_sub_F hL₀U)).resolve_left (Finset.mem_singleton.not.mp hL₀_ne)
          exact Finset.mem_image.mp (hU_inter_M_sub (Finset.mem_inter.mpr ⟨hL₀U, hL₀_img⟩))
        obtain ⟨v₁, hv₁_mem, hv₁_L⟩ := hLift L₁ hL₁_mem
        obtain ⟨v₂, hv₂_mem, hv₂_L⟩ := hLift L₂ hL₂_mem
        have hv₁_ne_v₂ : v₁ ≠ v₂ := fun h ↦ hL₁₂_ne (hv₁_L.symm.trans ((congrArg L' h).trans hv₂_L))
        have hv₁_ne_v : v₁ ≠ slice.v := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hv₁_mem).2
        have hv₂_ne_v : v₂ ≠ slice.v := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hv₂_mem).2
        have hadj_v₁ : G.Adj (u j₀) v₁ :=
          (G.mem_neighborFinset (u j₀) v₁).mp (hM_sub_nbr (Finset.mem_sdiff.mp hv₁_mem).1)
        have hadj_v₂ : G.Adj (u j₀) v₂ :=
          (G.mem_neighborFinset (u j₀) v₂).mp (hM_sub_nbr (Finset.mem_sdiff.mp hv₂_mem).1)
        obtain ⟨p', hp'_mem, hp'_inj, hp'_old, hroot_adm⟩ :=
          swap_pair_for_admissible p hp_mem hp_inj j₀ hroot_mem_U
        let L'' : V → Finset (Fin 6) := fun x ↦ if x = u j₀ then rootList 6 else L' x
        let y₁' : Fin m → V := fun j ↦ if j = j₀ then v₁ else y₁ j
        let y₂' : Fin m → V := fun j ↦ if j = j₀ then v₂ else y₂ j
        let γ' : Fin m → Fin 6 := fun j ↦ if j = j₀ then γ₀ else γ j
        let δ' : Fin m → Fin 6 := fun j ↦ if j = j₀ then δ₀ else δ j
        refine ⟨p', L'', y₁', y₂', γ', δ', hp'_mem, hp'_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hxS
          exact (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hxS) (hu_notS j₀)).trans (hL_S x hxS)
        · intro j hj
          by_cases hjeq : j = j₀
          · subst hjeq; simp [L'', card_rootList]
          · have hne_u : u j ≠ u j₀ := fun h ↦ hjeq (hu_inj h)
            have hj_lt : j.1 < t := by simp only [j₀, Fin.ext_iff] at hjeq; omega
            simpa [L'', hne_u] using hcard j hj_lt
        · intro j hj
          by_cases hjeq : j = j₀
          · subst hjeq; simpa [L''] using hroot_adm
          · have hne_u : u j ≠ u j₀ := fun h ↦ hjeq (hu_inj h)
            have hj_lt : j.1 < t := by simp only [j₀, Fin.ext_iff] at hjeq; omega
            rw [show L'' (u j) = L' (u j) from ite_eq_right_iff.mpr fun h ↦ absurd h hne_u,
              hp'_old j hj_lt]
            exact hadm j hj_lt
        · intro z hzNL j hj
          have hz_ne_u : z ≠ u j₀ := fun h ↦ hu_notS j₀ (h ▸ slice.NL_subset_S hzNL)
          have hLz_eq : L'' z = L' z := ite_eq_right_iff.mpr fun h ↦ absurd h hz_ne_u
          rw [hLz_eq]
          by_cases hjeq : j = j₀
          · subst hjeq
            simp only [L'', ↓reduceIte]
            exact hM_ne_root z (Finset.mem_union_left _ hzNL)
          · have hne_u : u j ≠ u j₀ := fun h ↦ hjeq (hu_inj h)
            have hj_lt : j.1 < t := by simp only [j₀, Fin.ext_iff] at hjeq; omega
            simpa [L'', hne_u] using hne_NL z hzNL j hj_lt
        · intro i j hij hj hadj
          have hi_lt : i.1 < t := by omega
          have hui_ne : u i ≠ u j₀ := fun h ↦ by
            have := hu_inj h; simp only [j₀, Fin.ext_iff] at this; omega
          have hLi_eq : L'' (u i) = L' (u i) := ite_eq_right_iff.mpr fun h ↦ absurd h hui_ne
          rw [hLi_eq]
          by_cases hjeq : j = j₀
          · subst hjeq
            simp only [L'', ↓reduceIte]
            have hui_prev : u i ∈ prevNbrs := Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩, rfl⟩,
                hadj⟩
            exact hM_ne_root (u i) (Finset.mem_union_right _ hui_prev)
          · have hne_u : u j ≠ u j₀ := fun h ↦ hjeq (hu_inj h)
            have hj_lt : j.1 < t := by simp only [j₀, Fin.ext_iff] at hjeq; omega
            simpa [L'', hne_u] using hne_AA i j hij hj_lt hadj
        · intro j hj hLj
          by_cases hjeq : j = j₀
          · subst hjeq
            have hv₁_ne_u : v₁ ≠ u j₀ := hadj_v₁.ne.symm
            have hv₂_ne_u : v₂ ≠ u j₀ := hadj_v₂.ne.symm
            have hLv₁ : L'' v₁ = L₁ :=
              (ite_eq_right_iff.mpr fun h ↦ absurd h hv₁_ne_u).trans hv₁_L
            have hLv₂ : L'' v₂ = L₂ :=
              (ite_eq_right_iff.mpr fun h ↦ absurd h hv₂_ne_u).trans hv₂_L
            obtain ⟨hγ_in, hγ_out⟩ := Finset.mem_sdiff.mp hγ₀
            obtain ⟨hγ_L₁, hγ_L₂⟩ := Finset.mem_inter.mp hγ_in
            obtain ⟨hδ_in, hδ_out⟩ := Finset.mem_sdiff.mp hδ₀
            rw [Finset.mem_union] at hδ_out; push Not at hδ_out
            simp only [y₁', y₂', γ', δ', ↓reduceIte, hLv₁, hLv₂]
            exact ⟨hM_eq_nbr ▸ hM_sub_Spref, hv₁_ne_v₂, hv₁_ne_v, hv₂_ne_v, hadj_v₁, hadj_v₂,
              Finset.mem_sdiff.mpr ⟨hγ_L₁, hγ_out⟩, Finset.mem_sdiff.mpr ⟨hγ_L₂, hγ_out⟩,
              Finset.mem_sdiff.mpr ⟨hδ_in, hδ_out.1⟩, Finset.mem_sdiff.mpr ⟨hδ_in, hδ_out.2⟩⟩
          · have hj_lt : j.1 < t := by simp only [j₀, Fin.ext_iff] at hjeq; omega
            refine hpreserve_old_root (rootList 6) y₁' y₂' γ' δ' (fun r hr ↦ ?_) j hj_lt hLj
            have hr_ne : r ≠ j₀ := by simp only [j₀, ne_eq, Fin.ext_iff]; omega
            simp only [y₁', y₂', γ', δ', hr_ne, ↓reduceIte, and_self]
  -- Extract final sequential assignment at `t = m`
  obtain ⟨p, L', y₁, y₂, γ, δ, hp_mem, hp_inj, hL_S, hcard, hadm, hne_NL, hne_AA, hroot⟩ :=
    hseq m le_rfl
  -- Construct the extended arc-colouring `c'`
  let isFbOut : V → V → Prop := fun a b ↦
    ∃ ha : a ∈ slice.A, L' a = rootList k ∧
      (b = y₁ (idxOf a ha) ∨ b = y₂ (idxOf a ha))
  let isFbIn : V → V → Prop := fun a b ↦
    ∃ hb : b ∈ slice.A, L' b = rootList k ∧
      (a = y₁ (idxOf b hb) ∨ a = y₂ (idxOf b hb))
  let cPair : V → V → Fin k := fun a b ↦
    if hb : a = slice.v ∧ b ∈ slice.A then
      (p (idxOf b hb.2).castSucc).1
    else if ha : a ∈ slice.A ∧ b = slice.v then
      (p (idxOf a ha.1).castSucc).2
    else if hfo : isFbOut a b then
      γ (idxOf a hfo.choose)
    else if hfi : isFbIn a b then
      δ (idxOf b hfi.choose)
    else if hne : (L' b \ L' a).Nonempty then
      hne.choose
    else ⟨0, by omega⟩
  let c' : G.toDigraph.arcSet → Fin k := fun e ↦
    if e.1.1 ∈ st.S ∧ e.1.2 ∈ st.S then st.c e else cPair e.1.1 e.1.2
  have hcard_SA : ∀ x ∈ st.S ∪ slice.A, #(L' x) = k / 2 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxS | hxA
    · rw [hL_S x hxS]; exact st.card_L x hxS
    · rw [← hu_idxOf x hxA]; exact hcard (idxOf x hxA) (idxOf x hxA).2
  have hc'_sdiff : ∀ a ∈ st.S ∪ slice.A, ∀ b ∈ st.S ∪ slice.A,
      ¬ (a ∈ st.S ∧ b ∈ st.S) → ∀ hab : G.Adj a b, c' ⟨(a, b), hab⟩ ∈ L' b \ L' a := by
    intro a haU b hbU hnotSS hab
    change (if a ∈ st.S ∧ b ∈ st.S then st.c ⟨(a, b), hab⟩ else cPair a b) ∈ L' b \ L' a
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotSS]
    dsimp only [cPair]
    by_cases hb2 : a = slice.v ∧ b ∈ slice.A
    · rw [dite_pos' hb2]
      let j := idxOf b hb2.2
      have huj : u j = b := hu_idxOf b hb2.2
      have hadm_j := mem_admissibleLists_iff.mp (hadm j j.2)
      have hp_j := Finset.mem_product.mp (hp_mem j.castSucc)
      have hout_v : (p j.castSucc).1 ∉ st.L slice.v := (Finset.mem_sdiff.mp hp_j.1).2
      change (p j.castSucc).1 ∈ L' b \ L' a
      rw [hb2.1, hL_S slice.v slice.v_mem, ← huj]
      exact Finset.mem_sdiff.mpr ⟨hadm_j.2.1, hout_v⟩
    · rw [dite_neg' hb2]
      by_cases hb3 : a ∈ slice.A ∧ b = slice.v
      · rw [dite_pos' hb3]
        let j := idxOf a hb3.1
        have huj : u j = a := hu_idxOf a hb3.1
        have hadm_j := mem_admissibleLists_iff.mp (hadm j j.2)
        have hp_j := Finset.mem_product.mp (hp_mem j.castSucc)
        change (p j.castSucc).2 ∈ L' b \ L' a
        rw [hb3.2, hL_S slice.v slice.v_mem, ← huj]
        exact Finset.mem_sdiff.mpr ⟨hp_j.2, hadm_j.2.2⟩
      · rw [dite_neg' hb3]
        by_cases hb4 : isFbOut a b
        · rw [dite_pos' hb4]
          let j := idxOf a hb4.choose
          have huj : u j = a := hu_idxOf a hb4.choose
          obtain ⟨hLa, hby⟩ := hb4.choose_spec
          have hr := hroot j j.2 (huj.symm ▸ hLa)
          change γ j ∈ L' b \ L' a
          rw [hLa]
          rcases hby with hb_eq | hb_eq <;> rw [hb_eq]
          · exact hr.2.2.2.2.2.2.1
          · exact hr.2.2.2.2.2.2.2.1
        · rw [dite_neg' hb4]
          by_cases hb5 : isFbIn a b
          · rw [dite_pos' hb5]
            let j := idxOf b hb5.choose
            have huj : u j = b := hu_idxOf b hb5.choose
            obtain ⟨hLb, hay⟩ := hb5.choose_spec
            have hr := hroot j j.2 (huj.symm ▸ hLb)
            change δ j ∈ L' b \ L' a
            rw [hLb]
            rcases hay with ha_eq | ha_eq <;> rw [ha_eq]
            · exact hr.2.2.2.2.2.2.2.2.1
            · exact hr.2.2.2.2.2.2.2.2.2
          · rw [dite_neg' hb5]
            have hLne : L' b ≠ L' a := by
              rcases Finset.mem_union.mp haU with haS | haA <;>
              rcases Finset.mem_union.mp hbU with hbS | hbA
              · exact absurd ⟨haS, hbS⟩ hnotSS
              · have haNL : a ∈ slice.NL := by
                  rw [← slice.neighbors_inter_S_eq b hbA]
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haS⟩
                rw [← hu_idxOf b hbA]
                exact (hne_NL a haNL (idxOf b hbA) (idxOf b hbA).2).symm
              · have hbNL : b ∈ slice.NL := by
                  rw [← slice.neighbors_inter_S_eq a haA]
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hbS⟩
                rw [← hu_idxOf a haA]
                exact hne_NL b hbNL (idxOf a haA) (idxOf a haA).2
              · let i := idxOf a haA
                let j := idxOf b hbA
                have hui : u i = a := hu_idxOf a haA
                have huj : u j = b := hu_idxOf b hbA
                have hij_ne : i ≠ j := fun h ↦ hab.ne (hui.symm.trans ((congrArg u h).trans huj))
                rw [← hui, ← huj]
                by_cases hlt : i.1 < j.1
                · exact (hne_AA i j hlt j.2 (hui.symm ▸ huj.symm ▸ hab)).symm
                · have hgt : j.1 < i.1 := by simp only [ne_eq, Fin.ext_iff] at hij_ne; omega
                  exact hne_AA j i hgt i.2 (huj.symm ▸ hui.symm ▸ hab.symm)
            have hne_sdiff : (L' b \ L' a).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              exact hLne (Finset.eq_of_subset_of_card_le
                (Finset.sdiff_eq_empty_iff_subset.mp hemp)
                (by rw [hcard_SA a haU, hcard_SA b hbU]))
            rw [dite_pos' hne_sdiff]
            exact hne_sdiff.choose_spec
  let st' := st.extend slice L' c' hL_S
    (fun x y hx hy hxy ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h)
    (fun x hxA ↦ hcard_SA x (Finset.mem_union_right _ hxA))
    (fun z x hzNL hxA hzx ↦ by
      have hzS : z ∈ st.S := slice.NL_subset_S hzNL
      have hx_notS : x ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S hxA
      exact ⟨hc'_sdiff z (Finset.mem_union_left _ hzS) x (Finset.mem_union_right _ hxA)
          (fun h ↦ hx_notS h.2) hzx,
        hc'_sdiff x (Finset.mem_union_right _ hxA) z (Finset.mem_union_left _ hzS)
          (fun h ↦ hx_notS h.1) hzx.symm⟩)
    (fun x₁ x₂ hx₁ hx₂ hx₁₂ ↦
      hc'_sdiff x₁ (Finset.mem_union_right _ hx₁) x₂ (Finset.mem_union_right _ hx₂)
        (fun h ↦ Finset.disjoint_left.mp slice.disjoint_A_S hx₁ h.1) hx₁₂)
    (fun x hxA hLx ↦ by
      let j := idxOf x hxA
      have huj : u j = x := hu_idxOf x hxA
      have hx_notS : x ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S hxA
      have hx_ne_v : x ≠ slice.v := fun h ↦ hx_notS (h ▸ slice.v_mem)
      obtain ⟨hsub, hy_ne, hy₁v, hy₂v, hadj₁, hadj₂, _, _, hδ₁, hδ₂⟩ :=
        hroot j j.2 (huj.symm ▸ hLx)
      have hadj₁' : G.Adj x (y₁ j) := huj ▸ hadj₁
      have hadj₂' : G.Adj x (y₂ j) := huj ▸ hadj₂
      have hsub_SA : G.neighborFinset x ⊆ st.S ∪ slice.A :=
        (huj ▸ hsub).trans (Finset.union_subset_union_right (hprefix_sub_A j.1))
      have ho_eq : ∀ y : V, y ≠ slice.v → (y = y₁ j ∨ y = y₂ j) →
          ∀ hxy : G.Adj x y, c' ⟨(x, y), hxy⟩ = γ j := by
        intro y hyv hy_or hxy
        have hfo : isFbOut x y := ⟨hxA, hLx, hy_or⟩
        change (if x ∈ st.S ∧ y ∈ st.S then st.c ⟨(x, y), hxy⟩ else cPair x y) = γ j
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx_notS]
        dsimp only [cPair]
        rw [dite_neg' (fun h : x = slice.v ∧ y ∈ slice.A ↦ hx_ne_v h.1),
          dite_neg' (fun h : x ∈ slice.A ∧ y = slice.v ↦ hyv h.2),
          dite_pos' hfo]
      have hi_eq : ∀ y : V, y ≠ slice.v → L' y ≠ rootList k → (y = y₁ j ∨ y = y₂ j) →
          ∀ hyx : G.Adj y x, c' ⟨(y, x), hyx⟩ = δ j := by
        intro y hyv hLy_ne hy_or hyx
        have hfi : isFbIn y x := ⟨hxA, hLx, hy_or⟩
        change (if y ∈ st.S ∧ x ∈ st.S then st.c ⟨(y, x), hyx⟩ else cPair y x) = δ j
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx_notS]
        dsimp only [cPair]
        rw [dite_neg' (fun h : y = slice.v ∧ x ∈ slice.A ↦ hyv h.1),
          dite_neg' (fun h : y ∈ slice.A ∧ x = slice.v ↦ hx_ne_v h.2),
          dite_neg' (fun h : isFbOut y x ↦ hLy_ne h.choose_spec.1),
          dite_pos' hfi]
      have hLy₁_ne : L' (y₁ j) ≠ rootList k :=
        fun h ↦ (Finset.mem_sdiff.mp hδ₁).2 (h ▸ (Finset.mem_sdiff.mp hδ₁).1)
      have hLy₂_ne : L' (y₂ j) ≠ rootList k :=
        fun h ↦ (Finset.mem_sdiff.mp hδ₂).2 (h ▸ (Finset.mem_sdiff.mp hδ₂).1)
      refine ⟨hsub_SA, y₁ j, y₂ j, hadj₁', hadj₂', hy_ne,
        (ho_eq (y₁ j) hy₁v (Or.inl rfl) hadj₁').trans
          (ho_eq (y₂ j) hy₂v (Or.inr rfl) hadj₂').symm,
        (hi_eq (y₁ j) hy₁v hLy₁_ne (Or.inl rfl) hadj₁'.symm).trans
          (hi_eq (y₂ j) hy₂v hLy₂_ne (Or.inr rfl) hadj₂'.symm).symm⟩)
    (fun x₁ x₂ hx₁ hx₂ hprof ↦ by
      have hv₁ : G.Adj slice.v x₁ :=
        (G.mem_neighborFinset slice.v x₁).mp (Finset.mem_sdiff.mp (slice.A_subset hx₁)).1
      have hv₂ : G.Adj slice.v x₂ :=
        (G.mem_neighborFinset slice.v x₂).mp (Finset.mem_sdiff.mp (slice.A_subset hx₂)).1
      have hp_pair := hprof slice.v slice.v_mem_NL hv₁ hv₂
      have hc_v : ∀ x (hx : x ∈ slice.A) (hvx : G.Adj slice.v x),
          c' ⟨(slice.v, x), hvx⟩ = (p (idxOf x hx).castSucc).1 ∧
          c' ⟨(x, slice.v), hvx.symm⟩ = (p (idxOf x hx).castSucc).2 := by
        intro x hx hvx
        have hx_notS : x ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S hx
        have hx_ne_v : x ≠ slice.v := fun h ↦ hx_notS (h ▸ slice.v_mem)
        constructor
        · change (if slice.v ∈ st.S ∧ x ∈ st.S then _ else cPair slice.v x) = _
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx_notS]
          dsimp only [cPair]
          rw [dite_pos' (⟨rfl, hx⟩ : slice.v = slice.v ∧ x ∈ slice.A)]
        · change (if x ∈ st.S ∧ slice.v ∈ st.S then _ else cPair x slice.v) = _
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx_notS]
          dsimp only [cPair]
          rw [dite_neg' (fun h : x = slice.v ∧ slice.v ∈ slice.A ↦ hx_ne_v h.1),
            dite_pos' (⟨hx, rfl⟩ : x ∈ slice.A ∧ slice.v = slice.v)]
      have hc₁ := hc_v x₁ hx₁ hv₁
      have hc₂ := hc_v x₂ hx₂ hv₂
      have hp_eq : p (idxOf x₁ hx₁).castSucc = p (idxOf x₂ hx₂).castSucc :=
        Prod.ext (hc₁.1.symm.trans (hp_pair.1.trans hc₂.1))
          (hc₁.2.symm.trans (hp_pair.2.trans hc₂.2))
      have hidx_eq : idxOf x₁ hx₁ = idxOf x₂ hx₂ := Fin.castSucc_injective _ (hp_inj hp_eq)
      exact (hu_idxOf x₁ hx₁).symm.trans ((congrArg u hidx_eq).trans (hu_idxOf x₂ hx₂)))
  exact ⟨st', by rw [BFSState.extend_S]; exact st.lt_card_extend_S slice⟩

/-- Every non-full `BFSState` with `k = ⌈2 * √(G.maxDegree)⌉₊` on a connected graph of maximum
degree `Δ ≥ 7` admits a strict stage extension. -/
theorem BFSState.exists_step_of_maxDegree_ge_seven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState G ⌈2 * Real.sqrt G.maxDegree⌉₊ w)
    (hG : G.Connected) (hΔ : 7 ≤ G.maxDegree) (hS : st.S ≠ Finset.univ) :
    ∃ st' : BFSState G ⌈2 * Real.sqrt G.maxDegree⌉₊ w, #st.S < #st'.S :=
  st.exists_step_of_ceil_eq hG rfl hΔ hS

/-- Every finite connected simple graph `G` with `7 ≤ G.maxDegree` is distinguishing type I
arc-colourable with `⌈2 * √(G.maxDegree)⌉₊` colours. -/
theorem distTypeIArcColorable_ceil_two_sqrt_of_maxDegree_ge_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hΔ : 7 ≤ G.maxDegree) :
    G.toDigraph.DistTypeIArcColorable ⌈2 * Real.sqrt G.maxDegree⌉₊ := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  exact (BFSState.initCeil G hw.symm (by omega)).distTypeIArcColorable_of_step
    fun st hS ↦ st.exists_step_of_maxDegree_ge_seven hG hΔ hS

/-- Upper bound `χ'_{D_{1,2}}(G.toDigraph) ≤ ⌈2 * √(G.maxDegree)⌉₊` for every finite connected
simple graph of maximum degree `Δ ≥ 7`. -/
theorem distTypeIArcChromaticIndex_le_of_maxDegree_ge_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hΔ : 7 ≤ G.maxDegree) :
    G.toDigraph.distTypeIArcChromaticIndex ≤ ⌈2 * Real.sqrt G.maxDegree⌉₊ := by
  have hc := distTypeIArcColorable_ceil_two_sqrt_of_maxDegree_ge_seven G hG hΔ
  exact (Digraph.distTypeIArcChromaticIndex_le_iff ⟨_, hc⟩).mpr hc

end Papers.arxiv_2506_13979
