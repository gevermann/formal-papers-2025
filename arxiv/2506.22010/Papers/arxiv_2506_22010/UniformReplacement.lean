module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22010.BasicObservations

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card

/-!
# Fault-Tolerant Matroid Bases: Uniform Set Replacement Lemma

Formalization of Lemma 1 (`lem:uniform`) of Matthias Bentert, Fedor V. Fomin, Petr A. Golovach,
and Laure Morelle, *Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`, Section 4).

## Main results

- `exists_faultTolerantBasis_subset_of_isUniformSet` (`lem:uniform`): if `X ⊆ M.E` is an
  `h`-uniform set (`1 ≤ h ≤ M.rank`) of size at least `(h - 1) * ((k + 1) * M.rank) ^ (M.rank - 1)
  + (k + 1) * M.rank`, then every `k`-fault-tolerant basis `B` can be replaced by a
  `k`-fault-tolerant basis `B'` agreeing with `B` outside `M.closure X` and satisfying
  `B' ∩ M.closure X ⊆ X`.
-/

public section

open Set
open scoped Matroid

namespace Papers.arxiv_2506_22010

/-- Cardinality split for a subset `F ⊆ B` of a finite set `B`. -/
private theorem ncard_sdiff_add_ncard_eq' {α : Type*} {F B : Set α}
    (hFB : F ⊆ B) (hBfin : B.Finite) : (B \ F).ncard + F.ncard = B.ncard := by
  classical
  have hFfin : F.Finite := hBfin.subset hFB
  have hsub : hFfin.toFinset ⊆ hBfin.toFinset := fun x hx ↦
    hBfin.mem_toFinset.mpr (hFB (hFfin.mem_toFinset.mp hx))
  have hEq : (B \ F) = ((hBfin.toFinset \ hFfin.toFinset : Finset α) : Set α) := by
    ext x; simp
  have hFc : F.ncard = hFfin.toFinset.card := by rw [← ncard_coe_finset, hFfin.coe_toFinset]
  have hBc : B.ncard = hBfin.toFinset.card := by rw [← ncard_coe_finset, hBfin.coe_toFinset]
  rw [hEq, ncard_coe_finset, hFc, hBc]
  exact Finset.card_sdiff_add_card_eq_card hsub

/-- Elementary binomial upper bound `n.choose m ≤ n ^ m` for all `n m : ℕ`. -/
private theorem nat_choose_le_pow (n m : ℕ) : n.choose m ≤ n ^ m := by
  induction n generalizing m with
  | zero => cases m <;> simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.choose_succ_succ]
      calc n.choose m + n.choose (m + 1)
          ≤ n ^ m + n ^ (m + 1) := Nat.add_le_add (ih m) (ih (m + 1))
        _ = n ^ m * (n + 1) := by rw [pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ (n + 1) ^ m * (n + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) m)
        _ = (n + 1) ^ (m + 1) := by rw [pow_succ]

/-- **Lemma 1 (`lem:uniform`)**: Let `M` be a finite matroid of rank `r ≥ 1` and `k ≥ 0`.
Let `X ⊆ M.E` be an `h`-uniform set (hence `1 ≤ h`) with `h ≤ r` and size at least
`(h - 1) * ((k + 1) * r) ^ (r - 1) + (k + 1) * r`. Then for any `k`-fault-tolerant basis `B` of
`M`, there is a `k`-fault-tolerant basis `B'` of `M` such that:
1. `B \ M.closure X = B' \ M.closure X`, and
2. `B' ∩ M.closure X ⊆ X`. -/
theorem exists_faultTolerantBasis_subset_of_isUniformSet {α : Type*} {M : Matroid α} [M.Finite]
    {k h : ℕ} {X B : Set α} (hr : 1 ≤ M.rank) (hhr : h ≤ M.rank)
    (hX : IsUniformSet M h X)
    (hXcard : (h - 1) * ((k + 1) * M.rank) ^ (M.rank - 1) + (k + 1) * M.rank ≤ X.ncard)
    (hB : IsFaultTolerantBasis M k B) :
    ∃ B', IsFaultTolerantBasis M k B' ∧
      B \ M.closure X = B' \ M.closure X ∧ B' ∩ M.closure X ⊆ X := by
  classical
  have hXE : X ⊆ M.E := (isUniformSet_iff.mp hX).2.1
  have hXfin : X.Finite := M.ground_finite.subset hXE
  have hBfin : B.Finite := M.ground_finite.subset hB.subset_ground
  have hXrk : M.rk X = h := (isUniformSet_iff_rk.mp hX).2.2.1
  -- Case 1: `B ⊆ M.closure X`.
  by_cases hBsub : B ⊆ M.closure X
  · have hBrk : M.rk B = M.rank := by
      have := hB.spanning.eRk_eq
      rw [← M.cast_rk_eq (M.isRkFinite_set B), ← M.cast_rank_eq] at this
      exact Nat.cast_injective this
    have hr_le_h : M.rank ≤ h := by
      calc M.rank = M.rk B := hBrk.symm
        _ ≤ M.rk (M.closure X) := M.rk_mono hBsub
        _ = M.rk X := M.rk_closure_eq X
        _ = h := hXrk
    have hh_eq : h = M.rank := le_antisymm hhr hr_le_h
    have hclX_eq : M.closure X = M.E := by
      refine le_antisymm (M.closure_subset_ground X) ?_
      have hclB : M.closure B = M.E := by
        simpa using (isFaultTolerantSpanning_iff_closure.mp hB.spanning).2 ∅ (empty_subset B)
          (by simp)
      rw [← hclB]
      exact (M.closure_subset_closure hBsub).trans_eq (M.closure_closure X)
    have hkr_le_X : ((k + M.rank : ℕ) : ℕ∞) ≤ X.encard := by
      rw [← hXfin.cast_ncard_eq, Nat.cast_le]
      have h1 : k + M.rank ≤ (k + 1) * M.rank := by
        calc k + M.rank = k * 1 + M.rank := by rw [Nat.mul_one]
          _ ≤ k * M.rank + M.rank := Nat.add_le_add_right (Nat.mul_le_mul_left k hr) M.rank
          _ = (k + 1) * M.rank := by rw [Nat.add_mul, Nat.one_mul]
      omega
    obtain ⟨B', hB'X, hB'enc⟩ := exists_subset_encard_eq hkr_le_X
    have hB'fin : B'.Finite := hXfin.subset hB'X
    have hB'ncard : B'.ncard = k + M.rank := by
      rw [← hB'fin.cast_ncard_eq] at hB'enc
      exact Nat.cast_injective hB'enc
    have hB'unif : IsUniformSet M M.rank B' := by
      rw [← hh_eq]
      exact hX.subset_isUniformSet hB'X (by rw [hB'enc]; exact Nat.cast_le.mpr (by omega))
    have hB'ftb : IsFaultTolerantBasis M k B' :=
      (isFaultTolerantBasis_iff_isUniformSet_of_card_eq hr (hB'X.trans hXE) hB'ncard).mpr hB'unif
    refine ⟨B', hB'ftb, ?_, fun _ hmem ↦ hB'X hmem.1⟩
    rw [hclX_eq, sdiff_eq_empty.mpr hB.subset_ground, sdiff_eq_empty.mpr hB'ftb.subset_ground]
  -- Case 2: `B \ M.closure X` is nonempty.
  · let P : Set α → Prop :=
      fun B' ↦ IsFaultTolerantBasis M k B' ∧ B \ M.closure X = B' \ M.closure X
    let S : Set ℕ := {n | ∃ B', P B' ∧ (B' ∩ (M.closure X \ X)).ncard = n}
    have hSne : S.Nonempty := ⟨(B ∩ (M.closure X \ X)).ncard, B, ⟨hB, rfl⟩, rfl⟩
    obtain ⟨B', ⟨hB'ftb, hB'out⟩, hB'min_eq⟩ := Nat.find_spec hSne
    have hB'min : ∀ B'', P B'' →
        (B' ∩ (M.closure X \ X)).ncard ≤ (B'' ∩ (M.closure X \ X)).ncard := fun B'' hB'' ↦ by
      rw [hB'min_eq]
      exact Nat.find_min' hSne ⟨B'', hB'', rfl⟩
    refine ⟨B', hB'ftb, hB'out, ?_⟩
    by_contra hnot_sub
    obtain ⟨x, ⟨hxB', hxclX⟩, hxnotX⟩ := not_subset.mp hnot_sub
    have hB'fin : B'.Finite := M.ground_finite.subset hB'ftb.subset_ground
    have hB'bounds := faultTolerantBasis_card_bounds hr hB'ftb
    let Y : Set α := B' \ {x}
    have hYsub : Y ⊆ B' := sdiff_subset
    have hYfin : Y.Finite := hB'fin.subset hYsub
    have hYcard : Y.ncard + 1 = B'.ncard := by
      have := ncard_sdiff_add_ncard_eq' (singleton_subset_iff.mpr hxB') hB'fin
      simpa [Y] using this
    have hYle : Y.ncard ≤ (k + 1) * M.rank - 1 := by omega
    let ℱ : Set (Set α) := {F | F ⊆ Y ∧ F.encard ≤ k ∧ M.rk (Y \ F) < M.rank}
    -- For each `F ∈ ℱ`, `M.rk (Y \ F) = M.rank - 1` and `Y \ F` has a basis `Z_F ⊆ Y`.
    have hF_rk : ∀ F ∈ ℱ, M.rk (Y \ F) = M.rank - 1 := by
      intro F ⟨hFY, hFk, hFlt⟩
      have hB'F : B' \ F = insert x (Y \ F) := by
        ext z
        simp only [Y, mem_sdiff, mem_insert_iff, mem_singleton_iff]
        constructor
        · intro ⟨hzB', hzF⟩
          by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr ⟨⟨hzB', hzx⟩, hzF⟩
        · rintro (rfl | ⟨⟨hzB', _⟩, hzF⟩)
          · exact ⟨hxB', fun hxF ↦ (hFY hxF).2 rfl⟩
          · exact ⟨hzB', hzF⟩
      have hFull : M.rk (B' \ F) = M.rank :=
        (isFaultTolerantSpanning_iff_rk.mp hB'ftb.spanning).2 F (hFY.trans hYsub) hFk
      have hstep : M.rk (B' \ F) ≤ M.rk (Y \ F) + 1 := by
        rw [hB'F]
        exact M.rk_insert_le (M.isRkFinite_set _) x
      omega
    -- Collect all `(r - 1)`-subsets `Z ⊆ Y` whose closure agrees with some `M.closure (Y \ F)`.
    let 𝒵 : Finset (Finset α) :=
      (hYfin.toFinset.powersetCard (M.rank - 1)).filter
        (fun Z ↦ ∃ F ∈ ℱ, M.closure (Z : Set α) = M.closure (Y \ F))
    have hF_has_Z : ∀ F ∈ ℱ, ∃ Z ∈ 𝒵, M.closure (Z : Set α) = M.closure (Y \ F) := by
      intro F hF
      have hsub_ground : Y \ F ⊆ M.E := sdiff_subset.trans (hYsub.trans hB'ftb.subset_ground)
      obtain ⟨Z, hZ⟩ := M.exists_isBasis (Y \ F) hsub_ground
      have hZsubY : Z ⊆ Y := hZ.subset.trans sdiff_subset
      have hZfin : Z.Finite := hYfin.subset hZsubY
      have hZcard : Z.ncard = M.rank - 1 := by
        rw [← hZ.rk_eq_ncard, hF_rk F hF]
      refine ⟨hZfin.toFinset, ?_, ?_⟩
      · simp only [𝒵, Finset.mem_filter, Finset.mem_powersetCard, Finite.coe_toFinset]
        refine ⟨⟨fun z hz ↦ hYfin.mem_toFinset.mpr (hZsubY (hZfin.mem_toFinset.mp hz)), ?_⟩,
          F, hF, hZ.closure_eq_closure⟩
        rw [← ncard_coe_finset, Finite.coe_toFinset, hZcard]
      · rw [Finite.coe_toFinset]
        exact hZ.closure_eq_closure
    have h𝒵_card : 𝒵.card ≤ ((k + 1) * M.rank) ^ (M.rank - 1) := by
      have h1 : 𝒵.card ≤ (hYfin.toFinset.powersetCard (M.rank - 1)).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_powersetCard] at h1
      have h2 : hYfin.toFinset.card = Y.ncard := by
        rw [← ncard_coe_finset, Finite.coe_toFinset]
      rw [h2] at h1
      calc 𝒵.card ≤ Y.ncard.choose (M.rank - 1) := h1
        _ ≤ Y.ncard ^ (M.rank - 1) := nat_choose_le_pow _ _
        _ ≤ ((k + 1) * M.rank) ^ (M.rank - 1) := Nat.pow_le_pow_left (by omega) _
    -- Each `Z ∈ 𝒵` satisfies `(M.closure Z ∩ X).ncard ≤ h - 1`.
    have hZ_inter : ∀ Z ∈ 𝒵, (M.closure (Z : Set α) ∩ X).ncard ≤ h - 1 := by
      intro Z hZ
      simp only [𝒵, Finset.mem_filter] at hZ
      obtain ⟨_, F, hF, hZcl⟩ := hZ
      by_contra hgt
      push Not at hgt
      have hge : (h : ℕ∞) ≤ (M.closure (Z : Set α) ∩ X).encard := by
        have hfin : (M.closure (Z : Set α) ∩ X).Finite := hXfin.subset inter_subset_right
        rw [← hfin.cast_ncard_eq]
        exact Nat.cast_le.mpr (by omega)
      have hcl_eq : M.closure (M.closure (Z : Set α) ∩ X) = M.closure X :=
        hX.closure_eq_of_subset inter_subset_right hge
      have hclX_sub : M.closure X ⊆ M.closure (Z : Set α) := by
        rw [← hcl_eq]
        exact (M.closure_subset_closure inter_subset_left).trans_eq (M.closure_closure _)
      have hx_in_cl : x ∈ M.closure (Y \ F) := hZcl ▸ hclX_sub hxclX
      have hB'F_sub : B' \ F ⊆ M.closure (Y \ F) := by
        intro z ⟨hzB', hzF⟩
        by_cases hzx : z = x
        · exact hzx ▸ hx_in_cl
        · exact M.subset_closure (Y \ F) (sdiff_subset.trans (hYsub.trans hB'ftb.subset_ground))
            ⟨⟨hzB', hzx⟩, hzF⟩
      have hFull : M.rk (B' \ F) = M.rank :=
        (isFaultTolerantSpanning_iff_rk.mp hB'ftb.spanning).2 F (hF.1.trans hYsub) hF.2.1
      have hle : M.rk (B' \ F) ≤ M.rk (Y \ F) := by
        calc M.rk (B' \ F) ≤ M.rk (M.closure (Y \ F)) := M.rk_mono hB'F_sub
          _ = M.rk (Y \ F) := M.rk_closure_eq _
      have hlt : M.rk (Y \ F) < M.rank := hF.2.2
      omega
    -- Counting argument: there exists `y ∈ X \ B'` outside `M.closure Z` for all `Z ∈ 𝒵`.
    let bad : Finset α :=
      𝒵.biUnion fun Z ↦ hXfin.toFinset.filter (fun y ↦ y ∈ M.closure (Z : Set α))
    have hbad_card : bad.card ≤ (h - 1) * ((k + 1) * M.rank) ^ (M.rank - 1) := by
      calc bad.card
          ≤ ∑ Z ∈ 𝒵, (hXfin.toFinset.filter (fun y ↦ y ∈ M.closure (Z : Set α))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _Z ∈ 𝒵, (h - 1) := by
            refine Finset.sum_le_sum fun Z hZ ↦ ?_
            have hEq : (hXfin.toFinset.filter (fun y ↦ y ∈ M.closure (Z : Set α)) : Set α) =
                M.closure (Z : Set α) ∩ X := by
              ext y; simp [and_comm]
            rw [← ncard_coe_finset, hEq]
            exact hZ_inter Z hZ
        _ = 𝒵.card * (h - 1) := by simp
        _ ≤ ((k + 1) * M.rank) ^ (M.rank - 1) * (h - 1) := Nat.mul_le_mul_right _ h𝒵_card
        _ = (h - 1) * ((k + 1) * M.rank) ^ (M.rank - 1) := Nat.mul_comm _ _
    have hB'X_lt : (B' ∩ X).ncard ≤ (k + 1) * M.rank - 1 := by
      have hsub : B' ∩ X ⊆ Y := fun z ⟨hzB', hzX⟩ ↦ ⟨hzB', fun hzx ↦ hxnotX (hzx ▸ hzX)⟩
      exact (ncard_le_ncard hsub hYfin).trans hYle
    have hXdiff_card : (h - 1) * ((k + 1) * M.rank) ^ (M.rank - 1) + 1 ≤ (X \ B').ncard := by
      have hadd := ncard_sdiff_add_ncard_eq' (inter_subset_right (s := B') (t := X)) hXfin
      have hEq : X \ (B' ∩ X) = X \ B' := by ext z; simp
      rw [hEq] at hadd
      have hpos : 1 ≤ (k + 1) * M.rank := by
        have : 1 * 1 ≤ (k + 1) * M.rank := Nat.mul_le_mul (Nat.succ_pos k) hr
        omega
      omega
    have hgood_nonempty : ((hXfin.toFinset \ hB'fin.toFinset) \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : hXfin.toFinset \ hB'fin.toFinset ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle : (hXfin.toFinset \ hB'fin.toFinset).card ≤ bad.card := Finset.card_le_card hsub
      have hEq : ((hXfin.toFinset \ hB'fin.toFinset : Finset α) : Set α) = X \ B' := by
        ext z; simp
      rw [← ncard_coe_finset, hEq] at hle
      omega
    obtain ⟨y, hy⟩ := hgood_nonempty
    simp only [Finset.mem_sdiff, Finite.mem_toFinset] at hy
    obtain ⟨⟨hyX, hynotB'⟩, hynotbad⟩ := hy
    have hy_not_cl : ∀ F ∈ ℱ, y ∉ M.closure (Y \ F) := by
      intro F hF hycl
      obtain ⟨Z, hZ𝒵, hZcl⟩ := hF_has_Z F hF
      apply hynotbad
      simp only [bad, Finset.mem_biUnion, Finset.mem_filter, Finite.mem_toFinset]
      exact ⟨Z, hZ𝒵, hyX, hZcl.symm ▸ hycl⟩
    -- Define `B* = insert y Y = (B' \ {x}) ∪ {y}` to contradict minimality of `B'`.
    let Bstar : Set α := insert y Y
    have hBstar_sub : Bstar ⊆ M.E :=
      insert_subset (hXE hyX) (hYsub.trans hB'ftb.subset_ground)
    have hBstar_fin : Bstar.Finite := hYfin.insert y
    have hy_not_Y : y ∉ Y := fun hyY ↦ hynotB' hyY.1
    have hBstar_card : Bstar.ncard = B'.ncard := by
      rw [ncard_insert_of_notMem hy_not_Y hYfin, hYcard]
    have hBstar_out : B \ M.closure X = Bstar \ M.closure X := by
      rw [hB'out]
      ext z
      simp only [Bstar, Y, mem_sdiff, mem_insert_iff, mem_singleton_iff]
      have hyclX : y ∈ M.closure X := M.subset_closure X hXE hyX
      constructor
      · intro ⟨hzB', hzncl⟩
        exact ⟨Or.inr ⟨hzB', fun hzx ↦ hzncl (hzx ▸ hxclX)⟩, hzncl⟩
      · rintro ⟨rfl | ⟨hzB', _⟩, hzncl⟩
        · exact (hzncl hyclX).elim
        · exact ⟨hzB', hzncl⟩
    have hBstar_sp : IsFaultTolerantSpanning M k Bstar := by
      rw [isFaultTolerantSpanning_iff_rk]
      refine ⟨hBstar_sub, fun F hFBstar hFk ↦ ?_⟩
      by_cases hyF : y ∈ F
      · let F' : Set α := insert x (F \ {y})
        have hF'sub : F' ⊆ B' := by
          refine insert_subset hxB' fun z ⟨hzF, hzy⟩ ↦ ?_
          rcases hFBstar hzF with rfl | hzY
          · exact (hzy rfl).elim
          · exact hzY.1
        have hFfin : F.Finite := hBstar_fin.subset hFBstar
        have hF'enc : F'.encard ≤ k := by
          have hy_not_diff : y ∉ F \ {y} := fun h ↦ h.2 rfl
          have h1 : (F \ {y}).encard + 1 = F.encard := by
            rw [← encard_insert_of_notMem hy_not_diff, insert_sdiff_singleton,
              insert_eq_of_mem hyF]
          have h2 : F'.encard ≤ (F \ {y}).encard + 1 := encard_insert_le _ _
          exact (h2.trans_eq h1).trans hFk
        have hdiff_eq : Bstar \ F = B' \ F' := by
          ext z
          simp only [Bstar, Y, F', mem_sdiff, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | ⟨hzB', hzx⟩, hzF⟩
            · exact (hzF hyF).elim
            · exact ⟨hzB', fun h ↦ h.elim hzx (fun h' ↦ hzF h'.1)⟩
          · rintro ⟨hzB', hnotF'⟩
            have hzx : z ≠ x := fun h ↦ hnotF' (Or.inl h)
            have hznotF : z ∉ F := by
              intro hzF
              by_cases hzy : z = y
              · exact hynotB' (hzy ▸ hzB')
              · exact hnotF' (Or.inr ⟨hzF, hzy⟩)
            exact ⟨Or.inr ⟨hzB', hzx⟩, hznotF⟩
        rw [hdiff_eq]
        exact (isFaultTolerantSpanning_iff_rk.mp hB'ftb.spanning).2 F' hF'sub hF'enc
      · have hFY : F ⊆ Y := fun z hzF ↦ (hFBstar hzF).resolve_left (fun hzy ↦ hyF (hzy ▸ hzF))
        have hdiff_eq : Bstar \ F = insert y (Y \ F) := by
          ext z
          simp only [Bstar, mem_sdiff, mem_insert_iff]
          constructor
          · rintro ⟨rfl | hzY, hzF⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hzY, hzF⟩
          · rintro (rfl | ⟨hzY, hzF⟩)
            · exact ⟨Or.inl rfl, hyF⟩
            · exact ⟨Or.inr hzY, hzF⟩
        rw [hdiff_eq]
        by_cases hrk_eq : M.rk (Y \ F) = M.rank
        · exact le_antisymm (M.rk_le_rank _) (hrk_eq ▸ M.rk_mono (subset_insert y _))
        · have hFmem : F ∈ ℱ := ⟨hFY, hFk, lt_of_le_of_ne (M.rk_le_rank _) hrk_eq⟩
          have hy_ncl : y ∈ M.E \ M.closure (Y \ F) := ⟨hXE hyX, hy_not_cl F hFmem⟩
          have heRk : M.eRk (insert y (Y \ F)) = M.eRk (Y \ F) + 1 :=
            M.eRk_insert_eq_add_one hy_ncl
          rw [← M.cast_rk_eq (M.isRkFinite_set _), ← M.cast_rk_eq (M.isRkFinite_set _),
            ← Nat.cast_one, ← Nat.cast_add] at heRk
          have hrk_add : M.rk (insert y (Y \ F)) = M.rk (Y \ F) + 1 := Nat.cast_injective heRk
          have hrkY := hF_rk F hFmem
          omega
    have hBstar_ftb : IsFaultTolerantBasis M k Bstar := by
      refine isFaultTolerantBasis_iff.mpr ⟨hBstar_sp, fun B'' hB'' ↦ ?_⟩
      have hcard_eq : Bstar.encard = B'.encard := by
        rw [← hBstar_fin.cast_ncard_eq, ← hB'fin.cast_ncard_eq, hBstar_card]
      rw [hcard_eq]
      exact (isFaultTolerantBasis_iff.mp hB'ftb).2 B'' hB''
    have hstrict : (Bstar ∩ (M.closure X \ X)).ncard < (B' ∩ (M.closure X \ X)).ncard := by
      have hEq : Bstar ∩ (M.closure X \ X) = (B' ∩ (M.closure X \ X)) \ {x} := by
        ext z
        simp only [Bstar, Y, mem_inter_iff, mem_sdiff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | ⟨hzB', hzx⟩, hzcl, hznX⟩
          · exact (hznX hyX).elim
          · exact ⟨⟨hzB', hzcl, hznX⟩, hzx⟩
        · rintro ⟨⟨hzB', hzcl, hznX⟩, hzx⟩
          exact ⟨Or.inr ⟨hzB', hzx⟩, hzcl, hznX⟩
      rw [hEq]
      have hfinS : (B' ∩ (M.closure X \ X)).Finite := hB'fin.subset inter_subset_left
      have hxS : x ∈ B' ∩ (M.closure X \ X) := ⟨hxB', hxclX, hxnotX⟩
      have hss : (B' ∩ (M.closure X \ X)) \ {x} ⊂ B' ∩ (M.closure X \ X) :=
        ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h ↦ by
          have : x ∈ (B' ∩ (M.closure X \ X)) \ {x} := h.symm ▸ hxS
          exact this.2 rfl⟩
      exact ncard_lt_ncard hss hfinS
    exact hstrict.not_ge (hB'min Bstar ⟨hBstar_ftb, hBstar_out⟩)

end Papers.arxiv_2506_22010
