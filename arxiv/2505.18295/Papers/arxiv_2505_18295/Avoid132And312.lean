module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Stack-sorting preimages and
   0-1-trees", arXiv:2505.18295v5, https://arxiv.org/abs/2505.18295v5, DOI:
   https://doi.org/10.46298/dmtcs.16393. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarBinaryTree.ZeroOneTree
public import Mathlib.Data.Finset.Interval
public import Papers.arxiv_2505_18295.PermutationDecomposition

/-!
# Stack-Sorting Preimage of $\mathrm{Av}_n(132, 312)$ and Boolean-Catalan Enumeration

This module formalizes Section 3 of Miklós Bóna, *Stack-sorting preimages and 0-1 trees*
(`arXiv:2505.18295v5`, DMTCS vol. 28:1, 2026), proving that the preimage
$s^{-1}(\mathrm{Av}_n(132, 312))$ under West's stack-sorting map $s$ is enumerated by the
Boolean-Catalan numbers $a_n$ (`Nat.booleanCatalan`).

## Main declarations

- `Papers.arxiv_2505_18295.stackPreimage132And312`: the finite set
  $s^{-1}(\mathrm{Av}_n(132, 312)) \subseteq S_n$.
- `Papers.arxiv_2505_18295.bSeq`: the cardinality $b_n = |s^{-1}(\mathrm{Av}_n(132, 312))|$ for
  $n \ge 1$, with $b_0 = 0$.
- `Papers.arxiv_2505_18295.bSeq_zero`, `Papers.arxiv_2505_18295.bSeq_one`,
  `Papers.arxiv_2505_18295.bSeq_two`, `Papers.arxiv_2505_18295.bSeq_three`: initial values
  $b_0 = 0$, $b_1 = 1$, $b_2 = 2$, $b_3 = 6$.
- `Papers.arxiv_2505_18295.bSeq_recurrence`: the quadratic convolution recurrence
  $$b_n = 2 b_{n - 1} + 2 \sum_{i = 2}^{n - 1} b_{i - 1} b_{n - i} \qquad (n \ge 2).$$
- `Papers.arxiv_2505_18295.bSeq_eq_booleanCatalan`: equality $b_n = a_n$ for all $n \ge 0$.
- `Papers.arxiv_2505_18295.example32PermMin`, `Papers.arxiv_2505_18295.example32PermMax`:
  the two $S_{10}$ gluing witnesses for Example 3.2 ($s(\ell) = 2134$, $s(r) = 32145$).

## Source correspondence

Corresponds to Section 3 of `0-1-trees_final-post.tex`:
- Theorem 3.1 (Equation (1)): `bSeq_recurrence` and `bSeq_eq_booleanCatalan`.
- Example 3.2 and Figure 3:
  `example32PermMin`, `example32PermMax`, `example32PermMin_stackSort_toList`,
  `example32PermMax_stackSort_toList`, `example32PermMin_mem_stackPreimage`,
  `example32PermMax_mem_stackPreimage`, and `example32PermMin_ne_example32PermMax`.
-/

@[expose] public section

namespace Papers.arxiv_2505_18295

open Equiv

/-! ### Stack-sorting preimage $s^{-1}(\mathrm{Av}_n(132, 312))$ and initial values -/

/-- The preimage $s^{-1}(\mathrm{Av}_n(132, 312))$ of $\mathrm{Av}_n(132, 312)$ under West's
stack-sorting map. -/
def stackPreimage132And312 (n : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun ω ↦ ω.stackSort ∈ avoids132And312 n

/-- The sequence $b_n = |s^{-1}(\mathrm{Av}_n(132, 312))|$ for $n \ge 1$, with $b_0 = 0$. -/
def bSeq : ℕ → ℕ
  | 0 => 0
  | n + 1 => (stackPreimage132And312 (n + 1)).card

@[simp, grind =]
theorem mem_stackPreimage132And312_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω ∈ stackPreimage132And312 n ↔ ω.stackSort ∈ avoids132And312 n := by
  simp [stackPreimage132And312]

@[simp, grind =]
theorem bSeq_zero : bSeq 0 = 0 := rfl

@[simp, grind =]
theorem bSeq_succ (n : ℕ) : bSeq (n + 1) = (stackPreimage132And312 (n + 1)).card := rfl

theorem bSeq_def {n : ℕ} (hn : 1 ≤ n) : bSeq n = (stackPreimage132And312 n).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm]; rfl

@[grind =]
theorem bSeq_one : bSeq 1 = 1 := by
  have huniv : stackPreimage132And312 1 = Finset.univ := by
    ext ω
    simp only [mem_stackPreimage132And312_iff, mem_avoids132And312_iff, Finset.mem_univ, iff_true]
    exact ⟨Perm.avoidsPattern_of_lt _ (by decide), Perm.avoidsPattern_of_lt _ (by decide)⟩
  rw [bSeq_succ, huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_one]

@[grind =]
theorem bSeq_two : bSeq 2 = 2 := by
  have huniv : stackPreimage132And312 2 = Finset.univ := by
    ext ω
    simp only [mem_stackPreimage132And312_iff, mem_avoids132And312_iff, Finset.mem_univ, iff_true]
    exact ⟨Perm.avoidsPattern_of_lt _ (by decide), Perm.avoidsPattern_of_lt _ (by decide)⟩
  rw [bSeq_succ, huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

@[grind =]
theorem bSeq_three : bSeq 3 = 6 := by
  have huniv : stackPreimage132And312 3 = Finset.univ := by
    ext ω
    simp only [mem_stackPreimage132And312_iff, Finset.mem_univ, iff_true]
    rw [mem_avoids132And312_iff_lrMax_or_lrMin]
    intro k
    fin_cases k
    · exact Or.inl (isLRMax_zero (by decide) _)
    · rcases le_total (ω.stackSort 0) (ω.stackSort 1) with h01 | h10
      · left
        intro j hj
        fin_cases j
        · exact h01
        · exact le_rfl
        · simp at hj
      · right
        intro j hj
        fin_cases j
        · exact h10
        · exact le_rfl
        · simp at hj
    · left
      have hlast : ω.stackSort 2 = 2 := by
        have hpos : ω (ω.symm 2) = 2 := ω.apply_symm_apply 2
        have hlist : ∀ L R : List (Fin 3),
            (∀ x ∈ L, x < (2 : Fin 3)) → (∀ x ∈ R, x < (2 : Fin 3)) →
            List.ofFn ω = L ++ (2 : Fin 3) :: R →
            ω.stackSort 2 = 2 := by
          intro L R hL hR heq
          have hss : (List.ofFn ω).stackSort = L.stackSort ++ R.stackSort ++ [2] := by
            rw [heq]
            exact List.stackSort_append_max_append L R 2 hL (fun x hx ↦ (hR x hx).le)
          have h3 : (L.stackSort ++ R.stackSort ++ [2]).length = 3 := by
            rw [← hss, List.length_stackSort, List.length_ofFn]
          simp only [List.length_append, List.length_stackSort, List.length_singleton] at h3
          have hget : (List.ofFn ω.stackSort)[2] = (L.stackSort ++ R.stackSort ++ [2])[2]'(by
              simp; omega) := by
            have hof : List.ofFn ω.stackSort = L.stackSort ++ R.stackSort ++ [2] := by
              rw [List.ofFn_eq_map, Perm.map_finRange_stackSort, ← List.ofFn_eq_map, hss]
            simp only [hof]
          rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega)] at hget
          simp only [List.length_append, List.length_stackSort] at hget
          have hsub : 2 - (L.length + R.length) = 0 := by omega
          simp only [hsub, List.getElem_singleton] at hget
          exact hget
        rcases h0 : ω.symm 2 with ⟨_ | _ | _ | v, hv⟩
        · have hw0 : ω 0 = 2 := by simpa [h0] using hpos
          refine hlist [] [ω 1, ω 2] (by simp) ?_ ?_
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · have hne : ω 1 ≠ ω 0 := ω.injective.ne (by decide)
              rw [hw0] at hne; have := (ω 1).isLt; omega
            · have hne : ω 2 ≠ ω 0 := ω.injective.ne (by decide)
              rw [hw0] at hne; have := (ω 2).isLt; omega
          · apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.length_ofFn] at hi1
            rcases i with _ | _ | _ | i <;> simp_all
        · have hw1 : ω 1 = 2 := by simpa [h0] using hpos
          refine hlist [ω 0] [ω 2] ?_ ?_ ?_
          · intro x hx
            simp only [List.mem_singleton] at hx; subst hx
            have hne : ω 0 ≠ ω 1 := ω.injective.ne (by decide)
            rw [hw1] at hne; have := (ω 0).isLt; omega
          · intro x hx
            simp only [List.mem_singleton] at hx; subst hx
            have hne : ω 2 ≠ ω 1 := ω.injective.ne (by decide)
            rw [hw1] at hne; have := (ω 2).isLt; omega
          · apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.length_ofFn] at hi1
            rcases i with _ | _ | _ | i <;> simp_all
        · have hw2 : ω 2 = 2 := by simpa [h0] using hpos
          refine hlist [ω 0, ω 1] [] ?_ (by simp) ?_
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · have hne : ω 0 ≠ ω 2 := ω.injective.ne (by decide)
              rw [hw2] at hne; have := (ω 0).isLt; omega
            · have hne : ω 1 ≠ ω 2 := ω.injective.ne (by decide)
              rw [hw2] at hne; have := (ω 1).isLt; omega
          · apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp only [List.length_ofFn] at hi1
            rcases i with _ | _ | _ | i <;> simp_all
        · omega
      intro j _
      change ω.stackSort j ≤ ω.stackSort 2
      rw [hlast]
      exact Fin.le_last _
  rw [bSeq_succ, huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

/-! ### Characterization of glued permutations in $s^{-1}(\mathrm{Av}_{m + 1}(132, 312))$ -/

private theorem mem_stackPreimage_gluePerm_iff {m : ℕ} (pos : Fin (m + 1)) {S : Finset (Fin m)}
    (hS : S.card = pos.val) (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) :
    gluePerm pos hS ℓ r ∈ stackPreimage132And312 (m + 1) ↔
      ℓ ∈ stackPreimage132And312 pos.val ∧
        ∀ j : Fin (m - pos.val),
          (IsLRMax r.stackSort j ∧
            ∀ s ∈ S, s < (Sᶜ).orderEmbOfFin (card_compl_fin hS) (r.stackSort j)) ∨
          (IsLRMin r.stackSort j ∧
            ∀ s ∈ S, (Sᶜ).orderEmbOfFin (card_compl_fin hS) (r.stackSort j) < s) := by
  set p := gluePerm pos hS ℓ r
  rw [mem_stackPreimage132And312_iff, mem_avoids132And312_iff_lrMax_or_lrMin,
    mem_stackPreimage132And312_iff, mem_avoids132And312_iff_lrMax_or_lrMin]
  have hleft_iff :
      (∀ k : Fin (m + 1), k.val < pos.val → IsLRMax p.stackSort k ∨ IsLRMin p.stackSort k) ↔
        ∀ i : Fin pos.val, IsLRMax ℓ.stackSort i ∨ IsLRMin ℓ.stackSort i := by
    constructor
    · intro h i
      have hk : (⟨i.val, by have := pos.isLt; omega⟩ : Fin (m + 1)).val < pos.val := i.isLt
      rcases h ⟨i.val, by have := pos.isLt; omega⟩ hk with hmax | hmin
      · left
        intro i' hi'
        have hle := hmax ⟨i'.val, by have := pos.isLt; omega⟩ hi'
        rw [gluePerm_stackSort_apply_lt pos hS ℓ r (k := ⟨i.val, _⟩) hk,
          gluePerm_stackSort_apply_lt pos hS ℓ r (k := ⟨i'.val, _⟩) i'.isLt] at hle
        exact (strictMono_leftEmb S hS).le_iff_le.mp hle
      · right
        intro i' hi'
        have hle := hmin ⟨i'.val, by have := pos.isLt; omega⟩ hi'
        rw [gluePerm_stackSort_apply_lt pos hS ℓ r (k := ⟨i.val, _⟩) hk,
          gluePerm_stackSort_apply_lt pos hS ℓ r (k := ⟨i'.val, _⟩) i'.isLt] at hle
        exact (strictMono_leftEmb S hS).le_iff_le.mp hle
    · intro h k hk
      rcases h ⟨k.val, hk⟩ with hmax | hmin
      · left
        intro k' hk'
        have hk'_lt : k'.val < pos.val := Nat.lt_of_le_of_lt hk' hk
        rw [gluePerm_stackSort_apply_lt pos hS ℓ r hk,
          gluePerm_stackSort_apply_lt pos hS ℓ r hk'_lt]
        exact (strictMono_leftEmb S hS).monotone (hmax ⟨k'.val, hk'_lt⟩ hk')
      · right
        intro k' hk'
        have hk'_lt : k'.val < pos.val := Nat.lt_of_le_of_lt hk' hk
        rw [gluePerm_stackSort_apply_lt pos hS ℓ r hk,
          gluePerm_stackSort_apply_lt pos hS ℓ r hk'_lt]
        exact (strictMono_leftEmb S hS).monotone (hmin ⟨k'.val, hk'_lt⟩ hk')
  have hmid_max_iff : ∀ j : Fin (m - pos.val),
      IsLRMax p.stackSort ⟨pos.val + j.val, by have := pos.isLt; omega⟩ ↔
        IsLRMax r.stackSort j ∧
          ∀ s ∈ S, s < (Sᶜ).orderEmbOfFin (card_compl_fin hS) (r.stackSort j) := by
    intro j
    have hk1 : pos.val ≤ (⟨pos.val + j.val, by have := pos.isLt; omega⟩ : Fin (m + 1)).val := by
      dsimp; omega
    have hk2 : (⟨pos.val + j.val, by have := pos.isLt; omega⟩ : Fin (m + 1)).val < m := by
      dsimp; omega
    have hsub : (⟨pos.val + j.val - pos.val, by omega⟩ : Fin (m - pos.val)) = j :=
      Fin.ext (by dsimp; omega)
    constructor
    · intro hmax
      refine ⟨fun j' hj' ↦ ?_, fun s hs ↦ ?_⟩
      · have hle := hmax ⟨pos.val + j'.val, by have := pos.isLt; omega⟩
          (Fin.le_def.mpr (by dsimp; exact Nat.add_le_add_left hj' _))
        rw [gluePerm_stackSort_apply_mid pos hS ℓ r hk1 hk2, hsub,
          gluePerm_stackSort_apply_mid pos hS ℓ r (k := ⟨pos.val + j'.val, _⟩)
            (by dsimp; omega) (by dsimp; omega)] at hle
        have hsub' : (⟨pos.val + j'.val - pos.val, by omega⟩ : Fin (m - pos.val)) = j' :=
          Fin.ext (by dsimp; omega)
        rw [hsub'] at hle
        exact (strictMono_rightEmb S hS).le_iff_le.mp hle
      · have hs_img : s ∈ Finset.univ.image (S.orderEmbOfFin hS) := by
          rw [Finset.image_orderEmbOfFin_univ]; exact hs
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs_img
        let i := ℓ.stackSort.symm a
        have hle := hmax ⟨i.val, by have := pos.isLt; omega⟩
          (Fin.le_def.mpr (by dsimp; have := i.isLt; omega))
        rw [gluePerm_stackSort_apply_lt pos hS ℓ r (k := ⟨i.val, _⟩) i.isLt,
          gluePerm_stackSort_apply_mid pos hS ℓ r hk1 hk2, hsub] at hle
        have ha : ℓ.stackSort ⟨i.val, i.isLt⟩ = a := ℓ.stackSort.apply_symm_apply a
        rw [ha] at hle
        have hlt_or_eq := lt_or_eq_of_le (Fin.castSucc_le_castSucc_iff.mp hle)
        rcases hlt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          have hmem1 := S.orderEmbOfFin_mem hS a
          have hmem2 := (Sᶜ).orderEmbOfFin_mem (card_compl_fin hS) (r.stackSort j)
          rw [← heq, Finset.mem_compl] at hmem2
          exact hmem2 hmem1
    · rintro ⟨hmax_r, hgt_S⟩ k' hk'
      rw [gluePerm_stackSort_apply_mid pos hS ℓ r hk1 hk2, hsub]
      by_cases hk'_lt : k'.val < pos.val
      · rw [gluePerm_stackSort_apply_lt pos hS ℓ r hk'_lt]
        exact (Fin.castSucc_lt_castSucc_iff.mpr (hgt_S _ (S.orderEmbOfFin_mem hS _))).le
      · have hk'_ge : pos.val ≤ k'.val := by omega
        have hk'_le : k'.val ≤ pos.val + j.val := hk'
        have hk'_lt_m : k'.val < m := by omega
        rw [gluePerm_stackSort_apply_mid pos hS ℓ r hk'_ge hk'_lt_m]
        exact (strictMono_rightEmb S hS).monotone
          (hmax_r ⟨k'.val - pos.val, by omega⟩ (Fin.le_def.mpr (by dsimp; omega)))
  have hmid_min_iff : ∀ j : Fin (m - pos.val),
      IsLRMin p.stackSort ⟨pos.val + j.val, by have := pos.isLt; omega⟩ ↔
        IsLRMin r.stackSort j ∧
          ∀ s ∈ S, (Sᶜ).orderEmbOfFin (card_compl_fin hS) (r.stackSort j) < s := by
    intro j
    have hk1 : pos.val ≤ (⟨pos.val + j.val, by have := pos.isLt; omega⟩ : Fin (m + 1)).val := by
      dsimp; omega
    have hk2 : (⟨pos.val + j.val, by have := pos.isLt; omega⟩ : Fin (m + 1)).val < m := by
      dsimp; omega
    have hsub : (⟨pos.val + j.val - pos.val, by omega⟩ : Fin (m - pos.val)) = j :=
      Fin.ext (by dsimp; omega)
    constructor
    · intro hmin
      refine ⟨fun j' hj' ↦ ?_, fun s hs ↦ ?_⟩
      · have hle := hmin ⟨pos.val + j'.val, by have := pos.isLt; omega⟩
          (Fin.le_def.mpr (by dsimp; exact Nat.add_le_add_left hj' _))
        rw [gluePerm_stackSort_apply_mid pos hS ℓ r hk1 hk2, hsub,
          gluePerm_stackSort_apply_mid pos hS ℓ r (k := ⟨pos.val + j'.val, _⟩)
            (by dsimp; omega) (by dsimp; omega)] at hle
        have hsub' : (⟨pos.val + j'.val - pos.val, by omega⟩ : Fin (m - pos.val)) = j' :=
          Fin.ext (by dsimp; omega)
        rw [hsub'] at hle
        exact (strictMono_rightEmb S hS).le_iff_le.mp hle
      · have hs_img : s ∈ Finset.univ.image (S.orderEmbOfFin hS) := by
          rw [Finset.image_orderEmbOfFin_univ]; exact hs
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs_img
        let i := ℓ.stackSort.symm a
        have hle := hmin ⟨i.val, by have := pos.isLt; omega⟩
          (Fin.le_def.mpr (by dsimp; have := i.isLt; omega))
        rw [gluePerm_stackSort_apply_lt pos hS ℓ r (k := ⟨i.val, _⟩) i.isLt,
          gluePerm_stackSort_apply_mid pos hS ℓ r hk1 hk2, hsub] at hle
        have ha : ℓ.stackSort ⟨i.val, i.isLt⟩ = a := ℓ.stackSort.apply_symm_apply a
        rw [ha] at hle
        have hlt_or_eq := lt_or_eq_of_le (Fin.castSucc_le_castSucc_iff.mp hle)
        rcases hlt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          have hmem1 := S.orderEmbOfFin_mem hS a
          have hmem2 := (Sᶜ).orderEmbOfFin_mem (card_compl_fin hS) (r.stackSort j)
          rw [heq, Finset.mem_compl] at hmem2
          exact hmem2 hmem1
    · rintro ⟨hmin_r, hlt_S⟩ k' hk'
      rw [gluePerm_stackSort_apply_mid pos hS ℓ r hk1 hk2, hsub]
      by_cases hk'_lt : k'.val < pos.val
      · rw [gluePerm_stackSort_apply_lt pos hS ℓ r hk'_lt]
        exact (Fin.castSucc_lt_castSucc_iff.mpr (hlt_S _ (S.orderEmbOfFin_mem hS _))).le
      · have hk'_ge : pos.val ≤ k'.val := by omega
        have hk'_le : k'.val ≤ pos.val + j.val := hk'
        have hk'_lt_m : k'.val < m := by omega
        rw [gluePerm_stackSort_apply_mid pos hS ℓ r hk'_ge hk'_lt_m]
        exact (strictMono_rightEmb S hS).monotone
          (hmin_r ⟨k'.val - pos.val, by omega⟩ (Fin.le_def.mpr (by dsimp; omega)))
  constructor
  · intro h
    refine ⟨hleft_iff.mp fun k hk ↦ h k, fun j ↦ ?_⟩
    rcases h ⟨pos.val + j.val, by have := pos.isLt; omega⟩ with hmax | hmin
    · exact Or.inl ((hmid_max_iff j).mp hmax)
    · exact Or.inr ((hmid_min_iff j).mp hmin)
  · rintro ⟨hL, hR⟩ k
    by_cases hk1 : k.val < pos.val
    · exact hleft_iff.mpr hL k hk1
    · by_cases hk2 : k.val < m
      · let j : Fin (m - pos.val) := ⟨k.val - pos.val, by omega⟩
        have hk_eq : (⟨pos.val + j.val, by have := pos.isLt; omega⟩ : Fin (m + 1)) = k :=
          Fin.ext (by dsimp [j]; omega)
        rw [← hk_eq]
        rcases hR j with hmax | hmin
        · exact Or.inl ((hmid_max_iff j).mpr hmax)
        · exact Or.inr ((hmid_min_iff j).mpr hmin)
      · have hklast : k = Fin.last m := Fin.ext (by have := k.isLt; simp [Fin.val_last]; omega)
        subst hklast
        left
        intro k' _
        rw [gluePerm_stackSort_apply_last]
        exact Fin.le_last _

private theorem orderEmbOfFin_compl_congr {m k : ℕ} {S₁ S₂ : Finset (Fin m)}
    (hS₁ : S₁.card = k) (hS₂ : S₂.card = k) (hS : S₁ = S₂) (a : Fin (m - k)) :
    (S₁ᶜ).orderEmbOfFin (card_compl_fin hS₁) a =
      (S₂ᶜ).orderEmbOfFin (card_compl_fin hS₂) a := by
  subst hS; rfl

private theorem two_choice_valueSet_iff {m : ℕ} {pos : Fin (m + 1)}
    (hposm : pos.val < m) {S : Finset (Fin m)} (hS : S.card = pos.val)
    (r : Perm (Fin (m - pos.val))) :
    (∀ j : Fin (m - pos.val),
      (IsLRMax r.stackSort j ∧
        ∀ s ∈ S, s < (Sᶜ).orderEmbOfFin (card_compl_fin hS) (r.stackSort j)) ∨
      (IsLRMin r.stackSort j ∧
        ∀ s ∈ S, (Sᶜ).orderEmbOfFin (card_compl_fin hS) (r.stackSort j) < s)) ↔
    r ∈ stackPreimage132And312 (m - pos.val) ∧
      (S = lrMinValueSet pos (r.stackSort ⟨0, by omega⟩) ∨
       S = lrMaxValueSet pos (r.stackSort ⟨0, by omega⟩)) := by
  let x₀ : Fin (m - pos.val) := r.stackSort ⟨0, by omega⟩
  let emb := (Sᶜ).orderEmbOfFin (card_compl_fin hS)
  rw [mem_stackPreimage132And312_iff, mem_avoids132And312_iff_lrMax_or_lrMin]
  constructor
  · intro h
    refine ⟨fun j ↦ (h j).elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1), ?_⟩
    rcases h ⟨0, by omega⟩ with ⟨_, hmax0⟩ | ⟨_, hmin0⟩
    · right
      refine eq_lrMaxValueSet_of_bounds hS x₀ hmax0 (fun z hz hzy s hs ↦ ?_)
      have hz_in : z ∈ Finset.univ.image emb := by
        rw [Finset.image_orderEmbOfFin_univ]; exact hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz_in
      let j := r.stackSort.symm x
      have hxj : r.stackSort j = x := r.stackSort.apply_symm_apply x
      have hx_lt : x < x₀ := emb.lt_iff_lt.mp hzy
      rcases h j with ⟨hmax_r, _⟩ | ⟨_, hmin_s⟩
      · exfalso
        have hle := hmax_r ⟨0, by omega⟩ (Nat.zero_le _)
        rw [hxj] at hle
        exact not_lt_of_ge hle hx_lt
      · rw [hxj] at hmin_s
        exact hmin_s s hs
    · left
      refine eq_lrMinValueSet_of_bounds hS x₀ hmin0 (fun z hz hzy s hs ↦ ?_)
      have hz_in : z ∈ Finset.univ.image emb := by
        rw [Finset.image_orderEmbOfFin_univ]; exact hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz_in
      let j := r.stackSort.symm x
      have hxj : r.stackSort j = x := r.stackSort.apply_symm_apply x
      have hx_gt : x₀ < x := emb.lt_iff_lt.mp hzy
      rcases h j with ⟨_, hmax_s⟩ | ⟨hmin_r, _⟩
      · rw [hxj] at hmax_s
        exact hmax_s s hs
      · exfalso
        have hle := hmin_r ⟨0, by omega⟩ (Nat.zero_le _)
        rw [hxj] at hle
        exact not_lt_of_ge hle hx_gt
  · rintro ⟨hr, hS_eq⟩ j
    rcases hS_eq with hS_eq | hS_eq
    · rcases hr j with hmax | hmin
      · by_cases hmin' : IsLRMin r.stackSort j
        · right
          refine ⟨hmin', fun s hs ↦ ?_⟩
          rw [hS_eq] at hs
          have hle : r.stackSort j ≤ x₀ := hmin' ⟨0, by omega⟩ (Nat.zero_le _)
          rw [Fin.lt_def, orderEmbOfFin_compl_congr hS (card_lrMinValueSet pos x₀) hS_eq,
            lrMinValueSet_compl_orderEmbOfFin]
          rw [mem_lrMinValueSet_iff] at hs
          split_ifs <;> omega
        · left
          refine ⟨hmax, fun s hs ↦ ?_⟩
          rw [hS_eq] at hs
          have hle0 : x₀ ≤ r.stackSort j := hmax ⟨0, by omega⟩ (Nat.zero_le _)
          have hne0 : x₀ ≠ r.stackSort j := fun heq ↦ hmin' fun j' hj' ↦ by
            have hj0 : (⟨0, by omega⟩ : Fin (m - pos.val)) = j := r.stackSort.injective heq
            rw [← hj0] at hj' ⊢
            exact isLRMin_zero (Nat.sub_pos_of_lt hposm) r.stackSort j' hj'
          have hlt0 : ¬ (r.stackSort j).val ≤ x₀.val := by
            have : x₀.val ≠ (r.stackSort j).val := fun h ↦ hne0 (Fin.ext h)
            have : x₀.val ≤ (r.stackSort j).val := hle0
            omega
          rw [Fin.lt_def, orderEmbOfFin_compl_congr hS (card_lrMinValueSet pos x₀) hS_eq,
            lrMinValueSet_compl_orderEmbOfFin]
          rw [mem_lrMinValueSet_iff] at hs
          split_ifs; omega
      · right
        refine ⟨hmin, fun s hs ↦ ?_⟩
        rw [hS_eq] at hs
        have hle : r.stackSort j ≤ x₀ := hmin ⟨0, by omega⟩ (Nat.zero_le _)
        rw [Fin.lt_def, orderEmbOfFin_compl_congr hS (card_lrMinValueSet pos x₀) hS_eq,
          lrMinValueSet_compl_orderEmbOfFin]
        rw [mem_lrMinValueSet_iff] at hs
        split_ifs <;> omega
    · rcases hr j with hmax | hmin
      · left
        refine ⟨hmax, fun s hs ↦ ?_⟩
        rw [hS_eq] at hs
        have hle : x₀ ≤ r.stackSort j := hmax ⟨0, by omega⟩ (Nat.zero_le _)
        have hnotlt : ¬ (r.stackSort j).val < x₀.val := Nat.not_lt.mpr hle
        rw [Fin.lt_def, orderEmbOfFin_compl_congr hS (card_lrMaxValueSet pos x₀) hS_eq,
          lrMaxValueSet_compl_orderEmbOfFin]
        rw [mem_lrMaxValueSet_iff] at hs
        split_ifs; omega
      · by_cases hmax' : IsLRMax r.stackSort j
        · left
          refine ⟨hmax', fun s hs ↦ ?_⟩
          rw [hS_eq] at hs
          have hle : x₀ ≤ r.stackSort j := hmax' ⟨0, by omega⟩ (Nat.zero_le _)
          have hnotlt : ¬ (r.stackSort j).val < x₀.val := Nat.not_lt.mpr hle
          rw [Fin.lt_def, orderEmbOfFin_compl_congr hS (card_lrMaxValueSet pos x₀) hS_eq,
            lrMaxValueSet_compl_orderEmbOfFin]
          rw [mem_lrMaxValueSet_iff] at hs
          split_ifs; omega
        · right
          refine ⟨hmin, fun s hs ↦ ?_⟩
          rw [hS_eq] at hs
          have hle0 : r.stackSort j ≤ x₀ := hmin ⟨0, by omega⟩ (Nat.zero_le _)
          have hne0 : r.stackSort j ≠ x₀ := fun heq ↦ hmax' fun j' hj' ↦ by
            have hj0 : j = ⟨0, by omega⟩ := r.stackSort.injective heq
            rw [hj0] at hj' ⊢
            exact isLRMax_zero (Nat.sub_pos_of_lt hposm) r.stackSort j' hj'
          have hlt0 : (r.stackSort j).val < x₀.val := by
            have : (r.stackSort j).val ≠ x₀.val := fun h ↦ hne0 (Fin.ext h)
            have : (r.stackSort j).val ≤ x₀.val := hle0
            omega
          rw [Fin.lt_def, orderEmbOfFin_compl_congr hS (card_lrMaxValueSet pos x₀) hS_eq,
            lrMaxValueSet_compl_orderEmbOfFin]
          rw [mem_lrMaxValueSet_iff] at hs
          split_ifs; omega

/-! ### Fiber bijections and Theorem 3.1 -/

private theorem gluePerm_congr_set {m : ℕ} (pos : Fin (m + 1)) {S₁ S₂ : Finset (Fin m)}
    (hS₁ : S₁.card = pos.val) (hS₂ : S₂.card = pos.val) (hS : S₁ = S₂)
    (ℓ : Perm (Fin pos.val)) (r : Perm (Fin (m - pos.val))) :
    gluePerm pos hS₁ ℓ r = gluePerm pos hS₂ ℓ r := by
  subst hS; rfl

private theorem permCongr_finCongr_mem_iff {n m : ℕ} (h : n = m) (r : Perm (Fin n)) :
    Equiv.permCongr (finCongr h) r ∈ stackPreimage132And312 m ↔
      r ∈ stackPreimage132And312 n := by
  subst h
  have hid : Equiv.permCongr (finCongr (rfl : n = n)) r = r := by
    ext x; simp
  rw [hid]

private def permSubZeroEquiv (m : ℕ) :
    Perm (Fin (m - (0 : Fin (m + 1)).val)) ≃ Perm (Fin m) :=
  Equiv.permCongr (finCongr (Nat.sub_zero m))

private theorem permSubZeroEquiv_mem_iff {m : ℕ}
    (r : Perm (Fin (m - (0 : Fin (m + 1)).val))) :
    permSubZeroEquiv m r ∈ stackPreimage132And312 m ↔
      r ∈ stackPreimage132And312 (m - (0 : Fin (m + 1)).val) :=
  permCongr_finCongr_mem_iff (Nat.sub_zero m) r

private noncomputable def preimageFiberZeroEquiv (m : ℕ) :
    { p : Perm (Fin (m + 1)) // p ∈ stackPreimage132And312 (m + 1) ∧ p.symm (Fin.last m) = 0 } ≃
      { r : Perm (Fin m) // r ∈ stackPreimage132And312 m } where
  toFun p :=
    ⟨permSubZeroEquiv m (rightStandardize p.1 0 ((Equiv.symm_apply_eq _).mp p.2.2).symm), by
      have hp : p.1 0 = Fin.last m := ((Equiv.symm_apply_eq _).mp p.2.2).symm
      have hgl := gluePerm_leftStandardize_rightStandardize p.1 0 hp
      have hmem : gluePerm (0 : Fin (m + 1)) (card_leftValueSet p.1 0 hp)
          (leftStandardize p.1 0 hp) (rightStandardize p.1 0 hp) ∈
            stackPreimage132And312 (m + 1) := by
        rw [hgl]; exact p.2.1
      rw [mem_stackPreimage_gluePerm_iff] at hmem
      rw [permSubZeroEquiv_mem_iff, mem_stackPreimage132And312_iff,
        mem_avoids132And312_iff_lrMax_or_lrMin]
      intro j
      rcases hmem.2 j with ⟨hmax, _⟩ | ⟨hmin, _⟩
      · exact Or.inl hmax
      · exact Or.inr hmin⟩
  invFun r :=
    have hS0 : (∅ : Finset (Fin m)).card = (0 : Fin (m + 1)).val := rfl
    ⟨gluePerm (0 : Fin (m + 1)) hS0 1 ((permSubZeroEquiv m).symm r.1), by
      refine ⟨?_, gluePerm_symm_last _ _ _ _⟩
      rw [mem_stackPreimage_gluePerm_iff]
      refine ⟨?_, fun j ↦ ?_⟩
      · rw [mem_stackPreimage132And312_iff, mem_avoids132And312_iff_lrMax_or_lrMin]
        intro k
        exact Fin.elim0 k
      · have hr_mem : (permSubZeroEquiv m).symm r.1 ∈
            stackPreimage132And312 (m - (0 : Fin (m + 1)).val) := by
          rw [← permSubZeroEquiv_mem_iff, Equiv.apply_symm_apply]
          exact r.2
        have hr := (mem_avoids132And312_iff_lrMax_or_lrMin
          ((permSubZeroEquiv m).symm r.1).stackSort).mp
          ((mem_stackPreimage132And312_iff _).mp hr_mem) j
        rcases hr with hmax | hmin
        · exact Or.inl ⟨hmax, by simp⟩
        · exact Or.inr ⟨hmin, by simp⟩⟩
  left_inv p := by
    apply Subtype.ext
    have hp : p.1 0 = Fin.last m := ((Equiv.symm_apply_eq _).mp p.2.2).symm
    have hS0 : leftValueSet p.1 0 hp = ∅ :=
      Finset.card_eq_zero.mp (card_leftValueSet p.1 0 hp)
    have hℓ1 : leftStandardize p.1 0 hp = 1 := by
      apply Equiv.ext
      intro i
      exact Fin.elim0 (Fin.cast rfl i)
    dsimp only
    rw [Equiv.symm_apply_apply]
    calc gluePerm (0 : Fin (m + 1)) rfl 1 (rightStandardize p.1 0 hp)
      _ = gluePerm (0 : Fin (m + 1)) (card_leftValueSet p.1 0 hp)
            (leftStandardize p.1 0 hp) (rightStandardize p.1 0 hp) := by
          simp only [hS0, hℓ1]
      _ = p.1 := gluePerm_leftStandardize_rightStandardize p.1 0 hp
  right_inv r := by
    apply Subtype.ext
    dsimp only
    rw [rightStandardize_gluePerm (0 : Fin (m + 1)) rfl 1 ((permSubZeroEquiv m).symm r.1),
      Equiv.apply_symm_apply]

private noncomputable def preimageFiberLastEquiv (m : ℕ) :
    { p : Perm (Fin (m + 1)) //
        p ∈ stackPreimage132And312 (m + 1) ∧ p.symm (Fin.last m) = Fin.last m } ≃
      { ℓ : Perm (Fin m) // ℓ ∈ stackPreimage132And312 m } where
  toFun p := ⟨leftStandardize p.1 (Fin.last m) ((Equiv.symm_apply_eq _).mp p.2.2).symm, by
    have hp : p.1 (Fin.last m) = Fin.last m := ((Equiv.symm_apply_eq _).mp p.2.2).symm
    have hgl := gluePerm_leftStandardize_rightStandardize p.1 (Fin.last m) hp
    have hmem : gluePerm (Fin.last m) (card_leftValueSet p.1 (Fin.last m) hp)
        (leftStandardize p.1 (Fin.last m) hp)
        (rightStandardize p.1 (Fin.last m) hp) ∈ stackPreimage132And312 (m + 1) := by
      rw [hgl]; exact p.2.1
    rw [mem_stackPreimage_gluePerm_iff] at hmem
    exact hmem.1⟩
  invFun ℓ :=
    ⟨gluePerm (Fin.last m) (by simp : (Finset.univ : Finset (Fin m)).card = (Fin.last m).val)
        ℓ.1 1, by
      refine ⟨?_, gluePerm_symm_last _ _ _ _⟩
      rw [mem_stackPreimage_gluePerm_iff]
      exact ⟨ℓ.2, fun j ↦ Fin.elim0 (Fin.cast (Nat.sub_self m) j)⟩⟩
  left_inv p := by
    apply Subtype.ext
    have hp : p.1 (Fin.last m) = Fin.last m := ((Equiv.symm_apply_eq _).mp p.2.2).symm
    have hSu : leftValueSet p.1 (Fin.last m) hp = Finset.univ :=
      Finset.eq_univ_of_card _
        ((card_leftValueSet p.1 (Fin.last m) hp).trans (Fintype.card_fin m).symm)
    have hr1 : rightStandardize p.1 (Fin.last m) hp = 1 := by
      apply Equiv.ext
      intro j
      exact Fin.elim0 (Fin.cast (Nat.sub_self m) j)
    calc gluePerm (Fin.last m) (by simp : (Finset.univ : Finset (Fin m)).card = (Fin.last m).val)
          (leftStandardize p.1 (Fin.last m) hp) 1
      _ = gluePerm (Fin.last m) (card_leftValueSet p.1 (Fin.last m) hp)
            (leftStandardize p.1 (Fin.last m) hp) (rightStandardize p.1 (Fin.last m) hp) := by
          simp only [hSu, hr1]
      _ = p.1 := gluePerm_leftStandardize_rightStandardize p.1 (Fin.last m) hp
  right_inv ℓ := by
    apply Subtype.ext
    exact leftStandardize_gluePerm (Fin.last m) (by simp) ℓ.1 1

private noncomputable def preimageFiberMidEquiv {m : ℕ} (pos : Fin (m + 1)) (hpos0 : 0 < pos.val)
    (hposm : pos.val < m) :
    { p : Perm (Fin (m + 1)) // p ∈ stackPreimage132And312 (m + 1) ∧ p.symm (Fin.last m) = pos } ≃
      Bool ×
        { ℓ : Perm (Fin pos.val) // ℓ ∈ stackPreimage132And312 pos.val } ×
        { r : Perm (Fin (m - pos.val)) // r ∈ stackPreimage132And312 (m - pos.val) } where
  toFun p :=
    have hp : p.1 pos = Fin.last m := ((Equiv.symm_apply_eq _).mp p.2.2).symm
    let S := leftValueSet p.1 pos hp
    let hS := card_leftValueSet p.1 pos hp
    let ℓ := leftStandardize p.1 pos hp
    let r := rightStandardize p.1 pos hp
    have hmem : gluePerm pos hS ℓ r ∈ stackPreimage132And312 (m + 1) := by
      rw [gluePerm_leftStandardize_rightStandardize]; exact p.2.1
    have hcond := (mem_stackPreimage_gluePerm_iff pos hS ℓ r).mp hmem
    have htwo := (two_choice_valueSet_iff hposm hS r).mp hcond.2
    let x₀ := r.stackSort ⟨0, by omega⟩
    let b : Bool := decide (S = lrMinValueSet pos x₀)
    ⟨b, ⟨ℓ, hcond.1⟩, ⟨r, htwo.1⟩⟩
  invFun
    | ⟨false, ℓ, r⟩ =>
      let x₀ := r.1.stackSort ⟨0, by omega⟩
      ⟨gluePerm pos (card_lrMaxValueSet pos x₀) ℓ.1 r.1, by
        refine ⟨?_, gluePerm_symm_last _ _ _ _⟩
        rw [mem_stackPreimage_gluePerm_iff,
          two_choice_valueSet_iff hposm (card_lrMaxValueSet pos x₀)]
        exact ⟨ℓ.2, r.2, Or.inr rfl⟩⟩
    | ⟨true, ℓ, r⟩ =>
      let x₀ := r.1.stackSort ⟨0, by omega⟩
      ⟨gluePerm pos (card_lrMinValueSet pos x₀) ℓ.1 r.1, by
        refine ⟨?_, gluePerm_symm_last _ _ _ _⟩
        rw [mem_stackPreimage_gluePerm_iff,
          two_choice_valueSet_iff hposm (card_lrMinValueSet pos x₀)]
        exact ⟨ℓ.2, r.2, Or.inl rfl⟩⟩
  left_inv p := by
    apply Subtype.ext
    have hp : p.1 pos = Fin.last m := ((Equiv.symm_apply_eq _).mp p.2.2).symm
    let S := leftValueSet p.1 pos hp
    let hS := card_leftValueSet p.1 pos hp
    let ℓ := leftStandardize p.1 pos hp
    let r := rightStandardize p.1 pos hp
    have hmem : gluePerm pos hS ℓ r ∈ stackPreimage132And312 (m + 1) := by
      rw [gluePerm_leftStandardize_rightStandardize]; exact p.2.1
    have htwo : S = lrMinValueSet pos (r.stackSort ⟨0, by omega⟩) ∨
        S = lrMaxValueSet pos (r.stackSort ⟨0, by omega⟩) :=
      ((two_choice_valueSet_iff hposm hS r).mp
        ((mem_stackPreimage_gluePerm_iff pos hS ℓ r).mp hmem).2).2
    let x₀ := r.stackSort ⟨0, by omega⟩
    dsimp only
    rcases htwo with hmin | hmax
    · rw [decide_eq_true hmin]
      exact (gluePerm_congr_set pos _ hS hmin.symm ℓ r).trans
        (gluePerm_leftStandardize_rightStandardize p.1 pos hp)
    · have hne : S ≠ lrMinValueSet pos x₀ := by
        intro h
        exact lrMinValueSet_ne_lrMaxValueSet hpos0 x₀ (h.symm.trans hmax)
      rw [decide_eq_false hne]
      exact (gluePerm_congr_set pos _ hS hmax.symm ℓ r).trans
        (gluePerm_leftStandardize_rightStandardize p.1 pos hp)
  right_inv
    | ⟨false, ⟨ℓ, hℓ⟩, ⟨r, hr⟩⟩ => by
      let x₀ := r.stackSort ⟨0, by omega⟩
      let hS := card_lrMaxValueSet pos x₀
      ext : 1
      · dsimp only
        rw [leftValueSet_gluePerm pos hS ℓ r, rightStandardize_gluePerm pos hS ℓ r]
        exact decide_eq_false (lrMinValueSet_ne_lrMaxValueSet hpos0 x₀).symm
      · ext : 1
        · exact Subtype.ext (leftStandardize_gluePerm pos hS ℓ r)
        · exact Subtype.ext (rightStandardize_gluePerm pos hS ℓ r)
    | ⟨true, ⟨ℓ, hℓ⟩, ⟨r, hr⟩⟩ => by
      let x₀ := r.stackSort ⟨0, by omega⟩
      let hS := card_lrMinValueSet pos x₀
      ext : 1
      · dsimp only
        rw [leftValueSet_gluePerm pos hS ℓ r, rightStandardize_gluePerm pos hS ℓ r]
        exact decide_eq_true rfl
      · ext : 1
        · exact Subtype.ext (leftStandardize_gluePerm pos hS ℓ r)
        · exact Subtype.ext (rightStandardize_gluePerm pos hS ℓ r)

private theorem card_filter_stackPreimage_eq (n : ℕ) (P : Perm (Fin n) → Prop) [DecidablePred P] :
    ((stackPreimage132And312 n).filter P).card =
      Fintype.card { p : Perm (Fin n) // p ∈ stackPreimage132And312 n ∧ P p } := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
  simp

/-- For every $n \ge 2$, the sequence $b_n = |s^{-1}(\mathrm{Av}_n(132, 312))|$ satisfies the
quadratic convolution recurrence of the Boolean-Catalan numbers. -/
theorem bSeq_recurrence {n : ℕ} (hn : 2 ≤ n) :
    bSeq n =
      2 * bSeq (n - 1) +
        2 * ∑ i ∈ Finset.Icc 2 (n - 1), bSeq (i - 1) * bSeq (n - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm2 : m + 2 - 1 = m + 1 := by omega
  rw [hm2, bSeq_succ]
  have hpart : (stackPreimage132And312 (m + 2)).card =
      ∑ pos : Fin (m + 2),
        ((stackPreimage132And312 (m + 2)).filter fun p ↦ p.symm (Fin.last (m + 1)) = pos).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_filter]
      intro p _ h1 h2
      exact hne (h1.symm.trans h2)
  rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 2)))]
  have hlast_mem : Fin.last (m + 1) ∈ (Finset.univ : Finset (Fin (m + 2))).erase 0 := by
    simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ hlast_mem]
  have h0_card :
      ((stackPreimage132And312 (m + 2)).filter fun p ↦ p.symm (Fin.last (m + 1)) = 0).card =
        bSeq (m + 1) := by
    rw [card_filter_stackPreimage_eq, bSeq_succ, ← Fintype.card_coe]
    exact Fintype.card_congr (preimageFiberZeroEquiv (m + 1))
  have hlast_card :
      ((stackPreimage132And312 (m + 2)).filter
        fun p ↦ p.symm (Fin.last (m + 1)) = Fin.last (m + 1)).card = bSeq (m + 1) := by
    rw [card_filter_stackPreimage_eq, bSeq_succ, ← Fintype.card_coe]
    exact Fintype.card_congr (preimageFiberLastEquiv (m + 1))
  rw [h0_card, hlast_card]
  have hmid_sum :
      (∑ pos ∈ ((Finset.univ : Finset (Fin (m + 2))).erase 0).erase (Fin.last (m + 1)),
        ((stackPreimage132And312 (m + 2)).filter
          fun p ↦ p.symm (Fin.last (m + 1)) = pos).card) =
      2 * ∑ i ∈ Finset.Icc 2 (m + 1), bSeq (i - 1) * bSeq (m + 2 - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun pos _ ↦ pos.val + 1) ?_ ?_ ?_ ?_
    · intro pos hpos
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
        Fin.ext_iff, Fin.val_zero, Fin.val_last] at hpos
      simp only [Finset.mem_Icc]
      have := pos.isLt
      omega
    · intro pos₁ _ pos₂ _ h
      exact Fin.ext (by omega)
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨⟨i - 1, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
        Fin.ext_iff, Fin.val_zero, Fin.val_last]
      omega
    · intro pos hpos
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
        Fin.ext_iff, Fin.val_zero, Fin.val_last] at hpos
      have hpos0 : 0 < pos.val := by omega
      have hposm : pos.val < m + 1 := by have := pos.isLt; omega
      rw [card_filter_stackPreimage_eq, Fintype.card_congr (preimageFiberMidEquiv pos hpos0 hposm),
        Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
        Fintype.card_coe, ← bSeq_def (by omega), ← bSeq_def (by omega)]
      have hi1 : pos.val + 1 - 1 = pos.val := by omega
      have hi2 : m + 2 - (pos.val + 1) = m + 1 - pos.val := by omega
      rw [hi1, hi2]
  rw [hmid_sum]
  ring

/-- For every $n \ge 0$, the sequence $b_n$ equals the $n$-th Boolean-Catalan number $a_n$. -/
theorem bSeq_eq_booleanCatalan (n : ℕ) :
    bSeq n = Nat.booleanCatalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [bSeq_zero, Nat.booleanCatalan_zero]
    · rw [Nat.zero_add, bSeq_one, Nat.booleanCatalan_one]
    · rw [bSeq_recurrence (by omega), Nat.booleanCatalan_succ_succ]
      simp only [Nat.add_sub_cancel]
      rw [ih (m + 1) (by omega)]
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      rw [ih (i - 1) (by omega), ih (m + 2 - i) (by omega)]

/-! ### Example 3.2 witnesses in $S_{10}$ -/

/-- The permutation $2314 \in S_4$ (0-indexed `[1, 2, 0, 3]`), whose stack-sorting image is
$s(2314) = 2134$ (`[1, 0, 2, 3]`). -/
def example32Ell : Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

/-- The permutation $35241 \in S_5$ (0-indexed `[2, 4, 1, 3, 0]`), whose stack-sorting image is
$s(35241) = 32145$ (`[2, 1, 0, 3, 4]`), with leftmost entry `3` (0-indexed `2`) acting as both a
left-to-right maximum and a left-to-right minimum of $s(r)$. -/
def example32R : Perm (Fin 5) :=
  (PatternPerm.ofList [3, 5, 2, 4, 1] (by decide) (by decide) (by decide)).perm

/-- Position of the maximum entry `9` (1-indexed `10`) in Example 3.2. -/
abbrev example32Pos : Fin 10 := ⟨4, by decide⟩

/-- Leftmost entry `2` (1-indexed `3`) of $s(R)$ in Example 3.2. -/
abbrev example32X0 : Fin (9 - example32Pos.val) := ⟨2, by decide⟩

/-- First glued permutation in $S_{10}$ for Example 3.2, obtained by placing the values
`{4, 5, 6, 7}` (0-indexed `{3, 4, 5, 6}`) in $L$ so the leftmost entry `3` of $s(R)$ acts as a
left-to-right minimum of $s(p)$, yielding $s(p) = 5\,4\,6\,7\,3\,2\,1\,8\,9\,10$. -/
noncomputable def example32PermMin : Perm (Fin 10) :=
  gluePerm example32Pos (card_lrMinValueSet example32Pos example32X0)
    example32Ell example32R

/-- Second glued permutation in $S_{10}$ for Example 3.2, obtained by placing the values
`{3, 4, 5, 6}` (0-indexed `{2, 3, 4, 5}`) in $L$ so the leftmost entry `7` of $s(R)$ acts as a
left-to-right maximum of $s(p)$, yielding $s(p) = 4\,3\,5\,6\,7\,2\,1\,8\,9\,10$. -/
noncomputable def example32PermMax : Perm (Fin 10) :=
  gluePerm example32Pos (card_lrMaxValueSet example32Pos example32X0)
    example32Ell example32R

private theorem example32Ell_stackSort_toList :
    List.ofFn example32Ell.stackSort = [1, 0, 2, 3] := by
  rw [List.ofFn_eq_map, Perm.map_finRange_stackSort, ← List.ofFn_eq_map]
  have h0 : List.ofFn example32Ell = ([1, 2, 0] : List (Fin 4)) ++ (3 : Fin 4) :: [] := by
    decide
  have h1 : ([1, 2, 0] : List (Fin 4)) = [(1 : Fin 4)] ++ (2 : Fin 4) :: [(0 : Fin 4)] := rfl
  rw [h0, List.stackSort_append_max_append _ _ _ (by decide) (by simp),
    h1, List.stackSort_append_max_append _ _ _ (by decide) (by decide),
    List.stackSort_singleton, List.stackSort_singleton, List.stackSort_nil]
  rfl

private theorem example32Ell_stackSort_apply (i : Fin 4) :
    example32Ell.stackSort i = ([1, 0, 2, 3] : List (Fin 4))[i.val] := by
  have hget := (List.ext_getElem_iff.mp example32Ell_stackSort_toList).2 i.val (by simp) (by simp)
  simpa only [List.getElem_ofFn] using hget

private theorem example32R_stackSort_toList :
    List.ofFn example32R.stackSort = [2, 1, 0, 3, 4] := by
  rw [List.ofFn_eq_map, Perm.map_finRange_stackSort, ← List.ofFn_eq_map]
  have h0 : List.ofFn example32R = ([(2 : Fin 5)] : List (Fin 5)) ++ (4 : Fin 5) :: [1, 3, 0] := by
    decide
  have h1 : ([1, 3, 0] : List (Fin 5)) = [(1 : Fin 5)] ++ (3 : Fin 5) :: [(0 : Fin 5)] := rfl
  rw [h0, List.stackSort_append_max_append _ _ _ (by decide) (by decide),
    h1, List.stackSort_append_max_append _ _ _ (by decide) (by decide),
    List.stackSort_singleton, List.stackSort_singleton, List.stackSort_singleton]
  rfl

private theorem example32R_stackSort_apply (i : Fin 5) :
    example32R.stackSort i = ([2, 1, 0, 3, 4] : List (Fin 5))[i.val] := by
  have hget := (List.ext_getElem_iff.mp example32R_stackSort_toList).2 i.val (by simp) (by simp)
  simpa only [List.getElem_ofFn] using hget

private theorem example32Min_leftEmb (i : Fin 4) :
    (leftEmb (lrMinValueSet example32Pos example32X0)
      (card_lrMinValueSet example32Pos example32X0) i).val = i.val + 3 := by
  let f : Fin 4 → Fin 9 := fun a ↦ ⟨a.val + 3, by omega⟩
  have heq := orderEmbOfFin_eq_of_strictMono (f := f)
    (card_lrMinValueSet example32Pos example32X0)
    (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp [f]; omega))
    (fun a ↦ by
      rw [mem_lrMinValueSet_iff]
      dsimp only [f]
      omega)
  exact congrArg (fun z : Fin 9 ↦ z.val) (congrFun heq i)

private theorem example32Max_leftEmb (i : Fin 4) :
    (leftEmb (lrMaxValueSet example32Pos example32X0)
      (card_lrMaxValueSet example32Pos example32X0) i).val = i.val + 2 := by
  let f : Fin 4 → Fin 9 := fun a ↦ ⟨a.val + 2, by omega⟩
  have heq := orderEmbOfFin_eq_of_strictMono (f := f)
    (card_lrMaxValueSet example32Pos example32X0)
    (fun _ _ h ↦ Fin.lt_def.mpr (by dsimp [f]; omega))
    (fun a ↦ by
      rw [mem_lrMaxValueSet_iff]
      dsimp only [f]
      omega)
  exact congrArg (fun z : Fin 9 ↦ z.val) (congrFun heq i)

/-- The stack-sorting image of `example32PermMin` has one-line notation
`[4, 3, 5, 6, 2, 1, 0, 7, 8, 9]` (`5 4 6 7 3 2 1 8 9 10` in 1-indexed notation). -/
theorem example32PermMin_stackSort_toList :
    List.ofFn example32PermMin.stackSort = [4, 3, 5, 6, 2, 1, 0, 7, 8, 9] := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_ofFn] at hi1
  rw [List.getElem_ofFn]
  apply Fin.ext
  dsimp only [example32PermMin]
  have hi1' : i < 10 := hi1
  clear hi1
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · rw [gluePerm_stackSort_apply_lt example32Pos _ _ _ (k := ⟨0, by decide⟩)
      (by dsimp only [example32Pos]; decide), example32Min_leftEmb, example32Ell_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_lt example32Pos _ _ _ (k := ⟨1, by decide⟩)
      (by dsimp only [example32Pos]; decide), example32Min_leftEmb, example32Ell_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_lt example32Pos _ _ _ (k := ⟨2, by decide⟩)
      (by dsimp only [example32Pos]; decide), example32Min_leftEmb, example32Ell_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_lt example32Pos _ _ _ (k := ⟨3, by decide⟩)
      (by dsimp only [example32Pos]; decide), example32Min_leftEmb, example32Ell_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_mid example32Pos _ _ _ (k := ⟨4, by decide⟩)
      (by dsimp only [example32Pos]; decide) (by decide), rightEmb_apply, Fin.val_castSucc,
      lrMinValueSet_compl_orderEmbOfFin, example32R_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_mid example32Pos _ _ _ (k := ⟨5, by decide⟩)
      (by dsimp only [example32Pos]; decide) (by decide), rightEmb_apply, Fin.val_castSucc,
      lrMinValueSet_compl_orderEmbOfFin, example32R_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_mid example32Pos _ _ _ (k := ⟨6, by decide⟩)
      (by dsimp only [example32Pos]; decide) (by decide), rightEmb_apply, Fin.val_castSucc,
      lrMinValueSet_compl_orderEmbOfFin, example32R_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_mid example32Pos _ _ _ (k := ⟨7, by decide⟩)
      (by dsimp only [example32Pos]; decide) (by decide), rightEmb_apply, Fin.val_castSucc,
      lrMinValueSet_compl_orderEmbOfFin, example32R_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_mid example32Pos _ _ _ (k := ⟨8, by decide⟩)
      (by dsimp only [example32Pos]; decide) (by decide), rightEmb_apply, Fin.val_castSucc,
      lrMinValueSet_compl_orderEmbOfFin, example32R_stackSort_apply]
    rfl
  · have h9 : (⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi1'⟩ : Fin 10) = Fin.last 9 := rfl
    rw [h9, gluePerm_stackSort_apply_last]; rfl
  · omega

/-- The stack-sorting image of `example32PermMax` has one-line notation
`[3, 2, 4, 5, 6, 1, 0, 7, 8, 9]` (`4 3 5 6 7 2 1 8 9 10` in 1-indexed notation). -/
theorem example32PermMax_stackSort_toList :
    List.ofFn example32PermMax.stackSort = [3, 2, 4, 5, 6, 1, 0, 7, 8, 9] := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_ofFn] at hi1
  rw [List.getElem_ofFn]
  apply Fin.ext
  dsimp only [example32PermMax]
  have hi1' : i < 10 := hi1
  clear hi1
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · rw [gluePerm_stackSort_apply_lt example32Pos _ _ _ (k := ⟨0, by decide⟩)
      (by dsimp only [example32Pos]; decide), example32Max_leftEmb, example32Ell_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_lt example32Pos _ _ _ (k := ⟨1, by decide⟩)
      (by dsimp only [example32Pos]; decide), example32Max_leftEmb, example32Ell_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_lt example32Pos _ _ _ (k := ⟨2, by decide⟩)
      (by dsimp only [example32Pos]; decide), example32Max_leftEmb, example32Ell_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_lt example32Pos _ _ _ (k := ⟨3, by decide⟩)
      (by dsimp only [example32Pos]; decide), example32Max_leftEmb, example32Ell_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_mid example32Pos _ _ _ (k := ⟨4, by decide⟩)
      (by dsimp only [example32Pos]; decide) (by decide), rightEmb_apply, Fin.val_castSucc,
      lrMaxValueSet_compl_orderEmbOfFin, example32R_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_mid example32Pos _ _ _ (k := ⟨5, by decide⟩)
      (by dsimp only [example32Pos]; decide) (by decide), rightEmb_apply, Fin.val_castSucc,
      lrMaxValueSet_compl_orderEmbOfFin, example32R_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_mid example32Pos _ _ _ (k := ⟨6, by decide⟩)
      (by dsimp only [example32Pos]; decide) (by decide), rightEmb_apply, Fin.val_castSucc,
      lrMaxValueSet_compl_orderEmbOfFin, example32R_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_mid example32Pos _ _ _ (k := ⟨7, by decide⟩)
      (by dsimp only [example32Pos]; decide) (by decide), rightEmb_apply, Fin.val_castSucc,
      lrMaxValueSet_compl_orderEmbOfFin, example32R_stackSort_apply]
    rfl
  · rw [gluePerm_stackSort_apply_mid example32Pos _ _ _ (k := ⟨8, by decide⟩)
      (by dsimp only [example32Pos]; decide) (by decide), rightEmb_apply, Fin.val_castSucc,
      lrMaxValueSet_compl_orderEmbOfFin, example32R_stackSort_apply]
    rfl
  · have h9 : (⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi1'⟩ : Fin 10) = Fin.last 9 := rfl
    rw [h9, gluePerm_stackSort_apply_last]; rfl
  · omega

private theorem example32Ell_mem_stackPreimage :
    example32Ell ∈ stackPreimage132And312 example32Pos.val := by
  rw [mem_stackPreimage132And312_iff, mem_avoids132And312_iff_lrMax_or_lrMin]
  intro k
  fin_cases k
  · left; intro j hj; rcases j with ⟨_ | j, hj'⟩
    · exact le_rfl
    · exfalso; have : j + 1 ≤ 0 := hj; omega
  · right; intro j hj; fin_cases j <;> simp_all [example32Ell_stackSort_apply]
  · left; intro j hj; fin_cases j <;> simp_all [example32Ell_stackSort_apply]
  · left; intro j hj; fin_cases j <;> simp only [example32Ell_stackSort_apply] <;> decide

private theorem example32R_mem_stackPreimage :
    example32R ∈ stackPreimage132And312 5 := by
  rw [mem_stackPreimage132And312_iff, mem_avoids132And312_iff_lrMax_or_lrMin]
  intro k
  fin_cases k
  · left; intro j hj; rcases j with ⟨_ | j, hj'⟩
    · exact le_rfl
    · exfalso; have : j + 1 ≤ 0 := hj; omega
  · right; intro j hj; fin_cases j <;> simp_all [example32R_stackSort_apply]
  · right; intro j hj; fin_cases j <;> simp_all [example32R_stackSort_apply]
  · left; intro j hj; fin_cases j <;> simp_all [example32R_stackSort_apply]
  · left; intro j hj; fin_cases j <;> simp only [example32R_stackSort_apply] <;> decide

/-- `example32PermMin` belongs to $s^{-1}(\mathrm{Av}_{10}(132, 312))$. -/
theorem example32PermMin_mem_stackPreimage :
    example32PermMin ∈ stackPreimage132And312 10 := by
  dsimp only [example32PermMin]
  rw [mem_stackPreimage_gluePerm_iff,
    two_choice_valueSet_iff (by dsimp only [example32Pos]; decide)
      (card_lrMinValueSet example32Pos example32X0)]
  refine ⟨example32Ell_mem_stackPreimage, example32R_mem_stackPreimage, Or.inl ?_⟩
  rw [example32R_stackSort_apply]
  rfl

/-- `example32PermMax` belongs to $s^{-1}(\mathrm{Av}_{10}(132, 312))$. -/
theorem example32PermMax_mem_stackPreimage :
    example32PermMax ∈ stackPreimage132And312 10 := by
  dsimp only [example32PermMax]
  rw [mem_stackPreimage_gluePerm_iff,
    two_choice_valueSet_iff (by dsimp only [example32Pos]; decide)
      (card_lrMaxValueSet example32Pos example32X0)]
  refine ⟨example32Ell_mem_stackPreimage, example32R_mem_stackPreimage, Or.inr ?_⟩
  rw [example32R_stackSort_apply]
  rfl

/-- The two glued permutations in Example 3.2 are distinct. -/
theorem example32PermMin_ne_example32PermMax :
    example32PermMin ≠ example32PermMax := by
  intro h
  have h1 := congrArg (fun p : Perm (Fin 10) ↦ List.ofFn p.stackSort) h
  rw [example32PermMin_stackSort_toList, example32PermMax_stackSort_toList] at h1
  contradiction

end Papers.arxiv_2505_18295
