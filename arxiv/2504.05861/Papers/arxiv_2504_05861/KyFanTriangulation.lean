module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_05861.KyFanAlternating

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ky Fan's Lemma and Tucker's Lemma on `∂[0, 2N]^{n+1}`

This internal module implements the upper-hemisphere door-pairing involution (`upperMate`) on
non-equator facets of the Kuhn boundary triangulation of `[0, 2N]^{n+1}`, proving Ky Fan's Lemma
(`odd_card_posAlt_bdry`) and Tucker's Lemma (`exists_tucker_edge`) purely combinatorially.
-/

public section

namespace Papers.arxiv_2504_05861

open scoped BigOperators

section KyFan

/-- The fixed-point-free pairing involution on non-equator facets `(s, k)` of `H_+`. -/
private def upperMate {n N : ℕ} (hN : 1 ≤ N) (s : BdrySimplex (n + 1) N) (k : Fin (n + 2)) :
    BdrySimplex (n + 1) N × Fin (n + 2) :=
  if hk0 : k = 0 then
    let j := s.perm.symm 0
    have hj_ne : j ≠ s.axis := fun h ↦ by
      have : s.perm j = 0 := s.perm.apply_symm_apply 0
      rw [h, s.hperm_axis] at this
      exact (Fin.last_pos (n := n)).ne' this
    if hbj : 0 < s.base j then
      -- Interior cube step along `j` (lowering `base j` by 1)
      ({ axis := s.axis
         hi := s.hi
         base := Function.update s.base j (s.base j - 1)
         perm := s.perm.trans (rotDownInit n)
         haxis_base := by rw [Function.update_of_ne hj_ne.symm, s.haxis_base]
         hbase_lt := fun a ha ↦ by
           by_cases haj : a = j
           · subst haj; rw [Function.update_self]; have := s.hbase_lt j ha; omega
           · rw [Function.update_of_ne haj]; exact s.hbase_lt a ha
         hperm_axis := by simp [s.hperm_axis, rotDownInit_last] }, Fin.last (n + 1))
    else
      -- Ridge step onto face `(j, false)`!
      if hhi : s.hi = false then
        ({ axis := j
           hi := false
           base := s.base
           perm := s.perm.trans (Equiv.swap 0 (Fin.last (n + 1)))
           haxis_base := by simp; omega
           hbase_lt := fun a ha ↦ by
             by_cases hai : a = s.axis
             · subst hai; rw [s.haxis_base, hhi]; simp; omega
             · exact s.hbase_lt a hai
           hperm_axis := by simp [j] }, 0)
      else
        ({ axis := j
           hi := false
           base := Function.update s.base s.axis (2 * N - 1)
           perm := (s.perm.trans (rotDownInit n)).trans
             (Equiv.swap (⟨n, by omega⟩ : Fin (n + 2)) (Fin.last (n + 1)))
           haxis_base := by rw [Function.update_of_ne hj_ne]; simp; omega
           hbase_lt := fun a ha ↦ by
             by_cases hai : a = s.axis
             · subst hai; rw [Function.update_self]; omega
             · rw [Function.update_of_ne hai]; exact s.hbase_lt a hai
           hperm_axis := by simp [j, rotDownInit_zero] }, Fin.last (n + 1))
  else if hkl : k = Fin.last (n + 1) then
    let j := s.perm.symm ⟨n, by omega⟩
    have hj_ne : j ≠ s.axis := fun h ↦ by
      have : s.perm j = ⟨n, by omega⟩ := s.perm.apply_symm_apply _
      rw [h, s.hperm_axis] at this
      have := congrArg Fin.val this; dsimp at this; omega
    if hbj : s.base j + 1 < 2 * N then
      -- Interior cube step along `j` (raising `base j` by 1)
      ({ axis := s.axis
         hi := s.hi
         base := Function.update s.base j (s.base j + 1)
         perm := s.perm.trans (rotDownInit n).symm
         haxis_base := by rw [Function.update_of_ne hj_ne.symm, s.haxis_base]
         hbase_lt := fun a ha ↦ by
           by_cases haj : a = j
           · subst haj; rw [Function.update_self]; exact hbj
           · rw [Function.update_of_ne haj]; exact s.hbase_lt a ha
         hperm_axis := by simp [s.hperm_axis, rotDownInit_symm_last] }, 0)
    else
      -- Ridge step onto face `(j, true)`!
      if hhi : s.hi = true then
        ({ axis := j
           hi := true
           base := Function.update (Function.update s.base s.axis (2 * N - 1)) j (2 * N)
           perm := s.perm.trans (Equiv.swap ⟨n, by omega⟩ (Fin.last (n + 1)))
           haxis_base := by simp
           hbase_lt := fun a ha ↦ by
             rw [Function.update_of_ne ha]
             by_cases hai : a = s.axis
             · subst hai; rw [Function.update_self]; omega
             · rw [Function.update_of_ne hai]; exact s.hbase_lt a hai
           hperm_axis := by simp [j] }, Fin.last (n + 1))
      else
        ({ axis := j
           hi := true
           base := Function.update s.base j (2 * N)
           perm := (s.perm.trans (rotDownInit n).symm).trans
             (Equiv.swap 0 (Fin.last (n + 1)))
           haxis_base := by simp
           hbase_lt := fun a ha ↦ by
             rw [Function.update_of_ne ha]
             by_cases hai : a = s.axis
             · subst hai; rw [s.haxis_base, Bool.eq_false_iff.mpr hhi]; simp; omega
             · exact s.hbase_lt a hai
           hperm_axis := by simp [j, rotDownInit_symm_lastInit] }, 0)
  else
    -- Intermediate facet: swap ranks `k - 1` and `k` within the same cube and face!
    have hk_lt : k.1 < n + 1 := by
      have h1 := k.2; have h2 : k.1 ≠ n + 1 := fun h ↦ hkl (Fin.ext h); omega
    have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
    ({ axis := s.axis
       hi := s.hi
       base := s.base
       perm := s.perm.trans (Equiv.swap ⟨k.1 - 1, by omega⟩ k)
       haxis_base := s.haxis_base
       hbase_lt := s.hbase_lt
       hperm_axis := by
         rw [Equiv.trans_apply, s.hperm_axis]
         refine Equiv.swap_apply_of_ne_of_ne ?_ (Ne.symm hkl)
         intro h; have := congrArg Fin.val h; dsimp at this; omega }, k)

/-- The vertices of the facet opposite `k` in `s` equal the vertices of the facet opposite
`(upperMate hN s k).2` in `(upperMate hN s k).1`. -/
private lemma upperMate_facet_vertices {n N : ℕ} (hN : 1 ≤ N)
    (s : BdrySimplex (n + 1) N) (k : Fin (n + 2)) :
    (Finset.univ.erase (upperMate hN s k).2).image (upperMate hN s k).1.vertex =
      (Finset.univ.erase k).image s.vertex := by
  classical
  dsimp only [upperMate]
  split_ifs with hk0 hbj hhi hkl hbj2 hhi2
  · -- Case 1: `k = 0`, `0 < base j` (interior step down)
    subst hk0
    have hshift : ∀ (h1 h2 h3) (r : Fin (n + 1)),
        ({ axis := s.axis, hi := s.hi,
           base := Function.update s.base (s.perm.symm 0) (s.base (s.perm.symm 0) - 1),
           perm := s.perm.trans (rotDownInit n),
           haxis_base := h1, hbase_lt := h2, hperm_axis := h3 } : BdrySimplex (n + 1) N).vertex
          r.castSucc = s.vertex r.succ := by
      intro _ _ _ r; ext a
      simp only [BdrySimplex.vertex_coord, Equiv.trans_apply, rotDownInit_apply_eq]
      by_cases ha : a = s.axis
      · simp [ha]
      · have hlt := perm_lt_of_ne_axis s ha
        simp only [ha, ↓reduceIte]
        by_cases haj : a = s.perm.symm 0
        · subst haj
          have hp0 : s.perm (s.perm.symm 0) = 0 := s.perm.apply_symm_apply 0
          simp only [Function.update_self, hp0, Fin.val_zero, show 0 < n + 1 by omega, ↓reduceDIte,
            ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
          have hr := r.2
          split_ifs <;> omega
        · have hpne : (s.perm a).1 ≠ 0 := fun h ↦ haj (by
            have : s.perm a = 0 := Fin.ext h
            exact (s.perm.symm_apply_eq.mpr this.symm).symm)
          rw [Function.update_of_ne haj]
          simp only [hlt, ↓reduceDIte, hpne, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> omega
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr
      exact ⟨r'.succ, Fin.succ_ne_zero r', (hshift _ _ _ r').symm⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
      exact ⟨r'.castSucc, Fin.castSucc_ne_last r', hshift _ _ _ r'⟩
  · -- Case 2: `k = 0`, `base j = 0`, `hi = false` (ridge `(i, 0) ↔ (j, 0)`)
    subst hk0
    have hpt : ∀ (h1 h2 h3) (r : Fin (n + 2)), r ≠ 0 →
        ({ axis := s.perm.symm 0, hi := false, base := s.base,
           perm := s.perm.trans (Equiv.swap 0 (Fin.last (n + 1))),
           haxis_base := h1, hbase_lt := h2, hperm_axis := h3 } : BdrySimplex (n + 1) N).vertex r =
          s.vertex r := by
      intro _ _ _ r hr; ext a
      simp only [BdrySimplex.vertex_coord, Equiv.trans_apply]
      have hrpos : 0 < r.1 := Nat.pos_of_ne_zero fun h ↦ hr (Fin.ext h)
      by_cases haj : a = s.perm.symm 0
      · subst haj
        have hne_ax : s.perm.symm 0 ≠ s.axis := fun h ↦ by
          have : s.perm (s.perm.symm 0) = 0 := s.perm.apply_symm_apply 0
          rw [h, s.hperm_axis] at this; exact (Fin.last_pos (n := n)).ne' this
        have hp0 : s.perm (s.perm.symm 0) = 0 := s.perm.apply_symm_apply 0
        have hb0 : s.base (s.perm.symm 0) = 0 := by omega
        simp only [↓reduceIte, Bool.false_eq_true, hne_ax, hp0, Fin.val_zero, hb0]
        split_ifs <;> omega
      · by_cases hai : a = s.axis
        · subst hai
          simp only [haj, ↓reduceIte, hhi, s.hperm_axis, Equiv.swap_apply_right, Fin.val_zero,
            s.haxis_base]
          split_ifs <;> omega
        · have hpne0 : s.perm a ≠ 0 := fun h ↦ haj (s.perm.symm_apply_eq.mpr h.symm).symm
          have hpnen : s.perm a ≠ Fin.last (n + 1) := fun h ↦
            hai (s.perm.injective (h.trans s.hperm_axis.symm))
          simp only [haj, hai, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hpne0 hpnen]
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, (hpt _ _ _ r hr).symm.trans h⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨r, hr, (hpt _ _ _ r hr).trans h⟩⟩
  · -- Case 3: `k = 0`, `base j = 0`, `hi = true` (ridge `(i, 2N) ↔ (j, 0)`)
    subst hk0
    have hhi_t : s.hi = true := Bool.eq_true_of_not_eq_false hhi
    let nFin : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
    have hshift : ∀ (h1 h2 h3) (r : Fin (n + 1)),
        ({ axis := s.perm.symm 0, hi := false,
           base := Function.update s.base s.axis (2 * N - 1),
           perm := (s.perm.trans (rotDownInit n)).trans
             (Equiv.swap nFin (Fin.last (n + 1))),
           haxis_base := h1, hbase_lt := h2, hperm_axis := h3 } : BdrySimplex (n + 1) N).vertex
          r.castSucc = s.vertex r.succ := by
      intro _ _ _ r; ext a
      simp only [BdrySimplex.vertex_coord, Equiv.trans_apply, rotDownInit_apply_eq]
      by_cases haj : a = s.perm.symm 0
      · subst haj
        have hne_ax : s.perm.symm 0 ≠ s.axis := fun h ↦ by
          have : s.perm (s.perm.symm 0) = 0 := s.perm.apply_symm_apply 0
          rw [h, s.hperm_axis] at this; exact (Fin.last_pos (n := n)).ne' this
        have hp0 : s.perm (s.perm.symm 0) = 0 := s.perm.apply_symm_apply 0
        have hb0 : s.base (s.perm.symm 0) = 0 := by omega
        simp only [↓reduceIte, Bool.false_eq_true, hne_ax, hp0, Fin.val_zero, Fin.val_succ, hb0]
        split_ifs <;> omega
      · by_cases hai : a = s.axis
        · subst hai
          have hnot : ¬ (Fin.last (n + 1)).1 < n + 1 := by simp
          simp only [haj, ↓reduceIte, hhi_t, Function.update_self, s.hperm_axis, hnot, ↓reduceDIte,
            Equiv.swap_apply_right, Fin.val_castSucc, nFin]
          have hr := r.2
          split_ifs <;> omega
        · have hlt := perm_lt_of_ne_axis s hai
          have hpne0 : (s.perm a).1 ≠ 0 :=
            fun h ↦ haj (s.perm.symm_apply_eq.mpr (Fin.ext h).symm).symm
          have hne_n : (⟨(s.perm a).1 - 1, by omega⟩ : Fin (n + 2)) ≠ nFin := by
            intro h; have := congrArg Fin.val h; dsimp [nFin] at this; omega
          have hne_last : (⟨(s.perm a).1 - 1, by omega⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [haj, hai, ↓reduceIte, Function.update_of_ne hai, hlt, ↓reduceDIte, hpne0,
            Equiv.swap_apply_of_ne_of_ne hne_n hne_last, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> omega
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr
      exact ⟨r'.succ, Fin.succ_ne_zero r', (hshift _ _ _ r').symm⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
      exact ⟨r'.castSucc, Fin.castSucc_ne_last r', hshift _ _ _ r'⟩
  · -- Case 4: `k = last`, `base j + 1 < 2N` (interior step up)
    subst hkl
    let nFin : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
    have hshift : ∀ (h1 h2 h3) (r : Fin (n + 1)),
        ({ axis := s.axis, hi := s.hi,
           base := Function.update s.base (s.perm.symm nFin)
             (s.base (s.perm.symm nFin) + 1),
           perm := s.perm.trans (rotDownInit n).symm,
           haxis_base := h1, hbase_lt := h2, hperm_axis := h3 } : BdrySimplex (n + 1) N).vertex
          r.succ = s.vertex r.castSucc := by
      intro _ _ _ r; ext a
      simp only [BdrySimplex.vertex_coord, Equiv.trans_apply, rotDownInit_symm_apply_eq]
      by_cases ha : a = s.axis
      · simp [ha]
      · have hlt := perm_lt_of_ne_axis s ha
        simp only [ha, ↓reduceIte]
        by_cases haj : a = s.perm.symm nFin
        · subst haj
          have hpn : s.perm (s.perm.symm nFin) = nFin := s.perm.apply_symm_apply _
          simp only [Function.update_self, hpn, nFin, show n < n + 1 by omega, ↓reduceDIte,
            ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
          have hr := r.2
          split_ifs <;> omega
        · have hpne : (s.perm a).1 ≠ n := fun h ↦ haj (by
            have : s.perm a = nFin := Fin.ext h
            exact (s.perm.symm_apply_eq.mpr this.symm).symm)
          rw [Function.update_of_ne haj]
          simp only [hlt, ↓reduceDIte, hpne, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
      exact ⟨r'.castSucc, Fin.castSucc_ne_last r', (hshift _ _ _ r').symm⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr
      exact ⟨r'.succ, Fin.succ_ne_zero r', hshift _ _ _ r'⟩
  · -- Case 5: `k = last`, `base j + 1 = 2N`, `hi = true` (ridge `(i, 2N) ↔ (j, 2N)`)
    subst hkl
    let nFin : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
    have hpt : ∀ (h1 h2 h3) (r : Fin (n + 2)), r ≠ Fin.last (n + 1) →
        ({ axis := s.perm.symm nFin, hi := true,
           base := Function.update (Function.update s.base s.axis (2 * N - 1))
             (s.perm.symm nFin) (2 * N),
           perm := s.perm.trans (Equiv.swap nFin (Fin.last (n + 1))),
           haxis_base := h1, hbase_lt := h2, hperm_axis := h3 } : BdrySimplex (n + 1) N).vertex r =
          s.vertex r := by
      intro _ _ _ r hr; ext a
      simp only [BdrySimplex.vertex_coord, Equiv.trans_apply]
      have hrlt : r.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.2)
        (fun h ↦ hr (Fin.ext h))
      by_cases haj : a = s.perm.symm nFin
      · subst haj
        have hne_ax : s.perm.symm nFin ≠ s.axis := fun h ↦ by
          have : s.perm (s.perm.symm nFin) = nFin := s.perm.apply_symm_apply _
          rw [h, s.hperm_axis] at this
          have := congrArg Fin.val this; dsimp [nFin] at this; omega
        have hpn : s.perm (s.perm.symm nFin) = nFin := s.perm.apply_symm_apply _
        have hbn : s.base (s.perm.symm nFin) = 2 * N - 1 := by
          have := s.hbase_lt _ hne_ax
          have hbj' : ¬ s.base (s.perm.symm nFin) + 1 < 2 * N := hbj2
          omega
        simp only [↓reduceIte, hne_ax, hpn, hbn, nFin]
        split_ifs <;> omega
      · by_cases hai : a = s.axis
        · subst hai
          simp only [haj, ↓reduceIte, hhi2, Function.update_of_ne haj, Function.update_self,
            s.hperm_axis, Equiv.swap_apply_right, nFin]
          split_ifs <;> omega
        · have hpnen : s.perm a ≠ nFin := fun h ↦
            haj (s.perm.symm_apply_eq.mpr h.symm).symm
          have hpnel : s.perm a ≠ Fin.last (n + 1) := fun h ↦
            hai (s.perm.injective (h.trans s.hperm_axis.symm))
          simp only [haj, hai, ↓reduceIte, Function.update_of_ne haj, Function.update_of_ne hai,
            Equiv.swap_apply_of_ne_of_ne hpnen hpnel]
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, (hpt _ _ _ r hr).symm.trans h⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨r, hr, (hpt _ _ _ r hr).trans h⟩⟩
  · -- Case 6: `k = last`, `base j + 1 = 2N`, `hi = false` (ridge `(i, 0) ↔ (j, 2N)`)
    subst hkl
    have hhi_f : s.hi = false := Bool.eq_false_iff.mpr hhi2
    let nFin : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
    have hshift : ∀ (h1 h2 h3) (r : Fin (n + 1)),
        ({ axis := s.perm.symm nFin, hi := true,
           base := Function.update s.base (s.perm.symm nFin) (2 * N),
           perm := (s.perm.trans (rotDownInit n).symm).trans (Equiv.swap 0 (Fin.last (n + 1))),
           haxis_base := h1, hbase_lt := h2, hperm_axis := h3 } : BdrySimplex (n + 1) N).vertex
          r.succ = s.vertex r.castSucc := by
      intro _ _ _ r; ext a
      simp only [BdrySimplex.vertex_coord, Equiv.trans_apply, rotDownInit_symm_apply_eq]
      by_cases haj : a = s.perm.symm nFin
      · subst haj
        have hne_ax : s.perm.symm nFin ≠ s.axis := fun h ↦ by
          have : s.perm (s.perm.symm nFin) = nFin := s.perm.apply_symm_apply _
          rw [h, s.hperm_axis] at this
          have := congrArg Fin.val this; dsimp [nFin] at this; omega
        have hpn : s.perm (s.perm.symm nFin) = nFin := s.perm.apply_symm_apply _
        have hbn : s.base (s.perm.symm nFin) = 2 * N - 1 := by
          have := s.hbase_lt _ hne_ax
          have hbj' : ¬ s.base (s.perm.symm nFin) + 1 < 2 * N := hbj2
          omega
        simp only [↓reduceIte, hne_ax, hpn, hbn, Fin.val_castSucc, nFin]
        have hr := r.2
        split_ifs <;> omega
      · by_cases hai : a = s.axis
        · subst hai
          have hnot : ¬ (Fin.last (n + 1)).1 < n + 1 := by simp
          simp only [haj, ↓reduceIte, hhi_f, Bool.false_eq_true, Function.update_of_ne haj,
            s.haxis_base, s.hperm_axis, hnot, ↓reduceDIte, Equiv.swap_apply_right, Fin.val_zero,
            Fin.val_succ]
          split_ifs <;> omega
        · have hlt := perm_lt_of_ne_axis s hai
          have hpnen : (s.perm a).1 ≠ n := fun h ↦
            haj (s.perm.symm_apply_eq.mpr (Fin.ext h).symm).symm
          have hne0 : (⟨(s.perm a).1 + 1, by omega⟩ : Fin (n + 2)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hnel : (⟨(s.perm a).1 + 1, by omega⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [haj, hai, ↓reduceIte, Function.update_of_ne haj, hlt, ↓reduceDIte, hpnen,
            Equiv.swap_apply_of_ne_of_ne hne0 hnel, Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
      exact ⟨r'.castSucc, Fin.castSucc_ne_last r', (hshift _ _ _ r').symm⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr
      exact ⟨r'.succ, Fin.succ_ne_zero r', hshift _ _ _ r'⟩
  · -- Case 7: intermediate facet (`0 < k < last`)
    let km1 : Fin (n + 2) := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
    have hpt : ∀ (h1 h2 h3) (r : Fin (n + 2)), r ≠ k →
        ({ axis := s.axis, hi := s.hi, base := s.base,
           perm := s.perm.trans (Equiv.swap km1 k),
           haxis_base := h1, hbase_lt := h2, hperm_axis := h3 } : BdrySimplex (n + 1) N).vertex r =
          s.vertex r := by
      intro _ _ _ r hr; ext a
      simp only [BdrySimplex.vertex_coord, Equiv.trans_apply]
      by_cases ha : a = s.axis
      · simp [ha]
      · simp only [ha, ↓reduceIte]
        have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        have hrne : r.1 ≠ k.1 := fun h ↦ hr (Fin.ext h)
        by_cases h1 : s.perm a = km1
        · simp only [h1, Equiv.swap_apply_left, km1]; split_ifs <;> omega
        · by_cases h2 : s.perm a = k
          · simp only [h2, Equiv.swap_apply_right, km1]; split_ifs <;> omega
          · simp only [Equiv.swap_apply_of_ne_of_ne h1 h2]
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, (hpt _ _ _ r hr).symm.trans h⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨r, hr, (hpt _ _ _ r hr).trans h⟩⟩

/-- `upperMate` is fixed-point-free on all pairs `(s, k)`. -/
private lemma upperMate_ne {n N : ℕ} (hN : 1 ≤ N)
    (s : BdrySimplex (n + 1) N) (k : Fin (n + 2)) :
    upperMate hN s k ≠ (s, k) := by
  dsimp only [upperMate]
  split_ifs with hk0 hbj hhi hkl hbj2 hhi2
  · intro h; have := congrArg Prod.snd h; dsimp at this; rw [hk0] at this
    exact (Fin.last_pos (n := n)).ne' this
  · intro h
    have hax : s.perm.symm 0 = s.axis := congrArg (fun p ↦ p.1.axis) h
    have : s.perm (s.perm.symm 0) = 0 := s.perm.apply_symm_apply 0
    rw [hax, s.hperm_axis] at this; exact (Fin.last_pos (n := n)).ne' this
  · intro h; have := congrArg Prod.snd h; dsimp at this; rw [hk0] at this
    exact (Fin.last_pos (n := n)).ne' this
  · intro h; have := congrArg Prod.snd h; dsimp at this; rw [hkl] at this
    exact (Fin.last_pos (n := n)).ne this
  · intro h
    have hax : s.perm.symm ⟨n, by omega⟩ = s.axis := congrArg (fun p ↦ p.1.axis) h
    have : s.perm (s.perm.symm ⟨n, by omega⟩) = ⟨n, by omega⟩ := s.perm.apply_symm_apply _
    rw [hax, s.hperm_axis] at this; have := congrArg Fin.val this; dsimp at this; omega
  · intro h; have := congrArg Prod.snd h; dsimp at this; rw [hkl] at this
    exact (Fin.last_pos (n := n)).ne this
  · intro h
    have hp : s.perm.trans (Equiv.swap ⟨k.1 - 1, by omega⟩ k) = s.perm :=
      congrArg (fun p ↦ p.1.perm) h
    have h1 := Equiv.congr_fun hp (s.perm.symm k)
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_right] at h1
    have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hk0 (Fin.ext h0)
    have := congrArg Fin.val h1; dsimp at this; omega

/-- `upperMate` preserves the upper hemisphere `H_+` for every non-equator facet! -/
private lemma upperMate_inUpper {n N : ℕ} (hN : 1 ≤ N)
    {s : BdrySimplex (n + 1) N} {k : Fin (n + 2)}
    (hup : s.inUpper) (hneq : ¬ IsEquatorFacet s k) :
    (upperMate hN s k).1.inUpper := by
  dsimp only [upperMate]
  split_ifs with hk0 hbj hhi hkl hbj2 hhi2
  · -- Case 1: `k = 0`, `0 < base j`
    rw [BdrySimplex.inUpper_iff] at hup ⊢
    by_cases ha : s.axis = Fin.last (n + 1)
    · simpa [ha] using hup
    · simp only [ha, ↓reduceIte] at hup ⊢
      by_cases hj : Fin.last (n + 1) = s.perm.symm 0
      · rw [hj, Function.update_self]
        have hne_N : s.base (Fin.last (n + 1)) ≠ N := fun hbaseN ↦
          hneq ⟨ha, hk0, by rw [hj, s.perm.apply_symm_apply], hbaseN⟩
        rw [← hj]; omega
      · rw [Function.update_of_ne hj]; exact hup
  · -- Case 2: `k = 0`, `base j = 0`, `hi = false`
    rw [BdrySimplex.inUpper_iff] at hup ⊢
    have ha_ne : s.axis ≠ Fin.last (n + 1) := by
      intro ha; simp only [ha, ↓reduceIte] at hup; rw [hhi] at hup; cases hup
    simp only [ha_ne, ↓reduceIte] at hup
    have hj_ne : s.perm.symm 0 ≠ Fin.last (n + 1) := by
      intro hj; rw [hj] at hbj; omega
    simp only [hj_ne, ↓reduceIte]; exact hup
  · -- Case 3: `k = 0`, `base j = 0`, `hi = true`
    rw [BdrySimplex.inUpper_iff] at hup ⊢
    by_cases ha : s.axis = Fin.last (n + 1)
    · have hj_ne : s.perm.symm 0 ≠ Fin.last (n + 1) := by
        intro hj; rw [← ha] at hj
        have : s.perm (s.perm.symm 0) = 0 := s.perm.apply_symm_apply 0
        rw [hj, s.hperm_axis] at this; exact (Fin.last_pos (n := n)).ne' this
      simp only [hj_ne, ↓reduceIte]
      rw [← ha, Function.update_self]; omega
    · simp only [ha, ↓reduceIte] at hup
      have hj_ne : s.perm.symm 0 ≠ Fin.last (n + 1) := by intro hj; rw [hj] at hbj; omega
      simp only [hj_ne, ↓reduceIte, Function.update_of_ne (Ne.symm ha)]; exact hup
  · -- Case 4: `k = last`, `base j + 1 < 2N`
    rw [BdrySimplex.inUpper_iff] at hup ⊢
    by_cases ha : s.axis = Fin.last (n + 1)
    · simpa [ha] using hup
    · simp only [ha, ↓reduceIte] at hup ⊢
      by_cases hj : Fin.last (n + 1) = s.perm.symm ⟨n, by omega⟩
      · rw [hj, Function.update_self, ← hj]; omega
      · rw [Function.update_of_ne hj]; exact hup
  · -- Case 5: `k = last`, `base j + 1 = 2N`, `hi = true`
    rw [BdrySimplex.inUpper_iff] at hup ⊢
    by_cases hj : s.perm.symm ⟨n, by omega⟩ = Fin.last (n + 1)
    · simp [hj]
    · simp only [hj, ↓reduceIte, Function.update_of_ne (Ne.symm hj)]
      by_cases ha : s.axis = Fin.last (n + 1)
      · rw [← ha, Function.update_self]; omega
      · simp only [ha, ↓reduceIte] at hup
        rw [Function.update_of_ne (Ne.symm ha)]; exact hup
  · -- Case 6: `k = last`, `base j + 1 = 2N`, `hi = false`
    rw [BdrySimplex.inUpper_iff] at hup ⊢
    have ha_ne : s.axis ≠ Fin.last (n + 1) := by
      intro ha; simp only [ha, ↓reduceIte] at hup; exact hhi2 hup
    simp only [ha_ne, ↓reduceIte] at hup
    by_cases hj : s.perm.symm ⟨n, by omega⟩ = Fin.last (n + 1)
    · simp [hj]
    · simp only [hj, ↓reduceIte, Function.update_of_ne (Ne.symm hj)]; exact hup
  · -- Case 7: intermediate facet
    exact hup

/-- `upperMate` never lands on an equator facet when applied to a non-equator facet in `H_+`. -/
private lemma upperMate_not_isEquatorFacet {n N : ℕ} (hN : 1 ≤ N)
    {s : BdrySimplex (n + 1) N} {k : Fin (n + 2)}
    (hup : s.inUpper) (_hneq : ¬ IsEquatorFacet s k) :
    ¬ IsEquatorFacet (upperMate hN s k).1 (upperMate hN s k).2 := by
  dsimp only [upperMate]
  rw [isEquatorFacet_iff]
  split_ifs with hk0 hbj hhi hkl hbj2 hhi2
  · rintro ⟨_, h0, _, _⟩; exact (Fin.last_pos (n := n)).ne' h0
  · rintro ⟨hj_ne, _, hp0, hbaseN⟩
    have hlast : s.perm (Fin.last (n + 1)) = Fin.last (n + 1) := by
      have : (Equiv.swap (0 : Fin (n + 2)) (Fin.last (n + 1))) (s.perm (Fin.last (n + 1))) = 0 :=
        hp0
      have h2 := congrArg (Equiv.swap (0 : Fin (n + 2)) (Fin.last (n + 1))) this
      simpa using h2
    have hax : s.axis = Fin.last (n + 1) := s.perm.injective (s.hperm_axis.trans hlast.symm)
    rw [BdrySimplex.inUpper_iff] at hup
    simp only [hax, ↓reduceIte] at hup
    rw [hhi] at hup; cases hup
  · rintro ⟨_, h0, _, _⟩; exact (Fin.last_pos (n := n)).ne' h0
  · rintro ⟨ha_ne, _, hp0, hbaseN⟩
    have hpn : s.perm (Fin.last (n + 1)) = ⟨n, by omega⟩ := by
      have h1 : (rotDownInit n).symm (s.perm (Fin.last (n + 1))) = 0 := hp0
      have h2 := congrArg (rotDownInit n) h1
      rw [Equiv.apply_symm_apply] at h2
      rw [h2]; exact rotDownInit_zero n
    have hj_eq : Fin.last (n + 1) = s.perm.symm ⟨n, by omega⟩ :=
      (s.perm.symm_apply_eq.mpr hpn.symm).symm
    dsimp only at hbaseN
    rw [hj_eq, Function.update_self, ← hj_eq] at hbaseN
    rw [BdrySimplex.inUpper_iff] at hup
    simp only [ha_ne, ↓reduceIte] at hup
    omega
  · rintro ⟨_, h0, _, _⟩; exact (Fin.last_pos (n := n)).ne' h0
  · rintro ⟨hj_ne, _, hp0, hbaseN⟩
    have h1 : (Equiv.swap (0 : Fin (n + 2)) (Fin.last (n + 1)))
        ((rotDownInit n).symm (s.perm (Fin.last (n + 1)))) = 0 := hp0
    have h2 := congrArg (Equiv.swap (0 : Fin (n + 2)) (Fin.last (n + 1))) h1
    simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at h2
    have h3 : s.perm (Fin.last (n + 1)) = Fin.last (n + 1) := by
      have := congrArg (rotDownInit n) h2
      rw [Equiv.apply_symm_apply] at this
      rw [this]; exact rotDownInit_last n
    have hax : s.axis = Fin.last (n + 1) := s.perm.injective (s.hperm_axis.trans h3.symm)
    rw [BdrySimplex.inUpper_iff] at hup
    simp only [hax, ↓reduceIte] at hup
    exact hhi2 hup
  · rintro ⟨_, h0, _, _⟩; exact hk0 h0

/-- `upperMate` is an involution on all pairs `(s, k)`. -/
private lemma upperMate_involutive {n N : ℕ} (hN : 1 ≤ N)
    (s : BdrySimplex (n + 1) N) (k : Fin (n + 2)) :
    upperMate hN (upperMate hN s k).1 (upperMate hN s k).2 = (s, k) := by
  -- Helper: check each of the 7 branches directly!
  by_cases hk0 : k = 0
  · subst hk0
    let j := s.perm.symm 0
    have hj_ne : j ≠ s.axis := fun h ↦ by
      have : s.perm j = 0 := s.perm.apply_symm_apply 0
      rw [h, s.hperm_axis] at this; exact (Fin.last_pos (n := n)).ne' this
    by_cases hbj : 0 < s.base j
    · -- Case 1 ↔ Case 4
      have hstep : upperMate hN s 0 =
          ({ axis := s.axis, hi := s.hi,
             base := Function.update s.base j (s.base j - 1),
             perm := s.perm.trans (rotDownInit n),
             haxis_base := by rw [Function.update_of_ne hj_ne.symm, s.haxis_base],
             hbase_lt := fun a ha ↦ by
               by_cases haj : a = j
               · subst haj; rw [Function.update_self]; have := s.hbase_lt j ha; omega
               · rw [Function.update_of_ne haj]; exact s.hbase_lt a ha
             hperm_axis := by simp [s.hperm_axis, rotDownInit_last] }, Fin.last (n + 1)) := by
        simp [upperMate, j, hbj]
      rw [hstep]
      have hj' : (s.perm.trans (rotDownInit n)).symm ⟨n, by omega⟩ = j := by
        apply (s.perm.trans (rotDownInit n)).injective
        simp [j, rotDownInit_zero]
      have hbj' : Function.update s.base j (s.base j - 1) j + 1 < 2 * N := by
        rw [Function.update_self]; have := s.hbase_lt j hj_ne; omega
      dsimp only [upperMate]
      simp only [(Fin.last_pos (n := n)).ne', ↓reduceDIte, hj', hbj']
      refine Prod.ext (bdrySimplex_ext rfl rfl ?_ ?_) rfl
      · ext a
        dsimp only
        by_cases haj : a = j
        · subst haj; rw [Function.update_self, Function.update_self]; omega
        · rw [Function.update_of_ne haj, Function.update_of_ne haj]
      · ext a; simp
    · by_cases hhi : s.hi = false
      · -- Case 2 ↔ Case 2
        have hstep : upperMate hN s 0 =
            ({ axis := j, hi := false, base := s.base,
               perm := s.perm.trans (Equiv.swap 0 (Fin.last (n + 1))),
               haxis_base := by simp; omega,
               hbase_lt := fun a ha ↦ by
                 by_cases hai : a = s.axis
                 · subst hai; rw [s.haxis_base, hhi]; simp; omega
                 · exact s.hbase_lt a hai
               hperm_axis := by simp [j] }, 0) := by
          simp [upperMate, j, hbj, hhi]
        rw [hstep]
        have hi' : (s.perm.trans (Equiv.swap 0 (Fin.last (n + 1)))).symm 0 = s.axis := by
          apply (s.perm.trans (Equiv.swap 0 (Fin.last (n + 1)))).injective
          simp [s.hperm_axis]
        have hbi' : ¬ 0 < s.base s.axis := by rw [s.haxis_base, hhi]; simp
        dsimp only [upperMate]
        simp only [↓reduceDIte, hi', hbi']
        refine Prod.ext (bdrySimplex_ext rfl hhi.symm rfl ?_) rfl
        ext a; simp
      · -- Case 3 ↔ Case 6
        have hhi_t : s.hi = true := Bool.eq_true_of_not_eq_false hhi
        have hstep : upperMate hN s 0 =
            ({ axis := j, hi := false,
               base := Function.update s.base s.axis (2 * N - 1),
               perm := (s.perm.trans (rotDownInit n)).trans
                 (Equiv.swap ⟨n, by omega⟩ (Fin.last (n + 1))),
               haxis_base := by rw [Function.update_of_ne hj_ne]; simp; omega,
               hbase_lt := fun a ha ↦ by
                 by_cases hai : a = s.axis
                 · subst hai; rw [Function.update_self]; omega
                 · rw [Function.update_of_ne hai]; exact s.hbase_lt a hai
               hperm_axis := by simp [j, rotDownInit_zero] }, Fin.last (n + 1)) := by
          simp [upperMate, j, hbj, hhi]
        rw [hstep]
        have hi' : ((s.perm.trans (rotDownInit n)).trans
            (Equiv.swap ⟨n, by omega⟩ (Fin.last (n + 1)))).symm ⟨n, by omega⟩ = s.axis := by
          apply ((s.perm.trans (rotDownInit n)).trans
            (Equiv.swap ⟨n, by omega⟩ (Fin.last (n + 1)))).injective
          simp [s.hperm_axis, rotDownInit_last]
        have hbi' : ¬ (Function.update s.base s.axis (2 * N - 1)) s.axis + 1 < 2 * N := by
          rw [Function.update_self]; omega
        dsimp only [upperMate]
        simp only [(Fin.last_pos (n := n)).ne', ↓reduceDIte, hi', hbi', Bool.false_eq_true]
        refine Prod.ext (bdrySimplex_ext rfl hhi_t.symm ?_ ?_) rfl
        · ext a
          dsimp only
          by_cases hai : a = s.axis
          · subst hai; rw [Function.update_self, s.haxis_base, hhi_t]; simp
          · rw [Function.update_of_ne hai, Function.update_of_ne hai]
        · ext a
          simp only [Equiv.trans_apply]
          by_cases haj : a = j
          · subst haj; simp [j, rotDownInit_zero, rotDownInit_symm_last]
          · by_cases hai : a = s.axis
            · subst hai; simp [s.hperm_axis, rotDownInit_last, rotDownInit_symm_lastInit]
            · have hlt := perm_lt_of_ne_axis s hai
              have hpne0 : (s.perm a).1 ≠ 0 := fun h ↦
                haj (s.perm.symm_apply_eq.mpr (Fin.ext h).symm).symm
              have hne_n : (⟨(s.perm a).1 - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨n, by omega⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hne_l : (⟨(s.perm a).1 - 1, by omega⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hlt1 : (s.perm a).1 - 1 < n + 1 := by omega
              have hne_n' : (s.perm a).1 - 1 ≠ n := by omega
              have hne0' : (⟨(s.perm a).1 - 1 + 1, by omega⟩ : Fin (n + 2)) ≠ 0 := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hnel' : (⟨(s.perm a).1 - 1 + 1, by omega⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp only [rotDownInit_apply_eq, rotDownInit_symm_apply_eq, hlt, hpne0,
                ↓reduceDIte,
                ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne_n hne_l, hlt1, hne_n',
                Equiv.swap_apply_of_ne_of_ne hne0' hnel']
              omega
  · by_cases hkl : k = Fin.last (n + 1)
    · subst hkl
      let j := s.perm.symm ⟨n, by omega⟩
      have hj_ne : j ≠ s.axis := fun h ↦ by
        have : s.perm j = ⟨n, by omega⟩ := s.perm.apply_symm_apply _
        rw [h, s.hperm_axis] at this; have := congrArg Fin.val this; dsimp at this; omega
      by_cases hbj : s.base j + 1 < 2 * N
      · -- Case 4 ↔ Case 1
        have hstep : upperMate hN s (Fin.last (n + 1)) =
            ({ axis := s.axis, hi := s.hi,
               base := Function.update s.base j (s.base j + 1),
               perm := s.perm.trans (rotDownInit n).symm,
               haxis_base := by rw [Function.update_of_ne hj_ne.symm, s.haxis_base],
               hbase_lt := fun a ha ↦ by
                 by_cases haj : a = j
                 · subst haj; rw [Function.update_self]; exact hbj
                 · rw [Function.update_of_ne haj]; exact s.hbase_lt a ha
               hperm_axis := by
                 simp [s.hperm_axis, rotDownInit_symm_last] }, 0) := by
          simp [upperMate, hk0, j, hbj]
        rw [hstep]
        have hj' : (s.perm.trans (rotDownInit n).symm).symm 0 = j := by
          apply (s.perm.trans (rotDownInit n).symm).injective
          simp [j, rotDownInit_symm_lastInit]
        have hbj' : 0 < Function.update s.base j (s.base j + 1) j := by
          rw [Function.update_self]; omega
        dsimp only [upperMate]
        simp only [↓reduceDIte, hj', hbj']
        refine Prod.ext (bdrySimplex_ext rfl rfl ?_ ?_) rfl
        · ext a
          dsimp only
          by_cases haj : a = j
          · subst haj; rw [Function.update_self, Function.update_self]; omega
          · rw [Function.update_of_ne haj, Function.update_of_ne haj]
        · ext a; simp
      · by_cases hhi : s.hi = true
        · -- Case 5 ↔ Case 5
          have hstep : upperMate hN s (Fin.last (n + 1)) =
              ({ axis := j, hi := true,
                 base := Function.update (Function.update s.base s.axis (2 * N - 1)) j (2 * N),
                 perm := s.perm.trans (Equiv.swap ⟨n, by omega⟩ (Fin.last (n + 1))),
                 haxis_base := by simp,
                 hbase_lt := fun a ha ↦ by
                   rw [Function.update_of_ne ha]
                   by_cases hai : a = s.axis
                   · subst hai; rw [Function.update_self]; omega
                   · rw [Function.update_of_ne hai]; exact s.hbase_lt a hai
                 hperm_axis := by simp [j] }, Fin.last (n + 1)) := by
            simp [upperMate, hk0, j, hbj, hhi]
          rw [hstep]
          have hi' : (s.perm.trans (Equiv.swap ⟨n, by omega⟩ (Fin.last (n + 1)))).symm
              ⟨n, by omega⟩ = s.axis := by
            apply (s.perm.trans (Equiv.swap ⟨n, by omega⟩ (Fin.last (n + 1)))).injective
            simp [s.hperm_axis]
          have hbi' : ¬ Function.update (Function.update s.base s.axis (2 * N - 1)) j (2 * N)
              s.axis + 1 < 2 * N := by
            rw [Function.update_of_ne hj_ne.symm, Function.update_self]; omega
          dsimp only [upperMate]
          simp only [(Fin.last_pos (n := n)).ne', ↓reduceDIte, hi', hbi']
          refine Prod.ext (bdrySimplex_ext rfl hhi.symm ?_ ?_) rfl
          · ext a
            dsimp only
            by_cases hai : a = s.axis
            · subst hai; rw [Function.update_self, s.haxis_base, hhi]; simp
            · rw [Function.update_of_ne hai]
              by_cases haj : a = j
              · subst haj; rw [Function.update_self]; have := s.hbase_lt j hj_ne; omega
              · rw [Function.update_of_ne haj, Function.update_of_ne haj, Function.update_of_ne hai]
          · ext a; simp
        · -- Case 6 ↔ Case 3
          have hhi_f : s.hi = false := Bool.eq_false_iff.mpr hhi
          have hstep : upperMate hN s (Fin.last (n + 1)) =
              ({ axis := j, hi := true,
                 base := Function.update s.base j (2 * N),
                 perm := (s.perm.trans (rotDownInit n).symm).trans
                   (Equiv.swap 0 (Fin.last (n + 1))),
                 haxis_base := by simp,
                 hbase_lt := fun a ha ↦ by
                   rw [Function.update_of_ne ha]
                   by_cases hai : a = s.axis
                   · subst hai; rw [s.haxis_base, hhi_f]; simp; omega
                   · exact s.hbase_lt a hai
                 hperm_axis := by simp [j, rotDownInit_symm_lastInit] }, 0) := by
            simp [upperMate, hk0, j, hbj, hhi]
          rw [hstep]
          have hi' : ((s.perm.trans (rotDownInit n).symm).trans
              (Equiv.swap 0 (Fin.last (n + 1)))).symm 0 = s.axis := by
            apply ((s.perm.trans (rotDownInit n).symm).trans
              (Equiv.swap 0 (Fin.last (n + 1)))).injective
            simp [s.hperm_axis, rotDownInit_symm_last]
          have hbi' : ¬ 0 < Function.update s.base j (2 * N) s.axis := by
            rw [Function.update_of_ne hj_ne.symm, s.haxis_base, hhi_f]; simp
          dsimp only [upperMate]
          simp only [↓reduceDIte, hi', hbi', Bool.true_eq_false]
          refine Prod.ext (bdrySimplex_ext rfl hhi_f.symm ?_ ?_) rfl
          · ext a
            dsimp only
            by_cases haj : a = j
            · subst haj; rw [Function.update_self]; have := s.hbase_lt j hj_ne; omega
            · rw [Function.update_of_ne haj, Function.update_of_ne haj]
          · ext a
            simp only [Equiv.trans_apply]
            by_cases haj : a = j
            · subst haj; simp [j, rotDownInit_symm_lastInit, rotDownInit_last]
            · by_cases hai : a = s.axis
              · subst hai; simp [s.hperm_axis, rotDownInit_symm_last, rotDownInit_zero]
              · have hlt := perm_lt_of_ne_axis s hai
                have hpnen : (s.perm a).1 ≠ n := fun h ↦
                  haj (s.perm.symm_apply_eq.mpr (Fin.ext h).symm).symm
                have hne0 : (⟨(s.perm a).1 + 1, by omega⟩ : Fin (n + 2)) ≠ 0 := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hnel : (⟨(s.perm a).1 + 1, by omega⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hlt1 : (s.perm a).1 + 1 < n + 1 := by omega
                have hne0' : (s.perm a).1 + 1 ≠ 0 := by omega
                have hnen' : (⟨(s.perm a).1 + 1 - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨n, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                have hnel' : (⟨(s.perm a).1 + 1 - 1, by omega⟩ : Fin (n + 2)) ≠
                    Fin.last (n + 1) := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                simp only [rotDownInit_apply_eq, rotDownInit_symm_apply_eq, hlt, hpnen,
                  ↓reduceDIte, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hne0 hnel, hlt1, hne0',
                  Equiv.swap_apply_of_ne_of_ne hnen' hnel']
                omega
    · -- Case 7 ↔ Case 7
      have hstep : upperMate hN s k =
          ({ axis := s.axis, hi := s.hi, base := s.base,
             perm := s.perm.trans (Equiv.swap ⟨k.1 - 1, by omega⟩ k),
             haxis_base := s.haxis_base, hbase_lt := s.hbase_lt,
             hperm_axis := by
               rw [Equiv.trans_apply, s.hperm_axis]
               refine Equiv.swap_apply_of_ne_of_ne ?_ (Ne.symm hkl)
               intro h; have := congrArg Fin.val h; dsimp at this; omega }, k) := by
        simp [upperMate, hk0, hkl]
      rw [hstep]
      dsimp only [upperMate]
      simp only [hk0, hkl, ↓reduceDIte]
      refine Prod.ext (bdrySimplex_ext rfl rfl rfl ?_) rfl
      ext a; simp

/-- Bijection from `BdrySimplex n N` to equator facets of `H_+` in `BdrySimplex (n + 1) N`:
inserts coordinate `Fin.last (n + 1)` with `base = N` and `perm =
  0`, shifting other ranks up by 1. -/
private def liftEquator {n N : ℕ} (hN : 1 ≤ N) (t : BdrySimplex n N) : BdrySimplex (n + 1) N where
  axis := t.axis.castSucc
  hi := t.hi
  base := Fin.snoc (α := fun _ ↦ ℕ) t.base N
  perm :=
    { toFun := fun a ↦
        if ha : a.1 < n + 1 then (t.perm ⟨a.1, ha⟩).succ else 0
      invFun := fun r ↦
        if hr : r = 0 then Fin.last (n + 1) else (t.perm.symm (r.pred hr)).castSucc
      left_inv := fun a ↦ by
        by_cases ha : a.1 < n + 1
        · simp only [ha, ↓reduceDIte, Fin.succ_ne_zero, Fin.pred_succ, Equiv.symm_apply_apply]
          ext; rfl
        · simp only [ha, ↓reduceDIte]
          ext; dsimp; omega
      right_inv := fun r ↦ by
        by_cases hr : r = 0
        · simp [hr]
        · simp only [hr, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply,
            Fin.succ_pred] }
  haxis_base := by simp [t.haxis_base]
  hbase_lt := fun a ha ↦ by
    cases a using Fin.lastCases with
    | last => rw [Fin.snoc_last]; omega
    | cast a =>
      rw [Fin.snoc_castSucc]
      exact t.hbase_lt a fun heq ↦ ha (congrArg Fin.castSucc heq)
  hperm_axis := by
    simp only [Equiv.coe_fn_mk, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, t.hperm_axis,
      Fin.succ_last]

private lemma liftEquator_inUpper {n N : ℕ} (hN : 1 ≤ N) (t : BdrySimplex n N) :
    (liftEquator hN t).inUpper := by
  rw [BdrySimplex.inUpper_iff]
  simp [liftEquator, Fin.castSucc_ne_last]

private lemma liftEquator_isEquatorFacet {n N : ℕ} (hN : 1 ≤ N) (t : BdrySimplex n N) :
    IsEquatorFacet (liftEquator hN t) 0 := by
  refine ⟨Fin.castSucc_ne_last t.axis, rfl, ?_, by simp [liftEquator]⟩
  simp [liftEquator]

private lemma liftEquator_vertex {n N : ℕ} (hN : 1 ≤ N) (t : BdrySimplex n N)
    (k : Fin (n + 1)) :
    (liftEquator hN t).vertex k.succ = Fin.snoc (α := fun _ ↦ ℕ) (t.vertex k) N := by
  ext a
  cases a using Fin.lastCases with
  | last =>
    simp [BdrySimplex.vertex_coord, liftEquator, (Fin.castSucc_ne_last t.axis).symm]
  | cast a =>
    simp only [BdrySimplex.vertex_coord, liftEquator, Fin.snoc_castSucc, Fin.castSucc_inj,
      Equiv.coe_fn_mk, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_succ]
    by_cases ha : a = t.axis
    · simp only [ha, ↓reduceIte]
    · simp only [ha, ↓reduceIte]; congr 1; split_ifs <;> omega

private lemma liftEquator_injective {n N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (liftEquator (n := n) hN) := by
  intro t₁ t₂ h
  have hax : t₁.axis = t₂.axis :=
    Fin.castSucc_injective (n + 1) (congrArg (fun s : BdrySimplex (n + 1) N ↦ s.axis) h)
  have hhi : t₁.hi = t₂.hi := congrArg (fun s : BdrySimplex (n + 1) N ↦ s.hi) h
  have hbase : t₁.base = t₂.base := funext fun a ↦ by
    have := congrFun (congrArg (fun s : BdrySimplex (n + 1) N ↦ s.base) h) a.castSucc
    simpa [liftEquator] using this
  have hperm : t₁.perm = t₂.perm := Equiv.ext fun a ↦ by
    have := Equiv.congr_fun (congrArg (fun s : BdrySimplex (n + 1) N ↦ s.perm) h) a.castSucc
    simp only [liftEquator, Equiv.coe_fn_mk, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
      Fin.eta] at this
    exact Fin.succ_injective _ this
  exact bdrySimplex_ext hax hhi hbase hperm

private lemma exists_liftEquator_of_isEquatorFacet {n N : ℕ} (hN : 1 ≤ N)
    {s : BdrySimplex (n + 1) N} {k : Fin (n + 2)} (heq : IsEquatorFacet s k) :
    k = 0 ∧ ∃ t : BdrySimplex n N, liftEquator hN t = s := by
  obtain ⟨hax_ne, rfl, hp0, hbN⟩ := heq
  refine ⟨rfl, ?_⟩
  obtain ⟨ax₀, hax₀⟩ := Fin.exists_castSucc_eq.mpr hax_ne
  have hp_pos : ∀ a : Fin (n + 1), s.perm a.castSucc ≠ 0 := fun a h ↦
    Fin.castSucc_ne_last a (s.perm.injective (h.trans hp0.symm))
  have hp_symm_ne : ∀ r : Fin (n + 1), s.perm.symm r.succ ≠ Fin.last (n + 1) := fun r h ↦ by
    have : s.perm (s.perm.symm r.succ) = r.succ := s.perm.apply_symm_apply _
    rw [h, hp0] at this; exact Fin.succ_ne_zero r this.symm
  let t : BdrySimplex n N :=
    { axis := ax₀
      hi := s.hi
      base := Fin.init s.base
      perm :=
        { toFun := fun a ↦ (s.perm a.castSucc).pred (hp_pos a)
          invFun := fun r ↦ ⟨(s.perm.symm r.succ).1, by
            have hne := hp_symm_ne r
            have h1 := (s.perm.symm r.succ).2
            have h2 : (s.perm.symm r.succ).1 ≠ n + 1 := fun h ↦ hne (Fin.ext h)
            omega⟩
          left_inv := fun a ↦ by
            ext; dsimp
            rw [Fin.succ_pred, Equiv.symm_apply_apply]; rfl
          right_inv := fun r ↦ by
            have hcast : (⟨(s.perm.symm r.succ).1, by
                have hne := hp_symm_ne r; have h1 := (s.perm.symm r.succ).2
                have h2 : (s.perm.symm r.succ).1 ≠ n + 1 := fun h ↦ hne (Fin.ext h); omega⟩ :
                Fin (n + 1)).castSucc = s.perm.symm r.succ := Fin.ext rfl
            simp only [hcast, Equiv.apply_symm_apply, Fin.pred_succ] }
      haxis_base := by simp [Fin.init, hax₀, s.haxis_base]
      hbase_lt := fun a ha ↦ s.hbase_lt a.castSucc
        (fun h ↦ ha (Fin.castSucc_injective _ (h.trans hax₀.symm)))
      hperm_axis := by
        apply Fin.ext
        simp only [Equiv.coe_fn_mk, Fin.val_pred, hax₀, s.hperm_axis, Fin.val_last]
        omega }
  refine ⟨t, bdrySimplex_ext hax₀ rfl ?_ ?_⟩
  · ext a
    cases a using Fin.lastCases with
    | last => simp [liftEquator, hbN]
    | cast a => simp [liftEquator, t, Fin.init]
  · ext a
    cases a using Fin.lastCases with
    | last => simp [liftEquator, hp0]
    | cast a =>
      simp only [liftEquator, t, Equiv.coe_fn_mk, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
        Fin.eta, Fin.succ_pred]

/-- Parity helper: if `ι` is a fixed-point-free involution on a finite set `S`, then
`Even S.card`. -/
private lemma even_card_of_involution {α : Type*} {S : Finset α}
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · subst hcard; simp
    · let S' := (S.erase x).erase (f x)
      have hfx : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne x hx, hmem x hx⟩
      have hcard' : S'.card + 2 = S.card := by
        rw [Finset.card_erase_of_mem hfx, Finset.card_erase_of_mem hx]
        have : 2 ≤ S.card := by
          have : ({x, f x} : Finset α) ⊆ S := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hx
            · exact hmem x hx
          have := Finset.card_le_card this
          rw [Finset.card_pair (hne x hx).symm] at this; exact this
        omega
      have hev : Even S'.card := ih S'.card (by omega)
        (fun y hy ↦ by
          have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
          have h1 : y ≠ f x := (Finset.mem_erase.mp hy).1
          have h2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          refine Finset.mem_erase.mpr ⟨fun h ↦ h2 (by rw [← hinv y hyS, h, hinv x hx]),
            Finset.mem_erase.mpr ⟨fun h ↦ h1 (by rw [← hinv y hyS, h]), hmem y hyS⟩⟩)
        (fun y hy ↦ hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        (fun y hy ↦ hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))) rfl
      rw [← hcard, ← hcard']
      exact hev.add (by decide)

/-- Parity helper: the sum of cardinalities of fibers has the same parity as the number of fibers
with odd cardinality. -/
private lemma odd_sum_iff_odd_card_filter_odd {α : Type*} (S : Finset α) (f : α → ℕ) :
    Odd (∑ x ∈ S, f x) ↔ Odd (S.filter fun x ↦ Odd (f x)).card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases ho : Odd (f a)
    · simp only [ho, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [ha])]
      simp only [Nat.odd_iff] at ho ih ⊢
      omega
    · simp only [ho, ↓reduceIte]
      simp only [Nat.odd_iff] at ho ih ⊢
      omega

/-- **Ky Fan's Lemma** on the Kuhn-triangulated boundary `∂[0, 2N]^{n+1}` (`N ≥ 1`):
for any nonzero integer labeling `λ` that is antipodal on `∂[0, 2N]^{n+1}` and has no
complementary edge in any boundary simplex, the number of positive-alternating `n`-simplices is
odd. -/
private theorem odd_card_posAlt_bdry : ∀ (n : ℕ) {N : ℕ} (_hN : 1 ≤ N)
    (lam : (Fin (n + 1) → ℕ) → ℤ),
    (∀ p, (∀ a, p a ≤ 2 * N) → (∃ a, p a = 0 ∨ p a = 2 * N) →
      lam p ≠ 0 ∧ lam (gridNeg N p) = -lam p) →
    (∀ (s : BdrySimplex n N) (k₁ k₂ : Fin (n + 1)),
      lam (s.vertex k₁) + lam (s.vertex k₂) ≠ 0) →
    Odd (@Finset.filter _ (fun s : BdrySimplex n N ↦
      IsAltSet (n + 1) true (Finset.univ.image (lam ∘ s.vertex)))
      (Classical.decPred _) Finset.univ).card
  | 0, N, hN, lam, hant, _ => by
    classical
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    -- `BdrySimplex 0 N` has exactly 2 elements: `hi = false` (`p = ![0]`) and `hi = true` (`p =
    -- ![2N]`).
    let s0 : BdrySimplex 0 N :=
      { axis := 0, hi := false, base := fun _ ↦ 0, perm := Equiv.refl _,
        haxis_base := rfl, hbase_lt := fun a ha ↦ (ha (Subsingleton.elim a 0)).elim,
        hperm_axis := rfl }
    let s1 : BdrySimplex 0 N :=
      { axis := 0, hi := true, base := fun _ ↦ 2 * N, perm := Equiv.refl _,
        haxis_base := rfl, hbase_lt := fun a ha ↦ (ha (Subsingleton.elim a 0)).elim,
        hperm_axis := rfl }
    have hne : s0 ≠ s1 := fun h ↦ by have := congrArg BdrySimplex.hi h; cases this
    have hall : (Finset.univ : Finset (BdrySimplex 0 N)) = {s0, s1} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hhi : s.hi
      · left
        refine bdrySimplex_ext (Subsingleton.elim _ _) hhi (funext fun a ↦ ?_)
          (Equiv.ext fun a ↦ Subsingleton.elim _ _)
        rw [Subsingleton.elim a s.axis, s.haxis_base, hhi]; rfl
      · right
        refine bdrySimplex_ext (Subsingleton.elim _ _) hhi (funext fun a ↦ ?_)
          (Equiv.ext fun a ↦ Subsingleton.elim _ _)
        rw [Subsingleton.elim a s.axis, s.haxis_base, hhi]; rfl
    have hneg0 : gridNeg N (s0.vertex 0) = s1.vertex 0 := by
      ext a; simp [gridNeg_coord, BdrySimplex.vertex_coord, s0, s1, Subsingleton.elim a 0]
    have h0ant := hant (s0.vertex 0) (s0.vertex_le 0) (s0.vertex_on_bdry 0)
    rw [hneg0] at h0ant
    have h_iff : ∀ s : BdrySimplex 0 N,
        IsAltSet 1 true (Finset.univ.image (lam ∘ s.vertex)) ↔ 0 < lam (s.vertex 0) := by
      intro s
      have himg : Finset.univ.image (lam ∘ s.vertex) = {lam (s.vertex 0)} := by
        ext x; simp
      rw [himg]
      have hne0 := (hant (s.vertex 0) (s.vertex_le 0) (s.vertex_on_bdry 0)).1
      constructor
      · rintro ⟨_, _, f, _, hsgn, hfeq⟩
        have hf0 : f 0 = lam (s.vertex 0) := by
          have : f 0 ∈ ({lam (s.vertex 0)} : Finset ℤ) :=
            hfeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ 0)
          exact Finset.mem_singleton.mp this
        exact hf0 ▸ (hsgn 0).mpr (by simp)
      · intro hpos
        refine ⟨by simp, fun a ha ↦ ?_, fun _ ↦ lam (s.vertex 0),
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne,
          fun i ↦ by rw [Subsingleton.elim i 0]; simp [hpos],
          by ext x; simp⟩
        rw [Finset.mem_singleton.mp ha]
        exact ⟨hne0, by simp; omega⟩
    simp_rw [hall]
    rcases lt_or_gt_of_ne h0ant.1 with hlt | hgt
    · have hpos1 : 0 < lam (s1.vertex 0) := by omega
      have hf : ({s0, s1} : Finset (BdrySimplex 0 N)).filter
          (fun s ↦ IsAltSet 1 true (Finset.univ.image (lam ∘ s.vertex))) = {s1} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, h_iff]
        constructor
        · rintro ⟨rfl | rfl, hp⟩
          · omega
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hpos1⟩
      rw [hf, Finset.card_singleton]; exact odd_one
    · have hneg1 : ¬ 0 < lam (s1.vertex 0) := by omega
      have hf : ({s0, s1} : Finset (BdrySimplex 0 N)).filter
          (fun s ↦ IsAltSet 1 true (Finset.univ.image (lam ∘ s.vertex))) = {s0} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, h_iff]
        constructor
        · rintro ⟨rfl | rfl, hp⟩
          · rfl
          · exact (hneg1 hp).elim
        · rintro rfl; exact ⟨Or.inl rfl, hgt⟩
      rw [hf, Finset.card_singleton]; exact odd_one
  | n + 1, N, hN, lam, hant, hno => by
    classical
    -- Induction hypothesis on the equator `x_{n+1} = N`!
    let lamEq : (Fin (n + 1) → ℕ) → ℤ := fun p ↦ lam (Fin.snoc (α := fun _ ↦ ℕ) p N)
    have hEq_ant : ∀ p, (∀ a, p a ≤ 2 * N) → (∃ a, p a = 0 ∨ p a = 2 * N) →
        lamEq p ≠ 0 ∧ lamEq (gridNeg N p) = -lamEq p := by
      intro p hp ⟨a, ha⟩
      have hsnoc_le : ∀ b : Fin (n + 2), Fin.snoc (α := fun _ ↦ ℕ) p N b ≤ 2 * N := by
        intro b; cases b using Fin.lastCases with
        | last => rw [Fin.snoc_last]; omega
        | cast b => rw [Fin.snoc_castSucc]; exact hp b
      have hsnoc_bdry : ∃ b : Fin (n + 2),
          Fin.snoc (α := fun _ ↦ ℕ) p N b = 0 ∨ Fin.snoc (α := fun _ ↦ ℕ) p N b = 2 * N :=
        ⟨a.castSucc, by simpa using ha⟩
      have hneg_eq : gridNeg N (Fin.snoc (α := fun _ ↦ ℕ) p N) =
          Fin.snoc (α := fun _ ↦ ℕ) (gridNeg N p) N := by
        ext b; cases b using Fin.lastCases with
        | last => simp [gridNeg_coord]; omega
        | cast b => simp [gridNeg_coord]
      have h1 := hant (Fin.snoc (α := fun _ ↦ ℕ) p N) hsnoc_le hsnoc_bdry
      rw [hneg_eq] at h1; exact h1
    have hEq_no : ∀ (t : BdrySimplex n N) (k₁ k₂ : Fin (n + 1)),
        lamEq (t.vertex k₁) + lamEq (t.vertex k₂) ≠ 0 := fun t k₁ k₂ ↦ by
      dsimp only [lamEq]
      rw [← liftEquator_vertex hN t k₁, ← liftEquator_vertex hN t k₂]
      exact hno (liftEquator hN t) k₁.succ k₂.succ
    have hIH := odd_card_posAlt_bdry n hN lamEq hEq_ant hEq_no
    -- Non-complementarity on every simplex `s : BdrySimplex (n + 1) N`.
    have hnc_s : ∀ s : BdrySimplex (n + 1) N,
        IsNonComp (Finset.univ.image (lam ∘ s.vertex)) := by
      intro s a ha
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp ha
      refine ⟨(hant (s.vertex k₁) (s.vertex_le k₁) (s.vertex_on_bdry k₁)).1, fun hna ↦ ?_⟩
      obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp hna
      exact hno s k₁ k₂ (by dsimp at hk₂; linarith)
    -- Double-count positive-alternating facets `(s, k)` with `s ∈ H_+`.
    let U : Finset (BdrySimplex (n + 1) N) := Finset.univ.filter BdrySimplex.inUpper
    let D : Finset (BdrySimplex (n + 1) N × Fin (n + 2)) :=
      (U ×ˢ Finset.univ).filter fun p ↦
        IsAltSet (n + 1) true ((Finset.univ.erase p.2).image (lam ∘ p.1.vertex))
    -- (A) Counting `D` by simplex `s ∈ U`: `Odd D.card ↔ Odd #{s ∈ U | Alt⁺ s ∨ Alt⁻ s}`.
    have hD_by_s : Odd D.card ↔
        Odd (U.filter fun s ↦
          IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex)) ∨
          IsAltSet (n + 2) false (Finset.univ.image (lam ∘ s.vertex))).card := by
      have hsum : D.card = ∑ s ∈ U,
          (Finset.univ.filter fun k : Fin (n + 2) ↦
            IsAltSet (n + 1) true ((Finset.univ.erase k).image (lam ∘ s.vertex))).card := by
        have hbi : D = U.biUnion fun s ↦
            (Finset.univ.filter fun k : Fin (n + 2) ↦
              IsAltSet (n + 1) true ((Finset.univ.erase k).image (lam ∘ s.vertex))).map
              ⟨fun k ↦ (s, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
          ext ⟨s, k⟩
          simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
            true_and, Finset.mem_biUnion, Finset.mem_map]
          exact ⟨fun ⟨hsU, halt⟩ ↦ ⟨s, hsU, k, halt, rfl⟩,
            fun ⟨_, haU, _, halt, h⟩ ↦ by cases h; exact ⟨haU, halt⟩⟩
        rw [hbi, Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun s _ ↦ Finset.card_map _
        · intro s₁ _ s₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_map] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
          exact hne (congrArg Prod.fst h).symm
      rw [hsum, odd_sum_iff_odd_card_filter_odd]
      have hfeq : (U.filter fun s ↦ Odd (Finset.univ.filter fun k : Fin (n + 2) ↦
            IsAltSet (n + 1) true ((Finset.univ.erase k).image (lam ∘ s.vertex))).card) =
          (U.filter fun s ↦
            IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex)) ∨
            IsAltSet (n + 2) false (Finset.univ.image (lam ∘ s.vertex))) := by
        ext s
        simp only [Finset.mem_filter]
        exact and_congr_right fun _ ↦ odd_card_posAlt_facets (lam ∘ s.vertex) (hnc_s s)
      rw [hfeq]
    -- (B) Splitting `D` into non-equator facets (even by `upperMate`) and equator facets (odd by
    -- IH).
    let Deq := D.filter fun p ↦ IsEquatorFacet p.1 p.2
    let Dint := D.filter fun p ↦ ¬ IsEquatorFacet p.1 p.2
    have hD_split : D.card = Dint.card + Deq.card :=
      (Finset.card_filter_add_card_filter_not (s := D)
        (p := fun p ↦ IsEquatorFacet p.1 p.2)).symm.trans (add_comm _ _)
    have hDint_even : Even Dint.card := by
      refine even_card_of_involution (fun p ↦ upperMate hN p.1 p.2) ?_ ?_ ?_
      · rintro ⟨s, k⟩ hp
        simp only [Dint, D, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true, true_and] at hp ⊢
        refine ⟨⟨upperMate_inUpper hN hp.1.1 hp.2, ?_⟩,
          upperMate_not_isEquatorFacet hN hp.1.1 hp.2⟩
        have hveq := upperMate_facet_vertices hN s k
        have himg : (Finset.univ.erase (upperMate hN s k).2).image
            (lam ∘ (upperMate hN s k).1.vertex) =
            (Finset.univ.erase k).image (lam ∘ s.vertex) := by
          rw [← Finset.image_image, ← Finset.image_image, hveq]
        rw [himg]; exact hp.1.2
      · rintro ⟨s, k⟩ _; exact upperMate_involutive hN s k
      · rintro ⟨s, k⟩ _; exact upperMate_ne hN s k
    have hDeq_odd : Odd Deq.card := by
      have hcard_eq : Deq.card = (Finset.univ.filter fun t : BdrySimplex n N ↦
          IsAltSet (n + 1) true (Finset.univ.image (lamEq ∘ t.vertex))).card := by
        refine (Finset.card_nbij (fun t ↦ (liftEquator hN t, (0 : Fin (n + 2)))) ?_ ?_ ?_).symm
        · intro t ht
          have htalt := (Finset.mem_filter.mp ht).2
          simp only [Deq, D, U, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, and_true, true_and]
          refine ⟨⟨liftEquator_inUpper hN t, ?_⟩, liftEquator_isEquatorFacet hN t⟩
          have himg : (Finset.univ.erase (0 : Fin (n + 2))).image
              (lam ∘ (liftEquator hN t).vertex) = Finset.univ.image (lamEq ∘ t.vertex) := by
            ext y
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
              Function.comp_apply, lamEq]
            constructor
            · rintro ⟨r, hr, rfl⟩
              obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
              exact ⟨r', (congrArg lam (liftEquator_vertex hN t r')).symm⟩
            · rintro ⟨r', rfl⟩
              exact ⟨r'.succ, Fin.succ_ne_zero r', congrArg lam (liftEquator_vertex hN t r')⟩
          rw [himg]; exact htalt
        · intro t₁ _ t₂ _ h
          exact liftEquator_injective hN (congrArg Prod.fst h)
        · rintro ⟨s, k⟩ hp
          simp only [Deq, D, U, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, and_true, true_and] at hp
          obtain ⟨rfl, t, rfl⟩ := exists_liftEquator_of_isEquatorFacet hN hp.2
          refine ⟨t, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
          have himg : (Finset.univ.erase (0 : Fin (n + 2))).image
              (lam ∘ (liftEquator hN t).vertex) = Finset.univ.image (lamEq ∘ t.vertex) := by
            ext y
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
              Function.comp_apply, lamEq]
            constructor
            · rintro ⟨r, hr, rfl⟩
              obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
              exact ⟨r', (congrArg lam (liftEquator_vertex hN t r')).symm⟩
            · rintro ⟨r', rfl⟩
              exact ⟨r'.succ, Fin.succ_ne_zero r', congrArg lam (liftEquator_vertex hN t r')⟩
          rw [← himg]; exact hp.1.2
      rw [hcard_eq]; exact hIH
    have hD_odd : Odd D.card := by
      rw [hD_split]
      exact hDint_even.add_odd hDeq_odd
    have hU_odd := hD_by_s.mp hD_odd
    -- (C) Bijection from `#{s ∈ univ | Alt⁺ s}` to `#{s ∈ U | Alt⁺ s ∨ Alt⁻ s}` via `s.neg hN`!
    have hU_disj : Disjoint
        (U.filter fun s ↦ IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex)))
        (U.filter fun s ↦ IsAltSet (n + 2) false (Finset.univ.image (lam ∘ s.vertex))) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨_, _, f₁, hm₁, hs₁, hi₁⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨_, _, f₂, hm₂, hs₂, hi₂⟩ := (Finset.mem_filter.mp h2).2
      -- Both `f₁ 0` and `f₂ 0` are the unique minimum-`natAbs` element of `S`, contradicting signs!
      have hmin : ∀ (f : Fin (n + 2) → ℤ), StrictMono (fun i ↦ (f i).natAbs) →
          Finset.univ.image (lam ∘ s.vertex) = Finset.univ.image f →
          ∀ x ∈ Finset.univ.image (lam ∘ s.vertex), (f 0).natAbs ≤ x.natAbs := by
        intro f hf hfeq x hx
        rw [hfeq] at hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hf.monotone (Fin.zero_le i)
      have h12 : (f₁ 0).natAbs ≤ (f₂ 0).natAbs :=
        hmin f₁ hm₁ hi₁ (f₂ 0) (hi₂ ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ 0))
      have h21 : (f₂ 0).natAbs ≤ (f₁ 0).natAbs :=
        hmin f₂ hm₂ hi₂ (f₁ 0) (hi₁ ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ 0))
      have heq : f₁ 0 = f₂ 0 := isNonComp_natAbs_injOn (hnc_s s)
        (hi₁ ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ 0))
        (hi₂ ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ 0)) (le_antisymm h12 h21)
      have hp1 : 0 < f₁ 0 := (hs₁ 0).mpr (by simp)
      have hp2 : ¬ 0 < f₂ 0 := fun h ↦ by have := (hs₂ 0).mp h; simp at this
      exact hp2 (heq ▸ hp1)
    have hneg_img : ∀ s : BdrySimplex (n + 1) N,
        Finset.univ.image (lam ∘ (s.neg hN).vertex) =
          (Finset.univ.image (lam ∘ s.vertex)).image Neg.neg := by
      intro s; ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨lam (s.vertex (Fin.rev k)), ⟨Fin.rev k, rfl⟩, ?_⟩
        have h1 := BdrySimplex.vertex_neg hN s (Fin.rev k)
        rw [Fin.rev_rev] at h1
        rw [h1]
        exact (hant (s.vertex (Fin.rev k)) (s.vertex_le _) (s.vertex_on_bdry _)).2.symm
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        refine ⟨Fin.rev k, ?_⟩
        rw [BdrySimplex.vertex_neg hN s k]
        exact (hant (s.vertex k) (s.vertex_le _) (s.vertex_on_bdry _)).2
    have hlower_eq : ((Finset.univ.filter fun s : BdrySimplex (n + 1) N ↦ ¬ s.inUpper).filter
          fun s ↦ IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex))).card =
        (U.filter fun s ↦ IsAltSet (n + 2) false (Finset.univ.image (lam ∘ s.vertex))).card := by
      refine Finset.card_nbij (BdrySimplex.neg hN) ?_ ?_ ?_
      · intro s hs
        simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        refine ⟨(BdrySimplex.inUpper_neg_iff hN s).mpr hs.1, ?_⟩
        rw [hneg_img s]
        exact isAltSet_image_neg.mpr hs.2
      · intro s₁ _ s₂ _ h
        rw [← BdrySimplex.neg_neg hN s₁, ← BdrySimplex.neg_neg hN s₂, h]
      · intro s hs
        simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        refine ⟨s.neg hN, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩), BdrySimplex.neg_neg hN s⟩
        · exact (BdrySimplex.inUpper_neg_iff hN s).not.mpr (not_not.mpr hs.1)
        · rw [hneg_img s]
          exact isAltSet_image_neg.mpr hs.2
    have htot_eq : (Finset.univ.filter fun s : BdrySimplex (n + 1) N ↦
          IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex))).card =
        (U.filter fun s ↦
          IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex)) ∨
          IsAltSet (n + 2) false (Finset.univ.image (lam ∘ s.vertex))).card := by
      have hsplit1 : (Finset.univ.filter fun s : BdrySimplex (n + 1) N ↦
            IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex))).card =
          (U.filter fun s ↦ IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex))).card +
          ((Finset.univ.filter fun s : BdrySimplex (n + 1) N ↦ ¬ s.inUpper).filter
            fun s ↦ IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex))).card := by
        rw [← Finset.card_filter_add_card_filter_not (p := BdrySimplex.inUpper)]
        congr 1 <;> (congr 1; ext s; simp [U, and_comm])
      have hsplit2 : (U.filter fun s ↦
            IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex)) ∨
            IsAltSet (n + 2) false (Finset.univ.image (lam ∘ s.vertex))).card =
          (U.filter fun s ↦ IsAltSet (n + 2) true (Finset.univ.image (lam ∘ s.vertex))).card +
          (U.filter fun s ↦ IsAltSet (n + 2) false (Finset.univ.image (lam ∘ s.vertex))).card := by
        rw [Finset.filter_or, Finset.card_union_of_disjoint hU_disj]
      rw [hsplit1, hsplit2, hlower_eq]
    rw [htot_eq]
    exact hU_odd

/-- **Tucker's Lemma** on `∂[0, 2N]^{n+1}`: any antipodal labeling into `{±1, ..., ±n}` has a
complementary edge (two vertices in the same boundary simplex with opposite labels). -/
theorem exists_tucker_edge {n N : ℕ} (hN : 1 ≤ N)
    (lam : (Fin (n + 1) → ℕ) → ℤ)
    (hrange : ∀ p, (∀ a, p a ≤ 2 * N) → (∃ a, p a = 0 ∨ p a = 2 * N) →
      1 ≤ (lam p).natAbs ∧ (lam p).natAbs ≤ n)
    (hant : ∀ p, (∀ a, p a ≤ 2 * N) → (∃ a, p a = 0 ∨ p a = 2 * N) →
      lam (gridNeg N p) = -lam p) :
    ∃ (s : BdrySimplex n N) (k₁ k₂ : Fin (n + 1)),
      lam (s.vertex k₁) + lam (s.vertex k₂) = 0 := by
  classical
  by_contra hnone
  push Not at hnone
  have hant' : ∀ p, (∀ a, p a ≤ 2 * N) → (∃ a, p a = 0 ∨ p a = 2 * N) →
      lam p ≠ 0 ∧ lam (gridNeg N p) = -lam p := fun p hp hb ↦
    ⟨Int.natAbs_ne_zero.mp (by have := (hrange p hp hb).1; omega), hant p hp hb⟩
  have hodd := odd_card_posAlt_bdry n hN lam hant' hnone
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hodd.pos
  obtain ⟨_, _, f, hf_mono, _, hf_img⟩ := (Finset.mem_filter.mp hs).2
  -- Pigeonhole: `n + 1` strictly increasing values of `(f i).natAbs` in `{1, ..., n}`!
  have hle : ∀ i : Fin (n + 1), (f i).natAbs ≤ n := fun i ↦ by
    have hmem : f i ∈ Finset.univ.image (lam ∘ s.vertex) :=
      hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    rw [← hk]
    exact (hrange (s.vertex k) (s.vertex_le k) (s.vertex_on_bdry k)).2
  have hge : ∀ i : Fin (n + 1), i.1 + 1 ≤ (f i).natAbs := fun i ↦ by
    induction i using Fin.inductionOn with
    | zero =>
      have hmem : f 0 ∈ Finset.univ.image (lam ∘ s.vertex) :=
        hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ 0)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
      rw [← hk]
      exact (hrange (s.vertex k) (s.vertex_le k) (s.vertex_on_bdry k)).1
    | succ i ih =>
      have hlt : (f i.castSucc).natAbs < (f i.succ).natAbs :=
        hf_mono (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      omega
  have := hge (Fin.last n)
  have := hle (Fin.last n)
  simp only [Fin.val_last] at *
  omega

end KyFan

end Papers.arxiv_2504_05861
