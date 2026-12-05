module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich, Songyu
   Liu, "Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and Graph Drawing",
   arXiv:2505.10789, https://arxiv.org/abs/2505.10789. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_10789.Defs

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Fin
import Papers.arxiv_2505_10789.Preliminaries

/-!
# Section 2: Sqrt-$n$ Bandwidth vs Linear BFS Width Separation

This module formalizes the subdivided star-of-stars separation theorem of Section 2 of
`arXiv:2505.10789` (`main.tex:358-369`):

* `sqrtSepGraph`: for every `n = k + 1 ≥ 9`, an explicit `n`-vertex tree with $m = \lfloor
  \sqrt{(n-1)/2}\rfloor$ subdivided star branches of length $m$ ending in $m$-leaf stars plus a
  padding tail on root `0`.
* `exists_graph_bandwidth_sqrt_bfsWidth_linear`: proves $\mathbf{bw}(G) = \Theta(\sqrt{n})$ and
  $\mathbf{bfsw}(G) = \mathbf{bfsw}_{\min}(G) = \Theta(n)$ with explicit universal constants.
-/

public section

namespace Papers.arxiv_2505_10789

open SimpleGraph

/-- Branch size parameter `m = ⌊√((n - 1) / 2)⌋` for the $\Theta(\sqrt{n})$ vs $\Theta(n)$
separation family (`main.tex:358-369`). -/
def sqrtSepParam (n : ℕ) : ℕ :=
  Nat.sqrt ((n - 1) / 2)

private lemma two_le_sqrtSepParam {n : ℕ} (hn : 9 ≤ n) : 2 ≤ sqrtSepParam n := by
  unfold sqrtSepParam
  exact Nat.le_sqrt.mpr (by omega)

private lemma sqrtSepParam_sq_bound {n : ℕ} (hn : 9 ≤ n) :
    2 * (sqrtSepParam n * sqrtSepParam n) + 1 ≤ n ∧
      n < 2 * ((sqrtSepParam n + 1) * (sqrtSepParam n + 1)) + 1 := by
  have h1 : sqrtSepParam n * sqrtSepParam n ≤ (n - 1) / 2 := Nat.sqrt_le _
  have h2 : (n - 1) / 2 < (sqrtSepParam n + 1) * (sqrtSepParam n + 1) := Nat.lt_succ_sqrt _
  omega

/-- Plain natural-number parent index for `sqrtSepGraph`. -/
private def sqrtSepParentVal (m x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x ≤ m * m then
    if (x - 1) % m = 0 then 0 else x - 1
  else if x ≤ 2 * (m * m) then
    ((x - 1 - m * m) / m + 1) * m
  else if x = 2 * (m * m) + 1 then 0
  else x - 1

private lemma sqrtSepParentVal_lt {m x : ℕ} (hx : x ≠ 0) :
    sqrtSepParentVal m x < x := by
  unfold sqrtSepParentVal
  simp only [hx, ↓reduceIte]
  split_ifs with h1 h2 h3 h4
  · omega
  · omega
  · have hm : 0 < m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0] at h3; omega
    have hlt : (x - 1 - m * m) / m < m := Nat.div_lt_of_lt_mul (by omega)
    have hle : ((x - 1 - m * m) / m + 1) * m ≤ m * m := Nat.mul_le_mul_right m hlt
    omega
  · omega
  · omega

private lemma sqrtSepParentVal_le (m x : ℕ) : sqrtSepParentVal m x ≤ x := by
  by_cases hx : x = 0
  · subst hx; simp [sqrtSepParentVal]
  · exact (sqrtSepParentVal_lt hx).le

/-- Parent function on `Fin (k + 1)` defining the subdivided star-of-stars tree with `m`
branches of length `m` ending in `m`-leaf stars, plus a linear tail of any remaining padding
vertices attached to root `0` (`main.tex:362-369`). -/
def sqrtSepParent (k : ℕ) (x : Fin (k + 1)) : Fin (k + 1) :=
  ⟨sqrtSepParentVal (sqrtSepParam (k + 1)) x.val,
    (sqrtSepParentVal_le (sqrtSepParam (k + 1)) x.val).trans_lt x.isLt⟩

private lemma sqrtSepParent_lt (k : ℕ) (x : Fin (k + 1)) (hx : x ≠ 0) :
    sqrtSepParent k x < x :=
  sqrtSepParentVal_lt (fun h ↦ hx (Fin.ext h))

/-- The explicit `(k + 1)`-vertex tree realizing $\mathbf{bw}(G) = \Theta(\sqrt{n})$ and
$\mathbf{bfsw}(G) = \mathbf{bfsw}_{\min}(G) = \Theta(n)$ (`main.tex:358-369`). -/
def sqrtSepGraph (k : ℕ) : SimpleGraph (Fin (k + 1)) :=
  SimpleGraph.parentTree (sqrtSepParent k)

/-- `sqrtSepGraph k` is a tree for every `k : ℕ`. -/
theorem isTree_sqrtSepGraph (k : ℕ) : (sqrtSepGraph k).IsTree :=
  SimpleGraph.parentTree_isTree (sqrtSepParent_lt k)

private lemma sqrtSep_bandwidth_lower {k : ℕ} (hn : 9 ≤ k + 1) :
    sqrtSepParam (k + 1) ≤ 2 * bandwidth (sqrtSepGraph k) := by
  classical
  set m := sqrtSepParam (k + 1) with hm_def
  have hm : 2 ≤ m := two_le_sqrtSepParam hn
  have hsq : 2 * (m * m) + 1 ≤ k + 1 := (sqrtSepParam_sq_bound hn).1
  let b0 : Fin (k + 1) := ⟨m, by nlinarith⟩
  have hdeg : m ≤ (sqrtSepGraph k).degree b0 := by
    let leaves : Finset (Fin (k + 1)) :=
      (Finset.range m).attach.image fun t ↦
        ⟨1 + m * m + t.val, by have := Finset.mem_range.mp t.property; nlinarith⟩
    have hcard : leaves.card = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have hval := congrArg Fin.val hab
        dsimp at hval
        exact Subtype.ext (by omega)
    have hsub : leaves ⊆ (sqrtSepGraph k).neighborFinset b0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨t, ht⟩, _, rfl⟩
      have ht' : t < m := Finset.mem_range.mp ht
      rw [mem_neighborFinset]
      have hxne : (⟨1 + m * m + t, by nlinarith⟩ : Fin (k + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hp : sqrtSepParent k ⟨1 + m * m + t, by nlinarith⟩ = b0 := by
        apply Fin.ext
        change sqrtSepParentVal (sqrtSepParam (k + 1)) (1 + m * m + t) = m
        rw [← hm_def]
        unfold sqrtSepParentVal
        have hc2 : ¬ (1 + m * m + t ≤ m * m) := by omega
        have hc3 : 1 + m * m + t ≤ 2 * (m * m) := by nlinarith
        have hdiv : (1 + m * m + t - 1 - m * m) / m = 0 := by
          have : 1 + m * m + t - 1 - m * m = t := by omega
          rw [this]
          exact Nat.div_eq_of_lt ht'
        simp [hc2, hc3, hdiv]
      exact (SimpleGraph.parentTree_adj (sqrtSepParent_lt k)).mpr (Or.inr ⟨hxne, hp⟩)
    have := Finset.card_le_card hsub
    rw [hcard, card_neighborFinset_eq_degree] at this
    exact this
  exact hdeg.trans (degree_le_two_mul_bandwidth (sqrtSepGraph k) b0)

private def sqrtSepSlotVal (k m x : ℕ) : ℕ :=
  let rpad := (k + 1) - (2 * (m * m) + 1)
  if x = 0 then rpad
  else if x ≤ m * m then
    let i := (x - 1) / m
    let s := (x - 1) % m
    if s < i then rpad + 1 + s else rpad + 1 + i
  else if x ≤ 2 * (m * m) then
    rpad + 1 + (x - 1 - m * m) / m
  else
    k - x

private def sqrtSepSlot (k : ℕ) (x : Fin (k + 1)) : ℕ :=
  sqrtSepSlotVal k (sqrtSepParam (k + 1)) x.val

private lemma sqrtSepSlotVal_adj_diff {k m x : ℕ} (hm : 2 ≤ m)
    (hsq : 2 * (m * m) + 1 ≤ k + 1) (hx0 : x ≠ 0) (hxlt : x < k + 1) :
    Int.natAbs ((sqrtSepSlotVal k m x : ℤ) -
      (sqrtSepSlotVal k m (sqrtSepParentVal m x) : ℤ)) ≤ 1 := by
  let rpad := (k + 1) - (2 * (m * m) + 1)
  by_cases h1 : x ≤ m * m
  · let i := (x - 1) / m
    let s := (x - 1) % m
    have hidx_eq : x - 1 = m * i + s := (Nat.div_add_mod (x - 1) m).symm
    have hs_lt : s < m := Nat.mod_lt (x - 1) (by omega)
    by_cases hs0 : s = 0
    · have hp : sqrtSepParentVal m x = 0 := by simp [sqrtSepParentVal, hx0, h1, s, hs0]
      have hsx : sqrtSepSlotVal k m x = rpad + 1 := by
        unfold sqrtSepSlotVal
        simp only [hx0, ↓reduceIte, h1]
        change (if s < i then rpad + 1 + s else rpad + 1 + i) = rpad + 1
        by_cases hsi : s < i
        · simp [hs0]
        · rw [hs0] at hsi
          have hi0 : i = 0 := Nat.eq_zero_of_not_pos hsi
          simp [hi0]
      have hsp : sqrtSepSlotVal k m (sqrtSepParentVal m x) = rpad := by
        rw [hp]; simp [sqrtSepSlotVal, rpad]
      rw [hsx, hsp]; omega
    · have hp : sqrtSepParentVal m x = x - 1 := by simp [sqrtSepParentVal, hx0, h1, s, hs0]
      have hp_pos : x - 1 ≠ 0 := by omega
      have hp_le : x - 1 ≤ m * m := by omega
      have hp_div : (x - 1 - 1) / m = i := by
        have : x - 1 - 1 = (s - 1) + m * i := by omega
        rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt (by omega)]
        omega
      have hp_mod : (x - 1 - 1) % m = s - 1 := by
        have : x - 1 - 1 = (s - 1) + m * i := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hsx : sqrtSepSlotVal k m x = if s < i then rpad + 1 + s else rpad + 1 + i := by
        simp [sqrtSepSlotVal, hx0, h1, i, s, rpad]
      have hsp : sqrtSepSlotVal k m (sqrtSepParentVal m x) =
          if s - 1 < i then rpad + 1 + (s - 1) else rpad + 1 + i := by
        rw [hp]; simp [sqrtSepSlotVal, hp_pos, hp_le, hp_div, hp_mod, rpad]
      rw [hsx, hsp]
      split_ifs <;> omega
  · by_cases h2 : x ≤ 2 * (m * m)
    · let i := (x - 1 - m * m) / m
      have hi_lt : i < m := Nat.div_lt_of_lt_mul (by omega)
      have hp : sqrtSepParentVal m x = (i + 1) * m := by
        simp [sqrtSepParentVal, hx0, h1, h2, i]
      have hp_pos : (i + 1) * m ≠ 0 := by nlinarith
      have hp_le : (i + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi_lt
      have hp_div : ((i + 1) * m - 1) / m = i := by
        have : (i + 1) * m - 1 = (m - 1) + m * i := by
          have : (i + 1) * m = m * i + m := by ring
          omega
        rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt (by omega)]
        omega
      have hp_mod : ((i + 1) * m - 1) % m = m - 1 := by
        have : (i + 1) * m - 1 = (m - 1) + m * i := by
          have : (i + 1) * m = m * i + m := by ring
          omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hsx : sqrtSepSlotVal k m x = rpad + 1 + i := by
        simp [sqrtSepSlotVal, hx0, h1, h2, i, rpad]
      have hsp : sqrtSepSlotVal k m (sqrtSepParentVal m x) = rpad + 1 + i := by
        have hnot : ¬ (m - 1 < i) := by omega
        rw [hp]; simp [sqrtSepSlotVal, hp_pos, hp_le, hp_div, hp_mod, hnot, rpad]
      rw [hsx, hsp]; omega
    · by_cases h3 : x = 2 * (m * m) + 1
      · have hp : sqrtSepParentVal m x = 0 := by
          unfold sqrtSepParentVal
          simp only [hx0, h1, h2, ↓reduceIte]
          simp only [h3, ↓reduceIte]
        have hsx : sqrtSepSlotVal k m x = k - (2 * (m * m) + 1) := by
          unfold sqrtSepSlotVal; simp only [hx0, h1, h2, ↓reduceIte]; rw [h3]
        have hsp : sqrtSepSlotVal k m (sqrtSepParentVal m x) = rpad := by
          rw [hp]; simp [sqrtSepSlotVal, rpad]
        rw [hsx, hsp]; dsimp only [rpad]; omega
      · have hp : sqrtSepParentVal m x = x - 1 := by simp [sqrtSepParentVal, hx0, h1, h2, h3]
        have hp_pos : x - 1 ≠ 0 := by omega
        have hp_n1 : ¬ (x - 1 ≤ m * m) := by omega
        have hp_n2 : ¬ (x - 1 ≤ 2 * (m * m)) := by omega
        have hsx : sqrtSepSlotVal k m x = k - x := by
          unfold sqrtSepSlotVal; simp only [hx0, ↓reduceIte, h1, h2]
        have hsp : sqrtSepSlotVal k m (sqrtSepParentVal m x) = k - (x - 1) := by
          rw [hp]; unfold sqrtSepSlotVal; simp only [hp_pos, ↓reduceIte, hp_n1, hp_n2]
        rw [hsx, hsp]; omega

private lemma sqrtSepSlot_fiber_card_le {k : ℕ} (hn : 9 ≤ k + 1) (q : ℕ) :
    (Finset.univ.filter fun x : Fin (k + 1) ↦ sqrtSepSlot k x = q).card ≤
      3 * sqrtSepParam (k + 1) := by
  set m := sqrtSepParam (k + 1) with hm_def
  have hm : 2 ≤ m := two_le_sqrtSepParam hn
  have hsq : 2 * (m * m) + 1 ≤ k + 1 := (sqrtSepParam_sq_bound hn).1
  let rpad := (k + 1) - (2 * (m * m) + 1)
  by_cases hq : q ≤ rpad
  · have hsub : (Finset.univ.filter fun x : Fin (k + 1) ↦ sqrtSepSlot k x = q) ⊆
        if q = rpad then {(0 : Fin (k + 1))} else
          if hlt : k - q < k + 1 then {⟨k - q, hlt⟩} else ∅ := by
      intro x hx
      have hslot : sqrtSepSlotVal k m x.val = q := by
        simpa [sqrtSepSlot, hm_def] using (Finset.mem_filter.mp hx).2
      unfold sqrtSepSlotVal at hslot
      by_cases hx0 : x.val = 0
      · have hqr : q = rpad := by simpa [rpad, hx0] using hslot.symm
        have hx_eq : x = (0 : Fin (k + 1)) := Fin.ext hx0
        simp [hqr, hx_eq]
      · by_cases h1 : x.val ≤ m * m
        · exfalso; simp only [hx0, ↓reduceIte, h1] at hslot
          have hge : rpad + 1 ≤ q := by
            split_ifs at hslot <;> exact (Nat.le_add_right (rpad + 1) _).trans_eq hslot
          omega
        · by_cases h2 : x.val ≤ 2 * (m * m)
          · exfalso; simp only [hx0, ↓reduceIte, h1, h2] at hslot
            have hge : rpad + 1 ≤ q := (Nat.le_add_right (rpad + 1) _).trans_eq hslot
            omega
          · simp only [hx0, ↓reduceIte, h1, h2] at hslot
            have hlt_x : x.val < k + 1 := x.isLt
            have hqne : q ≠ rpad := by dsimp only [rpad]; omega
            have hlt : k - q < k + 1 := by omega
            have hxeq : x = ⟨k - q, hlt⟩ := Fin.ext (by dsimp; omega)
            simp [hqne, hlt, hxeq]
    refine (Finset.card_le_card hsub).trans ?_
    split_ifs <;> simp <;> omega
  · let j := q - (rpad + 1)
    let A : Finset (Fin (k + 1)) := Finset.univ.filter fun x ↦
      0 < x.val ∧ x.val ≤ m * m ∧ (x.val - 1) % m = j
    let B : Finset (Fin (k + 1)) := Finset.univ.filter fun x ↦
      0 < x.val ∧ x.val ≤ m * m ∧ (x.val - 1) / m = j
    let C : Finset (Fin (k + 1)) := Finset.univ.filter fun x ↦
      m * m < x.val ∧ x.val ≤ 2 * (m * m) ∧ (x.val - 1 - m * m) / m = j
    have hsub : (Finset.univ.filter fun x : Fin (k + 1) ↦ sqrtSepSlot k x = q) ⊆ A ∪ B ∪ C := by
      intro x hx
      have hslot : sqrtSepSlotVal k m x.val = q := by
        simpa [sqrtSepSlot, hm_def] using (Finset.mem_filter.mp hx).2
      unfold sqrtSepSlotVal at hslot
      by_cases hx0 : x.val = 0
      · exfalso; simp only [hx0, ↓reduceIte] at hslot; dsimp only [rpad] at hq; omega
      · by_cases h1 : x.val ≤ m * m
        · simp only [hx0, ↓reduceIte, h1] at hslot
          rw [Finset.mem_union, Finset.mem_union]
          split_ifs at hslot with hlt
          · exact Or.inl (Or.inl (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by omega, h1, by dsimp only [j, rpad] at hq ⊢; omega⟩))
          · exact Or.inl (Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by omega, h1, by dsimp only [j, rpad] at hq ⊢; omega⟩))
        · by_cases h2 : x.val ≤ 2 * (m * m)
          · simp only [hx0, ↓reduceIte, h1, h2] at hslot
            rw [Finset.mem_union]
            exact Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by omega, h2, by dsimp only [j, rpad] at hq ⊢; omega⟩)
          · exfalso; simp only [hx0, ↓reduceIte, h1, h2] at hslot
            dsimp only [rpad] at hq; omega
    have hA : A.card ≤ m := by
      refine (Finset.card_le_card_of_injOn (fun x : Fin (k + 1) ↦ (x.val - 1) / m)
        (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)).trans_eq (Finset.card_range m)
      · have hx' := (Finset.mem_filter.mp hx).2
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))
      · dsimp only at hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have hx_eq : m * ((x.val - 1) / m) + (x.val - 1) % m = x.val - 1 := Nat.div_add_mod _ m
        have hy_eq : m * ((y.val - 1) / m) + (y.val - 1) % m = y.val - 1 := Nat.div_add_mod _ m
        rw [hxy, hx'.2.2] at hx_eq
        rw [hy'.2.2] at hy_eq
        exact Fin.ext (by omega)
    have hB : B.card ≤ m := by
      refine (Finset.card_le_card_of_injOn (fun x : Fin (k + 1) ↦ (x.val - 1) % m)
        (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)).trans_eq (Finset.card_range m)
      · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · dsimp only at hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have hx_eq : m * ((x.val - 1) / m) + (x.val - 1) % m = x.val - 1 := Nat.div_add_mod _ m
        have hy_eq : m * ((y.val - 1) / m) + (y.val - 1) % m = y.val - 1 := Nat.div_add_mod _ m
        rw [hxy, hx'.2.2] at hx_eq
        rw [hy'.2.2] at hy_eq
        exact Fin.ext (by omega)
    have hC : C.card ≤ m := by
      refine (Finset.card_le_card_of_injOn (fun x : Fin (k + 1) ↦ (x.val - 1 - m * m) % m)
        (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)).trans_eq (Finset.card_range m)
      · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · dsimp only at hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have hx_eq : m * ((x.val - 1 - m * m) / m) + (x.val - 1 - m * m) % m =
            x.val - 1 - m * m := Nat.div_add_mod _ m
        have hy_eq : m * ((y.val - 1 - m * m) / m) + (y.val - 1 - m * m) % m =
            y.val - 1 - m * m := Nat.div_add_mod _ m
        rw [hxy, hx'.2.2] at hx_eq
        rw [hy'.2.2] at hy_eq
        exact Fin.ext (by omega)
    have hle := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega

private lemma sqrtSep_bandwidth_upper {k : ℕ} (hn : 9 ≤ k + 1) :
    bandwidth (sqrtSepGraph k) ≤ 6 * sqrtSepParam (k + 1) := by
  classical
  have hm : 2 ≤ sqrtSepParam (k + 1) := two_le_sqrtSepParam hn
  have hsq : 2 * (sqrtSepParam (k + 1) * sqrtSepParam (k + 1)) + 1 ≤ k + 1 :=
    (sqrtSepParam_sq_bound hn).1
  let key : Fin (k + 1) → ℕ ×ₗ Fin (k + 1) := fun x ↦ toLex (sqrtSepSlot k x, x)
  have hkey_inj : Function.Injective key := fun a b h ↦ congrArg (fun p ↦ (ofLex p).2) h
  let S := Finset.univ.image key
  have hScard : S.card = k + 1 := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_fin]
  let e1 : Fin (k + 1) ≃ S :=
    { toFun := fun u ↦ ⟨key u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
      invFun := fun y ↦
        have hy : ∃ u, key u = y.val := by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp y.property; exact ⟨u, hu⟩
        hy.choose
      left_inv := fun u ↦ by
        have hy : ∃ u', key u' = key u := ⟨u, rfl⟩
        exact hkey_inj hy.choose_spec
      right_inv := fun y ↦ by
        have hy : ∃ u, key u = y.val := by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp y.property; exact ⟨u, hu⟩
        exact Subtype.ext hy.choose_spec }
  let π : Fin (k + 1) ≃ Fin (k + 1) := e1.trans (S.orderIsoOfFin hScard).symm.toEquiv
  have hπ_slot_mono : ∀ ⦃a b : Fin (k + 1)⦄, π a ≤ π b → sqrtSepSlot k a ≤ sqrtSepSlot k b := by
    intro a b hle
    have hk : key a ≤ key b := (S.orderIsoOfFin hScard).symm.le_iff_le.mp hle
    rcases Prod.Lex.le_iff.mp hk with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  refine (bandwidth_le_layoutBandwidth (sqrtSepGraph k) π).trans ?_
  rw [layoutBandwidth_le_iff]
  intro u v hadj
  have hdiff : Int.natAbs ((sqrtSepSlot k u : ℤ) - (sqrtSepSlot k v : ℤ)) ≤ 1 := by
    rcases (SimpleGraph.parentTree_adj (sqrtSepParent_lt k)).mp hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact sqrtSepSlotVal_adj_diff hm hsq (fun h ↦ hu (Fin.ext h)) u.isLt
    · have h : Int.natAbs ((sqrtSepSlot k v : ℤ) - (sqrtSepSlot k (sqrtSepParent k v) : ℤ)) ≤ 1 :=
        sqrtSepSlotVal_adj_diff hm hsq (fun h ↦ hv (Fin.ext h)) v.isLt
      omega
  have hbound : ∀ ⦃a b : Fin (k + 1)⦄, (π a).val ≤ (π b).val →
      Int.natAbs ((sqrtSepSlot k a : ℤ) - (sqrtSepSlot k b : ℤ)) ≤ 1 →
      (π b).val - (π a).val ≤ 6 * sqrtSepParam (k + 1) := by
    intro a b hle hd
    have hslot_le : sqrtSepSlot k a ≤ sqrtSepSlot k b :=
      hπ_slot_mono (Fin.le_iff_val_le_val.mpr hle)
    let F1 := Finset.univ.filter fun x : Fin (k + 1) ↦ sqrtSepSlot k x = sqrtSepSlot k a
    let F2 := Finset.univ.filter fun x : Fin (k + 1) ↦ sqrtSepSlot k x = sqrtSepSlot k b
    have hsub : (Finset.Icc (π a) (π b)).image π.symm ⊆ F1 ∪ F2 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨idx, hidx, rfl⟩
      rw [Finset.mem_Icc] at hidx
      have h1 : sqrtSepSlot k a ≤ sqrtSepSlot k (π.symm idx) :=
        hπ_slot_mono (by simpa using hidx.1)
      have h2 : sqrtSepSlot k (π.symm idx) ≤ sqrtSepSlot k b :=
        hπ_slot_mono (by simpa using hidx.2)
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have : sqrtSepSlot k (π.symm idx) = sqrtSepSlot k a ∨
          sqrtSepSlot k (π.symm idx) = sqrtSepSlot k b := by omega
      rcases this with h | h
      · exact Or.inl ⟨Finset.mem_univ _, h⟩
      · exact Or.inr ⟨Finset.mem_univ _, h⟩
    have hcard_Icc : ((Finset.Icc (π a) (π b)).image π.symm).card =
        (π b).val - (π a).val + 1 := by
      rw [Finset.card_image_of_injective _ π.symm.injective, Fin.card_Icc]
      omega
    have h1 := sqrtSepSlot_fiber_card_le hn (sqrtSepSlot k a)
    have h2 := sqrtSepSlot_fiber_card_le hn (sqrtSepSlot k b)
    have hle_c := (Finset.card_le_card hsub).trans (Finset.card_union_le F1 F2)
    rw [hcard_Icc] at hle_c
    dsimp only [F1, F2] at hle_c
    omega
  rcases le_total (π u).val (π v).val with hle | hle
  · have := hbound hle hdiff; omega
  · have := hbound hle (by omega); omega

private def sqrtSepBranchVal (m x : ℕ) : Option ℕ :=
  if x = 0 then none
  else if x ≤ m * m then some ((x - 1) / m)
  else if x ≤ 2 * (m * m) then some ((x - 1 - m * m) / m)
  else none

private def sqrtSepBranch (k : ℕ) (x : Fin (k + 1)) : Option ℕ :=
  sqrtSepBranchVal (sqrtSepParam (k + 1)) x.val

private lemma sqrtSepBranchVal_parent {m x : ℕ} (hm : 2 ≤ m) (hx0 : x ≠ 0) :
    sqrtSepBranchVal m (sqrtSepParentVal m x) = sqrtSepBranchVal m x ∨
      sqrtSepParentVal m x = 0 := by
  by_cases h1 : x ≤ m * m
  · let i := (x - 1) / m
    let s := (x - 1) % m
    have hidx_eq : x - 1 = m * i + s := (Nat.div_add_mod (x - 1) m).symm
    have hs_lt : s < m := Nat.mod_lt (x - 1) (by omega)
    by_cases hs0 : s = 0
    · right; simp [sqrtSepParentVal, hx0, h1, s, hs0]
    · left
      have hp : sqrtSepParentVal m x = x - 1 := by simp [sqrtSepParentVal, hx0, h1, s, hs0]
      have hp_pos : x - 1 ≠ 0 := by omega
      have hp_le : x - 1 ≤ m * m := by omega
      have hp_div : (x - 1 - 1) / m = i := by
        have : x - 1 - 1 = (s - 1) + m * i := by omega
        rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt (by omega)]
        omega
      rw [hp]; simp [sqrtSepBranchVal, hx0, h1, hp_pos, hp_le, hp_div, i]
  · by_cases h2 : x ≤ 2 * (m * m)
    · left
      let i := (x - 1 - m * m) / m
      have hi_lt : i < m := Nat.div_lt_of_lt_mul (by omega)
      have hp : sqrtSepParentVal m x = (i + 1) * m := by simp [sqrtSepParentVal, hx0, h1, h2, i]
      have hp_pos : (i + 1) * m ≠ 0 := by nlinarith
      have hp_le : (i + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi_lt
      have hp_div : ((i + 1) * m - 1) / m = i := by
        have : (i + 1) * m - 1 = (m - 1) + m * i := by
          have : (i + 1) * m = m * i + m := by ring
          omega
        rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt (by omega)]
        omega
      rw [hp]; simp [sqrtSepBranchVal, hx0, h1, h2, hp_pos, hp_le, hp_div, i]
    · by_cases h3 : x = 2 * (m * m) + 1
      · right
        unfold sqrtSepParentVal
        simp only [hx0, h1, h2, ↓reduceIte]
        simp only [h3, ↓reduceIte]
      · left
        have hp : sqrtSepParentVal m x = x - 1 := by simp [sqrtSepParentVal, hx0, h1, h2, h3]
        have hp_pos : x - 1 ≠ 0 := by omega
        have hp_n1 : ¬ (x - 1 ≤ m * m) := by omega
        have hp_n2 : ¬ (x - 1 ≤ 2 * (m * m)) := by omega
        rw [hp]; unfold sqrtSepBranchVal
        simp only [hx0, ↓reduceIte, h1, h2, hp_pos, hp_n1, hp_n2]

private lemma sqrtSep_pathTo_zero_val_le (k : ℕ) :
    ∀ (a : Fin (k + 1)) (p : (sqrtSepGraph k).Walk a 0),
      p.IsPath → ∀ z ∈ p.support, z.val ≤ a.val := by
  intro a
  induction ha : a.val using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    intro p hp z hz
    by_cases ha0 : a = 0
    · subst ha0
      have hp0 : p = Walk.nil := ((isTree_sqrtSepGraph k).existsUnique_path 0 0).unique
        hp Walk.IsPath.nil
      subst hp0
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz; exact Nat.le_of_eq ha
    · have hp_adj : (sqrtSepGraph k).Adj a (sqrtSepParent k a) :=
        SimpleGraph.parentTree_adj_self (sqrtSepParent_lt k) ha0
      obtain ⟨r, hr_path, _⟩ := (isTree_sqrtSepGraph k).existsUnique_path (sqrtSepParent k a) 0
      have hpa_lt : (sqrtSepParent k a).val < n := by
        rw [← ha]; exact sqrtSepParent_lt k a ha0
      have ha_not_r : a ∉ r.support := fun har ↦ by
        have hle := ih _ hpa_lt _ rfl r hr_path _ har
        omega
      have heq : p = Walk.cons hp_adj r :=
        ((isTree_sqrtSepGraph k).existsUnique_path a 0).unique hp (hr_path.cons ha_not_r)
      rw [heq, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzr
      · exact Nat.le_of_eq ha
      · exact (ih _ hpa_lt _ rfl r hr_path _ hzr).trans (by omega)

private lemma sqrtSep_pathTo_zero_branch {k : ℕ} (hn : 9 ≤ k + 1) (x : Fin (k + 1)) :
    ∃ q : (sqrtSepGraph k).Walk x 0,
      q.IsPath ∧ ∀ z ∈ q.support, z = 0 ∨ sqrtSepBranch k z = sqrtSepBranch k x := by
  have hm : 2 ≤ sqrtSepParam (k + 1) := two_le_sqrtSepParam hn
  induction hx : x.val using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h0 : x = 0
    · subst h0
      exact ⟨Walk.nil, Walk.IsPath.nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; exact Or.inl hz⟩
    · have hlt : sqrtSepParent k x < x := sqrtSepParent_lt k x h0
      have hval_lt : (sqrtSepParent k x).val < n := hx ▸ hlt
      obtain ⟨q', hq'_path, hq'_supp⟩ := ih (sqrtSepParent k x).val hval_lt (sqrtSepParent k x) rfl
      have hadj : (sqrtSepGraph k).Adj x (sqrtSepParent k x) :=
        SimpleGraph.parentTree_adj_self (sqrtSepParent_lt k) h0
      have hx_not_q' : x ∉ q'.support := fun hmem ↦ by
        have hle := sqrtSep_pathTo_zero_val_le k _ q' hq'_path x hmem
        have : (sqrtSepParent k x).val < x.val := hlt
        omega
      refine ⟨Walk.cons hadj q', hq'_path.cons hx_not_q', fun z hz ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact Or.inr rfl
      · rcases hq'_supp z hz' with rfl | hbr
        · exact Or.inl rfl
        · rcases sqrtSepBranchVal_parent hm (fun h ↦ h0 (Fin.ext h)) with hsame | hp0
          · exact Or.inr (hbr.trans hsame)
          · have hp0' : sqrtSepParent k x = 0 := Fin.ext hp0
            have hq'0 : ∀ {b : Fin (k + 1)} (hb : b = 0) (p0 : (sqrtSepGraph k).Walk b 0),
                p0.IsPath → ∀ y ∈ p0.support, y = 0 := by
              intro b hb p0 hp0'' y hy
              subst hb
              have := ((isTree_sqrtSepGraph k).existsUnique_path 0 0).unique hp0'' Walk.IsPath.nil
              subst this
              simpa using hy
            exact Or.inl (hq'0 hp0' q' hq'_path z hz')

private lemma ne_start_of_mem_tail_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {q : G.Walk u v} (hq : q.IsPath) {z : V} (hz : z ∈ q.support.tail) : z ≠ u := by
  cases q with
  | nil => simp at hz
  | @cons _ b _ _ q' =>
    intro hzu
    subst hzu
    have hnd := hq.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.support_cons, List.tail_cons] at hz
    exact hnd.1 hz

private lemma sqrtSep_leaf_path_len {k : ℕ} (hn : 9 ≤ k + 1) (i t : ℕ)
    (hi : i < sqrtSepParam (k + 1)) (ht : t < sqrtSepParam (k + 1)) :
    let m := sqrtSepParam (k + 1)
    let leaf : Fin (k + 1) := ⟨1 + m * m + i * m + t, by
      have hsq := (sqrtSepParam_sq_bound hn).1; nlinarith⟩
    ∃ q : (sqrtSepGraph k).Walk 0 leaf,
      q.IsPath ∧ q.length = m + 1 ∧
        ∀ z ∈ q.support, z = 0 ∨ sqrtSepBranch k z = some i := by
  set m := sqrtSepParam (k + 1) with hm_def
  have hm : 2 ≤ m := two_le_sqrtSepParam hn
  have hsq : 2 * (m * m) + 1 ≤ k + 1 := (sqrtSepParam_sq_bound hn).1
  have hpath : ∀ (s : ℕ) (hs : s < m),
      ∃ q : (sqrtSepGraph k).Walk 0 ⟨1 + i * m + s, by nlinarith⟩,
        q.IsPath ∧ q.length = s + 1 ∧
          ∀ z ∈ q.support, z = 0 ∨ (z.val ≤ 1 + i * m + s ∧ sqrtSepBranch k z = some i) := by
    intro s
    induction s with
    | zero =>
      intro _
      let v0 : Fin (k + 1) := ⟨1 + i * m, by nlinarith⟩
      have hv0_ne : v0 ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega
      have hp0 : sqrtSepParent k v0 = 0 := by
        apply Fin.ext
        change sqrtSepParentVal (sqrtSepParam (k + 1)) (1 + i * m) = 0
        rw [← hm_def]
        have h0 : 1 + i * m ≠ 0 := by omega
        have h1 : 1 + i * m ≤ m * m := by nlinarith
        have hmod : (1 + i * m - 1) % m = 0 := by
          have : 1 + i * m - 1 = i * m := by omega
          rw [this, Nat.mul_mod_left]
        unfold sqrtSepParentVal
        simp only [h0, h1, hmod, ↓reduceIte]
      have hadj : (sqrtSepGraph k).Adj 0 v0 :=
        (SimpleGraph.parentTree_adj (sqrtSepParent_lt k)).mpr (Or.inr ⟨hv0_ne, hp0⟩)
      refine ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp),
        rfl, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · right
        have h0 : 1 + i * m ≠ 0 := by omega
        have h1 : 1 + i * m ≤ m * m := by nlinarith
        have hdiv : (1 + i * m - 1) / m = i := by
          have : 1 + i * m - 1 = i * m := by omega
          rw [this, Nat.mul_div_cancel _ (by omega)]
        refine ⟨by dsimp [v0]; omega, ?_⟩
        change sqrtSepBranchVal (sqrtSepParam (k + 1)) (1 + i * m) = some i
        rw [← hm_def]
        unfold sqrtSepBranchVal
        simp only [h0, h1, ↓reduceIte, hdiv]
    | succ s ih =>
      intro hs
      obtain ⟨q, hq_path, hq_len, hq_supp⟩ := ih (by omega)
      let vs : Fin (k + 1) := ⟨1 + i * m + s, by nlinarith⟩
      let vs1 : Fin (k + 1) := ⟨1 + i * m + (s + 1), by nlinarith⟩
      have hvs1_ne : vs1 ≠ 0 := by
        intro h; have := congrArg Fin.val h; dsimp [vs1] at this; omega
      have hp_vs1 : sqrtSepParent k vs1 = vs := by
        apply Fin.ext
        change sqrtSepParentVal (sqrtSepParam (k + 1)) (1 + i * m + (s + 1)) = 1 + i * m + s
        rw [← hm_def]
        have h0 : 1 + i * m + (s + 1) ≠ 0 := by omega
        have h1 : 1 + i * m + (s + 1) ≤ m * m := by nlinarith
        have hmod : (1 + i * m + (s + 1) - 1) % m = s + 1 := by
          have : 1 + i * m + (s + 1) - 1 = (s + 1) + m * i := by ring_nf; omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
        have hmod_ne : (1 + i * m + (s + 1) - 1) % m ≠ 0 := by rw [hmod]; omega
        unfold sqrtSepParentVal
        simp only [h0, h1, hmod_ne, ↓reduceIte]
        omega
      have hadj : (sqrtSepGraph k).Adj vs vs1 :=
        (SimpleGraph.parentTree_adj (sqrtSepParent_lt k)).mpr (Or.inr ⟨hvs1_ne, hp_vs1⟩)
      have hnot : vs1 ∉ q.support := by
        intro hmem
        rcases hq_supp vs1 hmem with h0 | ⟨hle, _⟩
        · exact hvs1_ne h0
        · dsimp [vs1] at hle; omega
      refine ⟨q.concat hadj, hq_path.concat hnot hadj, by simp [hq_len], fun z hz ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz' | rfl
      · rcases hq_supp z hz' with rfl | ⟨hle, hbr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hbr⟩
      · right
        have h0 : 1 + i * m + (s + 1) ≠ 0 := by omega
        have h1 : 1 + i * m + (s + 1) ≤ m * m := by nlinarith
        have hdiv : (1 + i * m + (s + 1) - 1) / m = i := by
          have : 1 + i * m + (s + 1) - 1 = (s + 1) + m * i := by ring_nf; omega
          rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt hs]
          omega
        refine ⟨by dsimp [vs1]; omega, ?_⟩
        change sqrtSepBranchVal (sqrtSepParam (k + 1)) (1 + i * m + (s + 1)) = some i
        rw [← hm_def]
        unfold sqrtSepBranchVal
        simp only [h0, h1, ↓reduceIte, hdiv]
  obtain ⟨q, hq_path, hq_len, hq_supp⟩ := hpath (m - 1) (by omega)
  have hhub_lt : 1 + i * m + (m - 1) < k + 1 := by
    have : 1 + i * m + (m - 1) ≤ m * m := by
      have : (i + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi
      have : (i + 1) * m = i * m + m := by ring
      omega
    omega
  let hub : Fin (k + 1) := ⟨1 + i * m + (m - 1), hhub_lt⟩
  let leaf : Fin (k + 1) := ⟨1 + m * m + i * m + t, by nlinarith⟩
  have hleaf_ne : leaf ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [leaf] at this; omega
  have hp_leaf : sqrtSepParent k leaf = hub := by
    apply Fin.ext
    change sqrtSepParentVal (sqrtSepParam (k + 1)) (1 + m * m + i * m + t) =
      1 + i * m + (m - 1)
    rw [← hm_def]
    have h1 : ¬ (1 + m * m + i * m + t ≤ m * m) := by omega
    have h2 : 1 + m * m + i * m + t ≤ 2 * (m * m) := by nlinarith
    have hdiv : (1 + m * m + i * m + t - 1 - m * m) / m = i := by
      have : 1 + m * m + i * m + t - 1 - m * m = t + m * i := by ring_nf; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt ht]
      omega
    have hval_eq : (i + 1) * m = 1 + i * m + (m - 1) := by
      have : (i + 1) * m = i * m + m := by ring
      omega
    simp [sqrtSepParentVal, h1, h2, hdiv, hval_eq]
  have hadj : (sqrtSepGraph k).Adj hub leaf :=
    (SimpleGraph.parentTree_adj (sqrtSepParent_lt k)).mpr (Or.inr ⟨hleaf_ne, hp_leaf⟩)
  have hnot : leaf ∉ q.support := by
    intro hmem
    rcases hq_supp leaf hmem with h0 | ⟨hle, _⟩
    · exact hleaf_ne h0
    · dsimp [leaf] at hle
      have : m ≤ m * m := by nlinarith
      omega
  refine ⟨q.concat hadj, hq_path.concat hnot hadj, by simp [hq_len]; omega, fun z hz ↦ ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz' | rfl
  · rcases hq_supp z hz' with rfl | ⟨_, hbr⟩
    · exact Or.inl rfl
    · exact Or.inr hbr
  · right
    have h1 : ¬ (1 + m * m + i * m + t ≤ m * m) := by omega
    have h2 : 1 + m * m + i * m + t ≤ 2 * (m * m) := by nlinarith
    have hdiv : (1 + m * m + i * m + t - 1 - m * m) / m = i := by
      have : 1 + m * m + i * m + t - 1 - m * m = t + m * i := by ring_nf; omega
      rw [this, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt ht]
      omega
    change sqrtSepBranchVal (sqrtSepParam (k + 1)) (1 + m * m + i * m + t) = some i
    rw [← hm_def]
    simp [sqrtSepBranchVal, h1, h2, hdiv]

private lemma sqrtSep_minBfsWidth_lower {k : ℕ} (hn : 9 ≤ k + 1) :
    sqrtSepParam (k + 1) * (sqrtSepParam (k + 1) - 1) ≤ minBfsWidth (sqrtSepGraph k) := by
  classical
  set m := sqrtSepParam (k + 1) with hm_def
  have hm : 2 ≤ m := two_le_sqrtSepParam hn
  have hsq : 2 * (m * m) + 1 ≤ k + 1 := (sqrtSepParam_sq_bound hn).1
  rw [le_minBfsWidth_iff]
  intro v
  obtain ⟨q1, hq1_path, hq1_supp⟩ := sqrtSep_pathTo_zero_branch hn v
  let d0 := q1.length
  let i0 : ℕ := match sqrtSepBranch k v with | some i => i | none => 0
  let branches : Finset ℕ := (Finset.range m).erase i0
  have hbr_card : m - 1 ≤ branches.card := by
    dsimp only [branches]
    by_cases hmem : i0 ∈ Finset.range m
    · rw [Finset.card_erase_of_mem hmem, Finset.card_range]
    · rw [Finset.erase_eq_of_notMem hmem, Finset.card_range]; omega
  let pairs : Finset (ℕ × ℕ) := branches ×ˢ Finset.range m
  let leafOf : ℕ × ℕ → Fin (k + 1) := fun p ↦
    if hp : p.1 < m ∧ p.2 < m then
      ⟨1 + m * m + p.1 * m + p.2, by nlinarith⟩
    else 0
  have hmaps : Set.MapsTo leafOf (pairs : Set (ℕ × ℕ))
      (bfsLayer (sqrtSepGraph k) v (d0 + (m + 1))) := by
    intro ⟨i, t⟩ hit
    rw [Finset.mem_coe, Finset.mem_product] at hit
    have hi_er := Finset.mem_erase.mp hit.1
    have hi : i < m := Finset.mem_range.mp hi_er.2
    have ht : t < m := Finset.mem_range.mp hit.2
    have hbr_ne : sqrtSepBranch k v ≠ some i := by
      intro heq
      have : i0 = i := by simp [i0, heq]
      exact hi_er.1 this.symm
    have hleaf_eq : leafOf (i, t) = ⟨1 + m * m + i * m + t, by nlinarith⟩ := by
      simp [leafOf, hi, ht]
    rw [hleaf_eq, mem_bfsLayer_iff]
    obtain ⟨q2, hq2_path, hq2_len, hq2_supp⟩ := sqrtSep_leaf_path_len hn i t hi ht
    have hq_path : (q1.append q2).IsPath := by
      rw [Walk.isPath_append]
      refine ⟨hq1_path, hq2_path.tail, fun z hz1 hz2 ↦ ?_⟩
      have hz2_mem : z ∈ q2.support := List.mem_of_mem_tail hz2
      have hz_ne0 : z ≠ 0 := ne_start_of_mem_tail_isPath hq2_path hz2
      rcases hq1_supp z hz1 with rfl | h1
      · exact hz_ne0 rfl
      · rcases hq2_supp z hz2_mem with rfl | h2
        · exact hz_ne0 rfl
        · exact hbr_ne (h1.symm.trans h2)
    rw [edist_eq_length_of_isPath_of_isTree (isTree_sqrtSepGraph k) hq_path,
      Walk.length_append, hq2_len]
  have hinj : Set.InjOn leafOf (pairs : Set (ℕ × ℕ)) := by
    intro ⟨i1, t1⟩ h1 ⟨i2, t2⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hi1 : i1 < m := Finset.mem_range.mp (Finset.mem_erase.mp h1.1).2
    have ht1 : t1 < m := Finset.mem_range.mp h1.2
    have hi2 : i2 < m := Finset.mem_range.mp (Finset.mem_erase.mp h2.1).2
    have ht2 : t2 < m := Finset.mem_range.mp h2.2
    simp only [leafOf, hi1, ht1, hi2, ht2, and_self, ↓reduceDIte, Fin.mk.injEq] at heq
    have hsum : i1 * m + t1 = i2 * m + t2 := by omega
    have hi_eq : i1 = i2 := by
      have h1d : (t1 + m * i1) / m = i1 := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt ht1]; omega
      have h2d : (t2 + m * i2) / m = i2 := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt ht2]; omega
      have : t1 + m * i1 = t2 + m * i2 := by linarith
      rw [← h1d, ← h2d, this]
    subst hi_eq
    have ht_eq : t1 = t2 := by omega
    subst ht_eq; rfl
  have hcard : pairs.card ≤ (bfsLayer (sqrtSepGraph k) v (d0 + (m + 1))).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn leafOf hmaps hinj (Set.toFinite _)
  have hpairs : m * (m - 1) ≤ pairs.card := by
    rw [Finset.card_product, Finset.card_range]
    calc m * (m - 1) = (m - 1) * m := Nat.mul_comm _ _
      _ ≤ branches.card * m := Nat.mul_le_mul_right m hbr_card
  exact (hpairs.trans hcard).trans (ncard_bfsLayer_le_bfsWidthFrom _ _ _)

/-- **Theorem (Sqrt-$n$ separation, `main.tex:358-369`)**: For every $n \ge 9$, there exists an
$n$-vertex tree $G$ (`sqrtSepGraph (n - 1)`) satisfying $\mathbf{bw}(G) = \Theta(\sqrt{n})$ and
$\mathbf{bfsw}(G) = \mathbf{bfsw}_{\min}(G) = \Theta(n)$ with explicit universal constants. -/
theorem exists_graph_bandwidth_sqrt_bfsWidth_linear :
    ∃ (c₁ c₂ c₃ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ n : ℕ, 9 ≤ n →
        ∃ G : SimpleGraph (Fin n),
          G.IsTree ∧
          c₁ * Real.sqrt (n : ℝ) ≤ (bandwidth G : ℝ) ∧
          (bandwidth G : ℝ) ≤ c₂ * Real.sqrt (n : ℝ) ∧
          c₃ * (n : ℝ) ≤ (minBfsWidth G : ℝ) ∧
          (bfsWidth G : ℝ) ≤ (n : ℝ) := by
  refine ⟨(1 : ℝ) / 6, 6, (1 : ℝ) / 18, by norm_num, by norm_num, by norm_num, fun n hn ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  refine ⟨sqrtSepGraph k, isTree_sqrtSepGraph k, ?_, ?_, ?_, ?_⟩
  · set m := sqrtSepParam (k + 1)
    have hm : 2 ≤ m := two_le_sqrtSepParam hn
    have hsq := sqrtSepParam_sq_bound hn
    have hbw := sqrtSep_bandwidth_lower hn
    have hn_le : ((k + 1 : ℕ) : ℝ) ≤ (3 * (m : ℝ)) ^ 2 := by
      have hnat : k + 1 ≤ 9 * (m * m) := by nlinarith
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ (9 * (m * m) : ℕ) := by exact_mod_cast hnat
      push_cast at hcast ⊢
      nlinarith
    have hsqrt : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
      have h0 : (0 : ℝ) ≤ 3 * (m : ℝ) := by positivity
      calc Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((3 * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hn_le
        _ = 3 * (m : ℝ) := Real.sqrt_sq h0
    have hbw_r : (m : ℝ) ≤ 2 * (bandwidth (sqrtSepGraph k) : ℝ) := by exact_mod_cast hbw
    linarith
  · set m := sqrtSepParam (k + 1)
    have hsq := sqrtSepParam_sq_bound hn
    have hbw := sqrtSep_bandwidth_upper hn
    have hm_le : (m : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) := by
      have hnat : m * m ≤ k + 1 := by nlinarith
      have hcast : ((m * m : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢
      nlinarith
    have hsqrt : (m : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt hm_le
    have hbw_r : (bandwidth (sqrtSepGraph k) : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hbw
    linarith
  · set m := sqrtSepParam (k + 1)
    have hm : 2 ≤ m := two_le_sqrtSepParam hn
    have hsq := sqrtSepParam_sq_bound hn
    have hmin := sqrtSep_minBfsWidth_lower hn
    have hnat : k + 1 ≤ 18 * (m * (m - 1)) := by
      have h1 : m ≤ 2 * (m - 1) := by omega
      have h2 : m * m ≤ 2 * (m * (m - 1)) := by
        calc m * m ≤ m * (2 * (m - 1)) := Nat.mul_le_mul_left m h1
          _ = 2 * (m * (m - 1)) := by ring
      have h3 : k + 1 ≤ 9 * (m * m) := by nlinarith
      omega
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ 18 * (minBfsWidth (sqrtSepGraph k) : ℝ) := by
      have : k + 1 ≤ 18 * minBfsWidth (sqrtSepGraph k) :=
        hnat.trans (Nat.mul_le_mul_left 18 hmin)
      exact_mod_cast this
    linarith
  · have := bfsWidth_le_card (sqrtSepGraph k)
    rw [Fintype.card_fin] at this
    exact_mod_cast this

end Papers.arxiv_2505_10789
