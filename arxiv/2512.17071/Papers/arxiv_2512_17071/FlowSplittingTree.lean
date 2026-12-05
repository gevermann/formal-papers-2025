module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Flow-Splitting Trees

Formalizes the `(d - 1)`-ary flow-splitting trees `aryTreeGraph d L` on `AryTreeVert d L` and
the integer vector splitting flow `aryTreeFlow` from Kun–Tóth (`arXiv:2512.17071`,
`\label{lemma:surgery}`), routing `w : Fin k → ℤ` from the root to unit/zero leaf inflows while
preserving coordinate `ℓ^∞` bounds and internal flow conservation, with depth bound
`aryTreeDepth_bound`.
-/

public section

namespace Papers.arxiv_2512_17071

section AryFlowSplittingTree

/-- Vertex type of the `(d - 1)`-ary tree of depth `L`: pairs `(t, idx)` with level
`t : Fin (L + 1)` and breadth index `idx : Fin ((d - 1) ^ t.1)`. -/
abbrev AryTreeVert (d L : ℕ) : Type := Σ (t : Fin (L + 1)), Fin ((d - 1) ^ t.1)

/-- Root vertex `(0, 0)` of `AryTreeVert d L`. -/
def aryTreeRoot (d L : ℕ) : AryTreeVert d L := ⟨0, ⟨0, by simp⟩⟩

lemma aryTreeRoot_def (d L : ℕ) : aryTreeRoot d L = ⟨0, ⟨0, by simp⟩⟩ := by rfl

/-- `(d - 1)`-ary tree graph of depth `L` on `AryTreeVert d L`. -/
def aryTreeGraph (d L : ℕ) : SimpleGraph (AryTreeVert d L) where
  Adj x y :=
    (y.1.1 = x.1.1 + 1 ∧ y.2.1 / (d - 1) = x.2.1) ∨
    (x.1.1 = y.1.1 + 1 ∧ x.2.1 / (d - 1) = y.2.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

instance instDecidableRelAryTreeGraph (d L : ℕ) : DecidableRel (aryTreeGraph d L).Adj :=
  fun x y ↦ decidable_of_iff
    ((y.1.1 = x.1.1 + 1 ∧ y.2.1 / (d - 1) = x.2.1) ∨
      (x.1.1 = y.1.1 + 1 ∧ x.2.1 / (d - 1) = y.2.1)) (by simp [aryTreeGraph])

lemma aryTreeGraph_adj_iff (d L : ℕ) (x y : AryTreeVert d L) :
    (aryTreeGraph d L).Adj x y ↔
      (y.1.1 = x.1.1 + 1 ∧ y.2.1 / (d - 1) = x.2.1) ∨
      (x.1.1 = y.1.1 + 1 ∧ x.2.1 / (d - 1) = y.2.1) := by rfl

private lemma aryTreeVert_ext {d L : ℕ} {x y : AryTreeVert d L}
    (h1 : x.1.1 = y.1.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨tx, ix⟩; rcases y with ⟨ty, iy⟩
  obtain rfl : tx = ty := Fin.ext h1; congr 1; exact Fin.ext h2

private lemma aryChild_lt {d t idx c : ℕ} (hx : idx < (d - 1) ^ t) (hc : c < d - 1) :
    (d - 1) * idx + c < (d - 1) ^ (t + 1) := by
  have h1 : (d - 1) * idx + (d - 1) = (d - 1) * (idx + 1) := by ring
  have h2 := Nat.mul_le_mul_left (d - 1) hx; rw [← pow_succ', Nat.succ_eq_add_one] at h2; omega

private def aryTreeParent {d L : ℕ} (_hd : 3 ≤ d) (x : AryTreeVert d L) :
    Finset (AryTreeVert d L) :=
  if h : 0 < x.1.1 then
    {⟨⟨x.1.1 - 1, by omega⟩, ⟨x.2.1 / (d - 1), Nat.div_lt_of_lt_mul (by
      have hpow : (d - 1) ^ x.1.1 = (d - 1) * (d - 1) ^ (x.1.1 - 1) := by
        conv_lhs => rw [show x.1.1 = (x.1.1 - 1) + 1 by omega, pow_succ']
      exact hpow ▸ x.2.isLt)⟩⟩}
  else ∅

private def aryTreeChildren {d L : ℕ} (_hd : 3 ≤ d) (x : AryTreeVert d L) :
    Finset (AryTreeVert d L) :=
  if h : x.1.1 < L then
    Finset.univ.image fun c : Fin (d - 1) ↦
      ⟨⟨x.1.1 + 1, by omega⟩, ⟨(d - 1) * x.2.1 + c.1, aryChild_lt x.2.isLt c.isLt⟩⟩
  else ∅

private lemma aryTreeGraph_neighborFinset {d L : ℕ} (hd : 3 ≤ d) (x : AryTreeVert d L) :
    (aryTreeGraph d L).neighborFinset x = aryTreeParent hd x ∪ aryTreeChildren hd x := by
  classical
  ext y
  simp only [SimpleGraph.mem_neighborFinset, aryTreeGraph_adj_iff, Finset.mem_union,
    aryTreeParent, aryTreeChildren]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; rw [dite_eq_left (by omega)]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨y.2.1 % (d - 1), Nat.mod_lt _ (by omega)⟩, aryTreeVert_ext h1.symm
        (by dsimp; rw [← h2]; exact Nat.div_add_mod y.2.1 (d - 1))⟩
    · left; rw [dite_eq_left (by omega), Finset.mem_singleton]
      exact aryTreeVert_ext (by dsimp; omega) (by simp [h2])
  · rintro (hp | hc)
    · by_cases h0 : 0 < x.1.1
      · rw [dite_eq_left h0, Finset.mem_singleton] at hp
        rw [hp]; exact Or.inr ⟨by dsimp; omega, rfl⟩
      · rw [dite_eq_right h0] at hp; exact absurd hp (Finset.notMem_empty _)
    · by_cases hlt : x.1.1 < L
      · rw [dite_eq_left hlt, Finset.mem_image] at hc; obtain ⟨c, _, rfl⟩ := hc
        exact Or.inl ⟨rfl, by
          dsimp; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.isLt, add_zero]⟩
      · rw [dite_eq_right hlt] at hc; exact absurd hc (Finset.notMem_empty _)

private lemma disjoint_aryTreeParent_children {d L : ℕ} (hd : 3 ≤ d) (x : AryTreeVert d L) :
    Disjoint (aryTreeParent hd x) (aryTreeChildren hd x) := by
  rw [Finset.disjoint_left]; intro y hy1 hy2
  dsimp only [aryTreeParent, aryTreeChildren] at hy1 hy2
  by_cases h0 : 0 < x.1.1
  · rw [dite_eq_left h0, Finset.mem_singleton] at hy1
    by_cases hlt : x.1.1 < L
    · rw [dite_eq_left hlt, Finset.mem_image] at hy2; obtain ⟨c, _, hc⟩ := hy2
      have hfst := congrArg (fun p : AryTreeVert d L ↦ p.1.1) (hy1.symm.trans hc.symm)
      dsimp at hfst; omega
    · rw [dite_eq_right hlt] at hy2; exact Finset.notMem_empty _ hy2
  · rw [dite_eq_right h0] at hy1; exact Finset.notMem_empty _ hy1

private lemma card_aryTreeChildren {d L : ℕ} (hd : 3 ≤ d) {x : AryTreeVert d L} (hx : x.1.1 < L) :
    (aryTreeChildren hd x).card = d - 1 := by
  rw [aryTreeChildren, dite_eq_left hx, Finset.card_image_of_injective _ (fun c₁ c₂ h ↦ by
    have := congrArg (fun p : AryTreeVert d L ↦ p.2.1) h
    dsimp at this; exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]

theorem aryTreeGraph_degree_root {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) :
    (aryTreeGraph d L).degree (aryTreeRoot d L) = d - 1 := by
  rw [SimpleGraph.degree, aryTreeGraph_neighborFinset hd,
    Finset.card_union_of_disjoint (disjoint_aryTreeParent_children hd _),
    show aryTreeParent hd (aryTreeRoot d L) = ∅ by simp [aryTreeParent, aryTreeRoot],
    Finset.card_empty, zero_add, card_aryTreeChildren hd (by simp [aryTreeRoot]; omega)]

theorem aryTreeGraph_degree_internal {d L : ℕ} (hd : 3 ≤ d)
    {x : AryTreeVert d L} (hx0 : 0 < x.1.1) (hxL : x.1.1 < L) :
    (aryTreeGraph d L).degree x = d := by
  rw [SimpleGraph.degree, aryTreeGraph_neighborFinset hd,
    Finset.card_union_of_disjoint (disjoint_aryTreeParent_children hd _),
    show (aryTreeParent hd x).card = 1 by rw [aryTreeParent, dite_eq_left hx0]; simp,
    card_aryTreeChildren hd hxL]; omega

theorem aryTreeGraph_degree_leaf {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L)
    {x : AryTreeVert d L} (hxL : x.1.1 = L) :
    (aryTreeGraph d L).degree x = 1 := by
  rw [SimpleGraph.degree, aryTreeGraph_neighborFinset hd,
    Finset.card_union_of_disjoint (disjoint_aryTreeParent_children hd _),
    show (aryTreeParent hd x).card = 1 by rw [aryTreeParent, dite_eq_left (by omega)]; simp,
    show aryTreeChildren hd x = ∅ by rw [aryTreeChildren, dite_eq_right (by omega)],
    Finset.card_empty, add_zero]

private def prefixNatAbs {k : ℕ} (v : Fin k → ℤ) (i : ℕ) : ℕ :=
  ∑ j : Fin k, if j.1 < i then (v j).natAbs else 0

private lemma prefixNatAbs_zero {k : ℕ} (v : Fin k → ℤ) : prefixNatAbs v 0 = 0 := by
  simp [prefixNatAbs]

private lemma prefixNatAbs_succ {k : ℕ} (v : Fin k → ℤ) {i : ℕ} (hi : i < k) :
    prefixNatAbs v (i + 1) = prefixNatAbs v i + (v ⟨i, hi⟩).natAbs := by
  have hsplit : ∀ j : Fin k, (if j.1 < i + 1 then (v j).natAbs else 0) =
      (if j.1 < i then (v j).natAbs else 0) +
        if j = ⟨i, hi⟩ then (v j).natAbs else 0 := fun j ↦ by
    by_cases hj : j.1 < i
    · have hne : j ≠ ⟨i, hi⟩ := fun e ↦ by subst e; dsimp at hj; omega
      simp [hj, hne, show j.1 < i + 1 by omega]
    · by_cases hje : j.1 = i
      · have hj_eq : j = ⟨i, hi⟩ := Fin.ext hje
        subst hj_eq; simp
      · have hne : j ≠ ⟨i, hi⟩ := fun e ↦ hje (congrArg Fin.val e)
        simp [hj, hne, show ¬j.1 < i + 1 by omega]
  simp_rw [prefixNatAbs, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private lemma prefixNatAbs_self {k : ℕ} (v : Fin k → ℤ) :
    prefixNatAbs v k = ∑ j : Fin k, (v j).natAbs :=
  Finset.sum_congr rfl fun j _ ↦ ite_eq_left j.isLt

private def splitCount {k : ℕ} (cap : ℕ) (v : Fin k → ℤ) (c i : ℕ) : ℕ :=
  min (prefixNatAbs v (i + 1)) ((c + 1) * cap) - max (prefixNatAbs v i) (c * cap)

private def splitVec (b cap : ℕ) {k : ℕ} (v : Fin k → ℤ) (c : Fin b) (i : Fin k) : ℤ :=
  Int.sign (v i) * (splitCount cap v c.1 i.1 : ℤ)

private lemma sum_fin_telescope (n : ℕ) (f : ℕ → ℤ) :
    ∑ i : Fin n, (f (i.1 + 1) - f i.1) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

private lemma splitVec_natAbs {b cap : ℕ} {k : ℕ} (v : Fin k → ℤ) (c : Fin b) (i : Fin k) :
    (splitVec b cap v c i).natAbs = splitCount cap v c.1 i.1 := by
  dsimp only [splitVec]; by_cases hvi : v i = 0
  · have h0 : prefixNatAbs v (i.1 + 1) = prefixNatAbs v i.1 := by
      rw [prefixNatAbs_succ v i.isLt, show (⟨i.1, i.isLt⟩ : Fin k) = i from rfl, hvi,
        Int.natAbs_zero, add_zero]
    rw [show splitCount cap v c.1 i.1 = 0 by dsimp [splitCount]; omega]; simp
  · rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hvi, one_mul, Int.natAbs_natCast]

private lemma splitVec_sum_children {b cap : ℕ} {k : ℕ} (v : Fin k → ℤ)
    (hv : ∑ j : Fin k, (v j).natAbs ≤ b * cap) (i : Fin k) :
    ∑ c : Fin b, splitVec b cap v c i = v i := by
  dsimp only [splitVec]; rw [← Finset.mul_sum]
  have hsum : ∑ c : Fin b, splitCount cap v c.1 i.1 = (v i).natAbs := by
    let f : ℕ → ℤ := fun c ↦
      ((min (prefixNatAbs v (i.1 + 1)) (c * cap) - min (prefixNatAbs v i.1) (c * cap) : ℕ) : ℤ)
    have ha : prefixNatAbs v i.1 ≤ prefixNatAbs v (i.1 + 1) := by
      rw [prefixNatAbs_succ v i.isLt]; omega
    have hterm : ∀ c : Fin b, (splitCount cap v c.1 i.1 : ℤ) = f (c.1 + 1) - f c.1 := fun c ↦ by
      have hlc : c.1 * cap ≤ (c.1 + 1) * cap := by nlinarith
      have hlo : min (prefixNatAbs v (i.1 + 1)) (c.1 * cap) -
          min (prefixNatAbs v i.1) (c.1 * cap) ≤
          min (prefixNatAbs v (i.1 + 1)) ((c.1 + 1) * cap) -
            min (prefixNatAbs v i.1) ((c.1 + 1) * cap) := by omega
      dsimp only [f]; rw [← Int.ofNat_sub hlo]; congr 1; dsimp only [splitCount]; omega
    zify; simp_rw [hterm, sum_fin_telescope]
    have hle : prefixNatAbs v (i.1 + 1) ≤ b * cap := by
      have h1 : prefixNatAbs v (i.1 + 1) ≤ prefixNatAbs v k :=
        Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
      rw [prefixNatAbs_self] at h1; exact h1.trans hv
    dsimp only [f]; rw [zero_mul, min_zero, min_zero, Nat.sub_zero, Int.ofNat_zero, sub_zero,
      min_eq_left hle, min_eq_left (ha.trans hle), prefixNatAbs_succ v i.isLt,
      Nat.add_sub_cancel_left, show (⟨i.1, i.isLt⟩ : Fin k) = i from rfl, Int.natCast_natAbs]
  rw [← Nat.cast_sum, hsum, Int.sign_mul_natAbs]

private lemma splitVec_l1_le {b cap : ℕ} {k : ℕ} (v : Fin k → ℤ) (c : Fin b) :
    ∑ i : Fin k, (splitVec b cap v c i).natAbs ≤ cap := by
  simp_rw [splitVec_natAbs]
  let f : ℕ → ℤ := fun i ↦ ((max (min (prefixNatAbs v i) ((c.1 + 1) * cap)) (c.1 * cap) : ℕ) : ℤ)
  have hlc : c.1 * cap ≤ (c.1 + 1) * cap := by nlinarith
  have hterm : ∀ i : Fin k, (splitCount cap v c.1 i.1 : ℤ) = f (i.1 + 1) - f i.1 := fun i ↦ by
    have ha : prefixNatAbs v i.1 ≤ prefixNatAbs v (i.1 + 1) := by
      rw [prefixNatAbs_succ v i.isLt]; omega
    have hlo : max (min (prefixNatAbs v i.1) ((c.1 + 1) * cap)) (c.1 * cap) ≤
        max (min (prefixNatAbs v (i.1 + 1)) ((c.1 + 1) * cap)) (c.1 * cap) := by omega
    dsimp only [f]; rw [← Int.ofNat_sub hlo]; congr 1; dsimp only [splitCount]; omega
  zify; simp_rw [hterm, sum_fin_telescope]; dsimp only [f]
  have hf0 : max (min (prefixNatAbs v 0) ((c.1 + 1) * cap)) (c.1 * cap) = c.1 * cap := by
    rw [prefixNatAbs_zero, Nat.zero_min, Nat.max_eq_right (Nat.zero_le _)]
  have hfk : max (min (prefixNatAbs v k) ((c.1 + 1) * cap)) (c.1 * cap) ≤ (c.1 + 1) * cap :=
    max_le (Nat.min_le_right _ _) hlc
  have hcap : (c.1 + 1) * cap - c.1 * cap = cap := by
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [hf0]; omega

private lemma abs_splitVec_le {b cap : ℕ} {k : ℕ} (v : Fin k → ℤ) (c : Fin b) (i : Fin k) :
    |splitVec b cap v c i| ≤ |v i| := by
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs (v i), Int.ofNat_le, splitVec_natAbs]
  dsimp only [splitCount]
  rw [prefixNatAbs_succ v i.isLt, show (⟨i.1, i.isLt⟩ : Fin k) = i from rfl]
  omega

private def aryNodeVec (d L : ℕ) {k : ℕ} (w : Fin k → ℤ) : ℕ → ℕ → (Fin k → ℤ)
  | 0, _ => w
  | t + 1, idx =>
    if hd : 2 ≤ d then
      splitVec (d - 1) ((d - 1) ^ (L - (t + 1)))
        (aryNodeVec d L w t (idx / (d - 1))) ⟨idx % (d - 1), Nat.mod_lt _ (by omega)⟩
    else 0

private lemma aryNodeVec_l1_le {d L : ℕ} (hd : 3 ≤ d) {k : ℕ} (w : Fin k → ℤ)
    (hw : ∑ i : Fin k, (w i).natAbs ≤ (d - 1) ^ L) (t idx : ℕ) :
    ∑ i : Fin k, (aryNodeVec d L w t idx i).natAbs ≤ (d - 1) ^ (L - t) := by
  cases t with
  | zero => simpa [aryNodeVec] using hw
  | succ t => simp only [aryNodeVec, dite_eq_left (by omega : 2 ≤ d)]; exact splitVec_l1_le _ _

private lemma abs_aryNodeVec_le {d L : ℕ} {k : ℕ} (w : Fin k → ℤ) (t idx : ℕ) (i : Fin k) :
    |aryNodeVec d L w t idx i| ≤ |w i| := by
  induction t generalizing idx with
  | zero => simp [aryNodeVec]
  | succ t ih =>
    dsimp only [aryNodeVec]; split_ifs with hd
    exacts [(abs_splitVec_le _ _ i).trans (ih _), by simp]

/-- Flow-splitting assignment on `aryTreeGraph d L` routing integer vector `w : Fin k → ℤ` from
the root down to the `(d - 1) ^ L` leaves while preserving `ℓ^∞` coordinate bounds and internal
flow conservation. -/
def aryTreeFlow (d L : ℕ) {k : ℕ} (w : Fin k → ℤ) (x y : AryTreeVert d L) : Fin k → ℤ :=
  if y.1.1 = x.1.1 + 1 ∧ y.2.1 / (d - 1) = x.2.1 then aryNodeVec d L w y.1.1 y.2.1
  else if x.1.1 = y.1.1 + 1 ∧ x.2.1 / (d - 1) = y.2.1 then -aryNodeVec d L w x.1.1 x.2.1
  else 0

lemma aryTreeFlow_antisymm (d L : ℕ) {k : ℕ} (w : Fin k → ℤ) (x y : AryTreeVert d L) :
    aryTreeFlow d L w y x = -aryTreeFlow d L w x y := by
  dsimp only [aryTreeFlow]; split_ifs <;> first | omega | tauto | simp

lemma aryTreeFlow_eq_zero_of_not_adj (d L : ℕ) {k : ℕ} (w : Fin k → ℤ)
    {x y : AryTreeVert d L} (hnot : ¬(aryTreeGraph d L).Adj x y) :
    aryTreeFlow d L w x y = 0 := by
  rw [aryTreeGraph_adj_iff, not_or] at hnot
  dsimp only [aryTreeFlow]; rw [ite_eq_right hnot.1, ite_eq_right hnot.2]

theorem abs_aryTreeFlow_le (d L : ℕ) {k : ℕ} (w : Fin k → ℤ)
    (x y : AryTreeVert d L) (i : Fin k) : |aryTreeFlow d L w x y i| ≤ |w i| := by
  dsimp only [aryTreeFlow]; split_ifs
  exacts [abs_aryNodeVec_le w y.1.1 y.2.1 i, by simp [abs_aryNodeVec_le], by simp]

private lemma sum_aryTreeChildren {d L : ℕ} (hd : 3 ≤ d) {k : ℕ} (w : Fin k → ℤ)
    (hw : ∑ i : Fin k, (w i).natAbs ≤ (d - 1) ^ L) (x : AryTreeVert d L) (hx : x.1.1 < L) :
    ∑ y ∈ aryTreeChildren hd x, aryTreeFlow d L w x y = aryNodeVec d L w x.1.1 x.2.1 := by
  classical
  ext i
  rw [Finset.sum_apply, aryTreeChildren, dite_eq_left hx,
    Finset.sum_image (fun c₁ _ c₂ _ h ↦ by
      have := congrArg (fun p : AryTreeVert d L ↦ p.2.1) h
      dsimp at this; exact Fin.ext (by omega))]
  have hterm : ∀ c : Fin (d - 1),
      aryTreeFlow d L w x ⟨⟨x.1.1 + 1, by omega⟩,
        ⟨(d - 1) * x.2.1 + c.1, aryChild_lt x.2.isLt c.isLt⟩⟩ i =
      splitVec (d - 1) ((d - 1) ^ (L - (x.1.1 + 1)))
        (aryNodeVec d L w x.1.1 x.2.1) c i := fun c ↦ by
    have hdiv : ((d - 1) * x.2.1 + c.1) / (d - 1) = x.2.1 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.isLt, add_zero]
    have hmod : ((d - 1) * x.2.1 + c.1) % (d - 1) = c.1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    dsimp only [aryTreeFlow, aryNodeVec]
    rw [ite_eq_left ⟨rfl, hdiv⟩, dite_eq_left (by omega : 2 ≤ d)]
    simp [hdiv, hmod]
  simp_rw [hterm]; refine splitVec_sum_children (aryNodeVec d L w x.1.1 x.2.1) ?_ i
  have hle := aryNodeVec_l1_le (L := L) hd w hw x.1.1 x.2.1
  rwa [show L - x.1.1 = (L - (x.1.1 + 1)) + 1 by omega, pow_succ'] at hle

private lemma aryTree_sum_eq_neighborFinset {d L : ℕ} {k : ℕ} (w : Fin k → ℤ)
    (x : AryTreeVert d L) :
    ∑ y : AryTreeVert d L, aryTreeFlow d L w x y =
      ∑ y ∈ (aryTreeGraph d L).neighborFinset x, aryTreeFlow d L w x y :=
  (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦
    aryTreeFlow_eq_zero_of_not_adj d L w (by rwa [SimpleGraph.mem_neighborFinset] at hy)).symm

theorem aryTreeFlow_root_sum {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) {k : ℕ} (w : Fin k → ℤ)
    (hw : ∑ i : Fin k, (w i).natAbs ≤ (d - 1) ^ L) :
    ∑ y : AryTreeVert d L, aryTreeFlow d L w (aryTreeRoot d L) y = w := by
  rw [aryTree_sum_eq_neighborFinset, aryTreeGraph_neighborFinset hd,
    Finset.sum_union (disjoint_aryTreeParent_children hd _),
    show aryTreeParent hd (aryTreeRoot d L) = ∅ by simp [aryTreeParent, aryTreeRoot],
    Finset.sum_empty, zero_add,
    sum_aryTreeChildren hd w hw (aryTreeRoot d L) (by simp [aryTreeRoot]; omega)]; rfl

theorem aryTreeFlow_internal_sum {d L : ℕ} (hd : 3 ≤ d) {k : ℕ} (w : Fin k → ℤ)
    (hw : ∑ i : Fin k, (w i).natAbs ≤ (d - 1) ^ L)
    {x : AryTreeVert d L} (hx0 : 0 < x.1.1) (hxL : x.1.1 < L) :
    ∑ y : AryTreeVert d L, aryTreeFlow d L w x y = 0 := by
  rw [aryTree_sum_eq_neighborFinset, aryTreeGraph_neighborFinset hd,
    Finset.sum_union (disjoint_aryTreeParent_children hd _), sum_aryTreeChildren hd w hw x hxL]
  dsimp only [aryTreeParent, aryTreeFlow]
  rw [dite_eq_left hx0, Finset.sum_singleton]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, rfl⟩, neg_add_cancel]

private lemma aryTreeFlow_leaf_inflow_eq {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) {k : ℕ}
    (w : Fin k → ℤ) {x : AryTreeVert d L} (hxL : x.1.1 = L) :
    ∑ y : AryTreeVert d L, aryTreeFlow d L w y x = aryNodeVec d L w L x.2.1 := by
  have hsub : ∀ i, ∑ y : AryTreeVert d L, aryTreeFlow d L w y x i =
      ∑ y ∈ (aryTreeGraph d L).neighborFinset x, aryTreeFlow d L w y x i := fun i ↦
    (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hy
      simp [aryTreeFlow_eq_zero_of_not_adj d L w (fun h ↦ hy h.symm)]).symm
  ext i; rw [Finset.sum_apply, hsub i, aryTreeGraph_neighborFinset hd,
    show aryTreeChildren hd x = ∅ by rw [aryTreeChildren, dite_eq_right (by omega)],
    Finset.union_empty]
  dsimp only [aryTreeParent]; rw [dite_eq_left (by omega : 0 < x.1.1), Finset.sum_singleton,
    aryTreeFlow_antisymm]; dsimp only [aryTreeFlow]
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, rfl⟩, neg_neg]
  exact congrArg (fun t ↦ aryNodeVec d L w t x.2.1 i) hxL

theorem aryTreeFlow_leaf_inflow_norm_le {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) {k : ℕ}
    (w : Fin k → ℤ) (hw : ∑ i : Fin k, (w i).natAbs ≤ (d - 1) ^ L)
    {x : AryTreeVert d L} (hxL : x.1.1 = L) :
    ∑ i : Fin k, (∑ y : AryTreeVert d L, aryTreeFlow d L w y x i).natAbs ≤ 1 := by
  have hsum (i : Fin k) : ∑ y : AryTreeVert d L, aryTreeFlow d L w y x i =
      aryNodeVec d L w L x.2.1 i := by
    rw [← Finset.sum_apply, aryTreeFlow_leaf_inflow_eq hd hL w hxL]
  simp_rw [hsum]; simpa using aryNodeVec_l1_le (L := L) hd w hw L x.2.1

theorem aryTreeFlow_leaf_unit_or_zero {d L : ℕ} (hd : 3 ≤ d) (hL : 1 ≤ L) {k : ℕ}
    (w : Fin k → ℤ) (hw : ∑ i : Fin k, (w i).natAbs ≤ (d - 1) ^ L)
    {x : AryTreeVert d L} (hxL : x.1.1 = L) :
    (∀ i : Fin k, (∑ y : AryTreeVert d L, aryTreeFlow d L w y x i) = 0) ∨
      ∃ i₀ : Fin k,
        ((∑ y : AryTreeVert d L, aryTreeFlow d L w y x i₀) = 1 ∨
          (∑ y : AryTreeVert d L, aryTreeFlow d L w y x i₀) = -1) ∧
        ∀ i : Fin k, i ≠ i₀ → (∑ y : AryTreeVert d L, aryTreeFlow d L w y x i) = 0 := by
  let v : Fin k → ℤ := fun i ↦ ∑ y : AryTreeVert d L, aryTreeFlow d L w y x i
  have hv_le := aryTreeFlow_leaf_inflow_norm_le hd hL w hw hxL
  by_cases hzero : ∀ i : Fin k, v i = 0
  · exact Or.inl hzero
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hzero
    have hpos : 1 ≤ (v i₀).natAbs := Int.natAbs_pos.mpr hi₀
    have hsingle : (v i₀).natAbs ≤ 1 := (Finset.single_le_sum (f := fun i ↦ (v i).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans hv_le
    have h1 : (v i₀).natAbs = 1 := by omega
    refine Or.inr ⟨i₀, Int.natAbs_eq_iff.mp h1, fun i hi ↦ ?_⟩
    have hpair : (v i₀).natAbs + (v i).natAbs ≤ 1 :=
      ((Finset.sum_pair hi.symm).symm.trans_le
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _))).trans hv_le
    have h0 : (v i).natAbs = 0 := by omega
    exact Int.natAbs_eq_zero.mp h0

theorem aryTreeFlow_two_zero_leaves {d L : ℕ} (hd : 3 ≤ d) {k : ℕ}
    (w : Fin k → ℤ) (hw : ∑ i : Fin k, (w i).natAbs + 2 ≤ (d - 1) ^ L) :
    2 ≤ (Finset.univ.filter (fun idx : Fin ((d - 1) ^ L) ↦
      ∀ i : Fin k, (∑ y : AryTreeVert d L,
        aryTreeFlow d L w y ⟨⟨L, Nat.lt_succ_self L⟩, idx⟩ i) = 0)).card := by
  classical
  have hL : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, pow_zero] at hw; omega
  have hsum_leaves : ∀ t : ℕ, t ≤ L →
      ∑ idx : Fin ((d - 1) ^ t), ∑ i : Fin k, (aryNodeVec d L w t idx.1 i).natAbs =
        ∑ i : Fin k, (w i).natAbs := fun t ht ↦ by
    induction t with
    | zero =>
      simp only [aryNodeVec]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_smul]
    | succ t ih =>
      have hsplit : ∑ idx : Fin ((d - 1) ^ (t + 1)),
          ∑ i : Fin k, (aryNodeVec d L w (t + 1) idx.1 i).natAbs =
          ∑ p : Fin ((d - 1) ^ t), ∑ c : Fin (d - 1),
            ∑ i : Fin k, (splitVec (d - 1) ((d - 1) ^ (L - (t + 1)))
              (aryNodeVec d L w t p.1) c i).natAbs := by
        let e : Fin ((d - 1) ^ t) × Fin (d - 1) ≃ Fin ((d - 1) ^ (t + 1)) :=
          finProdFinEquiv.trans (finCongr (by ring))
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun c _ ↦
          Finset.sum_congr rfl fun i _ ↦ ?_
        have hval : (e (p, c)).1 = c.1 + (d - 1) * p.1 := by simp [e, finProdFinEquiv, mul_comm]
        have hdiv : (c.1 + (d - 1) * p.1) / (d - 1) = p.1 := by
          rw [add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.isLt, add_zero]
        have hmod : (c.1 + (d - 1) * p.1) % (d - 1) = c.1 := by
          rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
        simp only [aryNodeVec, dite_eq_left (by omega : 2 ≤ d), hval, hdiv, hmod]
      rw [hsplit, ← ih (by omega)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : ∑ j : Fin k, (aryNodeVec d L w t p.1 j).natAbs ≤
          (d - 1) * (d - 1) ^ (L - (t + 1)) := by
        have h1 := aryNodeVec_l1_le (L := L) hd w (by omega) t p.1
        rwa [show L - t = (L - (t + 1)) + 1 by omega, pow_succ'] at h1
      have hcap := splitVec_sum_children (b := d - 1) (cap := (d - 1) ^ (L - (t + 1)))
        (aryNodeVec d L w t p.1) hle i
      simp_rw [splitVec_natAbs]
      by_cases hv : aryNodeVec d L w t p.1 i = 0
      · rw [hv, Int.natAbs_zero]; refine Finset.sum_eq_zero fun c _ ↦ ?_
        have h0 := splitVec_natAbs (b := d - 1) (cap := (d - 1) ^ (L - (t + 1)))
          (aryNodeVec d L w t p.1) c i
        rw [splitVec, hv, Int.sign_zero, zero_mul, Int.natAbs_zero] at h0; exact h0.symm
      · have h1 := congrArg Int.natAbs hcap; dsimp only [splitVec] at h1
        rw [← Finset.mul_sum, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hv, one_mul] at h1
        exact_mod_cast h1
  let nzSet := Finset.univ.filter (fun idx : Fin ((d - 1) ^ L) ↦
    ¬∀ i : Fin k, (∑ y : AryTreeVert d L,
      aryTreeFlow d L w y ⟨⟨L, Nat.lt_succ_self L⟩, idx⟩ i) = 0)
  have hnz_card : nzSet.card ≤ ∑ i : Fin k, (w i).natAbs := by
    calc nzSet.card = ∑ _ ∈ nzSet, 1 := by simp
      _ ≤ ∑ idx ∈ nzSet, ∑ i : Fin k, (aryNodeVec d L w L idx.1 i).natAbs :=
          Finset.sum_le_sum fun idx hidx ↦ by
            rw [Finset.mem_filter] at hidx; obtain ⟨i₀, hi₀⟩ := not_forall.mp hidx.2
            have hin := congrFun (aryTreeFlow_leaf_inflow_eq hd hL w
              (x := ⟨⟨L, Nat.lt_succ_self L⟩, idx⟩) rfl) i₀
            rw [Finset.sum_apply] at hin; dsimp only at hin
            have hpos : 1 ≤ (aryNodeVec d L w L idx.1 i₀).natAbs :=
              Int.natAbs_pos.mpr (by rwa [← hin])
            exact hpos.trans
              (Finset.single_le_sum (f := fun i ↦ (aryNodeVec d L w L idx.1 i).natAbs)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
      _ ≤ ∑ idx : Fin ((d - 1) ^ L), ∑ i : Fin k, (aryNodeVec d L w L idx.1 i).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ i : Fin k, (w i).natAbs := hsum_leaves L le_rfl
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin ((d - 1) ^ L))))
    (p := fun idx ↦ ∀ i : Fin k, (∑ y : AryTreeVert d L,
      aryTreeFlow d L w y ⟨⟨L, Nat.lt_succ_self L⟩, idx⟩ i) = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  change _ + nzSet.card = (d - 1) ^ L at hpart; omega

/-- Sufficient tree depth `L = k * M * D + 2` for splitting integer vectors in `[-MD, MD]^k` into
unit/zero leaf inflows with at least two zero leaves when `3 ≤ d`. -/
def aryTreeDepth (_d k M D : ℕ) : ℕ := k * M * D + 2

lemma two_le_aryTreeDepth (d k M D : ℕ) : 2 ≤ aryTreeDepth d k M D := by
  dsimp only [aryTreeDepth]; omega

theorem aryTreeDepth_bound {d : ℕ} (hd : 3 ≤ d) (k M D : ℕ) :
    k * M * D + 2 ≤ (d - 1) ^ aryTreeDepth d k M D := by
  dsimp only [aryTreeDepth]
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)

end AryFlowSplittingTree

end Papers.arxiv_2512_17071
