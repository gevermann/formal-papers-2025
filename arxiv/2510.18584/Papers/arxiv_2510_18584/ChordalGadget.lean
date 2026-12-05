module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Papers.arxiv_2510_18584.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Abstract Chordal Gadget for Clique-to-Treedepth Reduction

This module provides the abstract graph-theoretic core of our polynomial-time reduction from
`Clique` to unweighted **Treedepth** on chordal graphs (supporting Theorem 1, `thm:fpt`,
`main.tex:365-370`):

* `isChordal_of_rank_peo`: any graph admitting an injective elimination rank where later neighbors
  form a clique is chordal.
* `GadgetVert`, `gadgetGraph`: the clique-plus-edge-gate chordal gadget on
  `(Fin (n + 1) × Fin W) ⊕ (Fin m × Option (Fin L))`.
* `gadgetGraph_isChordal`: `gadgetGraph` is always chordal.
* `treedepth_gadgetGraph_iff`: `treedepth (gadgetGraph ep) ≤ W * (n + 1) + (m - t)` holds if and
  only if the underlying graph has a `k`-clique.

## Main definitions

* `Papers.arxiv_2510_18584.GadgetVert`
* `Papers.arxiv_2510_18584.gadgetGraph`

## Main results

* `Papers.arxiv_2510_18584.isChordal_of_rank_peo`
* `Papers.arxiv_2510_18584.gadgetGraph_isChordal`
* `Papers.arxiv_2510_18584.treedepth_gadgetGraph_iff`

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph

/-- Uniqueness of Euclidean decomposition `a * W + r₁ = b * W + r₂` with `r₁, r₂ < W`. -/
theorem eq_of_mul_add_eq {a b r₁ r₂ W : ℕ} (hr₁ : r₁ < W) (hr₂ : r₂ < W)
    (h : a * W + r₁ = b * W + r₂) : a = b ∧ r₁ = r₂ := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) hr₁
  have h1 : (W * a + r₁) / W = (W * b + r₂) / W := by
    rw [Nat.mul_comm W a, Nat.mul_comm W b, h]
  rw [Nat.mul_add_div hW, Nat.mul_add_div hW, Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂,
    Nat.add_zero, Nat.add_zero] at h1
  exact ⟨h1, by rw [h1] at h; omega⟩

/-- Any simple graph admitting an injective elimination rank whose higher-ranked neighbors always
form a clique is chordal. -/
theorem isChordal_of_rank_peo {V : Type*} {G : SimpleGraph V} (rank : V → ℕ)
    (hrank_inj : Function.Injective rank)
    (hpeo : ∀ u v w, rank u < rank v → rank u < rank w → v ≠ w →
      G.Adj u v → G.Adj u w → G.Adj v w) : G.IsChordal := by
  intro a c hc hlen hcl
  have hpos : 0 < c.length := by omega
  obtain ⟨i, -, himin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin c.length))
    (fun j : Fin c.length => rank (c.getVert j.1))
    ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let ip : ℕ := if i.1 = 0 then c.length - 1 else i.1 - 1
  let inx : ℕ := if i.1 + 1 = c.length then 0 else i.1 + 1
  have hip_lt : ip < c.length := by dsimp [ip]; split_ifs <;> omega
  have hinx_lt : inx < c.length := by dsimp [inx]; split_ifs <;> omega
  have hip_ne_i : ip ≠ i.1 := by dsimp [ip]; split_ifs <;> omega
  have hinx_ne_i : inx ≠ i.1 := by dsimp [inx]; split_ifs <;> omega
  have hip_ne_inx : ip ≠ inx := by dsimp [ip, inx]; split_ifs <;> omega
  have hget_inj : ∀ x y, x < c.length → y < c.length → c.getVert x = c.getVert y → x = y :=
    fun x y hx hy h => hc.getVert_injOn' (by simp; omega) (by simp; omega) h
  set u := c.getVert i.1
  set v := c.getVert ip
  set w := c.getVert inx
  have huv_ne : u ≠ v := fun h => hip_ne_i (hget_inj ip i.1 hip_lt i.2 h.symm)
  have huw_ne : u ≠ w := fun h => hinx_ne_i (hget_inj inx i.1 hinx_lt i.2 h.symm)
  have hvw_ne : v ≠ w := fun h => hip_ne_inx (hget_inj ip inx hip_lt hinx_lt h)
  have hru_lt_v : rank u < rank v :=
    lt_of_le_of_ne (himin ⟨ip, hip_lt⟩ (Finset.mem_univ _))
      (fun h => huv_ne (hrank_inj h))
  have hru_lt_w : rank u < rank w :=
    lt_of_le_of_ne (himin ⟨inx, hinx_lt⟩ (Finset.mem_univ _))
      (fun h => huw_ne (hrank_inj h))
  have hadj_uv : G.Adj u v := by
    dsimp [u, v, ip]
    split_ifs with h0
    · have h := c.adj_getVert_succ (show c.length - 1 < c.length by omega)
      rw [show c.length - 1 + 1 = c.length by omega, Walk.getVert_length] at h
      rw [h0, Walk.getVert_zero]
      exact h.symm
    · have h := c.adj_getVert_succ (show i.1 - 1 < c.length by omega)
      rw [show i.1 - 1 + 1 = i.1 by omega] at h
      exact h.symm
  have hadj_uw : G.Adj u w := by
    dsimp [u, w, inx]
    split_ifs with hlast
    · have h := c.adj_getVert_succ i.2
      rw [hlast, Walk.getVert_length] at h
      rw [Walk.getVert_zero]
      exact h
    · exact c.adj_getVert_succ i.2
  have hadj_vw : G.Adj v w := hpeo u v w hru_lt_v hru_lt_w hvw_ne hadj_uv hadj_uw
  have hmem : s(v, w) ∈ c.edges :=
    hcl.mem_edges (c.getVert_mem_support ip) (c.getVert_mem_support inx) hadj_vw
  obtain ⟨j, hj, heq⟩ := c.mk_mem_edges_iff_exists.mp hmem
  let jnx : ℕ := if j + 1 = c.length then 0 else j + 1
  have hjnx_lt : jnx < c.length := by dsimp [jnx]; split_ifs <;> omega
  have hget_jnx : c.getVert (j + 1) = c.getVert jnx := by
    dsimp [jnx]
    split_ifs with hlast
    · rw [hlast, Walk.getVert_length, Walk.getVert_zero]
    · rfl
  rw [hget_jnx] at heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hj1 := hget_inj j ip hj hip_lt h1
    have hj2 := hget_inj jnx inx hjnx_lt hinx_lt h2
    dsimp [ip, inx, jnx] at hj1 hj2; split_ifs at hj1 hj2 <;> omega
  · have hj1 := hget_inj j inx hj hinx_lt h1
    have hj2 := hget_inj jnx ip hjnx_lt hip_lt h2
    dsimp [ip, inx, jnx] at hj1 hj2; split_ifs at hj1 hj2 <;> omega

/-- Strictly ordered pairs from a finite subset `S ⊆ Fin n` satisfy
`2 * |{(u, v) ∈ S × S | u < v}| = |S| * (|S| - 1)`. -/
theorem card_orderedPairs_fin {n : ℕ} (S : Finset (Fin n)) :
    2 * ((S ×ˢ S).filter fun p => p.1 < p.2).card = S.card * (S.card - 1) := by
  let P := (S ×ˢ S).filter fun p => p.1 < p.2
  let Q := (S ×ˢ S).filter fun p => p.2 < p.1
  let D := (S ×ˢ S).filter fun p => p.1 = p.2
  change 2 * P.card = S.card * (S.card - 1)
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  have hD : D.card = S.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h (by rw [← h1, h, h2])
    · intro x hx
      exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
  have hdisj1 : Disjoint P Q := Finset.disjoint_left.mpr fun p hp hq =>
    lt_asymm (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hdisj2 : Disjoint (P ∪ Q) D := Finset.disjoint_left.mpr fun p hp hd => by
    have heq := (Finset.mem_filter.mp hd).2
    rcases Finset.mem_union.mp hp with h | h
    · exact lt_irrefl _ (heq ▸ (Finset.mem_filter.mp h).2)
    · exact lt_irrefl _ (heq ▸ (Finset.mem_filter.mp h).2)
  have hunion : (P ∪ Q) ∪ D = S ×ˢ S := by
    ext p
    simp only [P, Q, D, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
  have hcard : P.card + Q.card + D.card = S.card * S.card := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
      hunion, Finset.card_product]
  rw [← hPQ, hD] at hcard
  cases hc : S.card with
  | zero => rw [hc] at hcard; omega
  | succ r =>
    rw [hc] at hcard
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- Vertex type of the chordal gadget graph: a padded clique `Fin (n + 1) × Fin W` together with
edge gates `(idx, none)` and payload cliques `(idx, some j)`. -/
abbrev GadgetVert (n m W L : ℕ) : Type :=
  (Fin (n + 1) × Fin W) ⊕ (Fin m × Option (Fin L))

/-- The chordal gadget graph associated to edge endpoint map `ep : Fin m → Fin n × Fin n`. -/
def gadgetGraph {n m W L : ℕ} (ep : Fin m → Fin n × Fin n) :
    SimpleGraph (GadgetVert n m W L) where
  Adj x y :=
    match x, y with
    | .inl a, .inl b => a ≠ b
    | .inl (v, _), .inr (idx, o) => o = none ∧ (v.1 = (ep idx).1.1 ∨ v.1 = (ep idx).2.1)
    | .inr (idx, o), .inl (v, _) => o = none ∧ (v.1 = (ep idx).1.1 ∨ v.1 = (ep idx).2.1)
    | .inr (idx₁, o₁), .inr (idx₂, o₂) => idx₁ = idx₂ ∧ o₁ ≠ o₂
  symm := ⟨fun x y h => by
    cases x with
    | inl a =>
      cases y with
      | inl b => exact h.symm
      | inr b => exact h
    | inr a =>
      cases y with
      | inl b => exact h
      | inr b => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl a => exact h rfl
    | inr a => exact h.2 rfl⟩

theorem gadgetGraph_adj_inl_inl {n m W L : ℕ} (ep : Fin m → Fin n × Fin n)
    (a b : Fin (n + 1) × Fin W) :
    (gadgetGraph (W := W) (L := L) ep).Adj (.inl a) (.inl b) ↔ a ≠ b := by rfl

theorem gadgetGraph_adj_inl_inr {n m W L : ℕ} (ep : Fin m → Fin n × Fin n)
    (v : Fin (n + 1)) (r : Fin W) (idx : Fin m) (o : Option (Fin L)) :
    (gadgetGraph (W := W) (L := L) ep).Adj (.inl (v, r)) (.inr (idx, o)) ↔
      o = none ∧ (v.1 = (ep idx).1.1 ∨ v.1 = (ep idx).2.1) := by rfl

theorem gadgetGraph_adj_inr_inl {n m W L : ℕ} (ep : Fin m → Fin n × Fin n)
    (idx : Fin m) (o : Option (Fin L)) (v : Fin (n + 1)) (r : Fin W) :
    (gadgetGraph (W := W) (L := L) ep).Adj (.inr (idx, o)) (.inl (v, r)) ↔
      o = none ∧ (v.1 = (ep idx).1.1 ∨ v.1 = (ep idx).2.1) := by rfl

theorem gadgetGraph_adj_inr_inr {n m W L : ℕ} (ep : Fin m → Fin n × Fin n)
    (idx₁ idx₂ : Fin m) (o₁ o₂ : Option (Fin L)) :
    (gadgetGraph (W := W) (L := L) ep).Adj (.inr (idx₁, o₁)) (.inr (idx₂, o₂)) ↔
      idx₁ = idx₂ ∧ o₁ ≠ o₂ := by rfl

/-- The gadget graph `gadgetGraph ep` is always chordal. -/
theorem gadgetGraph_isChordal {n m W L : ℕ} (ep : Fin m → Fin n × Fin n) :
    (gadgetGraph (W := W) (L := L) ep).IsChordal := by
  let val : Option (Fin L) → ℕ := fun o => match o with | none => L | some j => j.1
  have hval_lt : ∀ o : Option (Fin L), val o < L + 1 := fun o => by
    cases o with
    | none => exact Nat.lt_succ_self L
    | some j => exact Nat.lt_succ_of_lt j.2
  let rank : GadgetVert n m W L → ℕ := fun x =>
    match x with
    | .inr (idx, o) => idx.1 * (L + 1) + val o
    | .inl (v, r) => m * (L + 1) + v.1 * W + r.1
  have hrank_lt : ∀ (idx : Fin m) (o : Option (Fin L)),
      rank (.inr (idx, o)) < m * (L + 1) := by
    intro idx o
    dsimp [rank]
    have h1 : (idx.1 + 1) * (L + 1) ≤ m * (L + 1) := Nat.mul_le_mul_right _ idx.2
    nlinarith [hval_lt o]
  have hrank_inj : Function.Injective rank := by
    intro x y hxy
    cases x with
    | inl a =>
      rcases a with ⟨v₁, r₁⟩
      cases y with
      | inl b =>
        rcases b with ⟨v₂, r₂⟩
        dsimp [rank] at hxy
        have h := eq_of_mul_add_eq r₁.2 r₂.2 (by omega : v₁.1 * W + r₁.1 = v₂.1 * W + r₂.1)
        exact congrArg Sum.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      | inr b =>
        rcases b with ⟨idx, o⟩
        have hlt := hrank_lt idx o
        dsimp [rank] at hxy hlt; omega
    | inr a =>
      rcases a with ⟨idx₁, o₁⟩
      cases y with
      | inl b =>
        rcases b with ⟨v, r⟩
        have hlt := hrank_lt idx₁ o₁
        dsimp [rank] at hxy hlt; omega
      | inr b =>
        rcases b with ⟨idx₂, o₂⟩
        dsimp [rank] at hxy
        have h := eq_of_mul_add_eq (hval_lt o₁) (hval_lt o₂) hxy
        have ho : o₁ = o₂ := by
          cases o₁ with
          | none =>
            cases o₂ with
            | none => rfl
            | some j₂ => dsimp [val] at h; omega
          | some j₁ =>
            cases o₂ with
            | none => dsimp [val] at h; omega
            | some j₂ => dsimp [val] at h; exact congrArg some (Fin.ext h.2)
        exact congrArg Sum.inr (Prod.ext (Fin.ext h.1) ho)
  refine isChordal_of_rank_peo rank hrank_inj ?_
  intro u v w huv huw hvw hadj_uv hadj_uw
  cases u with
  | inl a =>
    cases v with
    | inl bv =>
      cases w with
      | inl bw => exact (gadgetGraph_adj_inl_inl ep bv bw).mpr (fun h => hvw (congrArg Sum.inl h))
      | inr bw =>
        rcases bw with ⟨idx, o⟩
        have hlt := hrank_lt idx o
        dsimp [rank] at huw hlt; omega
    | inr bv =>
      rcases bv with ⟨idx, o⟩
      have hlt := hrank_lt idx o
      dsimp [rank] at huv hlt; omega
  | inr a =>
    rcases a with ⟨idx, o⟩
    cases o with
    | some j =>
      cases v with
      | inl bv =>
        rcases bv with ⟨v', r'⟩
        have h := (gadgetGraph_adj_inr_inl ep idx (some j) v' r').mp hadj_uv
        exact False.elim (Option.some_ne_none j h.1)
      | inr bv =>
        cases w with
        | inl bw =>
          rcases bw with ⟨w', r'⟩
          have h := (gadgetGraph_adj_inr_inl ep idx (some j) w' r').mp hadj_uw
          exact False.elim (Option.some_ne_none j h.1)
        | inr bw =>
          rcases bv with ⟨idx₁, o₁⟩
          rcases bw with ⟨idx₂, o₂⟩
          have h1 := ((gadgetGraph_adj_inr_inr ep idx idx₁ (some j) o₁).mp hadj_uv).1
          have h2 := ((gadgetGraph_adj_inr_inr ep idx idx₂ (some j) o₂).mp hadj_uw).1
          subst h1 h2
          exact (gadgetGraph_adj_inr_inr ep idx idx o₁ o₂).mpr ⟨rfl, fun h => hvw (by rw [h])⟩
    | none =>
      cases v with
      | inl bv =>
        cases w with
        | inl bw =>
          exact (gadgetGraph_adj_inl_inl ep bv bw).mpr (fun h => hvw (congrArg Sum.inl h))
        | inr bw =>
          rcases bw with ⟨idx₂, o₂⟩
          have h1 := (gadgetGraph_adj_inr_inr ep idx idx₂ none o₂).mp hadj_uw
          rcases h1 with ⟨rfl, hne⟩
          cases o₂ with
          | none => exact False.elim (hne rfl)
          | some j₂ => dsimp [rank, val] at huw; omega
      | inr bv =>
        rcases bv with ⟨idx₁, o₁⟩
        have h1 := (gadgetGraph_adj_inr_inr ep idx idx₁ none o₁).mp hadj_uv
        rcases h1 with ⟨rfl, hne⟩
        cases o₁ with
        | none => exact False.elim (hne rfl)
        | some j₁ => dsimp [rank, val] at huv; omega

/-- 5-tier template tag for the clique-to-chordal-treedepth upper bound. -/
private inductive TierTag (n m W L k t : ℕ) where
  | topOut (i : Fin (m - t))
  | payOut (i : Fin (m - t)) (j : Fin L)
  | midS (p : Fin (k * W))
  | botRest (q : Fin ((n + 1 - k) * W))
  | botIn (idx : Fin m) (o : Option (Fin L))
  deriving DecidableEq

private def tierLe {n m W L k t : ℕ} :
    TierTag n m W L k t → TierTag n m W L k t → Prop
  | .topOut i₁, .topOut i₂ => i₁.1 ≤ i₂.1
  | .topOut i₁, .payOut i₂ _ => i₁.1 ≤ i₂.1
  | .topOut _, .midS _ => True
  | .topOut _, .botRest _ => True
  | .topOut _, .botIn _ _ => True
  | .payOut i₁ j₁, .payOut i₂ j₂ => i₁ = i₂ ∧ j₁.1 ≤ j₂.1
  | .midS p₁, .midS p₂ => p₁.1 ≤ p₂.1
  | .midS _, .botRest _ => True
  | .midS _, .botIn _ _ => True
  | .botRest q₁, .botRest q₂ => q₁.1 ≤ q₂.1
  | .botIn idx₁ none, .botIn idx₂ _ => idx₁ = idx₂
  | .botIn idx₁ (some j₁), .botIn idx₂ (some j₂) => idx₁ = idx₂ ∧ j₁.1 ≤ j₂.1
  | _, _ => False

private def tierForestOrder (n m W L k t : ℕ) : ForestOrder (TierTag n m W L k t) where
  le := tierLe
  lt a b := tierLe a b ∧ ¬ tierLe b a
  le_refl a := by
    cases a with
    | topOut _ => exact le_rfl
    | payOut _ _ => exact ⟨rfl, le_rfl⟩
    | midS _ => exact le_rfl
    | botRest _ => exact le_rfl
    | botIn _ o => cases o <;> simp [tierLe]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [tierLe] at hab hbc ⊢
    all_goals try omega
    case botIn.botIn.botIn idx₁ o₁ idx₂ o₂ idx₃ o₃ =>
      cases o₁ <;> cases o₂ <;> cases o₃ <;> simp only at hab hbc ⊢
      all_goals try exact hab.trans hbc
      · exact hab.trans hbc.1
      · exact ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [tierLe] at hab hba
    · exact congrArg TierTag.topOut (Fin.ext (le_antisymm hab hba))
    · exact congrArg₂ TierTag.payOut hab.1 (Fin.ext (le_antisymm hab.2 hba.2))
    · exact congrArg TierTag.midS (Fin.ext (le_antisymm hab hba))
    · exact congrArg TierTag.botRest (Fin.ext (le_antisymm hab hba))
    case botIn.botIn idx₁ o₁ idx₂ o₂ =>
      cases o₁ <;> cases o₂ <;> simp only at hab hba
      · exact congrArg (fun idx => TierTag.botIn idx none) hab
      · exact congrArg₂ (fun idx j => TierTag.botIn idx (some j)) hab.1
          (Fin.ext (le_antisymm hab.2 hba.2))
  le_total_of_le a b c hac hbc := by
    cases c with
    | topOut ic =>
      cases a <;> cases b <;> simp only [tierLe] at hac hbc ⊢
      exact le_total _ _
    | payOut ic jc =>
      cases a <;> cases b <;> simp only [tierLe] at hac hbc ⊢
      · exact le_total _ _
      · exact Or.inl (by rw [hbc.1]; exact hac)
      · exact Or.inr (by rw [hac.1]; exact hbc)
      · rcases Nat.le_total _ _ with h | h
        · exact Or.inl ⟨hac.1.trans hbc.1.symm, h⟩
        · exact Or.inr ⟨hbc.1.trans hac.1.symm, h⟩
    | midS pc =>
      cases a <;> cases b <;> simp only [tierLe] at hac hbc ⊢
      all_goals try exact Or.inl trivial
      all_goals try exact Or.inr trivial
      all_goals exact le_total _ _
    | botRest qc =>
      cases a <;> cases b <;> simp only [tierLe] at hac hbc ⊢
      all_goals try exact Or.inl trivial
      all_goals try exact Or.inr trivial
      all_goals exact le_total _ _
    | botIn idxc oc =>
      cases a <;> cases b <;> simp only [tierLe] at hac hbc ⊢
      all_goals try exact Or.inl trivial
      all_goals try exact Or.inr trivial
      · exact le_total _ _
      · exact le_total _ _
      case botIn.botIn idx₁ o₁ idx₂ o₂ =>
        cases o₁ <;> cases o₂ <;> cases oc <;> simp only at hac hbc ⊢
        · exact Or.inl (hac.trans hbc.symm)
        · exact Or.inl (hac.trans hbc.symm)
        · exact Or.inl (hac.trans hbc.1.symm)
        · exact Or.inr (hbc.trans hac.1.symm)
        · rcases Nat.le_total _ _ with h | h
          · exact Or.inl ⟨hac.1.trans hbc.1.symm, h⟩
          · exact Or.inr ⟨hbc.1.trans hac.1.symm, h⟩

/-- **Clique-to-chordal-treedepth equivalence**: under `2 ≤ k ≤ n` and `t = k(k-1)/2 ≤ m`,
`gadgetGraph ep` has treedepth at most `W * (n + 1) + (m - t)` (with `W = m + 2` and
`L = W * (n + 1 - k) - 1`) if and only if the edge map `ep` contains a `k`-clique. -/
theorem treedepth_gadgetGraph_iff {n m k t : ℕ} (ep : Fin m → Fin n × Fin n)
    (hep_inj : Function.Injective ep) (hep_lt : ∀ idx, (ep idx).1 < (ep idx).2)
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (ht2 : 2 * t = k * (k - 1)) (htm : t ≤ m) :
    let W := m + 2
    let L := W * (n + 1 - k) - 1
    let D := W * (n + 1) + (m - t)
    treedepth (gadgetGraph (W := W) (L := L) ep) ≤ D ↔
      ∃ S : Finset (Fin n), S.card = k ∧
        ∀ u ∈ S, ∀ v ∈ S, u < v → ∃ idx : Fin m, ep idx = (u, v) := by
  classical
  dsimp only
  set W := m + 2
  set L := W * (n + 1 - k) - 1
  set D := W * (n + 1) + (m - t)
  have hW_pos : 0 < W := by omega
  have hL_succ : L + 1 = W * (n + 1 - k) := by
    have hpos : 0 < W * (n + 1 - k) := Nat.mul_pos hW_pos (by omega)
    omega
  have ht_pos : 1 ≤ t := by
    have h1 : 1 ≤ k - 1 := by omega
    have h2 : 2 ≤ k * (k - 1) := by nlinarith
    omega
  constructor
  · intro htd
    rw [treedepth_eq_weightedTreedepth, weightedTreedepth_le_iff, hasWeightedTreedepthLe_iff] at htd
    obtain ⟨T, hT, hdepth⟩ := htd
    have hcard_anc : ∀ x, (T.closedAncestors x).card ≤ D := by
      intro x
      have h1 := (weightedDepth_le_iff.mp hdepth) x
      rw [pathWeight_eq_sum] at h1
      simpa using h1
    let K : Finset (GadgetVert n m W L) :=
      Finset.univ.image (fun p : Fin (n + 1) × Fin W => Sum.inl p)
    have hK_card : K.card = W * (n + 1) := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    have hK_nonempty : K.Nonempty :=
      ⟨Sum.inl (⟨0, Nat.succ_pos n⟩, ⟨0, hW_pos⟩),
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨xmax, hxmax_mem, hxmax_max⟩ :=
      Finset.exists_max_image K (fun x => T.level x) hK_nonempty
    have hK_le : ∀ x ∈ K, T.le x xmax := by
      intro x hx
      by_cases hxeq : x = xmax
      · rw [hxeq]; exact T.le_refl _
      · have hadj : (gadgetGraph (W := W) (L := L) ep).Adj x xmax := by
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hxmax_mem
          exact (gadgetGraph_adj_inl_inl ep a b).mpr (fun h => hxeq (congrArg Sum.inl h))
        rcases (isTreedepthDecomposition_iff.mp hT) hadj with h | h
        · exact h
        · exact False.elim (not_lt_of_ge (hxmax_max x hx) (T.level_lt_of_lt h (Ne.symm hxeq)))
    let B_in : Finset (Fin m) := Finset.univ.filter fun idx => T.le (.inr (idx, none)) xmax
    let B_out : Finset (Fin m) := Finset.univ \ B_in
    have hBin_card : B_in.card ≤ m - t := by
      let B_in_v : Finset (GadgetVert n m W L) := B_in.image fun idx => .inr (idx, none)
      have hdisj : Disjoint K B_in_v := Finset.disjoint_left.mpr fun x hx hb => by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨_, -, h⟩ := Finset.mem_image.mp hb
        cases h
      have hsub : K ∪ B_in_v ⊆ T.closedAncestors xmax := by
        intro x hx
        rw [ForestOrder.mem_closedAncestors]
        rcases Finset.mem_union.mp hx with h | h
        · exact hK_le x h
        · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp h
          exact (Finset.mem_filter.mp hidx).2
      have hle : K.card + B_in_v.card ≤ D := by
        calc K.card + B_in_v.card
            = (K ∪ B_in_v).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (T.closedAncestors xmax).card := Finset.card_le_card hsub
          _ ≤ D := hcard_anc xmax
      have hBinv : B_in_v.card = B_in.card := by
        refine Finset.card_image_of_injective _ fun i j h => ?_
        injection h with h'; injection h'
      rw [hK_card, hBinv] at hle
      omega
    have hBout_card : t ≤ B_out.card := by
      have h1 : B_out.card = m - B_in.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hBout_nonempty : B_out.Nonempty := Finset.card_pos.mp (by omega)
    have hBout_below : ∀ idx ∈ B_out, ∀ (v : Fin (n + 1)) (r : Fin W),
        (v.1 = (ep idx).1.1 ∨ v.1 = (ep idx).2.1) →
        T.le (.inl (v, r)) (.inr (idx, none)) := by
      intro idx hidx v r hv
      have hadj : (gadgetGraph (W := W) (L := L) ep).Adj (.inl (v, r)) (.inr (idx, none)) :=
        (gadgetGraph_adj_inl_inr ep v r idx none).mpr ⟨rfl, hv⟩
      rcases (isTreedepthDecomposition_iff.mp hT) hadj with h | h
      · exact h
      · have hle_max : T.le (.inr (idx, none)) xmax :=
          T.le_trans _ _ _ h (hK_le _ (Finset.mem_image.mpr ⟨(v, r), Finset.mem_univ _, rfl⟩))
        have hnot : ¬ T.le (.inr (idx, none)) xmax := by
          intro hle
          exact (Finset.mem_sdiff.mp hidx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        exact False.elim (hnot hle_max)
    let Kanc : Fin m → Finset (GadgetVert n m W L) := fun idx =>
      K.filter fun x => T.le x (.inr (idx, none))
    obtain ⟨idxStar, -, hidxStar_max⟩ :=
      Finset.exists_max_image B_out (fun idx => (Kanc idx).card) hBout_nonempty
    let K_top := Kanc idxStar
    have hKanc_sub : ∀ idx ∈ B_out, Kanc idx ⊆ K_top := by
      intro idx hidx
      by_contra hnsub
      obtain ⟨a, ha_in, ha_not⟩ := Finset.not_subset.mp hnsub
      have haK : a ∈ K := (Finset.mem_filter.mp ha_in).1
      have ha_le : T.le a (.inr (idx, none)) := (Finset.mem_filter.mp ha_in).2
      have htop_sub : K_top ⊆ Kanc idx := by
        intro b hb
        have hbK : b ∈ K := (Finset.mem_filter.mp hb).1
        have hb_le : T.le b (.inr (idxStar, none)) := (Finset.mem_filter.mp hb).2
        have hba : T.le b a := by
          rcases T.le_total_of_le (hK_le b hbK) (hK_le a haK) with h | h
          · exact h
          · exact False.elim (ha_not (Finset.mem_filter.mpr ⟨haK, T.le_trans _ _ _ h hb_le⟩))
        exact Finset.mem_filter.mpr ⟨hbK, T.le_trans _ _ _ hba ha_le⟩
      have hssub : K_top ⊂ Kanc idx := Finset.ssubset_iff_subset_ne.mpr
        ⟨htop_sub, fun heq => ha_not (heq ▸ ha_in)⟩
      exact not_lt_of_ge (hidxStar_max idx hidx) (Finset.card_lt_card hssub)
    let S : Finset (Fin n) :=
      Finset.univ.filter fun u : Fin n => ∀ r : Fin W, Sum.inl (u.castSucc, r) ∈ K_top
    have hBout_in_S : ∀ idx ∈ B_out, (ep idx).1 ∈ S ∧ (ep idx).2 ∈ S := by
      intro idx hidx
      constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r =>
          hKanc_sub idx hidx (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨((ep idx).1.castSucc, r), Finset.mem_univ _, rfl⟩,
             hBout_below idx hidx (ep idx).1.castSucc r (Or.inl rfl)⟩)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r =>
          hKanc_sub idx hidx (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨((ep idx).2.castSucc, r), Finset.mem_univ _, rfl⟩,
             hBout_below idx hidx (ep idx).2.castSucc r (Or.inr rfl)⟩)⟩
    let Q : Finset (GadgetVert n m W L) :=
      Finset.univ.image fun o : Option (Fin L) => Sum.inr (idxStar, o)
    have hQ_card : Q.card = L + 1 := by
      rw [Finset.card_image_of_injective _ (fun o₁ o₂ h => by injection h with h'; injection h'),
        Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have hQ_nonempty : Q.Nonempty :=
      ⟨.inr (idxStar, none), Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨ymax, hymax_mem, hymax_max⟩ :=
      Finset.exists_max_image Q (fun y => T.level y) hQ_nonempty
    have hQ_le : ∀ y ∈ Q, T.le y ymax := by
      intro y hy
      by_cases hyeq : y = ymax
      · rw [hyeq]; exact T.le_refl _
      · have hadj : (gadgetGraph (W := W) (L := L) ep).Adj y ymax := by
          obtain ⟨o₁, -, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨o₂, -, rfl⟩ := Finset.mem_image.mp hymax_mem
          exact (gadgetGraph_adj_inr_inr ep idxStar idxStar o₁ o₂).mpr
            ⟨rfl, fun h => hyeq (by rw [h])⟩
        rcases (isTreedepthDecomposition_iff.mp hT) hadj with h | h
        · exact h
        · exact False.elim (not_lt_of_ge (hymax_max y hy) (T.level_lt_of_lt h (Ne.symm hyeq)))
    have hKtop_card_le : K_top.card ≤ W * k + (m - t) := by
      have hdisj : Disjoint K_top Q := Finset.disjoint_left.mpr fun x hx hq => by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
        obtain ⟨_, -, h⟩ := Finset.mem_image.mp hq
        cases h
      have hsub : K_top ∪ Q ⊆ T.closedAncestors ymax := by
        intro x hx
        rw [ForestOrder.mem_closedAncestors]
        rcases Finset.mem_union.mp hx with h | h
        · exact T.le_trans _ _ _ (Finset.mem_filter.mp h).2
            (hQ_le _ (Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩))
        · exact hQ_le x h
      have hle : K_top.card + Q.card ≤ D := by
        calc K_top.card + Q.card
            = (K_top ∪ Q).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (T.closedAncestors ymax).card := Finset.card_le_card hsub
          _ ≤ D := hcard_anc ymax
      rw [hQ_card, hL_succ] at hle
      have hWn : W * (n + 1) = W * k + W * (n + 1 - k) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
      omega
    have hSW_le : S.card * W ≤ K_top.card := by
      have hsub : (S ×ˢ (Finset.univ : Finset (Fin W))).image
          (fun p => Sum.inl (p.1.castSucc, p.2)) ⊆ K_top := by
        intro x hx
        obtain ⟨⟨u, r⟩, hur, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hur).1).2 r
      have hinj : Function.Injective (fun p : Fin n × Fin W =>
          (Sum.inl (p.1.castSucc, p.2) : GadgetVert n m W L)) := by
        intro p₁ p₂ h
        injection h with h'
        rcases Prod.mk.inj h' with ⟨h1, h2⟩
        exact Prod.ext (Fin.castSucc_injective _ h1) h2
      calc S.card * W
          = (S ×ˢ (Finset.univ : Finset (Fin W))).card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = ((S ×ˢ (Finset.univ : Finset (Fin W))).image
              (fun p => Sum.inl (p.1.castSucc, p.2))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ K_top.card := Finset.card_le_card hsub
    have hS_le_k : S.card ≤ k := by
      have hmtW : m - t < W := by omega
      have h1 : S.card * W < (k + 1) * W := by nlinarith
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right h1)
    let P_S := (S ×ˢ S).filter fun p => p.1 < p.2
    have hBout_img_sub : B_out.image ep ⊆ P_S := by
      intro p hp
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (hBout_in_S idx hidx), hep_lt idx⟩
    have hBout_le_PS : B_out.card ≤ P_S.card := by
      rw [← Finset.card_image_of_injective B_out hep_inj]
      exact Finset.card_le_card hBout_img_sub
    have h2PS : 2 * P_S.card = S.card * (S.card - 1) := card_orderedPairs_fin S
    have hS_eq_k : S.card = k := by
      by_contra hne
      have hlt : S.card ≤ k - 1 := by omega
      have hmul : S.card * (S.card - 1) ≤ (k - 1) * (k - 2) :=
        Nat.mul_le_mul hlt (by omega)
      have hstrict : (k - 1) * (k - 2) < k * (k - 1) := by
        have hpos1 : 0 < k - 1 := by omega
        have : k - 2 < k := by omega
        nlinarith
      omega
    have hPS_eq : (B_out.image ep).card = P_S.card := by
      rw [Finset.card_image_of_injective B_out hep_inj]
      rw [hS_eq_k] at h2PS
      omega
    have hImg_eq : B_out.image ep = P_S :=
      Finset.eq_of_subset_of_card_le hBout_img_sub hPS_eq.ge
    refine ⟨S, hS_eq_k, fun u hu v hv huv => ?_⟩
    have hmem : (u, v) ∈ B_out.image ep := by
      rw [hImg_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
    obtain ⟨idx, -, hidx⟩ := Finset.mem_image.mp hmem
    exact ⟨idx, hidx⟩
  · rintro ⟨S, hScard, hSclique⟩
    rw [treedepth_eq_weightedTreedepth, weightedTreedepth_le_iff, hasWeightedTreedepthLe_iff]
    let E_S : Finset (Fin m) := Finset.univ.filter fun idx => (ep idx).1 ∈ S ∧ (ep idx).2 ∈ S
    have hES_card : E_S.card = t := by
      let P_S := (S ×ˢ S).filter fun p => p.1 < p.2
      have himg : E_S.image ep = P_S := by
        ext p
        simp only [Finset.mem_image, E_S, P_S, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product]
        constructor
        · rintro ⟨idx, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨h1, h2⟩, hep_lt idx⟩
        · rintro ⟨⟨h1, h2⟩, hlt⟩
          obtain ⟨idx, hidx⟩ := hSclique p.1 h1 p.2 h2 hlt
          exact ⟨idx, ⟨hidx.symm ▸ h1, hidx.symm ▸ h2⟩, hidx⟩
      have h1 : E_S.card = P_S.card := by
        rw [← Finset.card_image_of_injective E_S hep_inj, himg]
      have h2 : 2 * P_S.card = S.card * (S.card - 1) := card_orderedPairs_fin S
      rw [hScard] at h2
      omega
    let E_out : Finset (Fin m) := Finset.univ \ E_S
    have hEout_card : E_out.card = m - t := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hES_card]
    let eOut : {idx : Fin m // idx ∈ E_out} ≃ Fin (m - t) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hEout_card])
    let S' : Finset (Fin (n + 1)) := S.map Fin.castSuccEmb
    have hS'_card : S'.card = k := by rw [Finset.card_map, hScard]
    let Rest : Finset (Fin (n + 1)) := Finset.univ \ S'
    have hRest_card : Rest.card = n + 1 - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS'_card]
    let eS : ({v : Fin (n + 1) // v ∈ S'} × Fin W) ≃ Fin (k * W) :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_prod, Fintype.card_coe, hS'_card, Fintype.card_fin])
    let eRest : ({v : Fin (n + 1) // v ∈ Rest} × Fin W) ≃ Fin ((n + 1 - k) * W) :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_prod, Fintype.card_coe, hRest_card, Fintype.card_fin])
    let tagOf : GadgetVert n m W L → TierTag n m W L k t := fun x =>
      match x with
      | .inl (v, r) =>
        if hv : v ∈ S' then .midS (eS (⟨v, hv⟩, r))
        else .botRest (eRest (⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩, r))
      | .inr (idx, none) =>
        if hidx : idx ∈ E_out then .topOut (eOut ⟨idx, hidx⟩)
        else .botIn idx none
      | .inr (idx, some j) =>
        if hidx : idx ∈ E_out then .payOut (eOut ⟨idx, hidx⟩) j
        else .botIn idx (some j)
    have htag_inj : Function.Injective tagOf := by
      intro x y hxy
      cases x with
      | inl a =>
        rcases a with ⟨v₁, r₁⟩
        cases y with
        | inl b =>
          rcases b with ⟨v₂, r₂⟩
          dsimp [tagOf] at hxy
          split_ifs at hxy with hv₁ hv₂ hv₂
          · rcases Prod.mk.inj (eS.injective (TierTag.midS.inj hxy)) with ⟨hv, hr⟩
            exact congrArg Sum.inl (Prod.ext (congrArg Subtype.val hv) hr)
          · rcases Prod.mk.inj (eRest.injective (TierTag.botRest.inj hxy)) with ⟨hv, hr⟩
            exact congrArg Sum.inl (Prod.ext (congrArg Subtype.val hv) hr)
        | inr b =>
          rcases b with ⟨idx, _ | j⟩ <;> dsimp [tagOf] at hxy <;> split_ifs at hxy
      | inr a =>
        rcases a with ⟨idx₁, o₁⟩
        cases y with
        | inl b =>
          rcases b with ⟨v, r⟩
          cases o₁ <;> dsimp [tagOf] at hxy <;> split_ifs at hxy
        | inr b =>
          rcases b with ⟨idx₂, o₂⟩
          cases o₁ with
          | none =>
            cases o₂ with
            | none =>
              dsimp [tagOf] at hxy
              split_ifs at hxy with h1 h2 h2
              · have h := eOut.injective (TierTag.topOut.inj hxy)
                exact congrArg Sum.inr (Prod.ext (congrArg Subtype.val h) rfl)
              · exact congrArg Sum.inr (Prod.ext (TierTag.botIn.inj hxy).1 rfl)
            | some j₂ =>
              dsimp [tagOf] at hxy; split_ifs at hxy; cases hxy
          | some j₁ =>
            cases o₂ with
            | none =>
              dsimp [tagOf] at hxy; split_ifs at hxy; cases hxy
            | some j₂ =>
              dsimp [tagOf] at hxy
              split_ifs at hxy with h1 h2 h2
              · rcases TierTag.payOut.inj hxy with ⟨hi, hj⟩
                have h := eOut.injective hi
                exact congrArg Sum.inr (Prod.ext (congrArg Subtype.val h) (congrArg some hj))
              · rcases TierTag.botIn.inj hxy with ⟨hi, hj⟩
                exact congrArg Sum.inr (Prod.ext hi hj)
    let emb : GadgetVert n m W L ↪ TierTag n m W L k t := ⟨tagOf, htag_inj⟩
    let T := (tierForestOrder n m W L k t).comap emb
    refine ⟨T, ?_, ?_⟩
    · rw [isTreedepthDecomposition_iff]
      intro x y hadj
      simp only [T, ForestOrder.comap_le, emb, Function.Embedding.coeFn_mk]
      change tierLe (tagOf x) (tagOf y) ∨ tierLe (tagOf y) (tagOf x)
      cases x with
      | inl a =>
        rcases a with ⟨v₁, r₁⟩
        cases y with
        | inl b =>
          rcases b with ⟨v₂, r₂⟩
          dsimp [tagOf]
          split_ifs with hv₁ hv₂ hv₂ <;> dsimp [tierLe]
          · exact le_total _ _
          · exact Or.inl trivial
          · exact Or.inr trivial
          · exact le_total _ _
        | inr b =>
          rcases b with ⟨idx, o⟩
          rcases (gadgetGraph_adj_inl_inr ep v₁ r₁ idx o).mp hadj with ⟨rfl, hv⟩
          dsimp [tagOf]
          split_ifs with hv₁ hidx hidx <;> dsimp [tierLe]
          · exact Or.inr trivial
          · exact Or.inl trivial
          · exact Or.inr trivial
          · have hidx_ES : idx ∈ E_S := by
              by_contra h
              exact hidx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            have hep := (Finset.mem_filter.mp hidx_ES).2
            have hv_S' : v₁ ∈ S' := by
              rcases hv with h1 | h2
              · exact Finset.mem_map.mpr ⟨(ep idx).1, hep.1, Fin.ext h1.symm⟩
              · exact Finset.mem_map.mpr ⟨(ep idx).2, hep.2, Fin.ext h2.symm⟩
            exact False.elim (hv₁ hv_S')
      | inr a =>
        rcases a with ⟨idx₁, o₁⟩
        cases y with
        | inl b =>
          rcases b with ⟨v₂, r₂⟩
          rcases (gadgetGraph_adj_inr_inl ep idx₁ o₁ v₂ r₂).mp hadj with ⟨rfl, hv⟩
          dsimp [tagOf]
          split_ifs with hidx hv₂ hv₂ <;> dsimp [tierLe]
          · exact Or.inl trivial
          · exact Or.inl trivial
          · exact Or.inr trivial
          · have hidx_ES : idx₁ ∈ E_S := by
              by_contra h
              exact hidx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
            have hep := (Finset.mem_filter.mp hidx_ES).2
            have hv_S' : v₂ ∈ S' := by
              rcases hv with h1 | h2
              · exact Finset.mem_map.mpr ⟨(ep idx₁).1, hep.1, Fin.ext h1.symm⟩
              · exact Finset.mem_map.mpr ⟨(ep idx₁).2, hep.2, Fin.ext h2.symm⟩
            exact False.elim (hv₂ hv_S')
        | inr b =>
          rcases b with ⟨idx₂, o₂⟩
          have hidx_eq : idx₁ = idx₂ :=
            ((gadgetGraph_adj_inr_inr ep idx₁ idx₂ o₁ o₂).mp hadj).1
          subst hidx_eq
          cases o₁ <;> cases o₂ <;> dsimp [tagOf] <;> split_ifs <;> dsimp [tierLe]
          · exact Or.inl le_rfl
          · exact Or.inl rfl
          · exact Or.inl le_rfl
          · exact Or.inl rfl
          · exact Or.inr le_rfl
          · exact Or.inr rfl
          · rcases Nat.le_total _ _ with h | h
            · exact Or.inl ⟨rfl, h⟩
            · exact Or.inr ⟨rfl, h⟩
          · rcases Nat.le_total _ _ with h | h
            · exact Or.inl ⟨rfl, h⟩
            · exact Or.inr ⟨rfl, h⟩
    · rw [weightedDepth_le_iff]
      intro y
      rw [pathWeight_eq_sum]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      let ancImg : Finset (TierTag n m W L k t) := (T.closedAncestors y).image tagOf
      have hcard_eq : (T.closedAncestors y).card = ancImg.card :=
        (Finset.card_image_of_injective _ htag_inj).symm
      rw [hcard_eq]
      have hmem_le : ∀ a ∈ ancImg, tierLe a (tagOf y) := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        have hx' := ForestOrder.mem_closedAncestors.mp hx
        have hx'' : (tierForestOrder n m W L k t).le (tagOf x) (tagOf y) := by
          simpa only [T, ForestOrder.comap_le, emb, Function.Embedding.coeFn_mk] using hx'
        exact hx''
      let F_top : Finset (TierTag n m W L k t) := Finset.univ.image TierTag.topOut
      let F_mid : Finset (TierTag n m W L k t) := Finset.univ.image TierTag.midS
      let F_rest : Finset (TierTag n m W L k t) := Finset.univ.image TierTag.botRest
      have hF_top : F_top.card = m - t := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => TierTag.topOut.inj h),
          Finset.card_univ, Fintype.card_fin]
      have hF_mid : F_mid.card = k * W := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => TierTag.midS.inj h),
          Finset.card_univ, Fintype.card_fin]
      have hF_rest : F_rest.card = (n + 1 - k) * W := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => TierTag.botRest.inj h),
          Finset.card_univ, Fintype.card_fin]
      have hWn : W * (n + 1) = k * W + (n + 1 - k) * W := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega), Nat.mul_comm]
      cases hty : tagOf y with
      | topOut i =>
        have hsub : ancImg ⊆ F_top := by
          intro a ha
          have hle := hmem_le a ha; rw [hty] at hle
          cases a with
          | topOut i' => exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩
          | payOut _ _ => exact False.elim hle
          | midS _ => exact False.elim hle
          | botRest _ => exact False.elim hle
          | botIn _ o' => cases o' <;> exact False.elim hle
        calc ancImg.card ≤ F_top.card := Finset.card_le_card hsub
          _ = m - t := hF_top
          _ ≤ D := by omega
      | payOut i j =>
        let F_pay : Finset (TierTag n m W L k t) :=
          Finset.univ.image fun j' : Fin L => TierTag.payOut i j'
        have hF_pay : F_pay.card = L := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (TierTag.payOut.inj h).2),
            Finset.card_univ, Fintype.card_fin]
        have hsub : ancImg ⊆ F_top ∪ F_pay := by
          intro a ha
          have hle := hmem_le a ha; rw [hty] at hle
          cases a with
          | topOut i' =>
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩)
          | payOut i' j' =>
            rw [hle.1]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩)
          | midS _ => exact False.elim hle
          | botRest _ => exact False.elim hle
          | botIn _ o' => cases o' <;> exact False.elim hle
        have hL_le : L ≤ W * (n + 1) := by
          have : W * (n + 1 - k) ≤ W * (n + 1) := Nat.mul_le_mul_left W (by omega)
          omega
        calc ancImg.card ≤ (F_top ∪ F_pay).card := Finset.card_le_card hsub
          _ ≤ F_top.card + F_pay.card := Finset.card_union_le _ _
          _ = (m - t) + L := by rw [hF_top, hF_pay]
          _ ≤ D := by omega
      | midS p =>
        have hsub : ancImg ⊆ F_top ∪ F_mid := by
          intro a ha
          have hle := hmem_le a ha; rw [hty] at hle
          cases a with
          | topOut i' =>
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩)
          | midS p' =>
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p', Finset.mem_univ _, rfl⟩)
          | payOut _ _ => exact False.elim hle
          | botRest _ => exact False.elim hle
          | botIn _ o' => cases o' <;> exact False.elim hle
        calc ancImg.card ≤ (F_top ∪ F_mid).card := Finset.card_le_card hsub
          _ ≤ F_top.card + F_mid.card := Finset.card_union_le _ _
          _ = (m - t) + k * W := by rw [hF_top, hF_mid]
          _ ≤ D := by omega
      | botRest q =>
        have hsub : ancImg ⊆ (F_top ∪ F_mid) ∪ F_rest := by
          intro a ha
          have hle := hmem_le a ha; rw [hty] at hle
          cases a with
          | topOut i' =>
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩))
          | midS p' =>
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨p', Finset.mem_univ _, rfl⟩))
          | botRest q' =>
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q', Finset.mem_univ _, rfl⟩)
          | payOut _ _ => exact False.elim hle
          | botIn _ o' => cases o' <;> exact False.elim hle
        calc ancImg.card ≤ ((F_top ∪ F_mid) ∪ F_rest).card := Finset.card_le_card hsub
          _ ≤ (F_top ∪ F_mid).card + F_rest.card := Finset.card_union_le _ _
          _ ≤ (F_top.card + F_mid.card) + F_rest.card := by
            gcongr; exact Finset.card_union_le _ _
          _ = (m - t) + k * W + (n + 1 - k) * W := by rw [hF_top, hF_mid, hF_rest]
          _ = D := by omega
      | botIn idx o =>
        let F_in : Finset (TierTag n m W L k t) :=
          Finset.univ.image fun o' : Option (Fin L) => TierTag.botIn idx o'
        have hF_in : F_in.card = L + 1 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (TierTag.botIn.inj h).2),
            Finset.card_univ, Fintype.card_option, Fintype.card_fin]
        have hsub : ancImg ⊆ (F_top ∪ F_mid) ∪ F_in := by
          intro a ha
          have hle := hmem_le a ha; rw [hty] at hle
          cases a with
          | topOut i' =>
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩))
          | midS p' =>
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨p', Finset.mem_univ _, rfl⟩))
          | botIn idx' o' =>
            have heq : idx' = idx := by
              cases o' with
              | none => exact hle
              | some j' =>
                cases o with
                | none => exact False.elim hle
                | some j => exact hle.1
            rw [heq]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨o', Finset.mem_univ _, rfl⟩)
          | payOut _ _ => exact False.elim hle
          | botRest _ => exact False.elim hle
        calc ancImg.card ≤ ((F_top ∪ F_mid) ∪ F_in).card := Finset.card_le_card hsub
          _ ≤ (F_top ∪ F_mid).card + F_in.card := Finset.card_union_le _ _
          _ ≤ (F_top.card + F_mid.card) + F_in.card := by
            gcongr; exact Finset.card_union_le _ _
          _ = (m - t) + k * W + (L + 1) := by rw [hF_top, hF_mid, hF_in]
          _ = D := by rw [hL_succ, Nat.mul_comm W (n + 1 - k)]; omega

end Papers.arxiv_2510_18584
