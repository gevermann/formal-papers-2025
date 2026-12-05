module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19681.Bipartite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-Constrained Bipartite Cherry Counting

Formalization of Theorems 1.7 and 1.8 of `arXiv:2510.19681` on maximizing cherry ($S_2$) copies
and first Zagreb index in $r \times s$ bipartite graphs with a prescribed subset of minimum
degree at least $k$ (or $\ell$), together with right-constrained Ferrers reductions and reusable
bipartite quasi-star upper bounds, under standard Lean axioms.

## Main declarations

* **Reusable bipartite and quasi-star bounds**:
  `firstZagrebIndex_bipartite_le_add_mul_edges`,
  `firstZagrebIndex_bipartiteQuasiStar_eq_div_mod`,
  `firstZagrebIndex_bipartiteQuasiStar_le`,
  `firstZagrebIndex_bipartiteQuasiStar_le_add_mul`,
  `firstZagrebIndex_bipartiteExtremalB1_eq_bipartiteQuasiStar_of_eq`,
  `firstZagrebIndex_bipartiteExtremalB2_eq_bipartiteQuasiStar_of_eq`.
* **Theorem 1.7 (left-constrained bipartite cherry counting)**:
  `firstZagrebIndex_le_bipartiteConstrained_left`,
  `copyCount_cherryGraph_le_bipartiteConstrained_left`,
  `copyCount_cherryGraph_le_bipartite_left`.
* **Right-constrained bipartite family and Ferrers reduction**:
  `constrainedBipartiteRightFamily`, `mem_constrainedBipartiteRightFamily_iff`,
  `mem_constrainedBipartiteRightFamily_iff_degree`, `maxConstrainedBipartiteRightZagreb`,
  `extremalBipartiteRightFamily`, `exists_ferrers_of_extremalBipartiteRightFamily`,
  `exists_ferrersRight_of_constrainedBipartiteRight`.
* **Theorem 1.8 (right-constrained bipartite cherry counting)**:
  `firstZagrebIndex_le_bipartiteConstrained_right`,
  `copyCount_cherryGraph_le_bipartiteConstrained_right`,
  `copyCount_cherryGraph_le_bipartite_right`.

## Source correspondence

Corresponds to Sections 1.2, 2, and 3 (`Star_main_revision.tex`,
lines 313--347, 404--415, and 418--708): `\label{Thm:biparite-ell-k-Z_{1}(G)}`,
`\label{Thm:biparite-k-ell-Z_{1}(G)}`, and
`\label{THM-bi-degree-du1}` (`arXiv:2510.19681`).

## Formalization Notes

None in the constrained bipartite theorems formalized in this module.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

/-! ### 1. Reusable Bipartite and Quasi-Star Upper Bounds -/

private lemma card_fin_lt {n a : ℕ} (ha : a ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ u.1 < a) = a := by
  have heq : (Finset.univ.filter fun u : Fin n ↦ u.1 < a) = Finset.univ.map (Fin.castLEEmb ha) :=
    by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun h ↦ ⟨⟨u.1, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Any bipartite graph `G` on `Fin r ⊕ Fin s` satisfies `Z₁(G) ≤ (r + s) * |E(G)|`. -/
theorem firstZagrebIndex_bipartite_le_add_mul_edges {r s : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    G.firstZagrebIndex ≤ ((r : ℝ) + s) * (#G.edgeFinset : ℝ) := by
  rw [G.firstZagrebIndex_def, mul_comm]
  refine G.edgeDegreeSum_le_card_mul (fun _ _ ↦ add_comm _ _) fun u v huv ↦ ?_
  rcases u with i | j <;> rcases v with i' | j'
  · exact absurd huv (not_adj_inl_inl hbip i i')
  · have hi : G.degree (.inl i) ≤ s := degree_inl_le_right hbip i
    have hj : G.degree (.inr j') ≤ r := degree_inr_le_left hbip j'
    exact_mod_cast show G.degree (.inl i) + G.degree (.inr j') ≤ r + s by omega
  · have hj : G.degree (.inr j) ≤ r := degree_inr_le_left hbip j
    have hi : G.degree (.inl i') ≤ s := degree_inl_le_right hbip i'
    exact_mod_cast show G.degree (.inr j) + G.degree (.inl i') ≤ r + s by omega
  · exact absurd huv (not_adj_inr_inr hbip j j')

/-- Exact real polynomial identity for `Z₁(B(r, s, m))` in `p = m / r` and `q = m % r` when
`m ≤ r * s`: $Z_1(B(r, s, m)) = p r^2 + r p^2 + q^2 + q(2p + 1)$. -/
theorem firstZagrebIndex_bipartiteQuasiStar_eq_div_mod {r s m : ℕ} (hm : m ≤ r * s) :
    (bipartiteQuasiStar r s m).firstZagrebIndex =
      ((m / r : ℕ) : ℝ) * (r : ℝ) ^ 2 + (r : ℝ) * ((m / r : ℕ) : ℝ) ^ 2 +
        ((m % r : ℕ) : ℝ) ^ 2 + ((m % r : ℕ) : ℝ) * (2 * ((m / r : ℕ) : ℝ) + 1) := by
  rw [firstZagrebIndex_bipartiteQuasiStar hm]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : m = 0 := by simpa using hm
    simp
  · have hmod : m % r ≤ r := (Nat.mod_lt m hr).le
    push_cast [Nat.cast_sub hmod]
    ring

/-- Explicit upper bound on `Z₁(B(r, s, m))` eliminating `q = m % r` when `m ≤ r * s`:
$Z_1(B(r, s, m)) \le p r^2 + r p^2 + r^2 + r(2p + 1)$ for $p = \lfloor m / r \rfloor$. -/
theorem firstZagrebIndex_bipartiteQuasiStar_le {r s m : ℕ} (hm : m ≤ r * s) :
    (bipartiteQuasiStar r s m).firstZagrebIndex ≤
      ((m / r : ℕ) : ℝ) * (r : ℝ) ^ 2 + (r : ℝ) * ((m / r : ℕ) : ℝ) ^ 2 +
        (r : ℝ) ^ 2 + (r : ℝ) * (2 * ((m / r : ℕ) : ℝ) + 1) := by
  rw [firstZagrebIndex_bipartiteQuasiStar_eq_div_mod hm]
  have hmod : ((m % r : ℕ) : ℝ) ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · obtain rfl : m = 0 := by simpa using hm
      norm_num
    · exact Nat.cast_le.mpr (Nat.mod_lt m hr).le
  have hq0 : (0 : ℝ) ≤ (m % r : ℕ) := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ 2 * ((m / r : ℕ) : ℝ) + 1 := by positivity
  nlinarith

/-- Linear edge-count upper bound on `Z₁(B(r, s, m))` when `m ≤ r * s`:
$Z_1(B(r, s, m)) \le (r + s) m$. -/
theorem firstZagrebIndex_bipartiteQuasiStar_le_add_mul {r s m : ℕ} (hm : m ≤ r * s) :
    (bipartiteQuasiStar r s m).firstZagrebIndex ≤ ((r : ℝ) + s) * m := by
  simpa [card_edgeFinset_bipartiteQuasiStar hm] using
    firstZagrebIndex_bipartite_le_add_mul_edges (isBipartiteWith_bipartiteQuasiStar r s m)

/-- Boundary agreement at `m = r * k`: when `l ≤ r` and `k ≤ s`, `B₁(r, s, r * k, l, k)` and
`B(r, s, r * k)` have equal first Zagreb index (including `k = 0`). -/
theorem firstZagrebIndex_bipartiteExtremalB1_eq_bipartiteQuasiStar_of_eq {r s m l k : ℕ}
    (hl : l ≤ r) (hk : k ≤ s) (hm : m = r * k) :
    (bipartiteExtremalB1 r s m l k).firstZagrebIndex =
      (bipartiteQuasiStar r s m).firstZagrebIndex := by
  have hkl_m : k * l ≤ m := by rw [hm, mul_comm r k]; exact Nat.mul_le_mul_left k hl
  have hm_rs : m ≤ r * s := hm.le.trans (Nat.mul_le_mul_left r hk)
  rw [firstZagrebIndex_bipartiteExtremalB1 hl hk hkl_m hm.le,
    firstZagrebIndex_bipartiteQuasiStar_eq_div_mod hm_rs]
  have hsub_eq : m - k * l = (r - l) * k := by zify [hl, hkl_m]; rw [hm]; push_cast; ring
  have hm_bot : m - k * l ≤ (r - l) * k := hsub_eq.le
  rw [firstZagrebIndex_bipartiteQuasiStar_eq_div_mod hm_bot]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : l = 0 := by omega
    obtain rfl : m = 0 := by simp [hm]
    simp
  · rcases eq_or_lt_of_le hl with hlr | hlt
    · subst hlr
      rw [hsub_eq, Nat.sub_self, zero_mul, hm, Nat.mul_div_right k hr, Nat.mul_mod_right _ k]
      simp; ring
    · have hrl : 0 < r - l := by omega
      have hdiv_bot : (m - k * l) / (r - l) = k := by
        rw [hsub_eq, Nat.mul_div_right k hrl]
      have hmod_bot : (m - k * l) % (r - l) = 0 := by
        rw [hsub_eq, Nat.mul_mod_right (r - l) k]
      rw [hdiv_bot, hmod_bot, hm, Nat.mul_div_right k hr, Nat.mul_mod_right r k]
      push_cast [Nat.cast_sub hl]
      ring

/-- Boundary agreement at `m = r * k`: when `l ≤ r` and `k ≤ s`, `B₂(r, s, r * k, l, k)` and
`B(r, s, r * k)` have equal first Zagreb index (including `k = 0`). -/
theorem firstZagrebIndex_bipartiteExtremalB2_eq_bipartiteQuasiStar_of_eq {r s m l k : ℕ}
    (hl : l ≤ r) (hk : k ≤ s) (hm : m = r * k) :
    (bipartiteExtremalB2 r s m l k).firstZagrebIndex =
      (bipartiteQuasiStar r s m).firstZagrebIndex := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain rfl : m = 0 := by simpa using hm
    rw [firstZagrebIndex_congr_eq (bipartiteExtremalB2_zero_right r s 0 l),
      SimpleGraph.firstZagrebIndex_bot,
      firstZagrebIndex_bipartiteQuasiStar_eq_div_mod (Nat.zero_le _)]
    simp
  · have hkl_m : k * l ≤ m := by rw [hm, mul_comm r k]; exact Nat.mul_le_mul_left k hl
    have hm_rs : m ≤ r * s := hm.le.trans (Nat.mul_le_mul_left r hk)
    have hsub_eq : m - k * l = k * (r - l) := by zify [hl, hkl_m]; rw [hm]; push_cast; ring
    rw [firstZagrebIndex_bipartiteExtremalB2 hl hk hkl_m hm.le,
      firstZagrebIndex_bipartiteQuasiStar_eq_div_mod hm_rs,
      firstZagrebIndex_bipartiteQuasiStar_eq_div_mod hsub_eq.le,
      hsub_eq, Nat.mul_div_right (r - l) hk_pos, Nat.mul_mod_right k (r - l)]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · obtain rfl : l = 0 := by omega
      obtain rfl : m = 0 := by simp [hm]
      simp
    · rw [hm, Nat.mul_div_right k hr, Nat.mul_mod_right r k]
      push_cast [Nat.cast_sub hl]
      ring

/-! ### 2. Top-Left Complete Bipartite Decomposition and Theorem 1.7 -/

private def finSplitEquiv {a b : ℕ} (h : a ≤ b) : Fin a ⊕ Fin (b - a) ≃ Fin b where
  toFun := Sum.elim (Fin.castLE h) (fun i ↦ ⟨a + i.1, by omega⟩)
  invFun i := if hi : i.1 < a then .inl ⟨i.1, hi⟩ else .inr ⟨i.1 - a, by omega⟩
  left_inv x := by
    rcases x with i | j
    · dsimp only; split_ifs with hi
      · rfl
      · exact absurd i.isLt hi
    · dsimp only [Sum.elim]
      split_ifs with hlt
      · exact absurd hlt (by omega)
      · congr 1; ext; dsimp; omega
  right_inv i := by
    dsimp only; split_ifs with hi
    · rfl
    · ext; dsimp; omega

private lemma sum_fin_split {a b : ℕ} (h : a ≤ b) {M : Type*} [AddCommMonoid M]
    (f : Fin b → M) :
    ∑ i : Fin b, f i =
      (∑ i₁ : Fin a, f (Fin.castLE h i₁)) +
        ∑ i₂ : Fin (b - a), f ⟨a + i₂.1, by omega⟩ := by
  rw [← (finSplitEquiv h).sum_comp f, Fintype.sum_sum_type]; rfl

private lemma degree_inl_eq_card_filter {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (a : α) :
    G.degree (.inl a) = #(Finset.univ.filter fun b : β ↦ G.Adj (.inl a) (.inr b)) := by
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (.inl a) =
      (Finset.univ.filter fun b : β ↦ G.Adj (.inl a) (.inr b)).map Function.Embedding.inr by
    ext v; cases v <;> simp [not_adj_inl_inl hbip a _], Finset.card_map]

private lemma degree_inr_eq_card_filter {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (b : β) :
    G.degree (.inr b) = #(Finset.univ.filter fun a : α ↦ G.Adj (.inl a) (.inr b)) := by
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (.inr b) =
      (Finset.univ.filter fun a : α ↦ G.Adj (.inl a) (.inr b)).map Function.Embedding.inl by
    ext v; cases v <;> simp [G.adj_comm, not_adj_inr_inr hbip b _], Finset.card_map]

private lemma mem_constrainedBipartiteFamily_bounds {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)}
    (hG : G ∈ constrainedBipartiteFamily r s l k m) (hkl : k ≤ l) :
    l ≤ r ∧ k ≤ s ∧ k * l ≤ m ∧ m ≤ r * s := by
  classical
  rcases mem_constrainedBipartiteFamily_iff_degree.mp hG with ⟨hbip, hm, I, hIcard, hIdeg⟩
  have hlr : l ≤ r := hIcard ▸ (Finset.card_le_univ I).trans_eq (Finset.card_fin r)
  have hm_ub : m ≤ r * s := hm ▸ card_edgeFinset_le_mul hbip
  have hm_lb : k * l ≤ m := by
    calc
      k * l = ∑ _ ∈ I, k := by rw [Finset.sum_const, hIcard, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ I, G.degree (.inl i) := Finset.sum_le_sum hIdeg
      _ ≤ ∑ i : Fin r, G.degree (.inl i) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = m := (sum_left_degrees_eq_edges hbip).trans hm
  have hks : k ≤ s := by
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · have hk0 : k = 0 := by omega
      exact hk0 ▸ Nat.zero_le s
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (hIcard.symm ▸ hl_pos)
      exact (hIdeg i hi).trans (degree_inl_le_right hbip i)
  exact ⟨hlr, hks, hm_lb, hm_ub⟩

private def finShiftEmb {a b : ℕ} (h : a ≤ b) : Fin (b - a) ↪ Fin b :=
  ⟨fun i ↦ ⟨a + i.1, by omega⟩, fun _ _ hij ↦ by
    have := congrArg Fin.val hij; dsimp at this; ext; omega⟩

private lemma val_finShiftEmb {a b : ℕ} (h : a ≤ b) (i : Fin (b - a)) :
    (finShiftEmb h i).1 = a + i.1 := rfl

private lemma zagreb_le_bipartiteExtremal_of_topLeftComplete {r s m l k : ℕ}
    (hl : l ≤ r) (hk : k ≤ s) (hkl_m : k * l ≤ m) (hm_rk : m ≤ r * k)
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hm : #G.edgeFinset = m)
    (htop : ∀ (i : Fin r) (j : Fin s), i.1 < l → (G.Adj (.inl i) (.inr j) ↔ j.1 < k))
    (hiso : ∀ (i : Fin r) (j : Fin s), k ≤ j.1 → ¬ G.Adj (.inl i) (.inr j)) :
    G.firstZagrebIndex ≤
      if k + l ≤ r then (bipartiteExtremalB1 r s m l k).firstZagrebIndex
      else (bipartiteExtremalB2 r s m l k).firstZagrebIndex := by
  let G₂ : SimpleGraph (Fin (r - l) ⊕ Fin k) :=
    G.comap (Sum.map (fun i' : Fin (r - l) ↦ ⟨l + i'.1, by omega⟩) (Fin.castLE hk))
  let _ := Classical.decRel G₂.Adj
  have hbip₂ : G₂.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_of_no_same_side
      (fun a₁ a₂ h ↦ not_adj_inl_inl hbip _ _ h)
      (fun b₁ b₂ h ↦ not_adj_inr_inr hbip _ _ h)
  have hdegL1 (i₁ : Fin l) : G.degree (.inl (Fin.castLE hl i₁)) = k := by
    rw [degree_inl_eq_card_filter hbip, show (Finset.univ.filter fun j : Fin s ↦
        G.Adj (.inl (Fin.castLE hl i₁)) (.inr j)) =
      Finset.univ.filter fun j : Fin s ↦ j.1 < k by
        ext j; simp [htop (Fin.castLE hl i₁) j i₁.isLt], card_fin_lt hk]
  have hdegL2 (i₂ : Fin (r - l)) :
      G.degree (.inl ⟨l + i₂.1, by omega⟩) = G₂.degree (.inl i₂) := by
    rw [degree_inl_eq_card_filter hbip, degree_inl_eq_card_filter hbip₂]
    have heq : (Finset.univ.filter fun j : Fin s ↦
          G.Adj (.inl ⟨l + i₂.1, by omega⟩) (.inr j)) =
        (Finset.univ.filter fun j' : Fin k ↦ G₂.Adj (.inl i₂) (.inr j')).map
          (Fin.castLEEmb hk) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE, G₂, SimpleGraph.comap_adj,
        Sum.map_inl, Sum.map_inr]
      refine ⟨fun hadj ↦ ⟨⟨j.1, by by_contra hge; exact hiso _ j (by omega) hadj⟩,
        hadj, rfl⟩, fun ⟨j', hadj, hjeq⟩ ↦ ?_⟩
      rwa [show Fin.castLE hk j' = j from Fin.ext hjeq] at hadj
    rw [heq, Finset.card_map]
  have hdegR1 (j₁ : Fin k) :
      G.degree (.inr (Fin.castLE hk j₁)) = l + G₂.degree (.inr j₁) := by
    rw [degree_inr_eq_card_filter hbip, degree_inr_eq_card_filter hbip₂]
    let S₁ : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.1 < l
    let S₂ : Finset (Fin r) :=
      (Finset.univ.filter fun i' : Fin (r - l) ↦ G₂.Adj (.inl i') (.inr j₁)).map
        (finShiftEmb hl)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have hlt := (Finset.mem_filter.mp hi1).2
      obtain ⟨i', _, hi_eq⟩ := Finset.mem_map.mp hi2
      have hval := congrArg Fin.val hi_eq
      rw [val_finShiftEmb] at hval
      omega
    have hunion : (Finset.univ.filter fun i : Fin r ↦
        G.Adj (.inl i) (.inr (Fin.castLE hk j₁))) = S₁ ∪ S₂ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂,
        Finset.mem_map, Fin.ext_iff, val_finShiftEmb, G₂, SimpleGraph.comap_adj,
        Sum.map_inl, Sum.map_inr]
      refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
      · by_cases hil : i.1 < l
        · exact Or.inl hil
        · refine Or.inr ⟨⟨i.1 - l, by omega⟩, ?_, by dsimp; omega⟩
          rwa [show (⟨l + (i.1 - l), by omega⟩ : Fin r) = i by ext; dsimp; omega]
      · rcases h with hil | ⟨i', hadj, hieq⟩
        · exact (htop i (Fin.castLE hk j₁) hil).mpr j₁.isLt
        · rwa [show (⟨l + i'.1, by omega⟩ : Fin r) = i from Fin.ext hieq] at hadj
    rw [hunion, Finset.card_union_of_disjoint hdisj, card_fin_lt hl, Finset.card_map]
  have hdegR2 (j₂ : Fin (s - k)) : G.degree (.inr ⟨k + j₂.1, by omega⟩) = 0 := by
    rw [degree_inr_eq_card_filter hbip, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun i hi ↦ hiso i ⟨k + j₂.1, by omega⟩ (by dsimp; omega) (Finset.mem_filter.mp hi).2
  have hedges₂ : #G₂.edgeFinset = m - k * l := by
    have hsum : #G.edgeFinset = k * l + #G₂.edgeFinset := by
      rw [← sum_left_degrees_eq_edges hbip, sum_fin_split hl]
      simp_rw [hdegL1, hdegL2, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm l k,
        sum_left_degrees_eq_edges hbip₂]
    omega
  have hzag_decomp : G.firstZagrebIndex =
      (l : ℝ) * k ^ 2 + 2 * (m : ℝ) * l - k * l ^ 2 + G₂.firstZagrebIndex := by
    rw [G.firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type,
      sum_fin_split hl, sum_fin_split hk]
    have hsqL1 : ∑ i₁ : Fin l, (G.degree (.inl (Fin.castLE hl i₁)) : ℝ) ^ 2 = (l : ℝ) * k ^ 2 :=
      by simp_rw [hdegL1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsqL2 : ∑ i₂ : Fin (r - l), (G.degree (.inl ⟨l + i₂.1, by omega⟩) : ℝ) ^ 2 =
        ∑ i₂ : Fin (r - l), (G₂.degree (.inl i₂) : ℝ) ^ 2 := by
      simp_rw [hdegL2]
    have hsqR1 : ∑ j₁ : Fin k, (G.degree (.inr (Fin.castLE hk j₁)) : ℝ) ^ 2 =
        (k : ℝ) * l ^ 2 + 2 * (l : ℝ) * (#G₂.edgeFinset : ℝ) +
          ∑ j₁ : Fin k, (G₂.degree (.inr j₁) : ℝ) ^ 2 := by
      have hterm (j₁ : Fin k) : (G.degree (.inr (Fin.castLE hk j₁)) : ℝ) ^ 2 =
          (l : ℝ) ^ 2 + 2 * (l : ℝ) * (G₂.degree (.inr j₁) : ℝ) +
            (G₂.degree (.inr j₁) : ℝ) ^ 2 := by
        rw [hdegR1, Nat.cast_add]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hsumR : ∑ j₁ : Fin k, (G₂.degree (.inr j₁) : ℝ) = (#G₂.edgeFinset : ℝ) :=
        mod_cast sum_right_degrees_eq_edges hbip₂
      rw [hsumR]
    have hsqR2 : ∑ j₂ : Fin (s - k), (G.degree (.inr ⟨k + j₂.1, by omega⟩) : ℝ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j₂ _ ↦ by rw [hdegR2]; simp
    rw [hsqL1, hsqL2, hsqR1, hsqR2, add_zero, G₂.firstZagrebIndex_eq_sum_degree_sq,
      Fintype.sum_sum_type, hedges₂, Nat.cast_sub hkl_m, Nat.cast_mul]
    ring
  split_ifs with hklr
  · have hG₂_le := firstZagrebIndex_le_bipartiteQuasiStar hbip₂ (by omega : k ≤ r - l) hedges₂
    rw [firstZagrebIndex_bipartiteExtremalB1 hl hk hkl_m hm_rk]
    linarith
  · let G₂' := G₂.comap (Equiv.sumComm (Fin k) (Fin (r - l)))
    let _ := Classical.decRel G₂'.Adj
    have hbip₂' : G₂'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
      isBipartiteWith_of_no_same_side
        (fun a₁ a₂ h ↦ not_adj_inr_inr hbip₂ a₁ a₂ h)
        (fun b₁ b₂ h ↦ not_adj_inl_inl hbip₂ b₁ b₂ h)
    have hedges₂' : #G₂'.edgeFinset = m - k * l :=
      (card_edgeFinset_comap_equiv G₂ _).trans hedges₂
    have hG₂_le :=
      (firstZagrebIndex_comap_equiv G₂ (Equiv.sumComm (Fin k) (Fin (r - l)))).symm.le.trans
        (firstZagrebIndex_le_bipartiteQuasiStar hbip₂' (by omega : r - l ≤ k) hedges₂')
    rw [firstZagrebIndex_bipartiteExtremalB2 hl hk hkl_m hm_rk]
    linarith

private lemma constrainedBipartite_step_of_graft {r s r' s' l k m : ℕ}
    (hr'_le_r : r' ≤ r) (hs'_le_s : 1 + s' ≤ s) (hr'_le_m : r' ≤ m) (hk2 : 2 ≤ k)
    (hk_le_dL : k ≤ 1 + s') (hl_le_r' : l ≤ r') (hk_le_s : k ≤ s) (hl_le_r : l ≤ r)
    (hkl_m : k * l ≤ m) (hm_rk : m ≤ r * k)
    {G₀ : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G₀.Adj]
    {K₁ : SimpleGraph (Fin r' ⊕ Fin s')} [DecidableRel K₁.Adj]
    (hbipK₁ : K₁.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hmK₁ : #K₁.edgeFinset = m - r')
    (htopK₁ : ∀ (i' : Fin r') (j' : Fin s'), i'.1 < l →
      (K₁.Adj (.inl i') (.inr j') ↔ j'.1 < k - 1))
    (hisoK₁ : ∀ (i' : Fin r') (j' : Fin s'), k - 1 ≤ j'.1 → ¬ K₁.Adj (.inl i') (.inr j'))
    (hstep : G₀.firstZagrebIndex ≤ (graftRightStar hr'_le_r hs'_le_s K₁).firstZagrebIndex) :
    G₀.firstZagrebIndex ≤
      if k + l ≤ r then (bipartiteExtremalB1 r s m l k).firstZagrebIndex
      else (bipartiteExtremalB2 r s m l k).firstZagrebIndex := by
  let G_star := graftRightStar hr'_le_r hs'_le_s K₁
  obtain ⟨hbip_s, _, _, hedges_s, _⟩ := graftRightStar_props hr'_le_r hs'_le_s hbipK₁
  have hm_star : #G_star.edgeFinset = m := by rw [hedges_s, hmK₁]; omega
  have htop_star (i : Fin r) (j : Fin s) (hil : i.1 < l) :
      G_star.Adj (.inl i) (.inr j) ↔ j.1 < k := by
    rw [graftRightStar_adj_inl_inr]
    have hi : i.1 < r' := hil.trans_le hl_le_r'
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hj ↦ ⟨hi, ?_⟩⟩
    · rcases h with hj0 | ⟨hj1, hadj⟩
      · omega
      · have := (htopK₁ ⟨i.1, hi⟩ ⟨j.1 - 1, by omega⟩ hil).mp hadj
        dsimp at this; omega
    · by_cases hj0 : j.1 = 0
      · exact Or.inl hj0
      · have hj_lt : 1 ≤ j.1 ∧ j.1 < 1 + s' := ⟨by omega, hj.trans_le hk_le_dL⟩
        refine Or.inr ⟨hj_lt, (htopK₁ ⟨i.1, hi⟩ ⟨j.1 - 1, by omega⟩ hil).mpr ?_⟩
        dsimp; omega
  have hiso_star (i : Fin r) (j : Fin s) (hj : k ≤ j.1) : ¬ G_star.Adj (.inl i) (.inr j) := by
    rw [graftRightStar_adj_inl_inr]
    rintro ⟨hi, hj0 | ⟨hj1, hadj⟩⟩
    · omega
    · exact hisoK₁ ⟨i.1, hi⟩ ⟨j.1 - 1, by omega⟩ (by dsimp; omega) hadj
  exact hstep.trans
    (zagreb_le_bipartiteExtremal_of_topLeftComplete hl_le_r hk_le_s hkl_m hm_rk
      hbip_s hm_star htop_star hiso_star)

/-- Theorem 1.7 (`arXiv:2510.19681`, Zagreb form): among bipartite graphs in
`constrainedBipartiteFamily r s l k m` with `s ≤ r` and `k ≤ l`, the first Zagreb index is
maximized by `B₁(r, s, m, l, k)` (`m ≤ r * k`, `k + l ≤ r`), `B₂(r, s, m, l, k)`
(`m ≤ r * k`, `k + l > r`), or `B(r, s, m)` (`m ≥ r * k`). -/
theorem firstZagrebIndex_le_bipartiteConstrained_left {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hG : G ∈ constrainedBipartiteFamily r s l k m) (hsr : s ≤ r) (hkl : k ≤ l) :
    G.firstZagrebIndex ≤
      if m ≤ r * k then
        if k + l ≤ r then (bipartiteExtremalB1 r s m l k).firstZagrebIndex
        else (bipartiteExtremalB2 r s m l k).firstZagrebIndex
      else (bipartiteQuasiStar r s m).firstZagrebIndex := by
  induction k using Nat.strong_induction_on generalizing r s l m G with
  | ind k ih =>
    obtain ⟨hlr, hks, hkl_m, hm_ub⟩ := mem_constrainedBipartiteFamily_bounds hG hkl
    rcases mem_constrainedBipartiteFamily_iff_degree.mp hG with ⟨hbip, hm, _, _, _⟩
    by_cases hm_rk : r * k ≤ m
    · have hqs := firstZagrebIndex_le_bipartiteQuasiStar hbip hsr hm
      split_ifs with hm_le hklr
      · have heq : m = r * k := le_antisymm hm_le hm_rk
        rwa [firstZagrebIndex_bipartiteExtremalB1_eq_bipartiteQuasiStar_of_eq hlr hks heq]
      · have heq : m = r * k := le_antisymm hm_le hm_rk
        rwa [firstZagrebIndex_bipartiteExtremalB2_eq_bipartiteQuasiStar_of_eq hlr hks heq]
      · exact hqs
    · push Not at hm_rk
      rw [ite_eq_left_iff.mpr (by intro h; exact absurd hm_rk.le h)]
      rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
      · simp at hm_rk
      · rw [mul_one] at hm_rk
        have h1l : 1 + l ≤ r := by
          have : 1 * l ≤ m := hkl_m
          omega
        rw [ite_eq_left_iff.mpr (by intro h; exact absurd h1l h)]
        have hqs := firstZagrebIndex_le_bipartiteQuasiStar hbip hsr hm
        have hmr_div : m / r = 0 := Nat.div_eq_of_lt hm_rk
        have hmr_mod : m % r = m := Nat.mod_eq_of_lt hm_rk
        have hm_sub_lt : m - 1 * l < r - l := by omega
        have hsub_le : m - 1 * l ≤ (r - l) * 1 := by omega
        have hsub_div : (m - 1 * l) / (r - l) = 0 := Nat.div_eq_of_lt hm_sub_lt
        have hsub_mod : (m - 1 * l) % (r - l) = m - 1 * l := Nat.mod_eq_of_lt hm_sub_lt
        rw [firstZagrebIndex_bipartiteQuasiStar_eq_div_mod hm_ub, hmr_div, hmr_mod] at hqs
        rw [firstZagrebIndex_bipartiteExtremalB1 hlr hks hkl_m (by omega : m ≤ r * 1),
          firstZagrebIndex_bipartiteQuasiStar_eq_div_mod hsub_le, hsub_div, hsub_mod]
        have hl_le_m : l ≤ m := by simpa using hkl_m
        have hqs' : G.firstZagrebIndex ≤ (m : ℝ) ^ 2 + m :=
          hqs.trans (le_of_eq (by push_cast; ring))
        simp only [one_mul]
        push_cast [Nat.cast_sub hl_le_m]
        exact hqs'.trans (le_of_eq (by ring))
      · have hr_pos : 0 < r := by
          by_contra hr0; simp [Nat.eq_zero_of_not_pos hr0] at hm_rk
        have hs_pos : 0 < s := by omega
        obtain ⟨G₀, _, hG₀_ext, hG₀_le_max, hantiL, hantiR, hprefix, hG₀_maxR_opt⟩ :=
          exists_max_right_extremal_sorted hsr hkl ⟨G, hG⟩
        have hG_le_G₀ : G.firstZagrebIndex ≤ G₀.firstZagrebIndex :=
          (firstZagrebIndex_le_maxConstrainedBipartiteZagreb hG).trans
            (mem_extremalBipartiteFamily_iff.mp hG₀_ext).2.symm.le
        rcases mem_constrainedBipartiteFamily_iff_degree.mp
          (mem_extremalBipartiteFamily_iff.mp hG₀_ext).1 with ⟨hbip₀, hm₀, _⟩
        have hfer₀ := ferrers_adj_iff hG₀_ext hantiL hantiR
        let r' : ℕ := G₀.degree (.inr ⟨0, hs_pos⟩)
        let dL : ℕ := G₀.degree (.inl ⟨0, hr_pos⟩)
        have hdL_le_r' : dL ≤ r' := by
          have h1 := maxDegreeLeft_eq_zero_idx hr_pos hantiL
          have h2 := maxDegreeRight_eq_zero_idx hs_pos hantiR
          linarith
        have hk_le_dL : k ≤ dL := hprefix ⟨0, hr_pos⟩ (by change 0 < l; omega)
        have hr'_le_r : r' ≤ r := degree_inr_le_left hbip₀ ⟨0, hs_pos⟩
        have hdL_le_s : dL ≤ s := degree_inl_le_right hbip₀ ⟨0, hr_pos⟩
        have hl_le_r' : l ≤ r' := by
          have hl_pos : 0 < l := by omega
          have hi_lt : l - 1 < r := by omega
          have hdeg_i : k ≤ G₀.degree (.inl ⟨l - 1, hi_lt⟩) :=
            hprefix ⟨l - 1, hi_lt⟩ (by change l - 1 < l; omega)
          have hadj : G₀.Adj (.inl ⟨l - 1, hi_lt⟩) (.inr ⟨0, hs_pos⟩) :=
            (hfer₀ ⟨l - 1, hi_lt⟩ ⟨0, hs_pos⟩).1.mpr (by change 0 < G₀.degree _; omega)
          have := (hfer₀ ⟨l - 1, hi_lt⟩ ⟨0, hs_pos⟩).2.mp hadj
          change l - 1 < r' at this; omega
        let s' : ℕ := dL - 1
        have hs'_lt_r' : s' < r' := by omega
        have hs'_le_s : 1 + s' ≤ s := by omega
        let G₁ := rightStarRemainder hr'_le_r hs'_le_s G₀
        let _ := Classical.decRel G₁.Adj
        obtain ⟨hbip₁, hr'_le_m, hm₁, hdegL₁, hstep⟩ := rightStarRemainder_props hr_pos hs_pos
          hr'_le_r hs'_le_s hbip₀ hantiL hantiR hfer₀ rfl (by omega : dL ≤ 1 + s')
        rw [hm₀] at hr'_le_m hm₁ hstep
        by_cases hgt : r' * (k - 1) < m - r'
        · exfalso
          have hr'_lt_r : r' < r := by
            have h1 : r' * k = r' + r' * (k - 1) := by
              zify [show 1 ≤ k by omega]; ring
            have h2 : r' * k < r * k := by omega
            exact Nat.lt_of_mul_lt_mul_right h2
          have hm₁_rs : m - r' ≤ r' * s' := hm₁ ▸ card_edgeFinset_le_mul hbip₁
          have hk_le_div : k ≤ (m - r' - 1) / r' + 1 := by
            have hle : (k - 1) * r' ≤ m - r' - 1 := by rw [mul_comm]; omega
            have := (Nat.le_div_iff_mul_le (by omega : 0 < r')).mpr hle
            omega
          obtain ⟨G_hat, _, hmem_hat, hstar_le_hat, hhat_le_max, hhat_maxR⟩ :=
            exists_higher_maxDegreeRight_of_lt (by omega : 0 < r') hr'_lt_r hs'_lt_r' hs'_le_s
              (by omega : 0 < m - r') hm₁_rs hl_le_r' hk_le_div
          rw [show r' + (m - r') = m by omega] at hmem_hat
          let _ := Classical.decRel
            (graftRightStar hr'_lt_r.le hs'_le_s (bipartiteQuasiStar r' s' (m - r'))).Adj
          have hG₀_le_star := hstep (bipartiteQuasiStar r' s' (m - r'))
            (isBipartiteWith_bipartiteQuasiStar r' s' (m - r'))
            (card_edgeFinset_bipartiteQuasiStar hm₁_rs)
            (firstZagrebIndex_le_bipartiteQuasiStar hbip₁ hs'_lt_r'.le hm₁)
          have hhat_ext := mem_extremalBipartiteFamily_of_ge hG₀_ext hmem_hat
            (hG₀_le_star.trans hstar_le_hat)
          have hmax_r' :
              maxDegreeRight G₀ (bipartiteLeftFinset r s) (bipartiteRightFinset r s) = r' :=
            maxDegreeRight_eq_zero_idx hs_pos hantiR
          have := hG₀_maxR_opt G_hat hhat_ext hhat_le_max
          omega
        · push Not at hgt
          have hG₁_mem : G₁ ∈ constrainedBipartiteFamily r' s' l (k - 1) (m - r') :=
            mem_constrainedBipartiteFamily_iff_degree.mpr ⟨hbip₁, hm₁,
              Finset.univ.filter fun i' : Fin r' ↦ i'.1 < l, card_fin_lt hl_le_r',
              fun i' hi' ↦ by
                have hilt : i'.1 < l := (Finset.mem_filter.mp hi').2
                have := hprefix ⟨i'.1, i'.isLt.trans_le hr'_le_r⟩ hilt
                have h1 : 1 + G₁.degree (.inl i') =
                    G₀.degree (.inl ⟨i'.1, i'.isLt.trans_le hr'_le_r⟩) := hdegL₁ i'
                omega⟩
          have hIH := ih (k - 1) (by omega) hG₁_mem hs'_lt_r'.le (by omega : k - 1 ≤ l)
          rw [ite_eq_left_iff.mpr (by intro h; exact absurd hgt h)] at hIH
          have hk1_s' : k - 1 ≤ s' := by omega
          have hk1_m : (k - 1) * l ≤ m - r' :=
            (mem_constrainedBipartiteFamily_bounds hG₁_mem (by omega)).2.2.1
          by_cases hcond : (k - 1) + l ≤ r'
          · rw [ite_eq_left_iff.mpr (by intro h; exact absurd hcond h)] at hIH
            let K₁ := bipartiteExtremalB1 r' s' (m - r') l (k - 1)
            have hst : G₀.firstZagrebIndex ≤
                (graftRightStar hr'_le_r hs'_le_s K₁).firstZagrebIndex :=
              hstep K₁ (isBipartiteWith_bipartiteExtremalB1 _ _ _ _ _)
                (card_edgeFinset_bipartiteExtremalB1 hl_le_r' hk1_s' hk1_m hgt) hIH
            refine hG_le_G₀.trans (constrainedBipartite_step_of_graft hr'_le_r hs'_le_s hr'_le_m
              hk2 (by omega) hl_le_r' hks hlr hkl_m hm_rk.le
              (isBipartiteWith_bipartiteExtremalB1 r' s' (m - r') l (k - 1))
              (card_edgeFinset_bipartiteExtremalB1 hl_le_r' hk1_s' hk1_m hgt)
              (fun i' j' hi' ↦ by simp [hi'])
              (fun i' j' hj' ↦ by simp; omega)
              hst)
          · rw [ite_eq_right_iff.mpr (by intro h; exact absurd h hcond)] at hIH
            let K₁ := bipartiteExtremalB2 r' s' (m - r') l (k - 1)
            have hk1_pos : 0 < k - 1 := by omega
            have hst : G₀.firstZagrebIndex ≤
                (graftRightStar hr'_le_r hs'_le_s K₁).firstZagrebIndex :=
              hstep K₁ (isBipartiteWith_bipartiteExtremalB2 _ _ _ _ _)
                (card_edgeFinset_bipartiteExtremalB2 hl_le_r' hk1_s' hk1_m hgt) hIH
            refine hG_le_G₀.trans (constrainedBipartite_step_of_graft hr'_le_r hs'_le_s hr'_le_m
              hk2 (by omega) hl_le_r' hks hlr hkl_m hm_rk.le
              (isBipartiteWith_bipartiteExtremalB2 r' s' (m - r') l (k - 1))
              (card_edgeFinset_bipartiteExtremalB2 hl_le_r' hk1_s' hk1_m hgt)
              (fun i' j' hi' ↦ by
                have hip : i'.1 < l + (m - r' - (k - 1) * l) / (k - 1) := Nat.lt_add_right _ hi'
                rw [bipartiteExtremalB2_adj_inl_inr]
                exact ⟨fun ⟨_, h⟩ ↦ by
                    rcases h with ⟨_, hj⟩ | ⟨heq, _⟩
                    exacts [hj, absurd heq hip.ne],
                  fun hj ↦ ⟨hk1_pos.ne', Or.inl ⟨hip, hj⟩⟩⟩)
              (fun i' j' hj' ↦ by
                rw [bipartiteExtremalB2_adj_inl_inr]
                have hmod := Nat.mod_lt (m - r' - (k - 1) * l) hk1_pos
                rintro ⟨_, ⟨_, hlt⟩ | ⟨_, hlt⟩⟩ <;> omega)
              hst)

/-- Theorem 1.7 (`arXiv:2510.19681`, `Fin r ⊕ Fin s` cherry-count form): among bipartite graphs
in `constrainedBipartiteFamily r s l k m` with `s ≤ r` and `k ≤ l`, the number of copies of
`cherryGraph` ($S_2$) is maximized by `B₁(r, s, m, l, k)`, `B₂(r, s, m, l, k)`, or
`B(r, s, m)`. -/
theorem copyCount_cherryGraph_le_bipartiteConstrained_left {r s l k m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)}
    (hG : G ∈ constrainedBipartiteFamily r s l k m) (hsr : s ≤ r) (hkl : k ≤ l) :
    G.copyCount cherryGraph ≤
      if m ≤ r * k then
        if k + l ≤ r then (bipartiteExtremalB1 r s m l k).copyCount cherryGraph
        else (bipartiteExtremalB2 r s m l k).copyCount cherryGraph
      else (bipartiteQuasiStar r s m).copyCount cherryGraph := by
  classical
  have hzag := firstZagrebIndex_le_bipartiteConstrained_left hG hsr hkl
  obtain ⟨hlr, hks, hkl_m, hm_ub⟩ := mem_constrainedBipartiteFamily_bounds hG hkl
  have hm : #G.edgeFinset = m := (mem_constrainedBipartiteFamily_iff_degree.mp hG).2.1
  split_ifs at hzag ⊢ with hm_rk hklr
  · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
      (hm.trans (card_edgeFinset_bipartiteExtremalB1 hlr hks hkl_m hm_rk).symm)]
    exact hzag
  · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
      (hm.trans (card_edgeFinset_bipartiteExtremalB2 hlr hks hkl_m hm_rk).symm)]
    exact hzag
  · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
      (hm.trans (card_edgeFinset_bipartiteQuasiStar hm_ub).symm)]
    exact hzag

private noncomputable def equivSumFinOfPartition {V : Type*} [Fintype V] [DecidableEq V]
    {U W : Finset V} {r s : ℕ} (hdisj : Disjoint U W) (huniv : U ∪ W = Finset.univ)
    (hU : #U = r) (hW : #W = s) : Fin r ⊕ Fin s ≃ V :=
  let _ : DecidablePred (· ∈ U) := Classical.decPred _
  let eU : U ≃ Fin r := U.equivFin.trans (finCongr hU)
  let eW : W ≃ Fin s := W.equivFin.trans (finCongr hW)
  { toFun := Sum.elim (fun i ↦ (eU.symm i).1) (fun j ↦ (eW.symm j).1)
    invFun := fun v ↦
      if hv : v ∈ U then .inl (eU ⟨v, hv⟩)
      else .inr (eW ⟨v, by
        have hv_univ : v ∈ U ∪ W := huniv ▸ Finset.mem_univ v
        exact (Finset.mem_union.mp hv_univ).resolve_left hv⟩)
    left_inv := fun x ↦ by
      rcases x with i | j
      · simp [(eU.symm i).2]
      · have hnot : (eW.symm j).1 ∉ U := Finset.disjoint_right.mp hdisj (eW.symm j).2
        simp [hnot]
    right_inv := fun v ↦ by
      by_cases hv : v ∈ U
      · simp [hv]
      · simp [hv] }

/-- Theorem 1.7 (`arXiv:2510.19681`, arbitrary finite vertex type): if `G` is an `r × s`
bipartite graph on `V` with parts `U, W` (`#U = r`, `#W = s`, `s ≤ r`) and `m` edges containing
a subset `I ⊆ U` with `#I = l` (`k ≤ l`, `l ≤ r`, `k ≤ s`) and
`(k : WithTop ℕ) ≤ minDegreeOn G I`, then `G.copyCount cherryGraph` is bounded by
`B₁(r, s, m, l, k)`, `B₂(r, s, m, l, k)`, or `B(r, s, m)`. -/
theorem copyCount_cherryGraph_le_bipartite_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W I : Finset V} {r s l k m : ℕ}
    (hdisj : Disjoint U W) (huniv : U ∪ W = Finset.univ)
    (hU : #U = r) (hW : #W = s)
    (hbip : G.IsBipartiteWith (U : Set V) (W : Set V))
    (hm : #G.edgeFinset = m) (hsr : s ≤ r) (hkl : k ≤ l) (hlr : l ≤ r) (hks : k ≤ s)
    (hIU : I ⊆ U) (hIcard : #I = l) (hIdeg : (k : WithTop ℕ) ≤ minDegreeOn G I) :
    G.copyCount cherryGraph ≤
      if m ≤ r * k then
        if k + l ≤ r then (bipartiteExtremalB1 r s m l k).copyCount cherryGraph
        else (bipartiteExtremalB2 r s m l k).copyCount cherryGraph
      else (bipartiteQuasiStar r s m).copyCount cherryGraph := by
  classical
  let e := equivSumFinOfPartition hdisj huniv hU hW
  let G' : SimpleGraph (Fin r ⊕ Fin s) := G.comap e
  let _ := Classical.decRel G'.Adj
  have he_inl (i : Fin r) : e (.inl i) ∈ U := by simp [e, equivSumFinOfPartition]
  have he_inr (j : Fin s) : e (.inr j) ∈ W := by simp [e, equivSumFinOfPartition]
  have hbip' : G'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_of_no_same_side
      (fun a₁ a₂ hadj ↦ by
        rcases hbip.mem_of_adj hadj with ⟨_, hW2⟩ | ⟨hW1, _⟩
        · exact Finset.disjoint_left.mp hdisj (he_inl a₂) hW2
        · exact Finset.disjoint_left.mp hdisj (he_inl a₁) hW1)
      (fun b₁ b₂ hadj ↦ by
        rcases hbip.mem_of_adj hadj with ⟨hU1, _⟩ | ⟨_, hU2⟩
        · exact Finset.disjoint_left.mp hdisj hU1 (he_inr b₁)
        · exact Finset.disjoint_left.mp hdisj hU2 (he_inr b₂))
  let I' : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ e (.inl i) ∈ I
  have hI'card : #I' = l := by
    rw [← hIcard]
    refine Finset.card_bij (fun i _ ↦ e (.inl i))
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ h ↦ Sum.inl.inj (e.injective h))
      (fun v hv ↦ by
        have hvU : v ∈ U := hIU hv
        have he_inv : e.symm v = .inl ((U.equivFin.trans (finCongr hU)) ⟨v, hvU⟩) := by
          simp [e, equivSumFinOfPartition, hvU]
        refine ⟨(U.equivFin.trans (finCongr hU)) ⟨v, hvU⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have : e (.inl ((U.equivFin.trans (finCongr hU)) ⟨v, hvU⟩)) = v := by
            rw [← he_inv, e.apply_symm_apply]
          rwa [this]
        · rw [← he_inv, e.apply_symm_apply])
  have hmem' : G' ∈ constrainedBipartiteFamily r s l k m :=
    mem_constrainedBipartiteFamily_iff_degree.mpr ⟨hbip',
      (card_edgeFinset_comap_equiv G e).trans hm, I', hI'card, fun i hi ↦ by
        rw [degree_comap_equiv]
        exact le_minDegreeOn_iff.mp hIdeg (e (.inl i)) (Finset.mem_filter.mp hi).2⟩
  have hzag := (firstZagrebIndex_comap_equiv G e).symm.le.trans
    (firstZagrebIndex_le_bipartiteConstrained_left hmem' hsr hkl)
  obtain ⟨_, _, hkl_m, hm_ub⟩ := mem_constrainedBipartiteFamily_bounds hmem' hkl
  split_ifs at hzag ⊢ with hm_rk hklr
  · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
      (hm.trans (card_edgeFinset_bipartiteExtremalB1 hlr hks hkl_m hm_rk).symm)]
    exact hzag
  · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
      (hm.trans (card_edgeFinset_bipartiteExtremalB2 hlr hks hkl_m hm_rk).symm)]
    exact hzag
  · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
      (hm.trans (card_edgeFinset_bipartiteQuasiStar hm_ub).symm)]
    exact hzag

/-! ### 3. Right-Part Constrained Family and Ferrers Reduction -/

/-- The right-constrained bipartite graph family $\mathcal{B}_R(r, s, \mathrm{cardR},
\mathrm{minDegR}, m)$ of bipartite graphs on `Fin r ⊕ Fin s` with `m` edges containing a subset
`J ⊆ Fin s` of size `cardR` whose vertices have degree at least `minDegR`. -/
def constrainedBipartiteRightFamily (r s cardR minDegR m : ℕ) :
    Set (SimpleGraph (Fin r ⊕ Fin s)) :=
  {G | G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ G.edgeSet.ncard = m ∧
    ∃ J : Finset (Fin s), #J = cardR ∧
      (minDegR : WithTop ℕ) ≤ minDegreeOn G (J.map Function.Embedding.inr)}

/-- Definitional unfolding of `constrainedBipartiteRightFamily`. -/
theorem constrainedBipartiteRightFamily_def (r s cardR minDegR m : ℕ) :
    constrainedBipartiteRightFamily r s cardR minDegR m =
      {G | G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ G.edgeSet.ncard = m ∧
        ∃ J : Finset (Fin s), #J = cardR ∧
          (minDegR : WithTop ℕ) ≤ minDegreeOn G (J.map Function.Embedding.inr)} := by rfl

/-- Membership characterization for `constrainedBipartiteRightFamily`. -/
@[simp, grind =] theorem mem_constrainedBipartiteRightFamily_iff {r s cardR minDegR m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} :
    G ∈ constrainedBipartiteRightFamily r s cardR minDegR m ↔
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ G.edgeSet.ncard = m ∧
        ∃ J : Finset (Fin s), #J = cardR ∧
          (minDegR : WithTop ℕ) ≤ minDegreeOn G (J.map Function.Embedding.inr) := by rfl

/-- Characterization of `constrainedBipartiteRightFamily` via `#G.edgeFinset` and degrees. -/
theorem mem_constrainedBipartiteRightFamily_iff_degree {r s cardR minDegR m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj] :
    G ∈ constrainedBipartiteRightFamily r s cardR minDegR m ↔
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ #G.edgeFinset = m ∧
        ∃ J : Finset (Fin s), #J = cardR ∧ ∀ j ∈ J, minDegR ≤ G.degree (.inr j) := by
  rw [mem_constrainedBipartiteRightFamily_iff, SimpleGraph.edgeFinset,
    Set.ncard_eq_toFinset_card']
  simp only [le_minDegreeOn_iff, Finset.mem_map, Function.Embedding.inr_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Maximum first Zagreb index over `constrainedBipartiteRightFamily r s cardR minDegR m`
(`0` if empty). -/
noncomputable def maxConstrainedBipartiteRightZagreb (r s cardR minDegR m : ℕ) : ℝ :=
  sSup ((fun G ↦ @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj)) ''
    constrainedBipartiteRightFamily r s cardR minDegR m)

/-- Definitional unfolding of `maxConstrainedBipartiteRightZagreb`. -/
theorem maxConstrainedBipartiteRightZagreb_def (r s cardR minDegR m : ℕ) :
    maxConstrainedBipartiteRightZagreb r s cardR minDegR m =
      sSup ((fun G ↦ @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj)) ''
        constrainedBipartiteRightFamily r s cardR minDegR m) := by rfl

/-- Every graph in `constrainedBipartiteRightFamily` has first Zagreb index at most
`maxConstrainedBipartiteRightZagreb`. -/
theorem firstZagrebIndex_le_maxConstrainedBipartiteRightZagreb {r s cardR minDegR m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hG : G ∈ constrainedBipartiteRightFamily r s cardR minDegR m) :
    G.firstZagrebIndex ≤ maxConstrainedBipartiteRightZagreb r s cardR minDegR m := by
  rw [firstZagrebIndex_congr_decidable G _ (Classical.decRel G.Adj)]
  exact le_csSup ((Set.toFinite _).image _).bddAbove (Set.mem_image_of_mem _ hG)

/-- The extremal subfamily of `constrainedBipartiteRightFamily r s cardR minDegR m` attaining
`maxConstrainedBipartiteRightZagreb`. -/
def extremalBipartiteRightFamily (r s cardR minDegR m : ℕ) :
    Set (SimpleGraph (Fin r ⊕ Fin s)) :=
  {G ∈ constrainedBipartiteRightFamily r s cardR minDegR m |
    @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj) =
      maxConstrainedBipartiteRightZagreb r s cardR minDegR m}

/-- Definitional unfolding of `extremalBipartiteRightFamily`. -/
theorem extremalBipartiteRightFamily_def (r s cardR minDegR m : ℕ) :
    extremalBipartiteRightFamily r s cardR minDegR m =
      {G ∈ constrainedBipartiteRightFamily r s cardR minDegR m |
        @SimpleGraph.firstZagrebIndex _ _ G (Classical.decRel G.Adj) =
          maxConstrainedBipartiteRightZagreb r s cardR minDegR m} := by rfl

/-- Membership characterization for `extremalBipartiteRightFamily`. -/
@[simp, grind =] theorem mem_extremalBipartiteRightFamily_iff {r s cardR minDegR m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj] :
    G ∈ extremalBipartiteRightFamily r s cardR minDegR m ↔
      G ∈ constrainedBipartiteRightFamily r s cardR minDegR m ∧
        G.firstZagrebIndex = maxConstrainedBipartiteRightZagreb r s cardR minDegR m := by
  rw [extremalBipartiteRightFamily_def, Set.mem_ofPred_eq,
    firstZagrebIndex_congr_decidable G (Classical.decRel G.Adj) _]

/-- Whenever `constrainedBipartiteRightFamily` is nonempty, `extremalBipartiteRightFamily` is
nonempty. -/
theorem extremalBipartiteRightFamily_nonempty {r s cardR minDegR m : ℕ}
    (hne : (constrainedBipartiteRightFamily r s cardR minDegR m).Nonempty) :
    (extremalBipartiteRightFamily r s cardR minDegR m).Nonempty := by
  obtain ⟨G, hG, hEq⟩ := (Set.mem_image _ _ _).mp <|
    (hne.image (fun H : SimpleGraph (Fin r ⊕ Fin s) ↦
      @SimpleGraph.firstZagrebIndex _ _ H (Classical.decRel H.Adj))).csSup_mem
      ((Set.toFinite _).image _)
  exact ⟨G, hG, hEq⟩

/-- A graph in `constrainedBipartiteRightFamily` whose first Zagreb index is at least that of an
extremal graph is itself in `extremalBipartiteRightFamily`. -/
theorem mem_extremalBipartiteRightFamily_of_ge {r s cardR minDegR m : ℕ}
    {G H : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G ∈ extremalBipartiteRightFamily r s cardR minDegR m)
    (hH : H ∈ constrainedBipartiteRightFamily r s cardR minDegR m)
    (hle : G.firstZagrebIndex ≤ H.firstZagrebIndex) :
    H ∈ extremalBipartiteRightFamily r s cardR minDegR m := by
  rw [mem_extremalBipartiteRightFamily_iff] at hG ⊢
  exact ⟨hH, le_antisymm (firstZagrebIndex_le_maxConstrainedBipartiteRightZagreb hH)
    (hG.2 ▸ hle)⟩

private lemma comap_sumComm_mem_left_iff {r s cardR minDegR m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} :
    G.comap (Equiv.sumComm (Fin s) (Fin r)) ∈ constrainedBipartiteFamily s r cardR minDegR m ↔
      G ∈ constrainedBipartiteRightFamily r s cardR minDegR m := by
  classical
  rw [mem_constrainedBipartiteFamily_iff_degree, mem_constrainedBipartiteRightFamily_iff_degree]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun hbip ↦ isBipartiteWith_of_no_same_side
        (fun a₁ a₂ hadj ↦ not_adj_inr_inr hbip a₁ a₂ hadj)
        (fun b₁ b₂ hadj ↦ not_adj_inl_inl hbip b₁ b₂ hadj),
      fun hbip ↦ isBipartiteWith_of_no_same_side
        (fun b₁ b₂ hadj ↦ not_adj_inr_inr hbip b₁ b₂ hadj)
        (fun a₁ a₂ hadj ↦ not_adj_inl_inl hbip a₁ a₂ hadj)⟩
  · rw [card_edgeFinset_comap_equiv]
  · refine exists_congr fun J ↦ and_congr Iff.rfl ?_
    refine forall₂_congr fun j _ ↦ ?_
    rw [degree_comap_equiv G (Equiv.sumComm (Fin s) (Fin r)) (.inl j)]
    rfl

private lemma maxConstrainedBipartiteRightZagreb_eq {r s cardR minDegR m : ℕ} :
    maxConstrainedBipartiteRightZagreb r s cardR minDegR m =
      maxConstrainedBipartiteZagreb s r cardR minDegR m := by
  classical
  rw [maxConstrainedBipartiteRightZagreb_def, maxConstrainedBipartiteZagreb_def]
  congr 1
  ext x
  simp only [Set.mem_image]
  refine ⟨fun ⟨G, hG, hx⟩ ↦ ⟨G.comap (Equiv.sumComm (Fin s) (Fin r)),
    comap_sumComm_mem_left_iff.mpr hG, ?_⟩, fun ⟨H, hH, hx⟩ ↦ ?_⟩
  · rw [← hx]
    let _ := Classical.decRel G.Adj
    let _ := Classical.decRel (G.comap (Equiv.sumComm (Fin s) (Fin r))).Adj
    exact (firstZagrebIndex_comap_equiv G (Equiv.sumComm (Fin s) (Fin r))).trans
      (firstZagrebIndex_congr_decidable _ _ _)
  · refine ⟨H.comap (Equiv.sumComm (Fin r) (Fin s)), ?_, ?_⟩
    · rw [← comap_sumComm_mem_left_iff]
      convert hH using 1
      ext u v
      cases u <;> cases v <;> rfl
    · rw [← hx]
      let _ := Classical.decRel H.Adj
      let _ := Classical.decRel (H.comap (Equiv.sumComm (Fin r) (Fin s))).Adj
      exact (firstZagrebIndex_comap_equiv H (Equiv.sumComm (Fin r) (Fin s))).trans
        (firstZagrebIndex_congr_decidable _ _ _)

/-- Existence of a doubly degree-ordered Ferrers extremal graph in `extremalBipartiteRightFamily`
for arbitrary `r s cardR minDegR m : ℕ`. -/
theorem exists_ferrers_of_extremalBipartiteRightFamily {r s cardR minDegR m : ℕ}
    (hne : (extremalBipartiteRightFamily r s cardR minDegR m).Nonempty) :
    ∃ (H : SimpleGraph (Fin r ⊕ Fin s)) (_ : DecidableRel H.Adj),
      H ∈ extremalBipartiteRightFamily r s cardR minDegR m ∧
      Antitone (fun i : Fin r ↦ H.degree (.inl i)) ∧
      Antitone (fun j : Fin s ↦ H.degree (.inr j)) ∧
      (∀ j : Fin s, j.1 < cardR → minDegR ≤ H.degree (.inr j)) ∧
      (∀ (i : Fin r) (j : Fin s), H.Adj (.inl i) (.inr j) ↔ i.1 < H.degree (.inr j)) ∧
      (∀ (i : Fin r) (j : Fin s), H.Adj (.inl i) (.inr j) ↔ j.1 < H.degree (.inl i)) := by
  classical
  obtain ⟨G₀, hG₀⟩ := hne
  let _ := Classical.decRel G₀.Adj
  let G₀_flip : SimpleGraph (Fin s ⊕ Fin r) := G₀.comap (Equiv.sumComm (Fin s) (Fin r))
  let _ := Classical.decRel G₀_flip.Adj
  have hG₀_mem := (mem_extremalBipartiteRightFamily_iff.mp hG₀).1
  have hG₀_zag := (mem_extremalBipartiteRightFamily_iff.mp hG₀).2
  have hflip_mem : G₀_flip ∈ constrainedBipartiteFamily s r cardR minDegR m :=
    comap_sumComm_mem_left_iff.mpr hG₀_mem
  have hflip_ext : G₀_flip ∈ extremalBipartiteFamily s r cardR minDegR m :=
    mem_extremalBipartiteFamily_iff.mpr ⟨hflip_mem, by
      rw [firstZagrebIndex_comap_equiv, hG₀_zag, maxConstrainedBipartiteRightZagreb_eq]⟩
  obtain ⟨H_flip, _, hHflip_mem, hHflip_zag, _, _, hantiR_flip, hantiL_flip, hprefix⟩ :=
    exists_sorted_bipartite hflip_mem
  have hHflip_ext := mem_extremalBipartiteFamily_of_ge hflip_ext hHflip_mem hHflip_zag.symm.le
  have hfer_flip := ferrers_adj_iff hHflip_ext hantiR_flip hantiL_flip
  let H : SimpleGraph (Fin r ⊕ Fin s) := H_flip.comap (Equiv.sumComm (Fin r) (Fin s))
  let _ := Classical.decRel H.Adj
  have hH_mem : H ∈ constrainedBipartiteRightFamily r s cardR minDegR m := by
    rw [← comap_sumComm_mem_left_iff]
    convert hHflip_mem using 1
    ext u v; cases u <;> cases v <;> rfl
  have hH_ext : H ∈ extremalBipartiteRightFamily r s cardR minDegR m :=
    mem_extremalBipartiteRightFamily_iff.mpr ⟨hH_mem, by
      rw [firstZagrebIndex_comap_equiv, (mem_extremalBipartiteFamily_iff.mp hHflip_ext).2,
        maxConstrainedBipartiteRightZagreb_eq]⟩
  have hdegL (i : Fin r) : H.degree (.inl i) = H_flip.degree (.inr i) :=
    degree_comap_equiv H_flip (Equiv.sumComm (Fin r) (Fin s)) (.inl i)
  have hdegR (j : Fin s) : H.degree (.inr j) = H_flip.degree (.inl j) :=
    degree_comap_equiv H_flip (Equiv.sumComm (Fin r) (Fin s)) (.inr j)
  refine ⟨H, inferInstance, hH_ext,
    fun a b hab ↦ by dsimp only; rw [hdegL a, hdegL b]; exact hantiL_flip hab,
    fun a b hab ↦ by dsimp only; rw [hdegR a, hdegR b]; exact hantiR_flip hab,
    fun j hj ↦ by rw [hdegR j]; exact hprefix j hj,
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · change H_flip.Adj (.inr i) (.inl j) ↔ i.1 < H.degree (.inr j)
    rw [H_flip.adj_comm, hdegR j]
    exact (hfer_flip j i).1
  · change H_flip.Adj (.inr i) (.inl j) ↔ j.1 < H.degree (.inl i)
    rw [H_flip.adj_comm, hdegL i]
    exact (hfer_flip j i).2

/-- Given any `G ∈ constrainedBipartiteRightFamily r s cardR minDegR m`, there exists a doubly
degree-ordered Ferrers extremal graph `H ∈ extremalBipartiteRightFamily r s cardR minDegR m`
with `G.firstZagrebIndex ≤ H.firstZagrebIndex`. -/
theorem exists_ferrersRight_of_constrainedBipartiteRight {r s cardR minDegR m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hG : G ∈ constrainedBipartiteRightFamily r s cardR minDegR m) :
    ∃ (H : SimpleGraph (Fin r ⊕ Fin s)) (_ : DecidableRel H.Adj),
      H ∈ extremalBipartiteRightFamily r s cardR minDegR m ∧
      G.firstZagrebIndex ≤ H.firstZagrebIndex ∧
      Antitone (fun i : Fin r ↦ H.degree (.inl i)) ∧
      Antitone (fun j : Fin s ↦ H.degree (.inr j)) ∧
      (∀ j : Fin s, j.1 < cardR → minDegR ≤ H.degree (.inr j)) ∧
      (∀ (i : Fin r) (j : Fin s), H.Adj (.inl i) (.inr j) ↔ i.1 < H.degree (.inr j)) ∧
      (∀ (i : Fin r) (j : Fin s), H.Adj (.inl i) (.inr j) ↔ j.1 < H.degree (.inl i)) := by
  obtain ⟨H, instH, hH_ext, hantiL, hantiR, hprefix, hfer1, hfer2⟩ :=
    exists_ferrers_of_extremalBipartiteRightFamily (extremalBipartiteRightFamily_nonempty ⟨G, hG⟩)
  exact ⟨H, instH, hH_ext,
    (firstZagrebIndex_le_maxConstrainedBipartiteRightZagreb hG).trans
      (mem_extremalBipartiteRightFamily_iff.mp hH_ext).2.symm.le,
    hantiL, hantiR, hprefix, hfer1, hfer2⟩

/-! ### 4. Theorem 1.8: Right-Constrained Bipartite Cherry Bounds -/

private lemma mem_constrainedBipartiteRightFamily_bounds {r s k l m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)}
    (hG : G ∈ constrainedBipartiteRightFamily r s k l m) (hk_pos : 0 < k) :
    l ≤ r ∧ k ≤ s ∧ k * l ≤ m ∧ m ≤ r * s := by
  classical
  rcases mem_constrainedBipartiteRightFamily_iff_degree.mp hG with ⟨hbip, hm, J, hJcard, hJdeg⟩
  have hks : k ≤ s := hJcard ▸ (Finset.card_le_univ J).trans_eq (Finset.card_fin s)
  have hm_ub : m ≤ r * s := hm ▸ card_edgeFinset_le_mul hbip
  have hm_lb : k * l ≤ m := by
    calc
      k * l = ∑ _ ∈ J, l := by rw [Finset.sum_const, hJcard, smul_eq_mul]
      _ ≤ ∑ j ∈ J, G.degree (.inr j) := Finset.sum_le_sum hJdeg
      _ ≤ ∑ j : Fin s, G.degree (.inr j) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = m := (sum_right_degrees_eq_edges hbip).trans hm
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (hJcard.symm ▸ hk_pos)
  have hlr : l ≤ r := (hJdeg j hj).trans (degree_inr_le_left hbip j)
  exact ⟨hlr, hks, hm_lb, hm_ub⟩

/-- Theorem 1.8 (`arXiv:2510.19681`, Zagreb form): among bipartite graphs in
`constrainedBipartiteRightFamily r s k l m` with `s ≤ r` and `k ≤ l`, the first Zagreb index is
maximized by `B₁(r, s, m, l, k)` (`m ≤ r * k`, `k + l ≤ r`), `B₂(r, s, m, l, k)`
(`m ≤ r * k`, `k + l > r`), or `B(r, s, m)` (`m ≥ r * k`). -/
theorem firstZagrebIndex_le_bipartiteConstrained_right {r s k l m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel G.Adj]
    (hG : G ∈ constrainedBipartiteRightFamily r s k l m) (hsr : s ≤ r) (hkl : k ≤ l) :
    G.firstZagrebIndex ≤
      if m ≤ r * k then
        if k + l ≤ r then (bipartiteExtremalB1 r s m l k).firstZagrebIndex
        else (bipartiteExtremalB2 r s m l k).firstZagrebIndex
      else (bipartiteQuasiStar r s m).firstZagrebIndex := by
  rcases mem_constrainedBipartiteRightFamily_iff_degree.mp hG with ⟨hbip, hm, _⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · split_ifs with hm0 h0l
    · obtain rfl : m = 0 := by simpa using hm0
      have hG_bot : G = ⊥ := by
        rw [← SimpleGraph.edgeFinset_eq_empty, Finset.card_eq_zero.mp hm]
      have hB1_bot : bipartiteExtremalB1 r s 0 l 0 = ⊥ := by
        ext u v; cases u <;> cases v <;> simp
      rw [firstZagrebIndex_congr_eq hG_bot, firstZagrebIndex_congr_eq hB1_bot]
    · obtain rfl : m = 0 := by simpa using hm0
      have hG_bot : G = ⊥ := by
        rw [← SimpleGraph.edgeFinset_eq_empty, Finset.card_eq_zero.mp hm]
      rw [firstZagrebIndex_congr_eq hG_bot,
        firstZagrebIndex_congr_eq (bipartiteExtremalB2_zero_right r s 0 l)]
    · exact firstZagrebIndex_le_bipartiteQuasiStar hbip hsr hm
  · obtain ⟨hlr, hks, _, _⟩ := mem_constrainedBipartiteRightFamily_bounds hG hk_pos
    obtain ⟨H, _, hH_ext, hG_le_H, _, _, hprefixR, hfer1, _⟩ :=
      exists_ferrersRight_of_constrainedBipartiteRight hG
    rcases mem_constrainedBipartiteRightFamily_iff_degree.mp
      (mem_extremalBipartiteRightFamily_iff.mp hH_ext).1 with ⟨hbipH, hmH, _⟩
    let I : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.1 < l
    have hH_left : H ∈ constrainedBipartiteFamily r s l k m :=
      mem_constrainedBipartiteFamily_iff_degree.mpr ⟨hbipH, hmH, I, card_fin_lt hlr,
        fun i hi ↦ by
          have hil : i.1 < l := (Finset.mem_filter.mp hi).2
          rw [← H.card_neighborFinset_eq_degree]
          have hsub : (Finset.univ.filter fun j : Fin s ↦ j.1 < k).map Function.Embedding.inr ⊆
              H.neighborFinset (.inl i) := fun v hv ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
            have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
            simp only [Function.Embedding.inr_apply, SimpleGraph.mem_neighborFinset, hfer1 i j]
            exact hil.trans_le (hprefixR j hjk)
          calc
            k = #(Finset.univ.filter fun j : Fin s ↦ j.1 < k) := (card_fin_lt hks).symm
            _ = #((Finset.univ.filter fun j : Fin s ↦ j.1 < k).map Function.Embedding.inr) :=
              (Finset.card_map _).symm
            _ ≤ #(H.neighborFinset (.inl i)) := Finset.card_le_card hsub⟩
    exact hG_le_H.trans (firstZagrebIndex_le_bipartiteConstrained_left hH_left hsr hkl)

/-- Theorem 1.8 (`arXiv:2510.19681`, `Fin r ⊕ Fin s` cherry-count form): among bipartite graphs
in `constrainedBipartiteRightFamily r s k l m` with `s ≤ r` and `k ≤ l`, the number of copies of
`cherryGraph` ($S_2$) is maximized by `B₁(r, s, m, l, k)`, `B₂(r, s, m, l, k)`, or
`B(r, s, m)`. -/
theorem copyCount_cherryGraph_le_bipartiteConstrained_right {r s k l m : ℕ}
    {G : SimpleGraph (Fin r ⊕ Fin s)}
    (hG : G ∈ constrainedBipartiteRightFamily r s k l m) (hsr : s ≤ r) (hkl : k ≤ l) :
    G.copyCount cherryGraph ≤
      if m ≤ r * k then
        if k + l ≤ r then (bipartiteExtremalB1 r s m l k).copyCount cherryGraph
        else (bipartiteExtremalB2 r s m l k).copyCount cherryGraph
      else (bipartiteQuasiStar r s m).copyCount cherryGraph := by
  classical
  have hzag := firstZagrebIndex_le_bipartiteConstrained_right hG hsr hkl
  rcases mem_constrainedBipartiteRightFamily_iff_degree.mp hG with ⟨hbip, hm, _⟩
  have hm_ub : m ≤ r * s := hm ▸ card_edgeFinset_le_mul hbip
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · split_ifs at hzag ⊢ with hm0 h0l
    · obtain rfl : m = 0 := by simpa using hm0
      have hB1_bot : bipartiteExtremalB1 r s 0 l 0 = ⊥ := by
        ext u v; cases u <;> cases v <;> simp
      have hG_bot : G = ⊥ := by
        rw [← SimpleGraph.edgeFinset_eq_empty, Finset.card_eq_zero.mp hm]
      rw [hG_bot, hB1_bot]
    · obtain rfl : m = 0 := by simpa using hm0
      have hG_bot : G = ⊥ := by
        rw [← SimpleGraph.edgeFinset_eq_empty, Finset.card_eq_zero.mp hm]
      rw [hG_bot, bipartiteExtremalB2_zero_right]
    · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
        (hm.trans (card_edgeFinset_bipartiteQuasiStar hm_ub).symm)]
      exact hzag
  · obtain ⟨hlr, hks, hkl_m, _⟩ := mem_constrainedBipartiteRightFamily_bounds hG hk_pos
    split_ifs at hzag ⊢ with hm_rk hklr
    · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
        (hm.trans (card_edgeFinset_bipartiteExtremalB1 hlr hks hkl_m hm_rk).symm)]
      exact hzag
    · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
        (hm.trans (card_edgeFinset_bipartiteExtremalB2 hlr hks hkl_m hm_rk).symm)]
      exact hzag
    · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
        (hm.trans (card_edgeFinset_bipartiteQuasiStar hm_ub).symm)]
      exact hzag

/-- Theorem 1.8 (`arXiv:2510.19681`, arbitrary finite vertex type): if `G` is an `r × s`
bipartite graph on `V` with parts `U, W` (`#U = r`, `#W = s`, `s ≤ r`) and `m` edges containing
a subset `I ⊆ W` with `#I = k` (`k ≤ l`, `l ≤ r`, `k ≤ s`) and
`(l : WithTop ℕ) ≤ minDegreeOn G I`, then `G.copyCount cherryGraph` is bounded by
`B₁(r, s, m, l, k)`, `B₂(r, s, m, l, k)`, or `B(r, s, m)`. -/
theorem copyCount_cherryGraph_le_bipartite_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W I : Finset V} {r s l k m : ℕ}
    (hdisj : Disjoint U W) (huniv : U ∪ W = Finset.univ)
    (hU : #U = r) (hW : #W = s)
    (hbip : G.IsBipartiteWith (U : Set V) (W : Set V))
    (hm : #G.edgeFinset = m) (hsr : s ≤ r) (hkl : k ≤ l) (hlr : l ≤ r) (hks : k ≤ s)
    (hIW : I ⊆ W) (hIcard : #I = k) (hIdeg : (l : WithTop ℕ) ≤ minDegreeOn G I) :
    G.copyCount cherryGraph ≤
      if m ≤ r * k then
        if k + l ≤ r then (bipartiteExtremalB1 r s m l k).copyCount cherryGraph
        else (bipartiteExtremalB2 r s m l k).copyCount cherryGraph
      else (bipartiteQuasiStar r s m).copyCount cherryGraph := by
  classical
  let e := equivSumFinOfPartition hdisj huniv hU hW
  let G' : SimpleGraph (Fin r ⊕ Fin s) := G.comap e
  let _ := Classical.decRel G'.Adj
  have he_inl (i : Fin r) : e (.inl i) ∈ U := by simp [e, equivSumFinOfPartition]
  have he_inr (j : Fin s) : e (.inr j) ∈ W := by simp [e, equivSumFinOfPartition]
  have hbip' : G'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_of_no_same_side
      (fun a₁ a₂ hadj ↦ by
        rcases hbip.mem_of_adj hadj with ⟨_, hW2⟩ | ⟨hW1, _⟩
        · exact Finset.disjoint_left.mp hdisj (he_inl a₂) hW2
        · exact Finset.disjoint_left.mp hdisj (he_inl a₁) hW1)
      (fun b₁ b₂ hadj ↦ by
        rcases hbip.mem_of_adj hadj with ⟨hU1, _⟩ | ⟨_, hU2⟩
        · exact Finset.disjoint_left.mp hdisj hU1 (he_inr b₁)
        · exact Finset.disjoint_left.mp hdisj hU2 (he_inr b₂))
  let J' : Finset (Fin s) := Finset.univ.filter fun j : Fin s ↦ e (.inr j) ∈ I
  have hJ'card : #J' = k := by
    rw [← hIcard]
    refine Finset.card_bij (fun j _ ↦ e (.inr j))
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ Sum.inr.inj (e.injective h))
      (fun v hv ↦ by
        have hvW : v ∈ W := hIW hv
        have hvU : v ∉ U := Finset.disjoint_right.mp hdisj hvW
        have he_inv : e.symm v = .inr ((W.equivFin.trans (finCongr hW)) ⟨v, hvW⟩) := by
          simp [e, equivSumFinOfPartition, hvU]
        refine ⟨(W.equivFin.trans (finCongr hW)) ⟨v, hvW⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have : e (.inr ((W.equivFin.trans (finCongr hW)) ⟨v, hvW⟩)) = v := by
            rw [← he_inv, e.apply_symm_apply]
          rwa [this]
        · rw [← he_inv, e.apply_symm_apply])
  have hmem' : G' ∈ constrainedBipartiteRightFamily r s k l m :=
    mem_constrainedBipartiteRightFamily_iff_degree.mpr ⟨hbip',
      (card_edgeFinset_comap_equiv G e).trans hm, J', hJ'card, fun j hj ↦ by
        rw [degree_comap_equiv]
        exact le_minDegreeOn_iff.mp hIdeg (e (.inr j)) (Finset.mem_filter.mp hj).2⟩
  have hzag := (firstZagrebIndex_comap_equiv G e).symm.le.trans
    (firstZagrebIndex_le_bipartiteConstrained_right hmem' hsr hkl)
  have hm_ub : m ≤ r * s :=
    (card_edgeFinset_comap_equiv G e).trans hm ▸ card_edgeFinset_le_mul hbip'
  have hkl_m : k * l ≤ m := by
    calc
      k * l = ∑ _ ∈ I, l := by rw [Finset.sum_const, hIcard, smul_eq_mul]
      _ ≤ ∑ v ∈ I, G.degree v := Finset.sum_le_sum (le_minDegreeOn_iff.mp hIdeg)
      _ ≤ ∑ v ∈ W, G.degree v :=
        Finset.sum_le_sum_of_subset_of_nonneg hIW fun _ _ _ ↦ Nat.zero_le _
      _ = #G.edgeFinset := by
        simpa using G.isBipartiteWith_sum_degrees_eq_card_edges' hbip
      _ = m := hm
  split_ifs at hzag ⊢ with hm_rk hklr
  · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
      (hm.trans (card_edgeFinset_bipartiteExtremalB1 hlr hks hkl_m hm_rk).symm)]
    exact hzag
  · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
      (hm.trans (card_edgeFinset_bipartiteExtremalB2 hlr hks hkl_m hm_rk).symm)]
    exact hzag
  · rw [copyCount_cherryGraph_le_iff_firstZagrebIndex_le
      (hm.trans (card_edgeFinset_bipartiteQuasiStar hm_ub).symm)]
    exact hzag

end Papers.arxiv_2510_19681
