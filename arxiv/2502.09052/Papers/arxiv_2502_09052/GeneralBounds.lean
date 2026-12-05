module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09052.Defs
public import Papers.arxiv_2502_09052.Constructions
public import Papers.arxiv_2502_09052.ConnectedFeasibility

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum-Degree and Part-Size Bipartite Turán Lower Bounds

This module formalizes Proposition 3 and Proposition 4 of
Caro, Patkós, and Tuza (`arXiv:2502.09052`):

1. **Maximum-degree lower bounds**: circulant regular and Hamiltonian
   spanning subgraphs of `completeBipartiteGraph (Fin n) (Fin n)` yielding
   `ex_b(n, F) ≥ (Δ(F) - 1) * n` (`2 ≤ Δ(F)`), `ex_b(n, F) ≥ n` (`Δ(F) = 1`, `F ≠ K₂`),
   `ex_{b,c}(n, F) ≥ (Δ(F) - 1) * n` (`3 ≤ Δ(F)`), and `ex_{b,c}(n, F) ≥ 2n - 1` for
   non-excluded `F` via Proposition 1 (`exists_connected_spanning_free_iff`).
2. **Part-size lower bounds**: disjoint complete bipartite constructions
   `twoCompleteBipartiteGraph` ($K_{s-1, a-s+1} \cup K_{s-1, b-s+1}$) and
   `blockCompleteBipartiteGraph` ($x K_{L-1, L-1} \cup K_{y, y}$).

## Main declarations

- `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_ge_of_maxDegree`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_ge_of_maxDegree_eq_one`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_ge_of_maxDegree`,
  `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_ge_two_mul_sub_one`:
  Proposition 3.
- `Papers.arxiv_2502_09052.bipartiteExtremalNumber_ge_of_smallerPart`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_ge_of_smallerPart`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_ge_of_largerPart`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_ge_of_card`:
  Proposition 4.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.1 &
Section 2:
- Proposition 3: `bipartiteExtremalNumberSymm_ge_of_maxDegree`,
  `bipartiteExtremalNumberSymm_ge_of_maxDegree_eq_one`,
  `bipartiteConnectedExtremalNumberSymm_ge_of_maxDegree`,
  `bipartiteConnectedExtremalNumberSymm_ge_two_mul_sub_one`.
- Proposition 4: `bipartiteExtremalNumber_ge_of_smallerPart`,
  `bipartiteExtremalNumberSymm_ge_of_smallerPart`,
  `bipartiteExtremalNumberSymm_ge_of_largerPart`,
  `bipartiteExtremalNumberSymm_ge_of_card`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Maximum-Degree and Part-Size Lower Bounds (Propositions 3 and 4) -/

section DegreeAndPartBounds

variable {W : Type*} [Fintype W]

/-- **Proposition 3 (1)**: If `F` has maximum degree `Δ(F) ≥ 2` and
`Δ(F) - 1 ≤ n`, then `ex_b(n, F) ≥ (Δ(F) - 1) * n`. -/
theorem bipartiteExtremalNumberSymm_ge_of_maxDegree {F : SimpleGraph W} [DecidableRel F.Adj]
    {w₀ : W} (hw₀ : 2 ≤ F.degree w₀) {n : ℕ} (hn : F.degree w₀ - 1 ≤ n) :
    (F.degree w₀ - 1) * n ≤ bipartiteExtremalNumberSymm n F := by
  let k := F.degree w₀ - 1
  have hfree : F.Free (circulantBipartiteGraph n k) :=
    free_of_exists_degree_gt ⟨w₀, by omega⟩ fun v ↦
      le_of_eq (degree_circulantBipartiteGraph hn v)
  have hle := card_edgeFinset_le_bipartiteExtremalNumber
    (circulantBipartiteGraph_le n k) hfree
  rw [Fintype.card_fin, card_edgeFinset_circulantBipartiteGraph hn] at hle
  linarith

/-- **Proposition 3 (2)**: If `F` has maximum degree at most `1` and at least
two edges (`F ≠ K₂`), then `ex_b(n, F) ≥ n` for all `n`. -/
theorem bipartiteExtremalNumberSymm_ge_of_maxDegree_eq_one {F : SimpleGraph W} [DecidableRel F.Adj]
    (hF_deg : ∀ w : W, F.degree w ≤ 1) (hF_edges : 2 ≤ #F.edgeFinset) (n : ℕ) :
    n ≤ bipartiteExtremalNumberSymm n F := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Nat.zero_le _
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let S : SimpleGraph (Fin n ⊕ Fin n) :=
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inr _ => i.1 = 0
          | .inr _, .inl i => i.1 = 0
          | .inl _, .inl _ | .inr _, .inr _ => False
        symm := ⟨fun u v h ↦ by rcases u with u | u <;> rcases v with v | v <;> exact h⟩
        loopless := ⟨fun u h ↦ by rcases u with u | u <;> exact h⟩ }
    have hS_le : S ≤ completeBipartiteGraph (Fin n) (Fin n) := by
      intro u v hadj
      rcases u with u | u <;> rcases v with v | v <;> simp [S] at hadj ⊢
    have hS_free : F.Free S := by
      classical
      rintro ⟨f⟩
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hF_edges
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          rw [mem_edgeFinset] at he₁ he₂
          have hdisj : ({u₁, v₁} : Finset W) ∩ {u₂, v₂} = ∅ := by
            by_contra hne_disj
            obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne_disj
            rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_insert, Finset.mem_singleton] at hx
            have hdegx := hF_deg x
            rcases hx with ⟨hx1 | hx1, hx2 | hx2⟩
            · have he₁' : F.Adj x v₁ := hx1 ▸ he₁
              have he₂' : F.Adj x v₂ := hx2 ▸ he₂
              have hv12 : v₁ ≠ v₂ := fun h ↦ hne (by rw [← hx1, ← hx2, h])
              have hsub : ({v₁, v₂} : Finset W) ⊆ F.neighborFinset x := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> simp [he₁', he₂']
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_pair hv12, card_neighborFinset_eq_degree] at hcard
              omega
            · have he₁' : F.Adj x v₁ := hx1 ▸ he₁
              have he₂' : F.Adj u₂ x := hx2 ▸ he₂
              have hv1_u2 : v₁ ≠ u₂ := fun h ↦ hne (by rw [← hx1, ← hx2, h, Sym2.eq_swap])
              have hsub : ({v₁, u₂} : Finset W) ⊆ F.neighborFinset x := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> simp [he₁', he₂'.symm]
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_pair hv1_u2, card_neighborFinset_eq_degree] at hcard
              omega
            · have he₁' : F.Adj u₁ x := hx1 ▸ he₁
              have he₂' : F.Adj x v₂ := hx2 ▸ he₂
              have hu1_v2 : u₁ ≠ v₂ := fun h ↦ hne (by rw [← hx1, ← hx2, h, Sym2.eq_swap])
              have hsub : ({u₁, v₂} : Finset W) ⊆ F.neighborFinset x := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> simp [he₁'.symm, he₂']
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_pair hu1_v2, card_neighborFinset_eq_degree] at hcard
              omega
            · have he₁' : F.Adj x u₁ := (hx1 ▸ he₁).symm
              have he₂' : F.Adj x u₂ := (hx2 ▸ he₂).symm
              have hu12 : u₁ ≠ u₂ := fun h ↦ hne (by rw [← hx1, ← hx2, h])
              have hsub : ({u₁, u₂} : Finset W) ⊆ F.neighborFinset x := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> simp [he₁', he₂']
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_pair hu12, card_neighborFinset_eq_degree] at hcard
              omega
          have hadj1 := f.toHom.map_adj he₁
          have hadj2 := f.toHom.map_adj he₂
          have hp1 : f u₁ = .inl ⟨0, hn⟩ ∨ f v₁ = .inl ⟨0, hn⟩ := by
            change S.Adj (f u₁) (f v₁) at hadj1
            rcases hfu : f u₁ with iu | ju <;> rcases hfv : f v₁ with iv | jv
            · rw [hfu, hfv] at hadj1; exact False.elim hadj1
            · rw [hfu, hfv] at hadj1; left; congr 1; exact Fin.ext hadj1
            · rw [hfu, hfv] at hadj1; right; congr 1; exact Fin.ext hadj1
            · rw [hfu, hfv] at hadj1; exact False.elim hadj1
          have hp2 : f u₂ = .inl ⟨0, hn⟩ ∨ f v₂ = .inl ⟨0, hn⟩ := by
            change S.Adj (f u₂) (f v₂) at hadj2
            rcases hfu : f u₂ with iu | ju <;> rcases hfv : f v₂ with iv | jv
            · rw [hfu, hfv] at hadj2; exact False.elim hadj2
            · rw [hfu, hfv] at hadj2; left; congr 1; exact Fin.ext hadj2
            · rw [hfu, hfv] at hadj2; right; congr 1; exact Fin.ext hadj2
            · rw [hfu, hfv] at hadj2; exact False.elim hadj2
          rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
          · have hu : u₁ = u₂ := f.injective (h1.trans h2.symm)
            subst hu
            have : u₁ ∈ ({u₁, v₁} : Finset W) ∩ {u₁, v₂} := by simp
            rw [hdisj] at this; exact Finset.notMem_empty _ this
          · have hu : u₁ = v₂ := f.injective (h1.trans h2.symm)
            subst hu
            have : u₁ ∈ ({u₁, v₁} : Finset W) ∩ {u₂, u₁} := by simp
            rw [hdisj] at this; exact Finset.notMem_empty _ this
          · have hv : v₁ = u₂ := f.injective (h1.trans h2.symm)
            subst hv
            have : v₁ ∈ ({u₁, v₁} : Finset W) ∩ {v₁, v₂} := by simp
            rw [hdisj] at this; exact Finset.notMem_empty _ this
          · have hv : v₁ = v₂ := f.injective (h1.trans h2.symm)
            subst hv
            have : v₁ ∈ ({u₁, v₁} : Finset W) ∩ {u₂, v₁} := by simp
            rw [hdisj] at this; exact Finset.notMem_empty _ this
    classical
    have hcard : #S.edgeFinset = n := by
      rw [← sum_degree_inl_eq_card_edgeFinset hS_le]
      have hdeg0 : S.degree (.inl ⟨0, hn⟩) = n := by
        rw [← card_neighborFinset_eq_degree]
        have heq : S.neighborFinset (.inl ⟨0, hn⟩) =
            (univ : Finset (Fin n)).map Function.Embedding.inr := by
          ext x; rcases x with i | j <;> simp [S]
        rw [heq, Finset.card_map, Finset.card_fin]
      have hdeg_ne : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → S.degree (.inl i) = 0 := by
        intro i hi
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_neighborFinset] at hx
        rcases x with i' | j'
        · exact False.elim hx
        · exact hi (Fin.ext hx)
      rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi ↦ hdeg_ne i hi) (by simp), hdeg0]
    have hle := card_edgeFinset_le_bipartiteExtremalNumber hS_le hS_free
    rw [Fintype.card_fin, hcard] at hle
    exact hle

/-- **Proposition 3 (3)**: If `F` has maximum degree `Δ(F) ≥ 3` and
`Δ(F) - 1 ≤ n`, then `ex_{b,c}(n, F) ≥ (Δ(F) - 1) * n`. -/
theorem bipartiteConnectedExtremalNumberSymm_ge_of_maxDegree {F : SimpleGraph W}
    [DecidableRel F.Adj] {w₀ : W} (hw₀ : 3 ≤ F.degree w₀) {n : ℕ} (hn : F.degree w₀ - 1 ≤ n) :
    (F.degree w₀ - 1) * n ≤ bipartiteConnectedExtremalNumberSymm n F := by
  let k := F.degree w₀ - 1
  have hk2 : 2 ≤ k := by omega
  have hfree : F.Free (circulantBipartiteGraph n k) :=
    free_of_exists_degree_gt ⟨w₀, by omega⟩ fun v ↦
      le_of_eq (degree_circulantBipartiteGraph hn v)
  have hconn := connected_circulantBipartiteGraph hk2 hn
  have hle := card_edgeFinset_le_bipartiteConnectedExtremalNumber
    (circulantBipartiteGraph_le n k) hconn hfree
  rw [Fintype.card_fin, card_edgeFinset_circulantBipartiteGraph hn] at hle
  linarith

/-- **Proposition 3 (4)**: If `F` has no isolated vertices and
`F ∉ {K₂, 2K₂, P₃, P₃ ∪ K₂, P₄}` (`¬ IsExcludedConnectedBipartite F`), then
`ex_{b,c}(n, F) ≥ 2n - 1` for every `n ≥ 3`. -/
theorem bipartiteConnectedExtremalNumberSymm_ge_two_mul_sub_one {F : SimpleGraph W}
    [DecidableRel F.Adj] (h_iso : ∀ w : W, 0 < F.degree w)
    (hexcl : ¬ IsExcludedConnectedBipartite F) {n : ℕ} (hn : 3 ≤ n) :
    2 * n - 1 ≤ bipartiteConnectedExtremalNumberSymm n F := by
  classical
  obtain ⟨G, h_le, h_conn, h_free⟩ :=
    (exists_connected_spanning_free_iff F h_iso hn).mpr hexcl
  have hedge := h_conn.card_vert_le_card_edgeSet_add_one
  have hecard : Nat.card G.edgeSet = #G.edgeFinset := by
    simp only [G.edgeFinset_card, Nat.card_eq_fintype_card]
  rw [Nat.card_sum, Nat.card_fin, hecard] at hedge
  have hle := card_edgeFinset_le_bipartiteConnectedExtremalNumber h_le h_conn h_free
  rw [Fintype.card_fin] at hle
  exact Nat.le_trans (by omega) hle

/-- **Proposition 3 (particular consequence)**: If `F` has at least two edges and
`∀ w, F.degree w - 1 ≤ n`, then `ex_b(n, F) ≥ n`. -/
theorem bipartiteExtremalNumberSymm_ge_self_of_two_le_edges {F : SimpleGraph W}
    [DecidableRel F.Adj] (hF : 2 ≤ #F.edgeFinset) {n : ℕ}
    (hn : ∀ w : W, F.degree w - 1 ≤ n) :
    n ≤ bipartiteExtremalNumberSymm n F := by
  by_cases hdeg2 : ∃ w : W, 2 ≤ F.degree w
  · obtain ⟨w₀, hw₀⟩ := hdeg2
    calc n = 1 * n := (one_mul n).symm
      _ ≤ (F.degree w₀ - 1) * n := Nat.mul_le_mul_right n (by omega)
      _ ≤ bipartiteExtremalNumberSymm n F :=
        bipartiteExtremalNumberSymm_ge_of_maxDegree hw₀ (hn w₀)
  · push Not at hdeg2
    exact bipartiteExtremalNumberSymm_ge_of_maxDegree_eq_one (fun w ↦ by have := hdeg2 w; omega)
      hF n

/-- **Proposition 4 (1)**: If `F` is a connected bipartite graph with smaller
part size `s ≥ 1` (`F ≃g F'` for `F' ≤ completeBipartiteGraph (Fin s) (Fin L)` with `s ≤ L`),
then `ex_b(a, b, F) ≥ (s - 1) * (a - s + 1 + (b - s + 1))` for `s - 1 ≤ a` and `s - 1 ≤ b`. -/
theorem bipartiteExtremalNumber_ge_of_smallerPart {W' : Type*} {F : SimpleGraph W'}
    {s L : ℕ} {F' : SimpleGraph (Fin s ⊕ Fin L)}
    (he : Nonempty (F ≃g F')) (hconn : F'.Connected)
    (hF' : F' ≤ completeBipartiteGraph (Fin s) (Fin L)) (hs : 1 ≤ s) (hsL : s ≤ L)
    {a b : ℕ} (ha : s - 1 ≤ a) (hb : s - 1 ≤ b) :
    (s - 1) * (a - (s - 1) + (b - (s - 1))) ≤ bipartiteExtremalNumber a b F := by
  obtain ⟨e⟩ := he
  have hfree' : F'.Free (twoCompleteBipartiteGraph (s - 1) a b) :=
    free_twoCompleteBipartiteGraph_of_part_gt hconn hF' (by omega) (by omega)
  have hfree : F.Free (twoCompleteBipartiteGraph (s - 1) a b) :=
    (free_congr e (.refl (G := twoCompleteBipartiteGraph (s - 1) a b))).mpr hfree'
  have hle := card_edgeFinset_le_bipartiteExtremalNumber
    (twoCompleteBipartiteGraph_le (s - 1) a b) hfree
  rw [Fintype.card_fin, Fintype.card_fin,
    card_edgeFinset_twoCompleteBipartiteGraph ha hb] at hle
  exact hle

/-- **Proposition 4 (1), symmetric case**:
`ex_b(n, F) ≥ 2 * (s - 1) * (n - s + 1)` for `1 ≤ s` and `s - 1 ≤ n`. -/
theorem bipartiteExtremalNumberSymm_ge_of_smallerPart {W' : Type*} {F : SimpleGraph W'}
    {s L : ℕ} {F' : SimpleGraph (Fin s ⊕ Fin L)}
    (he : Nonempty (F ≃g F')) (hconn : F'.Connected)
    (hF' : F' ≤ completeBipartiteGraph (Fin s) (Fin L)) (hs : 1 ≤ s) (hsL : s ≤ L)
    {n : ℕ} (hn : s - 1 ≤ n) :
    2 * (s - 1) * (n - (s - 1)) ≤ bipartiteExtremalNumberSymm n F := by
  have h := bipartiteExtremalNumber_ge_of_smallerPart he hconn hF' hs hsL hn hn
  linarith

/-- **Proposition 4 (2), first bound**: If `F` is a connected bipartite graph
with larger part size `L ≥ 2`, then `ex_b(n, F) ≥ (n / (L - 1)) * (L - 1) ^ 2`. -/
theorem bipartiteExtremalNumberSymm_ge_of_largerPart {W' : Type*} {F : SimpleGraph W'}
    {s L : ℕ} {F' : SimpleGraph (Fin s ⊕ Fin L)}
    (he : Nonempty (F ≃g F')) (hconn : F'.Connected)
    (hF' : F' ≤ completeBipartiteGraph (Fin s) (Fin L)) (hL : 2 ≤ L) (n : ℕ) :
    (n / (L - 1)) * (L - 1) ^ 2 ≤ bipartiteExtremalNumberSymm n F := by
  obtain ⟨e⟩ := he
  have hfree' : F'.Free (blockCompleteBipartiteGraph n (L - 1)) :=
    free_blockCompleteBipartiteGraph_of_part_gt (by omega) hconn hF' (by omega)
  have hfree : F.Free (blockCompleteBipartiteGraph n (L - 1)) :=
    (free_congr e (.refl (G := blockCompleteBipartiteGraph n (L - 1)))).mpr hfree'
  have hle := card_edgeFinset_le_bipartiteExtremalNumber
    (blockCompleteBipartiteGraph_le n (L - 1)) hfree
  rw [Fintype.card_fin, card_edgeFinset_blockCompleteBipartiteGraph (by omega)] at hle
  exact Nat.le_trans (Nat.le_add_right _ _) hle

/-- Balanced block construction inside `completeBipartiteGraph (Fin n) (Fin n)` packing
`k` disjoint copies of `K_{p, q}` (`k ≤ 2 * n / (p + q)`). -/
def balancedBlocksGraph (n p q k : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inr j =>
      let m := p + q
      let x := k / 2
      (∃ c < x, c * m ≤ i.1 ∧ i.1 < c * m + p ∧ c * m ≤ j.1 ∧ j.1 < c * m + q) ∨
      (∃ c < x, c * m + p ≤ i.1 ∧ i.1 < (c + 1) * m ∧ c * m + q ≤ j.1 ∧ j.1 < (c + 1) * m) ∨
      (k % 2 = 1 ∧ x * m ≤ i.1 ∧ i.1 < x * m + p ∧ x * m ≤ j.1 ∧ j.1 < x * m + q)
    | .inr j, .inl i =>
      let m := p + q
      let x := k / 2
      (∃ c < x, c * m ≤ i.1 ∧ i.1 < c * m + p ∧ c * m ≤ j.1 ∧ j.1 < c * m + q) ∨
      (∃ c < x, c * m + p ≤ i.1 ∧ i.1 < (c + 1) * m ∧ c * m + q ≤ j.1 ∧ j.1 < (c + 1) * m) ∨
      (k % 2 = 1 ∧ x * m ≤ i.1 ∧ i.1 < x * m + p ∧ x * m ≤ j.1 ∧ j.1 < x * m + q)
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _, h | .inr _, .inr _, h => h
    | .inl _, .inr _, h | .inr _, .inl _, h => h
  loopless.irrefl | .inl _ | .inr _ => id

/-- **Proposition 4 (2), second bound**: If `F` is a connected graph on
`v = card W ≥ 2` vertices, then
`ex_b(n, F) ≥ (2 * n / (v - 1)) * ((v - 1) / 2) * ((v - 1 + 1) / 2)`. -/
theorem bipartiteExtremalNumberSymm_ge_of_card {F : SimpleGraph W}
    (hconn : F.Connected) (hv : 2 ≤ card W) (n : ℕ) :
    (2 * n / (card W - 1)) * ((card W - 1) / 2) * ((card W - 1 + 1) / 2) ≤
      bipartiteExtremalNumberSymm n F := by
  let m := card W - 1
  let p := m / 2
  let q := (m + 1) / 2
  let k := (2 * n) / m
  have hm : 1 ≤ m := by omega
  have hpq : p + q = m := by omega
  have hdiv : k * m + (2 * n) % m = 2 * n := by
    dsimp only [k]; rw [Nat.mul_comm]; exact Nat.div_add_mod (2 * n) m
  have hk2 : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  have hfit_p : (k / 2) * m + (if k % 2 = 1 then p else 0) ≤ n := by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hk0 : k = 2 * (k / 2) := by omega
      have hkm : k * m = 2 * ((k / 2) * m) :=
        calc k * m = (2 * (k / 2)) * m := congrArg (· * m) hk0
          _ = 2 * ((k / 2) * m) := by ring
      simp only [h0, zero_ne_one, ↓reduceIte, add_zero]; omega
    · have hk1 : k = 2 * (k / 2) + 1 := by omega
      have hkm : k * m = 2 * ((k / 2) * m) + m :=
        calc k * m = (2 * (k / 2) + 1) * m := congrArg (· * m) hk1
          _ = 2 * ((k / 2) * m) + m := by ring
      simp only [h1, ↓reduceIte]; omega
  have hfit_q : (k / 2) * m + (if k % 2 = 1 then q else 0) ≤ n := by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hk0 : k = 2 * (k / 2) := by omega
      have hkm : k * m = 2 * ((k / 2) * m) :=
        calc k * m = (2 * (k / 2)) * m := congrArg (· * m) hk0
          _ = 2 * ((k / 2) * m) := by ring
      simp only [h0, zero_ne_one, ↓reduceIte, add_zero]; omega
    · have hk1 : k = 2 * (k / 2) + 1 := by omega
      have hkm : k * m = 2 * ((k / 2) * m) + m :=
        calc k * m = (2 * (k / 2) + 1) * m := congrArg (· * m) hk1
          _ = 2 * ((k / 2) * m) + m := by ring
      simp only [h1, ↓reduceIte]; omega
  have block_eq : ∀ {c₁ c₂ x : ℕ}, c₁ * m ≤ x → x < (c₁ + 1) * m →
      c₂ * m ≤ x → x < (c₂ + 1) * m → c₁ = c₂ := by
    intro c₁ c₂ x h1a h1b h2a h2b
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (c₁ + 1) * m ≤ c₂ * m := Nat.mul_le_mul_right m (by omega)
      omega
    · have : (c₂ + 1) * m ≤ c₁ * m := Nat.mul_le_mul_right m (by omega)
      omega
  have div_mod_unique : ∀ x c r : ℕ, x = c * m + r → r < m → x / m = c ∧ x % m = r := by
    intro x c r hx hr
    subst hx
    rw [show c * m + r = r + m * c by ring]
    exact ⟨by rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, zero_add],
      by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
  let G := balancedBlocksGraph n p q k
  have hG_le : G ≤ completeBipartiteGraph (Fin n) (Fin n) := by
    intro u v hadj
    rcases u with u | u <;> rcases v with v | v <;> simp [G, balancedBlocksGraph] at hadj ⊢
  classical
  have hG_free : F.Free G := by
    rintro ⟨f⟩
    let tag : Fin n ⊕ Fin n → ℕ
      | .inl i => if i.1 / m < k / 2 then 2 * (i.1 / m) + (if i.1 % m < p then 0 else 1)
                  else 2 * (k / 2)
      | .inr j => if j.1 / m < k / 2 then 2 * (j.1 / m) + (if j.1 % m < q then 0 else 1)
                  else 2 * (k / 2)
    have h_inv : ∀ {u v : W} (w : F.Walk u v), tag (f u) = tag (f v) := by
      intro u v w
      induction w with
      | nil => rfl
      | @cons u z v hadj _ ih =>
        have hadjG : G.Adj (f u) (f z) := f.toHom.map_adj hadj
        have hstep : tag (f u) = tag (f z) := by
          rcases hfu : f u with iu | ju <;> rcases hfz : f z with iz | jz <;>
            (rw [hfu, hfz] at hadjG; simp only [G, balancedBlocksGraph] at hadjG)
          · rw [show p + q = m from hpq] at hadjG
            rcases hadjG with ⟨c, hc, h1, h2, h3, h4⟩ | ⟨c, hc, h1, h2, h3, h4⟩ |
              ⟨hodd, h1, h2, h3, h4⟩
            · have hcm : (c + 1) * m = c * m + m := by ring
              obtain ⟨di, mi⟩ := div_mod_unique iu.1 c (iu.1 - c * m) (by omega) (by omega)
              obtain ⟨dj, mj⟩ := div_mod_unique jz.1 c (jz.1 - c * m) (by omega) (by omega)
              have mip : iu.1 % m < p := by omega
              have mjq : jz.1 % m < q := by omega
              simp [tag, di, dj, hc, mip, mjq]
            · have hcm : (c + 1) * m = c * m + m := by ring
              obtain ⟨di, mi⟩ := div_mod_unique iu.1 c (iu.1 - c * m) (by omega) (by omega)
              obtain ⟨dj, mj⟩ := div_mod_unique jz.1 c (jz.1 - c * m) (by omega) (by omega)
              have mip : ¬ (iu.1 % m < p) := by omega
              have mjq : ¬ (jz.1 % m < q) := by omega
              simp [tag, di, dj, hc, mip, mjq]
            · have di : ¬ (iu.1 / m < k / 2) := by
                have := Nat.div_add_mod iu.1 m; have := Nat.mod_lt iu.1 hm
                have hcomm : m * (iu.1 / m) = (iu.1 / m) * m := Nat.mul_comm _ _
                by_contra hlt
                have : (iu.1 / m + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
                have : (iu.1 / m + 1) * m = (iu.1 / m) * m + m := by ring
                omega
              have dj : ¬ (jz.1 / m < k / 2) := by
                have := Nat.div_add_mod jz.1 m; have := Nat.mod_lt jz.1 hm
                have hcomm : m * (jz.1 / m) = (jz.1 / m) * m := Nat.mul_comm _ _
                by_contra hlt
                have : (jz.1 / m + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
                have : (jz.1 / m + 1) * m = (jz.1 / m) * m + m := by ring
                omega
              simp [tag, di, dj]
          · rw [show p + q = m from hpq] at hadjG
            rcases hadjG with ⟨c, hc, h1, h2, h3, h4⟩ | ⟨c, hc, h1, h2, h3, h4⟩ |
              ⟨hodd, h1, h2, h3, h4⟩
            · have hcm : (c + 1) * m = c * m + m := by ring
              obtain ⟨di, mi⟩ := div_mod_unique iz.1 c (iz.1 - c * m) (by omega) (by omega)
              obtain ⟨dj, mj⟩ := div_mod_unique ju.1 c (ju.1 - c * m) (by omega) (by omega)
              have mip : iz.1 % m < p := by omega
              have mjq : ju.1 % m < q := by omega
              simp [tag, di, dj, hc, mip, mjq]
            · have hcm : (c + 1) * m = c * m + m := by ring
              obtain ⟨di, mi⟩ := div_mod_unique iz.1 c (iz.1 - c * m) (by omega) (by omega)
              obtain ⟨dj, mj⟩ := div_mod_unique ju.1 c (ju.1 - c * m) (by omega) (by omega)
              have mip : ¬ (iz.1 % m < p) := by omega
              have mjq : ¬ (ju.1 % m < q) := by omega
              simp [tag, di, dj, hc, mip, mjq]
            · have di : ¬ (iz.1 / m < k / 2) := by
                have := Nat.div_add_mod iz.1 m; have := Nat.mod_lt iz.1 hm
                have hcomm : m * (iz.1 / m) = (iz.1 / m) * m := Nat.mul_comm _ _
                by_contra hlt
                have : (iz.1 / m + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
                have : (iz.1 / m + 1) * m = (iz.1 / m) * m + m := by ring
                omega
              have dj : ¬ (ju.1 / m < k / 2) := by
                have := Nat.div_add_mod ju.1 m; have := Nat.mod_lt ju.1 hm
                have hcomm : m * (ju.1 / m) = (ju.1 / m) * m := Nat.mul_comm _ _
                by_contra hlt
                have : (ju.1 / m + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
                have : (ju.1 / m + 1) * m = (ju.1 / m) * m + m := by ring
                omega
              simp [tag, di, dj]
        exact hstep.trans ih
    obtain ⟨w₀⟩ := hconn.nonempty
    have hsub : univ.image f.toHom ⊆
        (univ.filter fun x : Fin n ⊕ Fin n ↦
          tag x = tag (f w₀) ∧
          (∀ i : Fin n, x = .inl i → i.1 < (k / 2) * m + p) ∧
          (∀ j : Fin n, x = .inr j → j.1 < (k / 2) * m + q)) := by
      intro y hy
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      have hw_tag := h_inv (hconn.preconnected w w₀).some
      have hw_adj : ∃ w', F.Adj w w' := by
        have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨w', hne⟩ := exists_ne w
        obtain ⟨p⟩ := hconn.preconnected w w'
        cases p with
        | nil => exact absurd rfl hne
        | cons hadj _ => exact ⟨_, hadj⟩
      obtain ⟨w', hadj⟩ := hw_adj
      have hadjG : G.Adj (f w) (f w') := f.toHom.map_adj hadj
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨hw_tag, ?_, ?_⟩
      · intro i hi
        change f w = Sum.inl i at hi
        rcases hfw' : f w' with i' | j' <;>
          (rw [hi, hfw'] at hadjG; simp only [G, balancedBlocksGraph] at hadjG)
        rw [show p + q = m from hpq] at hadjG
        rcases hadjG with ⟨c, hc, _, h2, _, _⟩ | ⟨c, hc, _, h2, _, _⟩ | ⟨_, _, h2, _, _⟩
        · have hcm1 : (c + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
          have hcm2 : (c + 1) * m = c * m + m := by ring
          omega
        · have hcm1 : (c + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
          have hcm2 : (c + 1) * m = c * m + m := by ring
          omega
        · omega
      · intro j hj
        change f w = Sum.inr j at hj
        rcases hfw' : f w' with i' | j' <;>
          (rw [hj, hfw'] at hadjG; simp only [G, balancedBlocksGraph] at hadjG)
        rw [show p + q = m from hpq] at hadjG
        rcases hadjG with ⟨c, hc, _, _, _, h4⟩ | ⟨c, hc, _, _, _, h4⟩ | ⟨_, _, _, _, h4⟩
        · have hcm1 : (c + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
          have hcm2 : (c + 1) * m = c * m + m := by ring
          omega
        · have hcm1 : (c + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
          have hcm2 : (c + 1) * m = c * m + m := by ring
          omega
        · omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ f.injective, card_univ] at hcard
    have hfib : #(univ.filter fun x : Fin n ⊕ Fin n ↦
          tag x = tag (f w₀) ∧
          (∀ i : Fin n, x = .inl i → i.1 < (k / 2) * m + p) ∧
          (∀ j : Fin n, x = .inr j → j.1 < (k / 2) * m + q)) ≤ m := by
      let pos : Fin n ⊕ Fin n → ℕ
        | .inl i => if i.1 % m < p then i.1 % m else i.1 % m - p
        | .inr j => if j.1 % m < q then p + j.1 % m else q + (j.1 % m - q)
      have inl_tail : ∀ i : Fin n, ¬ i.1 / m < k / 2 → i.1 < (k / 2) * m + p →
          i.1 / m = k / 2 ∧ i.1 % m < p := by
        intro i h1 hb
        have hge : (k / 2) * m ≤ i.1 :=
          (Nat.mul_le_mul_right m (Nat.not_lt.mp h1)).trans (Nat.div_mul_le_self i.1 m)
        obtain ⟨hd, hmod⟩ := div_mod_unique i.1 (k / 2) (i.1 - (k / 2) * m) (by omega) (by omega)
        exact ⟨hd, by omega⟩
      have inr_tail : ∀ j : Fin n, ¬ j.1 / m < k / 2 → j.1 < (k / 2) * m + q →
          j.1 / m = k / 2 ∧ j.1 % m < q := by
        intro j h1 hb
        have hge : (k / 2) * m ≤ j.1 :=
          (Nat.mul_le_mul_right m (Nat.not_lt.mp h1)).trans (Nat.div_mul_le_self j.1 m)
        obtain ⟨hd, hmod⟩ := div_mod_unique j.1 (k / 2) (j.1 - (k / 2) * m) (by omega) (by omega)
        exact ⟨hd, by omega⟩
      calc _ ≤ #(Finset.range m) := by
            refine Finset.card_le_card_of_injOn pos (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hpos ↦ ?_)
            · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx
              rcases x with i | j <;> simp only [pos]
              · split_ifs <;> exact Finset.mem_range.mpr (by have := Nat.mod_lt i.1 hm; omega)
              · split_ifs <;> exact Finset.mem_range.mpr (by have := Nat.mod_lt j.1 hm; omega)
            · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx₁ hx₂
              have hteq : tag x₁ = tag x₂ := hx₁.1.trans hx₂.1.symm
              rcases x₁ with i₁ | j₁ <;> rcases x₂ with i₂ | j₂
              · simp only [tag, pos] at hteq hpos
                by_cases h1 : i₁.1 / m < k / 2 <;> by_cases h2 : i₂.1 / m < k / 2
                · simp only [h1, h2, ↓reduceIte] at hteq
                  have hd : i₁.1 / m = i₂.1 / m := by split_ifs at hteq <;> omega
                  have hm_eq : i₁.1 % m = i₂.1 % m := by split_ifs at hteq hpos <;> omega
                  have h12 : m * (i₁.1 / m) = m * (i₂.1 / m) := by rw [hd]
                  have := Nat.div_add_mod i₁.1 m; have := Nat.div_add_mod i₂.1 m
                  congr 1; ext; omega
                · simp only [h1, h2, ↓reduceIte] at hteq; split_ifs at hteq <;> omega
                · simp only [h1, h2, ↓reduceIte] at hteq; split_ifs at hteq <;> omega
                · obtain ⟨hd1, mr1⟩ := inl_tail i₁ h1 (hx₁.2.1 i₁ rfl)
                  obtain ⟨hd2, mr2⟩ := inl_tail i₂ h2 (hx₂.2.1 i₂ rfl)
                  simp only [mr1, mr2, ↓reduceIte] at hpos
                  have h12 : m * (i₁.1 / m) = m * (i₂.1 / m) := by rw [hd1, hd2]
                  have := Nat.div_add_mod i₁.1 m; have := Nat.div_add_mod i₂.1 m
                  congr 1; ext; omega
              · simp only [tag, pos] at hteq hpos
                have := Nat.mod_lt i₁.1 hm; have := Nat.mod_lt j₂.1 hm
                have hpq_raw : m / 2 + (m + 1) / 2 = m := by omega
                by_cases h1 : i₁.1 / m < k / 2 <;> by_cases h2 : j₂.1 / m < k / 2
                · simp only [h1, h2, ↓reduceIte] at hteq
                  split_ifs at hteq hpos <;> omega
                · simp only [h1, h2, ↓reduceIte] at hteq; split_ifs at hteq <;> omega
                · simp only [h1, h2, ↓reduceIte] at hteq; split_ifs at hteq <;> omega
                · obtain ⟨_, mr1⟩ := inl_tail i₁ h1 (hx₁.2.1 i₁ rfl)
                  obtain ⟨_, mr2⟩ := inr_tail j₂ h2 (hx₂.2.2 j₂ rfl)
                  simp only [mr1, mr2, ↓reduceIte] at hpos; omega
              · simp only [tag, pos] at hteq hpos
                have := Nat.mod_lt j₁.1 hm; have := Nat.mod_lt i₂.1 hm
                have hpq_raw : m / 2 + (m + 1) / 2 = m := by omega
                by_cases h1 : j₁.1 / m < k / 2 <;> by_cases h2 : i₂.1 / m < k / 2
                · simp only [h1, h2, ↓reduceIte] at hteq
                  split_ifs at hteq hpos <;> omega
                · simp only [h1, h2, ↓reduceIte] at hteq; split_ifs at hteq <;> omega
                · simp only [h1, h2, ↓reduceIte] at hteq; split_ifs at hteq <;> omega
                · obtain ⟨_, mr1⟩ := inr_tail j₁ h1 (hx₁.2.2 j₁ rfl)
                  obtain ⟨_, mr2⟩ := inl_tail i₂ h2 (hx₂.2.1 i₂ rfl)
                  simp only [mr1, mr2, ↓reduceIte] at hpos; omega
              · simp only [tag, pos] at hteq hpos
                by_cases h1 : j₁.1 / m < k / 2 <;> by_cases h2 : j₂.1 / m < k / 2
                · simp only [h1, h2, ↓reduceIte] at hteq
                  have hd : j₁.1 / m = j₂.1 / m := by split_ifs at hteq <;> omega
                  have hm_eq : j₁.1 % m = j₂.1 % m := by split_ifs at hteq hpos <;> omega
                  have h12 : m * (j₁.1 / m) = m * (j₂.1 / m) := by rw [hd]
                  have := Nat.div_add_mod j₁.1 m; have := Nat.div_add_mod j₂.1 m
                  congr 1; ext; omega
                · simp only [h1, h2, ↓reduceIte] at hteq; split_ifs at hteq <;> omega
                · simp only [h1, h2, ↓reduceIte] at hteq; split_ifs at hteq <;> omega
                · obtain ⟨hd1, mr1⟩ := inr_tail j₁ h1 (hx₁.2.2 j₁ rfl)
                  obtain ⟨hd2, mr2⟩ := inr_tail j₂ h2 (hx₂.2.2 j₂ rfl)
                  simp only [mr1, mr2, ↓reduceIte] at hpos
                  have h12 : m * (j₁.1 / m) = m * (j₂.1 / m) := by rw [hd1, hd2]
                  have := Nat.div_add_mod j₁.1 m; have := Nat.div_add_mod j₂.1 m
                  congr 1; ext; omega
        _ = m := Finset.card_range m
    omega
  have hcard : #G.edgeFinset = k * p * q := by
    rw [← sum_degree_inl_eq_card_edgeFinset hG_le]
    let B := (k / 2) * m + (if k % 2 = 1 then p else 0)
    have hdeg : ∀ i : Fin n, G.degree (.inl i) =
        if i.1 < B then
          if i.1 < (k / 2) * m ∧ ¬ i.1 % m < p then p else q
        else 0 := by
      intro i
      rw [← card_neighborFinset_eq_degree]
      by_cases hlt : i.1 < B
      · simp only [hlt, ↓reduceIte]
        by_cases hmain : i.1 < (k / 2) * m
        · let c := i.1 / m
          have hc : c < k / 2 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (k / 2) m])
          have hdm : c * m + i.1 % m = i.1 := by
            dsimp only [c]; rw [Nat.mul_comm]; exact Nat.div_add_mod i.1 m
          have hcm_c : (c + 1) * m = c * m + m := by ring
          by_cases hrem : i.1 % m < p
          · simp only [hmain, hrem, not_true_eq_false, and_false, ↓reduceIte]
            let g : Fin q → Fin n ⊕ Fin n := fun r ↦ .inr ⟨c * m + r.1, by
              have hcm1 : (c + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
              have hr_lt := r.isLt
              omega⟩
            let e : Fin q ↪ Fin n ⊕ Fin n :=
              ⟨g, fun _ _ h ↦ Fin.ext (by
                simp only [g, Sum.inr.injEq, Fin.mk.injEq] at h; omega)⟩
            have hf : G.neighborFinset (.inl i) = (univ : Finset (Fin q)).map e := by
              ext x
              rw [mem_neighborFinset, Finset.mem_map]
              rcases x with u | j
              · simp [G, balancedBlocksGraph, e, g]
              · simp only [mem_univ, true_and, G, balancedBlocksGraph]
                refine ⟨fun hadj ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
                · rw [show p + q = m from hpq] at hadj
                  rcases hadj with ⟨c', _, h1, _, h3, h4⟩ | ⟨c', _, h1, h2, _, _⟩ |
                    ⟨_, h1, _, _, _⟩
                  · have hcc : c' = c := by
                      have hcm_c : (c + 1) * m = c * m + m := by ring
                      have hcm_c' : (c' + 1) * m = c' * m + m := by ring
                      exact block_eq (c₁ := c') (c₂ := c) h1 (by omega) (by omega)
                        (by have := Nat.mod_lt i.1 hm; omega)
                    subst hcc
                    have hcm_c : (c + 1) * m = c * m + m := by ring
                    refine ⟨⟨j.1 - c * m, by omega⟩, ?_⟩
                    change g ⟨j.1 - c * m, _⟩ = .inr j
                    simp only [g, Sum.inr.injEq]; exact Fin.ext (by dsimp only; omega)
                  · have hcc : c' = c := by
                      have hcm_c : (c + 1) * m = c * m + m := by ring
                      have hcm_c' : (c' + 1) * m = c' * m + m := by ring
                      have := hdm
                      exact block_eq (c₁ := c') (c₂ := c) (x := i.1)
                        (by omega) (by omega) (by omega)
                        (by have := Nat.mod_lt i.1 hm; omega)
                    subst hcc; omega
                  · omega
                · change g r = .inr j at hr
                  simp only [g, Sum.inr.injEq, Fin.ext_iff] at hr
                  have hr_lt := r.isLt
                  have hcm_c : (c + 1) * m = c * m + m := by ring
                  left
                  rw [show p + q = m from hpq]
                  refine ⟨c, hc, by omega, by omega, by omega, by omega⟩
            rw [hf, Finset.card_map, Finset.card_fin]
          · simp only [hmain, hrem, not_false_eq_true, and_self, ↓reduceIte]
            let g : Fin p → Fin n ⊕ Fin n := fun r ↦ .inr ⟨c * m + q + r.1, by
              have hcm1 : (c + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
              have hr_lt := r.isLt
              omega⟩
            let e : Fin p ↪ Fin n ⊕ Fin n :=
              ⟨g, fun _ _ h ↦ Fin.ext (by
                simp only [g, Sum.inr.injEq, Fin.mk.injEq] at h; omega)⟩
            have hf : G.neighborFinset (.inl i) = (univ : Finset (Fin p)).map e := by
              ext x
              rw [mem_neighborFinset, Finset.mem_map]
              rcases x with u | j
              · simp [G, balancedBlocksGraph, e, g]
              · simp only [mem_univ, true_and, G, balancedBlocksGraph]
                refine ⟨fun hadj ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
                · rw [show p + q = m from hpq] at hadj
                  rcases hadj with ⟨c', _, h1, h2, _, _⟩ | ⟨c', _, h1, _, h3, h4⟩ |
                      ⟨_, h1, _, _, _⟩
                  · have hcc : c' = c := by
                      have hcm_c : (c + 1) * m = c * m + m := by ring
                      have hcm_c' : (c' + 1) * m = c' * m + m := by ring
                      have := hdm
                      exact block_eq (c₁ := c') (c₂ := c) (x := i.1) h1 (by omega) (by omega)
                        (by have := Nat.mod_lt i.1 hm; omega)
                    subst hcc; omega
                  · have hcc : c' = c := by
                      have hcm_c : (c + 1) * m = c * m + m := by ring
                      have hcm_c' : (c' + 1) * m = c' * m + m := by ring
                      have := hdm
                      exact block_eq (c₁ := c') (c₂ := c) (x := i.1)
                        (by omega) (by omega) (by omega)
                        (by have := Nat.mod_lt i.1 hm; omega)
                    subst hcc
                    have hcm_c : (c + 1) * m = c * m + m := by ring
                    refine ⟨⟨j.1 - (c * m + q), by omega⟩, ?_⟩
                    change g ⟨j.1 - (c * m + q), _⟩ = .inr j
                    simp only [g, Sum.inr.injEq]; exact Fin.ext (by dsimp only; omega)
                  · omega
                · change g r = .inr j at hr
                  simp only [g, Sum.inr.injEq, Fin.ext_iff] at hr
                  right; left
                  have hcm_c : (c + 1) * m = c * m + m := by ring
                  have hr_lt := r.isLt
                  have hrem' : p ≤ i.1 % m := Nat.not_lt.mp hrem
                  have hdm' : c * m + i.1 % m = i.1 := by
                    dsimp only [c]; rw [Nat.mul_comm]; exact Nat.div_add_mod i.1 m
                  have hjr1 : c * m + q ≤ j.1 := by
                    change c * m + q + r.1 = j.1 at hr
                    linarith
                  have hjr2 : j.1 < c * m + m := by
                    change c * m + q + r.1 = j.1 at hr
                    calc j.1 = c * m + (q + r.1) := by linarith
                      _ < c * m + (p + q) := by omega
                      _ = c * m + m := by rw [hpq]
                  rw [show p + q = m from hpq]
                  have hi_lt : i.1 < (c + 1) * m := by
                    have hmod := Nat.mod_lt i.1 hm
                    omega
                  refine ⟨c, hc, by omega, hi_lt, hjr1, hcm_c ▸ hjr2⟩
            rw [hf, Finset.card_map, Finset.card_fin]
        · simp only [hmain, false_and, ↓reduceIte]
          have hodd : k % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
            · dsimp only [B] at hlt
              simp only [h0, zero_ne_one, ↓reduceIte, add_zero] at hlt; omega
            · exact h1
          dsimp only [B] at hlt
          simp only [hodd, ↓reduceIte] at hlt
          let g : Fin q → Fin n ⊕ Fin n := fun r ↦ .inr ⟨(k / 2) * m + r.1, by
            have : (k / 2) * m + (if k % 2 = 1 then q else 0) ≤ n := hfit_q
            simp only [hodd, ↓reduceIte] at this
            have hr_lt := r.isLt
            omega⟩
          let e : Fin q ↪ Fin n ⊕ Fin n :=
            ⟨g, fun _ _ h ↦ Fin.ext (by
              simp only [g, Sum.inr.injEq, Fin.mk.injEq] at h; omega)⟩
          have hf : G.neighborFinset (.inl i) = (univ : Finset (Fin q)).map e := by
            ext x
            rw [mem_neighborFinset, Finset.mem_map]
            rcases x with u | j
            · simp [G, balancedBlocksGraph, e, g]
            · simp only [mem_univ, true_and, G, balancedBlocksGraph]
              refine ⟨fun hadj ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
              · rw [show p + q = m from hpq] at hadj
                rcases hadj with ⟨c, hc, _, h2, _, _⟩ | ⟨c, hc, _, h2, _, _⟩ |
                  ⟨_, h1, _, h3, h4⟩
                · have hcm1 : (c + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
                  have hcm2 : (c + 1) * m = c * m + m := by ring
                  omega
                · have hcm1 : (c + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
                  have hcm2 : (c + 1) * m = c * m + m := by ring
                  omega
                · refine ⟨⟨j.1 - (k / 2) * m, by omega⟩, ?_⟩
                  change g ⟨j.1 - (k / 2) * m, _⟩ = .inr j
                  simp only [g, Sum.inr.injEq]; exact Fin.ext (by dsimp only; omega)
              · change g r = .inr j at hr
                simp only [g, Sum.inr.injEq, Fin.ext_iff] at hr
                right; right
                have hr_lt := r.isLt
                rw [show p + q = m from hpq]
                refine ⟨hodd, by omega, hlt, by omega, by omega⟩
          rw [hf, Finset.card_map, Finset.card_fin]
      · simp only [hlt, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_neighborFinset] at hx
        rcases x with u | j <;> simp only [G, balancedBlocksGraph] at hx
        rw [show p + q = m from hpq] at hx
        rcases hx with ⟨c, hc, _, h2, _, _⟩ | ⟨c, hc, _, h2, _, _⟩ | ⟨hodd, _, h2, _, _⟩
        · have hcm1 : (c + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
          have hcm2 : (c + 1) * m = c * m + m := by ring
          omega
        · have hcm1 : (c + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
          have hcm2 : (c + 1) * m = c * m + m := by ring
          omega
        · dsimp only [B] at hlt
          simp only [hodd, ↓reduceIte] at hlt; omega
    simp_rw [hdeg]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul, Finset.filter_filter]
    let S1 := univ.filter fun i : Fin n ↦ i.1 < B ∧ (i.1 < (k / 2) * m ∧ ¬ i.1 % m < p)
    let S2 := univ.filter fun i : Fin n ↦ i.1 < B ∧ ¬ (i.1 < (k / 2) * m ∧ ¬ i.1 % m < p)
    have hS1 : #S1 = (k / 2) * q := by
      let g : Fin (k / 2) × Fin q → Fin n := fun pr ↦ ⟨pr.1.1 * m + p + pr.2.1, by
        have hcm1 : (pr.1.1 + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
        have hcm2 : (pr.1.1 + 1) * m = pr.1.1 * m + m := by ring
        have hB : (k / 2) * m ≤ B := Nat.le_add_right _ _
        have hr_lt := pr.2.isLt
        omega⟩
      have hginj : Function.Injective g := fun ⟨c1, r1⟩ ⟨c2, r2⟩ h ↦ by
        simp only [g, Fin.mk.injEq] at h
        have hr1_lt := r1.isLt
        have hr2_lt := r2.isLt
        have hc_eq : c1.1 = c2.1 := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt1 | hlt2
          · have : (c1.1 + 1) * m ≤ c2.1 * m := Nat.mul_le_mul_right m (by omega)
            have : (c1.1 + 1) * m = c1.1 * m + m := by ring
            omega
          · have : (c2.1 + 1) * m ≤ c1.1 * m := Nat.mul_le_mul_right m (by omega)
            have : (c2.1 + 1) * m = c2.1 * m + m := by ring
            omega
        have h' : c1.1 * m + p + r1.1 = c2.1 * m + p + r2.1 := h
        rw [hc_eq] at h'
        exact Prod.ext (Fin.ext hc_eq) (Fin.ext (by simp only; omega))
      have hf : S1 = univ.image g := by
        ext i
        simp only [S1, mem_filter, mem_univ, true_and, Finset.mem_image]
        refine ⟨fun ⟨_, hmain, hrem⟩ ↦ ?_, fun ⟨⟨c, r⟩, hr⟩ ↦ ?_⟩
        · have hc : i.1 / m < k / 2 := Nat.div_lt_of_lt_mul (by linarith [mul_comm (k / 2) m])
          have hdm : (i.1 / m) * m + i.1 % m = i.1 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod i.1 m
          have hmlt := Nat.mod_lt i.1 hm
          refine ⟨⟨⟨i.1 / m, hc⟩, ⟨i.1 % m - p, by omega⟩⟩, ?_⟩
          simp only [g]; exact Fin.ext (by simp only; omega)
        · change g ⟨c, r⟩ = i at hr
          subst hr
          have hcm1 : (c.1 + 1) * m ≤ (k / 2) * m := Nat.mul_le_mul_right m (by omega)
          have hcm2 : (c.1 + 1) * m = c.1 * m + m := by ring
          have hB : (k / 2) * m ≤ B := Nat.le_add_right _ _
          have hr_lt := r.isLt
          have hdiv : (c.1 * m + p + r.1) / m = c.1 := by
            rw [show c.1 * m + p + r.1 = (p + r.1) + m * c.1 by ring,
              Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
          have hmod : (c.1 * m + p + r.1) % m = p + r.1 := by
            rw [show c.1 * m + p + r.1 = (p + r.1) + m * c.1 by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          dsimp only [g, B] at hB ⊢
          refine ⟨by omega, by omega, by omega⟩
      rw [hf, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hS12 : #S1 + #S2 = B := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := univ.filter (fun i : Fin n ↦ i.1 < B))
        (p := fun i : Fin n ↦ i.1 < (k / 2) * m ∧ ¬ i.1 % m < p)
      simp only [Finset.filter_filter] at hpart
      have hB_cnt : #(univ.filter fun i : Fin n ↦ i.1 < B) = B := by
        let g : Fin B → Fin n := fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.isLt hfit_p⟩
        let e : Fin B ↪ Fin n :=
          ⟨g, fun _ _ h ↦ Fin.ext (by simp only [g, Fin.mk.injEq] at h; exact h)⟩
        have hf : univ.filter (fun i : Fin n ↦ i.1 < B) = univ.map e := by
          ext i
          simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
          exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
        rw [hf, Finset.card_map, Finset.card_fin]
      rw [hB_cnt] at hpart
      exact hpart
    change #S1 * p + #S2 * q = k * p * q
    have hk2 : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hB0 : B = (k / 2) * m := by simp [B, h0]
      have hS2 : #S2 = (k / 2) * p := by
        have hm0 : (k / 2) * m = (k / 2) * p + (k / 2) * q := by
          rw [← hpq]; ring
        omega
      rw [hS1, hS2]
      calc (k / 2 * q) * p + (k / 2 * p) * q = (2 * (k / 2) + 0) * p * q := by ring
        _ = (2 * (k / 2) + k % 2) * p * q := by rw [h0]
        _ = k * p * q := by rw [← hk2]
    · have hB1 : B = (k / 2) * m + p := by simp [B, h1]
      have hS2 : #S2 = (k / 2) * p + p := by
        have hm1 : (k / 2) * m + p = (k / 2) * p + (k / 2) * q + p := by
          rw [← hpq]; ring
        omega
      rw [hS1, hS2]
      calc (k / 2 * q) * p + (k / 2 * p + p) * q = (2 * (k / 2) + 1) * p * q := by ring
        _ = (2 * (k / 2) + k % 2) * p * q := by rw [h1]
        _ = k * p * q := by rw [← hk2]
  have hle := card_edgeFinset_le_bipartiteExtremalNumber hG_le hG_free
  rw [Fintype.card_fin, hcard] at hle
  exact hle

end DegreeAndPartBounds

end Papers.arxiv_2502_09052
