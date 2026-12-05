module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04920.BipartiteFamilies
public import Papers.arxiv_2505_04920.CliqueExtension

import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.ResidualAvailableColors
import Papers.arxiv_2505_04920.Forcing
import Papers.arxiv_2505_04920.MaxDegree

/-!
# Edge-Clique Attachments on Paths: `4 ≤ m`, Boundary `n = 2`, and Strict Inequality

Formalization under standard Lean axioms of Case I (`m ≥ 4`) and the strict-inequality note of
Nair, Lakshmanan S., and Arumugam (`arXiv:2505.04920v1`,
`k-sudoku_number.tex`, Section 3, `\label{th2}` and lines
322--370), together with the $n = 2$ boundary evaluation and counterexamples.

## Main declarations

- **Symmetry, local structure, and path $m$-Sudoku evaluation (`4 ≤ m`)**:
  `attachCliqueOnEdge_comm`, `isBipartite_pathGraph`, `degree_attachCliqueOnEdge_inl_of_ne`,
  `isLeaf_attachCliqueOnEdge_inl_of_ne`, `degree_attachCliqueOnEdge_inr_three`,
  `eq_of_degree_le_two_of_adj`, `kSudokuNumber_pathGraph_of_four_le`,
  `exists_ne_coloring_compl_triangle`.
- **Boundary order `n = 2` (`pathGraph 2`) and counterexample witnesses**:
  `attachCliqueOnEdge_pathGraph_two_iso_completeGraph`,
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two`,
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two_four_counterexample`,
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_four_ne_three`.
- **Case I (`4 ≤ m` and `3 ≤ n`) and strict-inequality remark**:
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le`,
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_eq_kSudokuNumber_add`,
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_lt`.

## Source correspondence

Corresponds to `k-sudoku_number.tex` (`arXiv:2505.04920v1`,
Section 3, lines 322--340, 370):
- `\label{th2}` Case I (`m ≥ 4`): `kSudokuNumber_pathGraph_of_four_le`,
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le`,
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_eq_kSudokuNumber_add`.
- Boundary `n = 2` and Case I/II separation:
  `attachCliqueOnEdge_pathGraph_two_iso_completeGraph`,
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two`,
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two_four_counterexample`,
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_four_ne_three`.
- Strict-inequality remark following Theorem 3.5 (line 370):
  `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_lt`.

## Formalization Notes

Two statement discrepancies occur in `\label{th2}` (`k-sudoku_number.tex`, lines 323--328):
1. At order $n = 2$ ($P_2$) with $m \ge 4$, attaching $K_m$ yields $K_m$
   (`attachCliqueOnEdge_pathGraph_two_iso_completeGraph`) with $\mathrm{sn}(H) = m - 1 \ne
   2 + m - 4$ (`chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two`,
   `chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two_four_counterexample`); the stated
   formula holds for all $n \ge 3$
   (`chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le`).
2. The second sentence `"Also, sn(H) = sn(P_n, 3)"` applies to Case II ($m = 3$) rather than
   $m \ge 4$ (`chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_four_ne_three`).
   See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

/-! ### 1. Preliminaries on `pathGraph` and `attachCliqueOnEdge` -/

section Preliminaries

/-- Attaching an `m`-clique along `(u, v)` is symmetric in the endpoints `u` and `v`. -/
theorem attachCliqueOnEdge_comm {V : Type*} (G : SimpleGraph V) (u v : V) (m : ℕ) :
    attachCliqueOnEdge G u v m = attachCliqueOnEdge G v u m := by
  ext p q
  rcases p with x | a <;> rcases q with y | b <;> simp [or_comm]

/-- Every path graph `pathGraph n` is bipartite. -/
lemma isBipartite_pathGraph (n : ℕ) : (pathGraph n).IsBipartite := by
  refine ⟨Coloring.mk (fun x ↦ ⟨x.val % 2, Nat.mod_lt _ (by omega)⟩) fun {u v} huv heq ↦ ?_⟩
  have hval := Fin.mk.inj heq
  rcases pathGraph_adj.mp huv with h | h <;> omega

/-- Base vertices outside `{u, v}` preserve their degree under `attachCliqueOnEdge`. -/
lemma degree_attachCliqueOnEdge_inl_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) (m : ℕ) :
    (attachCliqueOnEdge G u v m).degree (.inl x) = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hmap : (attachCliqueOnEdge G u v m).neighborFinset (.inl x) =
      (G.neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext p
    rcases p with y | a <;> simp [hxu, hxv]
  rw [hmap, Finset.card_map]

/-- Base leaves outside `{u, v}` remain leaves in `attachCliqueOnEdge G u v m`. -/
lemma isLeaf_attachCliqueOnEdge_inl_of_ne {V : Type*} {G : SimpleGraph V} {u v x : V}
    (hx : G.IsLeaf x) (hxu : x ≠ u) (hxv : x ≠ v) (m : ℕ) :
    (attachCliqueOnEdge G u v m).IsLeaf (.inl x) := by
  obtain ⟨w, hxw, huniq⟩ := isLeaf_iff.mp hx
  refine isLeaf_iff.mpr ⟨.inl w, attachCliqueOnEdge_adj_inl_inl.mpr hxw, fun p hp ↦ ?_⟩
  rcases p with y | a
  · exact congrArg Sum.inl (huniq y (attachCliqueOnEdge_adj_inl_inl.mp hp))
  · simp [hxu, hxv] at hp

/-- The unique added vertex in `attachCliqueOnEdge G u v 3` has degree `2` when `u ≠ v`. -/
lemma degree_attachCliqueOnEdge_inr_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (a₀ : Fin (3 - 2)) :
    (attachCliqueOnEdge G u v 3).degree (.inr a₀) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (attachCliqueOnEdge G u v 3).neighborFinset (.inr a₀) = {.inl u, .inl v} := by
    ext p
    rcases p with y | b
    · simp only [mem_neighborFinset, attachCliqueOnEdge_adj_inr_inl, Finset.mem_insert,
        Finset.mem_singleton, Sum.inl.injEq]
    · have hba : b = a₀ := Fin.ext (by have := b.isLt; have := a₀.isLt; omega)
      subst hba
      simp
  rw [hset, Finset.card_pair (Sum.inl_injective.ne huv)]

/-- In a graph where `G.degree z ≤ 2`, any two neighbors of `z` other than `q` coincide. -/
lemma eq_of_degree_le_two_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {z q y₁ y₂ : V} (hdeg : G.degree z ≤ 2) (hzq : G.Adj z q)
    (hy₁q : y₁ ≠ q) (hy₂q : y₂ ≠ q) (h₁ : G.Adj z y₁) (h₂ : G.Adj z y₂) : y₁ = y₂ := by
  classical
  have hq_mem : q ∈ G.neighborFinset z := (G.mem_neighborFinset z q).mpr hzq
  have hcard : ((G.neighborFinset z).erase q).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hq_mem, card_neighborFinset_eq_degree]; omega
  exact Finset.card_le_one.mp hcard
    y₁ (Finset.mem_erase.mpr ⟨hy₁q, (G.mem_neighborFinset z y₁).mpr h₁⟩)
    y₂ (Finset.mem_erase.mpr ⟨hy₂q, (G.mem_neighborFinset z y₂).mpr h₂⟩)

/-- For `1 ≤ n` and `4 ≤ m`, the `m`-Sudoku number of `pathGraph n` equals `n`. -/
theorem kSudokuNumber_pathGraph_of_four_le {n m : ℕ} (hn : 1 ≤ n) (hm : 4 ≤ m) :
    (pathGraph n).kSudokuNumber m = n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdeg := (pathGraph n).maxDegree_le_of_forall_degree_le 2 (degree_pathGraph_le_two n)
  simpa using (kSudokuNumber_eq_card_iff (pathGraph n) m).mpr (by omega)

end Preliminaries

/-! ### 2. Uncolored-Triangle Recoloring Obstruction -/

section TriangleObstruction

private noncomputable def attachCliqueTriangleIso {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {m : ℕ} (a : Fin (m - 2)) :
    (attachCliqueOnEdge G u v m).induce ({.inl u, .inl v, .inr a} : Set (V ⊕ Fin (m - 2))) ≃g
      cycleGraph 3 := by
  classical
  have huv_ne : u ≠ v := G.ne_of_adj huv
  refine
    { toFun := fun z ↦ match z.1 with
        | .inl x => if x = u then 0 else 1
        | .inr _ => 2
      invFun := fun i ↦ match i with
        | 0 => ⟨.inl u, Or.inl rfl⟩
        | 1 => ⟨.inl v, Or.inr (Or.inl rfl)⟩
        | 2 => ⟨.inr a, Or.inr (Or.inr rfl)⟩
      left_inv := fun ⟨z, hz⟩ ↦ ?_
      right_inv := fun i ↦ by fin_cases i <;> simp [huv_ne.symm]
      map_rel_iff' := @fun x y ↦ ?_ }
  · rcases z with x | b
    · rcases hz with h | h | h
      · cases Sum.inl.inj h; simp
      · cases Sum.inl.inj h; simp [huv_ne.symm]
      · exact False.elim (Sum.inl_ne_inr h)
    · rcases hz with h | h | h
      · exact False.elim (Sum.inr_ne_inl h)
      · exact False.elim (Sum.inr_ne_inl h)
      · cases Sum.inr.inj h; rfl
  · rw [cycleGraph_three_eq_top, top_adj]
    rcases x with ⟨x | b₁, hx⟩ <;> rcases y with ⟨y | b₂, hy⟩
    · rcases hx with h₁ | h₁ | h₁
      · cases Sum.inl.inj h₁
        rcases hy with h₂ | h₂ | h₂
        · cases Sum.inl.inj h₂; simp
        · cases Sum.inl.inj h₂; simp [huv, huv_ne.symm]
        · exact False.elim (Sum.inl_ne_inr h₂)
      · cases Sum.inl.inj h₁
        rcases hy with h₂ | h₂ | h₂
        · cases Sum.inl.inj h₂; simp [huv_ne.symm, huv.symm]
        · cases Sum.inl.inj h₂; simp [huv_ne.symm]
        · exact False.elim (Sum.inl_ne_inr h₂)
      · exact False.elim (Sum.inl_ne_inr h₁)
    · rcases hx with h₁ | h₁ | h₁
      · cases Sum.inl.inj h₁; simp
      · cases Sum.inl.inj h₁; simp [huv_ne.symm]
      · exact False.elim (Sum.inl_ne_inr h₁)
    · rcases hy with h₂ | h₂ | h₂
      · cases Sum.inl.inj h₂; simp
      · cases Sum.inl.inj h₂; simp [huv_ne.symm]
      · exact False.elim (Sum.inl_ne_inr h₂)
    · rcases hx with h₁ | h₁ | h₁
      · exact False.elim (Sum.inr_ne_inl h₁)
      · exact False.elim (Sum.inr_ne_inl h₁)
      · rcases hy with h₂ | h₂ | h₂
        · exact False.elim (Sum.inr_ne_inl h₂)
        · exact False.elim (Sum.inr_ne_inl h₂)
        · cases Sum.inr.inj h₁; cases Sum.inr.inj h₂; simp

/-- Recoloring an uncolored triangle `{Sum.inl u, Sum.inl v, Sum.inr a}` in
`attachCliqueOnEdge (pathGraph n) u v m` produces a distinct proper `Fin m`-coloring agreeing
everywhere outside `{Sum.inl u, Sum.inl v, Sum.inr a}`. -/
lemma exists_ne_coloring_compl_triangle {n m : ℕ} {u v : Fin n}
    (hstep : u.val + 1 = v.val) (a : Fin (m - 2))
    (c : (attachCliqueOnEdge (pathGraph n) u v m).Coloring (Fin m)) :
    ∃ c₂ : (attachCliqueOnEdge (pathGraph n) u v m).Coloring (Fin m),
      c₂ ≠ c ∧
        ∀ p, p ∉ ({.inl u, .inl v, .inr a} : Set (Fin n ⊕ Fin (m - 2))) → c₂ p = c p := by
  classical
  let H := attachCliqueOnEdge (pathGraph n) u v m
  have huv : (pathGraph n).Adj u v := pathGraph_adj.mpr (Or.inl hstep)
  let T : Set (Fin n ⊕ Fin (m - 2)) := {.inl u, .inl v, .inr a}
  let S' : Set (Fin n ⊕ Fin (m - 2)) := Tᶜ
  let C : Finset (Fin m) := {c (.inl u), c (.inl v), c (.inr a)}
  have hcu_cv : c (.inl u) ≠ c (.inl v) := c.valid (attachCliqueOnEdge_adj_inl_inl.mpr huv)
  have hcu_ca : c (.inl u) ≠ c (.inr a) := c.valid (attachCliqueOnEdge_adj_inl_inr.mpr (Or.inl rfl))
  have hcv_ca : c (.inl v) ≠ c (.inr a) := c.valid (attachCliqueOnEdge_adj_inl_inr.mpr (Or.inr rfl))
  have hC_card : C.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hcu_cv, hcu_ca]), Finset.card_pair hcv_ca]
  have hinr_notMem_C : ∀ z : Fin n ⊕ Fin (m - 2), z ∉ T → c z ∈ C →
      ∃ y : Fin n, y ≠ u ∧ y ≠ v ∧ z = .inl y := by
    rintro (y | b) hzT hcz
    · exact ⟨y, fun h ↦ hzT (h ▸ Or.inl rfl), fun h ↦ hzT (h ▸ Or.inr (Or.inl rfl)), rfl⟩
    · exfalso
      have hba : b ≠ a := fun h ↦ hzT (h ▸ Or.inr (Or.inr rfl))
      have h1 : c (.inr b) ≠ c (.inl u) := c.valid (attachCliqueOnEdge_adj_inr_inl.mpr (Or.inl rfl))
      have h2 : c (.inr b) ≠ c (.inl v) := c.valid (attachCliqueOnEdge_adj_inr_inl.mpr (Or.inr rfl))
      have h3 : c (.inr b) ≠ c (.inr a) := c.valid (attachCliqueOnEdge_adj_inr_inr.mpr hba)
      simp [C, h1, h2, h3] at hcz
  have hcard_avail : ∀ x : (S'ᶜ : Set (Fin n ⊕ Fin (m - 2))),
      2 ≤ (H.availableColors C S' c x.1).card := by
    rintro ⟨w, hw⟩
    change 2 ≤ (H.availableColors C S' c w).card
    have hwT : w ∈ T := Set.notMem_compl_iff.mp hw
    let B : Finset (Fin m) := ((H.neighborFinset w).filter (· ∈ S')).image c
    have hsum := Finset.card_sdiff_add_card_inter C B
    have hinter_le : (C ∩ B).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun col₁ h₁ col₂ h₂ ↦ ?_
      obtain ⟨hc₁, hz₁_img⟩ := Finset.mem_inter.mp h₁
      obtain ⟨hc₂, hz₂_img⟩ := Finset.mem_inter.mp h₂
      obtain ⟨z₁, hz₁_flt, rfl⟩ := Finset.mem_image.mp hz₁_img
      obtain ⟨z₂, hz₂_flt, rfl⟩ := Finset.mem_image.mp hz₂_img
      obtain ⟨hadj₁, hz₁S'⟩ := Finset.mem_filter.mp hz₁_flt
      obtain ⟨hadj₂, hz₂S'⟩ := Finset.mem_filter.mp hz₂_flt
      rw [mem_neighborFinset] at hadj₁ hadj₂
      obtain ⟨y₁, hy₁u, hy₁v, rfl⟩ := hinr_notMem_C z₁ hz₁S' hc₁
      obtain ⟨y₂, hy₂u, hy₂v, rfl⟩ := hinr_notMem_C z₂ hz₂S' hc₂
      rcases hwT with rfl | rfl | rfl
      · have h₁' : y₁.val + 1 = u.val :=
          (pathGraph_adj.mp (attachCliqueOnEdge_adj_inl_inl.mp hadj₁)).resolve_left
            fun h ↦ hy₁v (Fin.ext (by omega))
        have h₂' : y₂.val + 1 = u.val :=
          (pathGraph_adj.mp (attachCliqueOnEdge_adj_inl_inl.mp hadj₂)).resolve_left
            fun h ↦ hy₂v (Fin.ext (by omega))
        exact congrArg (fun y ↦ c (.inl y)) (Fin.ext (by omega))
      · have h₁' : v.val + 1 = y₁.val :=
          (pathGraph_adj.mp (attachCliqueOnEdge_adj_inl_inl.mp hadj₁)).resolve_right
            fun h ↦ hy₁u (Fin.ext (by omega))
        have h₂' : v.val + 1 = y₂.val :=
          (pathGraph_adj.mp (attachCliqueOnEdge_adj_inl_inl.mp hadj₂)).resolve_right
            fun h ↦ hy₂u (Fin.ext (by omega))
        exact congrArg (fun y ↦ c (.inl y)) (Fin.ext (by omega))
      · rcases attachCliqueOnEdge_adj_inr_inl.mp hadj₁ with rfl | rfl
        · exact False.elim (hy₁u rfl)
        · exact False.elim (hy₁v rfl)
    have hav_eq : (H.availableColors C S' c w).card = (C \ B).card := by
      rw [availableColors_def]
    omega
  let eCompl : H.induce S'ᶜ ≃g H.induce T :=
    { toFun := fun x ↦ ⟨x.1, Set.notMem_compl_iff.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, Set.notMem_compl_iff.mpr x.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let e : H.induce S'ᶜ ≃g cycleGraph 3 := eCompl.trans (attachCliqueTriangleIso huv a)
  let c₀ : (H.induce S'ᶜ).Coloring (Fin m) := c.comap (Embedding.induce S'ᶜ).toHom
  have hc₀ : c₀.RespectsList (fun x : (S'ᶜ : Set _) ↦ H.availableColors C S' c x.1) :=
    Coloring.respectsList_iff.mpr fun ⟨w, hw⟩ ↦ by
      refine mem_availableColors_iff.mpr ⟨?_, fun q _ hqw heq ↦ c.valid hqw heq.symm⟩
      change c w ∈ C
      rcases Set.notMem_compl_iff.mp hw with rfl | rfl | rfl <;> simp [C]
  let d₀ : (cycleGraph 3).Coloring (Fin m) := c₀.comap e.symm.toHom
  obtain ⟨d', hd'_ne, hd'_resp⟩ :=
    exists_ne_respectsList_cycleGraph_of_subset (by omega : 1 ≤ 3) hC_card.le
      (fun i ↦ hcard_avail (e.symm i))
      (fun i ↦ H.availableColors_subset C S' c (e.symm i).1) d₀ (hc₀.comap_iso e)
  let c' : (H.induce S'ᶜ).Coloring (Fin m) := d'.comap e.toHom
  have hc'_resp : c'.RespectsList (fun x : (S'ᶜ : Set _) ↦ H.availableColors C S' c x.1) :=
    Coloring.respectsList_iff.mpr fun x ↦ by
      simpa [c'] using Coloring.respectsList_iff.mp hd'_resp (e x)
  have hc'_ne : c' ≠ c₀ := fun heq ↦ hd'_ne (RelHom.ext fun i ↦ by
    simpa [c', d₀] using DFunLike.congr_fun heq (e.symm i))
  exact ⟨H.glueAvailableColors S' c c' hc'_resp,
    H.glueAvailableColors_ne_self S' c c' hc'_resp hc'_ne,
    fun p hp ↦ H.glueAvailableColors_apply_of_mem S' c c' hc'_resp hp⟩

end TriangleObstruction

/-! ### 3. Boundary Order `n = 2` (`pathGraph 2`) and Counterexample Witnesses -/

section PathTwoAndCounterexamples

/-- Attaching an `m`-clique (`2 ≤ m`) along any edge of `pathGraph 2` yields a graph isomorphic to
`completeGraph (Fin m)`. -/
noncomputable def attachCliqueOnEdge_pathGraph_two_iso_completeGraph {m : ℕ} (hm : 2 ≤ m)
    {u v : Fin 2} (huv : (pathGraph 2).Adj u v) :
    attachCliqueOnEdge (pathGraph 2) u v m ≃g completeGraph (Fin m) := by
  have huv_ne : u.val ≠ v.val := Fin.val_ne_of_ne ((pathGraph 2).ne_of_adj huv)
  have hall : ∀ p : Fin 2 ⊕ Fin (m - 2), p ∈ attachCliqueSet u v m := by
    rintro (x | a)
    · rw [mem_attachCliqueSet_inl]
      have hx : x.val = u.val ∨ x.val = v.val := by omega
      exact hx.imp Fin.ext Fin.ext
    · exact mem_attachCliqueSet_inr a
  exact
    ({ toFun := fun p ↦ ⟨p, hall p⟩
       invFun := Subtype.val
       left_inv := fun _ ↦ rfl
       right_inv := fun ⟨_, _⟩ ↦ rfl
       map_rel_iff' := Iff.rfl } :
      attachCliqueOnEdge (pathGraph 2) u v m ≃g
        (attachCliqueOnEdge (pathGraph 2) u v m).induce (attachCliqueSet u v m)).trans
      (attachCliqueInduceIso huv hm)

/-- For every `2 ≤ m` and every edge `huv : (pathGraph 2).Adj u v`, the chromatic Sudoku number of
`attachCliqueOnEdge (pathGraph 2) u v m` equals `m - 1`. -/
theorem chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two {m : ℕ} (hm : 2 ≤ m)
    {u v : Fin 2} (huv : (pathGraph 2).Adj u v) :
    (attachCliqueOnEdge (pathGraph 2) u v m).chromaticSudokuNumber = m - 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [(attachCliqueOnEdge_pathGraph_two_iso_completeGraph hm huv).chromaticSudokuNumber_eq]
  simpa using chromaticSudokuNumber_top (V := Fin m)

/-- Boundary counterexample at `(n, m) = (2, 4)`: `pathGraph 2` is connected with edge `{0, 1}`,
yet attaching `K_4` on `{0, 1}` gives chromatic Sudoku number `3` rather than `2 + 4 - 4 = 2`. -/
theorem chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two_four_counterexample :
    (pathGraph 2).Connected ∧ (pathGraph 2).Adj 0 1 ∧
      (attachCliqueOnEdge (pathGraph 2) 0 1 4).chromaticSudokuNumber = 3 ∧
      (attachCliqueOnEdge (pathGraph 2) 0 1 4).chromaticSudokuNumber ≠ 2 + 4 - 4 := by
  have hadj : (pathGraph 2).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  have hsn : (attachCliqueOnEdge (pathGraph 2) 0 1 4).chromaticSudokuNumber = 3 :=
    chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_two (by omega) hadj
  exact ⟨connected_pathGraph.mpr (by omega), hadj, hsn, by omega⟩

end PathTwoAndCounterexamples

/-! ### 4. Case I (`4 ≤ m` and `3 ≤ n`): Sharp Evaluation `n + m - 4` -/

section CaseFourLe

private lemma kSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le_le {n m : ℕ} (hn : 3 ≤ n)
    (hm : 4 ≤ m) {u v : Fin n} (hstep : u.val + 1 = v.val) :
    (attachCliqueOnEdge (pathGraph n) u v m).kSudokuNumber m ≤ n + m - 4 := by
  let H := attachCliqueOnEdge (pathGraph n) u v m
  have huv : (pathGraph n).Adj u v := pathGraph_adj.mpr (Or.inl hstep)
  have huv_ne : u ≠ v := (pathGraph n).ne_of_adj huv
  let c : H.Coloring (Fin m) :=
    Coloring.mk
      (fun p ↦ match p with
        | .inl x => ⟨x.val % 2, by omega⟩
        | .inr a => ⟨a.val + 2, by omega⟩)
      fun {p q} hpq heq ↦ by
        rcases p with x | a <;> rcases q with y | b
        · have hval := Fin.mk.inj heq
          rcases pathGraph_adj.mp (attachCliqueOnEdge_adj_inl_inl.mp hpq) with h | h <;> omega
        · have hval := Fin.mk.inj heq; omega
        · have hval := Fin.mk.inj heq; omega
        · have hval := Fin.mk.inj heq
          exact attachCliqueOnEdge_adj_inr_inr.mp hpq (Fin.ext (by omega))
  let S : Set (Fin n ⊕ Fin (m - 2)) := ({.inl u, .inl v} : Set (Fin n ⊕ Fin (m - 2)))ᶜ
  have hle := kSudokuNumber_le_of_forall_eq (S := S) c fun c' hc' p ↦ by
    have hinr : ∀ a : Fin (m - 2), c' (.inr a) = ⟨a.val + 2, by omega⟩ := fun a ↦
      hc' (.inr a) (by simp [S])
    have hlt2 : ∀ x : Fin n, x = u ∨ x = v → (c' (.inl x)).val < 2 := fun x hx ↦ by
      by_contra hge
      let a : Fin (m - 2) := ⟨(c' (.inl x)).val - 2, by have := (c' (.inl x)).isLt; omega⟩
      have hadj : H.Adj (.inl x) (.inr a) := attachCliqueOnEdge_adj_inl_inr.mpr hx
      exact c'.valid hadj (Fin.ext (by rw [hinr a]; dsimp [a]; omega))
    have hlt_u : (c' (.inl u)).val < 2 := hlt2 u (Or.inl rfl)
    have hlt_v : (c' (.inl v)).val < 2 := hlt2 v (Or.inr rfl)
    have hne_uv : (c' (.inl u)).val ≠ (c' (.inl v)).val :=
      Fin.val_ne_of_ne (c'.valid (attachCliqueOnEdge_adj_inl_inl.mpr huv))
    have hcu_cv : c' (.inl u) = c (.inl u) ∧ c' (.inl v) = c (.inl v) := by
      by_cases hu0 : 0 < u.val
      · let w : Fin n := ⟨u.val - 1, by omega⟩
        have hw_val : w.val = u.val - 1 := rfl
        have hwS : (.inl w : Fin n ⊕ Fin (m - 2)) ∈ S := by
          simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Sum.inl.injEq, not_or]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; omega,
            fun h ↦ by have := congrArg Fin.val h; omega⟩
        have hcw : (c' (.inl w)).val = (u.val - 1) % 2 :=
          congrArg Fin.val (hc' (.inl w) hwS)
        have hadj_uw : H.Adj (.inl u) (.inl w) :=
          attachCliqueOnEdge_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inr (by omega)))
        have hne_uw : (c' (.inl u)).val ≠ (c' (.inl w)).val := Fin.val_ne_of_ne (c'.valid hadj_uw)
        have hcu_val : (c' (.inl u)).val = u.val % 2 := by omega
        exact ⟨Fin.ext hcu_val, Fin.ext (by change (c' (.inl v)).val = v.val % 2; omega)⟩
      · let w : Fin n := ⟨2, by omega⟩
        have hw_val : w.val = 2 := rfl
        have hwS : (.inl w : Fin n ⊕ Fin (m - 2)) ∈ S := by
          simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Sum.inl.injEq, not_or]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; omega,
            fun h ↦ by have := congrArg Fin.val h; omega⟩
        have hcw : (c' (.inl w)).val = 2 % 2 := congrArg Fin.val (hc' (.inl w) hwS)
        have hadj_vw : H.Adj (.inl v) (.inl w) :=
          attachCliqueOnEdge_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl (by omega)))
        have hne_vw : (c' (.inl v)).val ≠ (c' (.inl w)).val := Fin.val_ne_of_ne (c'.valid hadj_vw)
        have hcv_val : (c' (.inl v)).val = v.val % 2 := by omega
        exact ⟨Fin.ext (by change (c' (.inl u)).val = u.val % 2; omega), Fin.ext hcv_val⟩
    by_cases hp : p ∈ S
    · exact hc' p hp
    · simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hp
      rcases hp with rfl | rfl
      · exact hcu_cv.1
      · exact hcu_cv.2
  have hcardS : S.ncard = n + m - 4 := by
    rw [Set.ncard_compl, Set.ncard_pair (Sum.inl_injective.ne huv_ne),
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  exact hcardS ▸ hle

private lemma le_kSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le {n m : ℕ}
    (hm : 4 ≤ m) {u v : Fin n} (hstep : u.val + 1 = v.val) :
    n + m - 4 ≤ (attachCliqueOnEdge (pathGraph n) u v m).kSudokuNumber m := by
  classical
  let H := attachCliqueOnEdge (pathGraph n) u v m
  have huv : (pathGraph n).Adj u v := pathGraph_adj.mpr (Or.inl hstep)
  have hcol : H.Colorable m := by
    rw [← chromaticNumber_le_iff_colorable,
      chromaticNumber_attachCliqueOnEdge_of_isBipartite (isBipartite_pathGraph n) huv (by omega)]
  rw [le_kSudokuNumber_iff hcol]
  intro S c₀ hS
  obtain ⟨c, hc⟩ := isExtendablePartialColoring_iff.mp hS.isExtendablePartialColoring
  have hcompl_sub : Sᶜ ⊆ attachCliqueSet u v m := by
    rintro (x | a) hxS
    · rw [Set.mem_compl_iff] at hxS
      rw [mem_attachCliqueSet_inl]
      by_contra hne_uv
      rw [not_or] at hne_uv
      have hdeg : H.degree (.inl x) ≤ 2 := by
        rw [degree_attachCliqueOnEdge_inl_of_ne hne_uv.1 hne_uv.2]
        exact degree_pathGraph_le_two n x
      have hlt : (insert (c (.inl x)) ((H.neighborFinset (.inl x)).image c)).card <
          (Finset.univ : Finset (Fin m)).card := by
        have h1 : (insert (c (.inl x)) ((H.neighborFinset (.inl x)).image c)).card ≤
            (H.neighborFinset (.inl x)).card + 1 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
        rw [card_neighborFinset_eq_degree] at h1
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [Finset.mem_insert, not_or] at hcol_not
      let c' : H.Coloring (Fin m) :=
        Coloring.mk (fun q ↦ if q = .inl x then col else c q) fun {p q} hpq ↦ by
          have hpq_ne := H.ne_of_adj hpq
          by_cases hpx : p = .inl x
          · rw [ite_eq_left hpx, ite_eq_right (hpx ▸ hpq_ne.symm)]
            exact fun h ↦ hcol_not.2 (h ▸ Finset.mem_image_of_mem c
              ((H.mem_neighborFinset (.inl x) q).mpr (hpx ▸ hpq)))
          · rw [ite_eq_right hpx]
            by_cases hqx : q = .inl x
            · rw [ite_eq_left hqx]
              exact fun h ↦ hcol_not.2 (h.symm ▸ Finset.mem_image_of_mem c
                ((H.mem_neighborFinset (.inl x) p).mpr (hqx ▸ hpq.symm)))
            · rw [ite_eq_right hqx]; exact c.valid hpq
      have hc' : ∀ z : S, c' z.1 = c₀ z := fun z ↦ by
        have hzx : z.1 ≠ .inl x := fun h ↦ hxS (h ▸ z.2)
        change (if z.1 = .inl x then col else c z.1) = c₀ z
        rw [ite_eq_right hzx, hc z]
      have heq := DFunLike.congr_fun (hS.eq_of_extends hc' hc) (.inl x)
      change (if (.inl x : Fin n ⊕ Fin (m - 2)) = .inl x then col else c (.inl x)) =
        c (.inl x) at heq
      rw [ite_eq_left rfl] at heq
      exact hcol_not.1 heq
    · exact mem_attachCliqueSet_inr a
  have htot : S.ncard + Sᶜ.ncard = n + (m - 2) := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_sum] using Set.ncard_add_ncard_compl S
  by_contra hlt_sn
  have hcompl_ge : 3 ≤ Sᶜ.ncard := by omega
  by_cases htwo_inr : ∃ a₁ a₂ : Fin (m - 2), a₁ ≠ a₂ ∧ .inr a₁ ∉ S ∧ .inr a₂ ∉ S
  · obtain ⟨a₁, a₂, ha_ne, ha₁S, ha₂S⟩ := htwo_inr
    let σ : (Fin n ⊕ Fin (m - 2)) ≃ (Fin n ⊕ Fin (m - 2)) :=
      Equiv.sumCongr (Equiv.refl _) (Equiv.swap a₁ a₂)
    let c' : H.Coloring (Fin m) :=
      Coloring.mk (fun p ↦ c (σ p)) fun {p q} hpq ↦ by
        rcases p with x | b₁ <;> rcases q with y | b₂
        · exact c.valid hpq
        · exact c.valid (attachCliqueOnEdge_adj_inl_inr.mpr
            (attachCliqueOnEdge_adj_inl_inr.mp hpq))
        · exact c.valid (attachCliqueOnEdge_adj_inr_inl.mpr
            (attachCliqueOnEdge_adj_inr_inl.mp hpq))
        · exact c.valid (attachCliqueOnEdge_adj_inr_inr.mpr
            ((Equiv.swap a₁ a₂).injective.ne (attachCliqueOnEdge_adj_inr_inr.mp hpq)))
    have hc' : ∀ z : S, c' z.1 = c₀ z := fun ⟨z, hz⟩ ↦ by
      rcases z with x | b
      · exact hc ⟨.inl x, hz⟩
      · have hb₁ : b ≠ a₁ := fun h ↦ ha₁S (h ▸ hz)
        have hb₂ : b ≠ a₂ := fun h ↦ ha₂S (h ▸ hz)
        change c (.inr (Equiv.swap a₁ a₂ b)) = c₀ ⟨.inr b, hz⟩
        rw [Equiv.swap_apply_of_ne_of_ne hb₁ hb₂]
        exact hc ⟨.inr b, hz⟩
    have heq := DFunLike.congr_fun (hS.eq_of_extends hc' hc) (.inr a₁)
    change c (.inr (Equiv.swap a₁ a₂ a₁)) = c (.inr a₁) at heq
    rw [Equiv.swap_apply_left] at heq
    exact c.valid (attachCliqueOnEdge_adj_inr_inr.mpr ha_ne) heq.symm
  · push Not at htwo_inr
    have hex_inr : ∃ a : Fin (m - 2), (.inr a : Fin n ⊕ Fin (m - 2)) ∈ Sᶜ := by
      by_contra hno_inr
      push Not at hno_inr
      have hsub_pair : Sᶜ ⊆ ({.inl u, .inl v} : Set (Fin n ⊕ Fin (m - 2))) := by
        intro p hp
        rcases p with x | b
        · rcases mem_attachCliqueSet_inl.mp (hcompl_sub hp) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact False.elim (hno_inr b hp)
      have hle2 : Sᶜ.ncard ≤ 2 :=
        (Set.ncard_le_ncard hsub_pair).trans ((Set.ncard_insert_le _ _).trans (by simp))
      omega
    obtain ⟨a, ha⟩ := hex_inr
    have hSc_sub : Sᶜ ⊆ ({.inl u, .inl v, .inr a} : Set (Fin n ⊕ Fin (m - 2))) := by
      intro p hp
      rcases p with x | b
      · rcases mem_attachCliqueSet_inl.mp (hcompl_sub hp) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · by_cases hba : b = a
        · subst hba; exact Or.inr (Or.inr rfl)
        · exact False.elim (ha (htwo_inr b a hba hp))
    have htri_le : ({.inl u, .inl v, .inr a} : Set (Fin n ⊕ Fin (m - 2))).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)
    have hSc_eq : Sᶜ = {.inl u, .inl v, .inr a} :=
      Set.eq_of_subset_of_ncard_le hSc_sub (htri_le.trans hcompl_ge)
    obtain ⟨c₂, hc₂_ne, hc₂_eq⟩ := exists_ne_coloring_compl_triangle hstep a c
    have hc₂ : ∀ z : S, c₂ z.1 = c₀ z := fun z ↦ by
      have hz_not : z.1 ∉ ({.inl u, .inl v, .inr a} : Set _) := by
        rw [← hSc_eq, Set.mem_compl_iff, not_not]
        exact z.2
      exact (hc₂_eq z.1 hz_not).trans (hc z)
    exact hc₂_ne (hS.eq_of_extends hc₂ hc)

/-- For `3 ≤ n`, `4 ≤ m`, and any edge `huv : (pathGraph n).Adj u v`, attaching `K_m` along
`{u, v}` yields a graph of chromatic Sudoku number `n + m - 4`. -/
theorem chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le {n m : ℕ} (hn : 3 ≤ n)
    (hm : 4 ≤ m) {u v : Fin n} (huv : (pathGraph n).Adj u v) :
    (attachCliqueOnEdge (pathGraph n) u v m).chromaticSudokuNumber = n + m - 4 := by
  rw [chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq
    (chromaticNumber_attachCliqueOnEdge_of_isBipartite (isBipartite_pathGraph n) huv (by omega))]
  rcases pathGraph_adj.mp huv with hstep | hstep
  · exact le_antisymm
      (kSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le_le hn hm hstep)
      (le_kSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le hm hstep)
  · rw [attachCliqueOnEdge_comm]
    exact le_antisymm
      (kSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le_le hn hm hstep)
      (le_kSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le hm hstep)

/-- For `3 ≤ n`, `4 ≤ m`, and any edge `huv : (pathGraph n).Adj u v`, the chromatic Sudoku number
of `attachCliqueOnEdge (pathGraph n) u v m` equals `(pathGraph n).kSudokuNumber m + m - 4`. -/
theorem chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_eq_kSudokuNumber_add {n m : ℕ}
    (hn : 3 ≤ n) (hm : 4 ≤ m) {u v : Fin n} (huv : (pathGraph n).Adj u v) :
    (attachCliqueOnEdge (pathGraph n) u v m).chromaticSudokuNumber =
      (pathGraph n).kSudokuNumber m + m - 4 := by
  rw [chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le hn hm huv,
    kSudokuNumber_pathGraph_of_four_le (by omega) hm]

/-- Strict inequality in the general bipartite edge-clique upper bound on paths: for `3 ≤ n` and
`4 ≤ m`, `(attachCliqueOnEdge (pathGraph n) u v m).chromaticSudokuNumber <
(pathGraph n).kSudokuNumber m + m - 3`. -/
theorem chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_lt {n m : ℕ} (hn : 3 ≤ n)
    (hm : 4 ≤ m) {u v : Fin n} (huv : (pathGraph n).Adj u v) :
    (attachCliqueOnEdge (pathGraph n) u v m).chromaticSudokuNumber <
      (pathGraph n).kSudokuNumber m + m - 3 := by
  rw [chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le hn hm huv,
    kSudokuNumber_pathGraph_of_four_le (by omega) hm]
  omega

/-- Concrete witness at `(n, m) = (3, 4)` distinguishing the `m ≥ 4` regime from `m = 3`:
`(attachCliqueOnEdge (pathGraph 3) 0 1 4).chromaticSudokuNumber = 3`, whereas
`(pathGraph 3).kSudokuNumber 3 = 2`. -/
theorem chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_three_four_ne_three :
    (attachCliqueOnEdge (pathGraph 3) 0 1 4).chromaticSudokuNumber = 3 ∧
      (pathGraph 3).kSudokuNumber 3 = 2 ∧
      (attachCliqueOnEdge (pathGraph 3) 0 1 4).chromaticSudokuNumber ≠
        (pathGraph 3).kSudokuNumber 3 := by
  have hadj : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  have h1 : (attachCliqueOnEdge (pathGraph 3) 0 1 4).chromaticSudokuNumber = 3 :=
    chromaticSudokuNumber_attachCliqueOnEdge_pathGraph_of_four_le (by omega) (by omega) hadj
  have h2 : (pathGraph 3).kSudokuNumber 3 = 2 := kSudokuNumber_pathGraph_three (by omega)
  exact ⟨h1, h2, by omega⟩

end CaseFourLe

end Papers.arxiv_2505_04920
