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

public import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.KSudoku
public import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.ResidualAvailableColors

/-!
# Shared `Fin 3` Forcing, Partial-Coloring, and Residual Path Obstruction Helpers

Reusable `Fin 3` unit-propagation forcing lemmas, simultaneous and sequential `2`-vertex and
`3`-vertex forcing bounds, parity-flip helpers, and `pathGraph`-embedding obstruction lemmas used
across the formalization of Nair, Lakshmanan S., and Arumugam (`arXiv:2505.04920v1`).

## Main declarations

- **Elementary `Fin 2` / `Fin 3` helpers**: `fin_three_eq_of_ne_pair`, `exists_fin_three_ne`,
  `fin_two_eq_iff_ne`, `eq_of_adj_two_colors`.
- **Sudoku coloring transfer & membership helpers**: `kSudokuNumber_le_of_forall_eq`,
  `mem_of_isKSudokuColoring_of_forall_adj_eq`.
- **`2`-vertex and `3`-vertex forcing lemmas**:
  `isKSudokuColoring_compl_pair_of_forced`, `kSudokuNumber_three_le_card_sub_two_of_forced_pair`,
  `isKSudokuColoring_compl_triple_of_forced`,
  `kSudokuNumber_three_le_card_sub_three_of_forced_triple`.
- **Residual path-embedding obstructions**: `not_isKSudokuColoring_three_of_iso_pathGraph`,
  `not_isKSudokuColoring_three_of_pathGraph_emb`.

## Source correspondence

Internal forcing and list-obstruction infrastructure supporting Sections 2--3 of
`k-sudoku_number.tex` (`arXiv:2505.04920v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

/-! ### 1. Elementary `Fin 2` and `Fin 3` Helpers -/

section FinHelpers

/-- Two values in `Fin 3` that both avoid two distinct colors `a ≠ b` must coincide. -/
lemma fin_three_eq_of_ne_pair {a b x y : Fin 3} (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y := by
  have h1 := Fin.val_ne_of_ne hab
  have h2 := Fin.val_ne_of_ne hxa
  have h3 := Fin.val_ne_of_ne hxb
  have h4 := Fin.val_ne_of_ne hya
  have h5 := Fin.val_ne_of_ne hyb
  exact Fin.ext (by omega)

/-- Any pair of colors `a, b : Fin 3` leaves a third color `d : Fin 3` distinct from both. -/
lemma exists_fin_three_ne {a b : Fin 3} : ∃ d : Fin 3, d ≠ a ∧ d ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Two distinct elements `a ≠ b` of `Fin 2` cannot agree on equality against a target `c`. -/
lemma fin_two_eq_iff_ne {a b c : Fin 2} (hab : a ≠ b) : (a = c) ≠ (b = c) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hne := Fin.val_ne_of_ne hab
  intro heq
  by_cases hac : a = c
  · have hbc : b = c := Eq.mp heq hac
    exact hab (hac.trans hbc.symm)
  · have hbc : b ≠ c := fun h ↦ hac (Eq.mpr heq h)
    have h1 := Fin.val_ne_of_ne hac
    have h2 := Fin.val_ne_of_ne hbc
    omega

/-- If vertex `v` is adjacent to `u₁` and `u₂` where `c'` agrees with `c` and `c u₁ ≠ c u₂` in
`Fin 3`, then `c' v = c v`. -/
lemma eq_of_adj_two_colors {V : Type*} {G : SimpleGraph V}
    {c c' : G.Coloring (Fin 3)} {v u₁ u₂ : V}
    (h1 : G.Adj v u₁) (h2 : G.Adj v u₂)
    (hc1 : c' u₁ = c u₁) (hc2 : c' u₂ = c u₂) (hne : c u₁ ≠ c u₂) :
    c' v = c v :=
  fin_three_eq_of_ne_pair hne
    (hc1 ▸ c'.valid h1) (hc2 ▸ c'.valid h2) (c.valid h1) (c.valid h2)

end FinHelpers

/-! ### 2. Sudoku Coloring Transfer and Monochromatic-Neighborhood Inclusion -/

section ColoringTransfer

/-- If agreement with `c : G.Coloring (Fin k)` on `S` forces global agreement with `c`, then
`G.kSudokuNumber k ≤ S.ncard`. -/
lemma kSudokuNumber_le_of_forall_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} {S : Set V} (c : G.Coloring (Fin k))
    (huniq : ∀ c' : G.Coloring (Fin k), (∀ v ∈ S, c' v = c v) → ∀ v, c' v = c v) :
    G.kSudokuNumber k ≤ S.ncard := by
  have hS : G.IsKSudokuColoring k (c.comap (Embedding.induce S).toHom) := by
    rw [isKSudokuColoring_iff]
    refine ⟨c, fun _ ↦ rfl, fun c' hc' ↦ DFunLike.ext _ _ fun v ↦ ?_⟩
    exact huniq c' (fun u hu ↦ hc' ⟨u, hu⟩) v
  exact kSudokuNumber_le_of_isKSudokuColoring hS

/-- In any `3`-Sudoku coloring `c₀` extending to `c`, a vertex whose neighborhood is monochromatic
under `c` must belong to the clue set `S`. -/
lemma mem_of_isKSudokuColoring_of_forall_adj_eq {V : Type*} {G : SimpleGraph V}
    {S : Set V} {c₀ : (G.induce S).Coloring (Fin 3)}
    (hS : G.IsKSudokuColoring 3 c₀) {c : G.Coloring (Fin 3)}
    (hc : ∀ x : S, c x.1 = c₀ x) {v : V} {a : Fin 3}
    (hadj : ∀ w, G.Adj v w → c w = a) : v ∈ S := by
  by_contra hvS
  obtain ⟨d, hda, hdv⟩ := exists_fin_three_ne (a := a) (b := c v)
  have havoid : ∀ w, G.Adj v w → c w ≠ d := fun w hvw ↦ hadj w hvw ▸ hda.symm
  have hc' : ∀ x : S, c.recolorVertex v d havoid x.1 = c₀ x := fun x ↦ by
    have hne : x.1 ≠ v := fun h ↦ hvS (h ▸ x.2)
    rw [c.recolorVertex_of_ne v d havoid hne, hc x]
  have heq := DFunLike.congr_fun (hS.eq_of_extends hc' hc) v
  rw [c.recolorVertex_self] at heq
  exact hdv heq

end ColoringTransfer

/-! ### 3. Unit-Propagation Forcing Lemmas for `2` and `3` Uncolored Vertices -/

section ForcingLemmas

/-- **Simultaneous `2`-vertex forcing**: if `c : G.Coloring (Fin 3)` is a proper `3`-coloring of
`G` such that `u` has two neighbors `u₁, u₂ ≠ w` receiving distinct colors under `c` and `w` has
two neighbors `w₁, w₂ ≠ u` receiving distinct colors under `c`, then restricting `c` to `{u, w}ᶜ`
yields a `3`-Sudoku coloring of `G`. -/
theorem isKSudokuColoring_compl_pair_of_forced {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) {u w u₁ u₂ w₁ w₂ : V}
    (hadj_u₁ : G.Adj u u₁) (hadj_u₂ : G.Adj u u₂)
    (hu₁w : u₁ ≠ w) (hu₂w : u₂ ≠ w) (hcol_u : c u₁ ≠ c u₂)
    (hadj_w₁ : G.Adj w w₁) (hadj_w₂ : G.Adj w w₂)
    (hw₁u : w₁ ≠ u) (hw₂u : w₂ ≠ u) (hcol_w : c w₁ ≠ c w₂) :
    G.IsKSudokuColoring 3 (c.comap (Embedding.induce ({u, w} : Set V)ᶜ).toHom) := by
  let S : Set V := ({u, w} : Set V)ᶜ
  rw [isKSudokuColoring_iff]
  refine ⟨c, fun _ ↦ rfl, fun c' hc' ↦ DFunLike.ext _ _ fun v ↦ ?_⟩
  have hu₁S : u₁ ∈ S := by simp [S, (G.ne_of_adj hadj_u₁).symm, hu₁w]
  have hu₂S : u₂ ∈ S := by simp [S, (G.ne_of_adj hadj_u₂).symm, hu₂w]
  have hw₁S : w₁ ∈ S := by simp [S, hw₁u, (G.ne_of_adj hadj_w₁).symm]
  have hw₂S : w₂ ∈ S := by simp [S, hw₂u, (G.ne_of_adj hadj_w₂).symm]
  by_cases hvu : v = u
  · subst hvu
    exact eq_of_adj_two_colors hadj_u₁ hadj_u₂ (hc' ⟨u₁, hu₁S⟩) (hc' ⟨u₂, hu₂S⟩) hcol_u
  · by_cases hvw : v = w
    · subst hvw
      exact eq_of_adj_two_colors hadj_w₁ hadj_w₂ (hc' ⟨w₁, hw₁S⟩) (hc' ⟨w₂, hw₂S⟩) hcol_w
    · exact hc' ⟨v, by simp [hvu, hvw]⟩

/-- **Simultaneous `2`-vertex forcing bound**: on a finite graph `G`, if `u ≠ w` are each adjacent
to two `c`-bicolored vertices outside `{u, w}` under `c : G.Coloring (Fin 3)`, then
`G.kSudokuNumber 3 ≤ Fintype.card V - 2`. -/
theorem kSudokuNumber_three_le_card_sub_two_of_forced_pair {V : Type*} [Fintype V]
    {G : SimpleGraph V} (c : G.Coloring (Fin 3)) {u w u₁ u₂ w₁ w₂ : V} (huw : u ≠ w)
    (hadj_u₁ : G.Adj u u₁) (hadj_u₂ : G.Adj u u₂)
    (hu₁w : u₁ ≠ w) (hu₂w : u₂ ≠ w) (hcol_u : c u₁ ≠ c u₂)
    (hadj_w₁ : G.Adj w w₁) (hadj_w₂ : G.Adj w w₂)
    (hw₁u : w₁ ≠ u) (hw₂u : w₂ ≠ u) (hcol_w : c w₁ ≠ c w₂) :
    G.kSudokuNumber 3 ≤ Fintype.card V - 2 := by
  have hS := isKSudokuColoring_compl_pair_of_forced c hadj_u₁ hadj_u₂ hu₁w hu₂w hcol_u
    hadj_w₁ hadj_w₂ hw₁u hw₂u hcol_w
  have hcard : ({u, w} : Set V)ᶜ.ncard = Fintype.card V - 2 := by
    rw [Set.ncard_compl, Set.ncard_pair huw, Nat.card_eq_fintype_card]
  exact (kSudokuNumber_le_of_isKSudokuColoring hS).trans_eq hcard

/-- **Sequential `3`-vertex forcing**: if `c : G.Coloring (Fin 3)` is a proper `3`-coloring of `G`
such that `a` has neighbors `a₁, a₂ ∉ {b, d}` with `c a₁ ≠ c a₂`, `b` has neighbors `b₁, b₂ ≠ d`
with `c b₁ ≠ c b₂`, and `d` has neighbors `d₁, d₂` with `c d₁ ≠ c d₂`, then restricting `c` to
`{a, b, d}ᶜ` yields a `3`-Sudoku coloring of `G`. -/
theorem isKSudokuColoring_compl_triple_of_forced {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) {a b d a₁ a₂ b₁ b₂ d₁ d₂ : V}
    (hadj_a₁ : G.Adj a a₁) (hadj_a₂ : G.Adj a a₂)
    (ha₁b : a₁ ≠ b) (ha₁d : a₁ ≠ d) (ha₂b : a₂ ≠ b) (ha₂d : a₂ ≠ d)
    (hcol_a : c a₁ ≠ c a₂)
    (hadj_b₁ : G.Adj b b₁) (hadj_b₂ : G.Adj b b₂)
    (hb₁d : b₁ ≠ d) (hb₂d : b₂ ≠ d) (hcol_b : c b₁ ≠ c b₂)
    (hadj_d₁ : G.Adj d d₁) (hadj_d₂ : G.Adj d d₂) (hcol_d : c d₁ ≠ c d₂) :
    G.IsKSudokuColoring 3 (c.comap (Embedding.induce ({a, b, d} : Set V)ᶜ).toHom) := by
  let S : Set V := ({a, b, d} : Set V)ᶜ
  rw [isKSudokuColoring_iff]
  refine ⟨c, fun _ ↦ rfl, fun c' hc' ↦ DFunLike.ext _ _ fun v ↦ ?_⟩
  have ha : c' a = c a := by
    have ha₁S : a₁ ∈ S := by simp [S, (G.ne_of_adj hadj_a₁).symm, ha₁b, ha₁d]
    have ha₂S : a₂ ∈ S := by simp [S, (G.ne_of_adj hadj_a₂).symm, ha₂b, ha₂d]
    exact eq_of_adj_two_colors hadj_a₁ hadj_a₂ (hc' ⟨a₁, ha₁S⟩) (hc' ⟨a₂, ha₂S⟩) hcol_a
  have hstep_b : ∀ {x : V}, G.Adj b x → x ≠ d → c' x = c x := fun {x} hbx hxd ↦ by
    by_cases hxa : x = a
    · exact hxa ▸ ha
    · exact hc' ⟨x, by simp [hxa, (G.ne_of_adj hbx).symm, hxd]⟩
  have hb : c' b = c b :=
    eq_of_adj_two_colors hadj_b₁ hadj_b₂
      (hstep_b hadj_b₁ hb₁d) (hstep_b hadj_b₂ hb₂d) hcol_b
  have hstep_d : ∀ {x : V}, G.Adj d x → c' x = c x := fun {x} hdx ↦ by
    by_cases hxa : x = a
    · exact hxa ▸ ha
    · by_cases hxb : x = b
      · exact hxb ▸ hb
      · exact hc' ⟨x, by simp [hxa, hxb, (G.ne_of_adj hdx).symm]⟩
  have hd : c' d = c d :=
    eq_of_adj_two_colors hadj_d₁ hadj_d₂ (hstep_d hadj_d₁) (hstep_d hadj_d₂) hcol_d
  by_cases hva : v = a
  · exact hva ▸ ha
  · by_cases hvb : v = b
    · exact hvb ▸ hb
    · by_cases hvd : v = d
      · exact hvd ▸ hd
      · exact hc' ⟨v, by simp [hva, hvb, hvd]⟩

/-- **Sequential `3`-vertex forcing bound**: on a finite graph `G`, if three pairwise distinct
vertices `a, b, d : V` are sequentially forced under `c : G.Coloring (Fin 3)`, then
`G.kSudokuNumber 3 ≤ Fintype.card V - 3`. -/
theorem kSudokuNumber_three_le_card_sub_three_of_forced_triple {V : Type*} [Fintype V]
    {G : SimpleGraph V} (c : G.Coloring (Fin 3)) {a b d a₁ a₂ b₁ b₂ d₁ d₂ : V}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hadj_a₁ : G.Adj a a₁) (hadj_a₂ : G.Adj a a₂)
    (ha₁b : a₁ ≠ b) (ha₁d : a₁ ≠ d) (ha₂b : a₂ ≠ b) (ha₂d : a₂ ≠ d)
    (hcol_a : c a₁ ≠ c a₂)
    (hadj_b₁ : G.Adj b b₁) (hadj_b₂ : G.Adj b b₂)
    (hb₁d : b₁ ≠ d) (hb₂d : b₂ ≠ d) (hcol_b : c b₁ ≠ c b₂)
    (hadj_d₁ : G.Adj d d₁) (hadj_d₂ : G.Adj d d₂) (hcol_d : c d₁ ≠ c d₂) :
    G.kSudokuNumber 3 ≤ Fintype.card V - 3 := by
  have hS := isKSudokuColoring_compl_triple_of_forced c hadj_a₁ hadj_a₂ ha₁b ha₁d ha₂b ha₂d hcol_a
    hadj_b₁ hadj_b₂ hb₁d hb₂d hcol_b hadj_d₁ hadj_d₂ hcol_d
  have hcard : ({a, b, d} : Set V)ᶜ.ncard = Fintype.card V - 3 := by
    rw [Set.ncard_compl, Set.ncard_insert_of_notMem (by simp [hab, had]),
      Set.ncard_pair hbd, Nat.card_eq_fintype_card]
  exact (kSudokuNumber_le_of_isKSudokuColoring hS).trans_eq hcard

end ForcingLemmas

/-! ### 4. Residual Path-Complement and Path-Embedding Obstructions -/

section ResidualPathObstructions

/-- If the uncolored complement `G.induce Sᶜ` is isomorphic to a nonempty path `pathGraph m`
(`1 ≤ m`) and every uncolored vertex has at most one neighbor inside `S`, then `c₀` cannot be a
`3`-Sudoku coloring of `G`. -/
lemma not_isKSudokuColoring_three_of_iso_pathGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} {c₀ : (G.induce S).Coloring (Fin 3)}
    (hS : G.IsKSudokuColoring 3 c₀) {m : ℕ} (hm : 1 ≤ m) (e : G.induce Sᶜ ≃g pathGraph m)
    (huniq : ∀ x : (Sᶜ : Set V), ∀ w₁ ∈ S, ∀ w₂ ∈ S, G.Adj x.1 w₁ → G.Adj x.1 w₂ → w₁ = w₂) :
    False := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨c₁, hc₁⟩ := isExtendablePartialColoring_iff.mp hS.isExtendablePartialColoring
  have hcard : ∀ x : (Sᶜ : Set V),
      2 ≤ (G.availableColors Finset.univ S c₁ x.1).card := fun x ↦ by
    have hge := G.card_availableColors_ge Finset.univ S c₁ x.1
    have hle : ((G.neighborFinset x.1).filter (· ∈ S)).card ≤ 1 :=
      Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦
        huniq x w₁ (Finset.mem_filter.mp hw₁).2 w₂ (Finset.mem_filter.mp hw₂).2
          ((mem_neighborFinset G x.1 w₁).mp (Finset.mem_filter.mp hw₁).1)
          ((mem_neighborFinset G x.1 w₂).mp (Finset.mem_filter.mp hw₂).1)
    have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
    omega
  obtain ⟨c₂, hne, _, hagree⟩ :=
    exists_ne_coloring_of_iso_pathGraph (C := Finset.univ) (S := S) (c := c₁)
      (fun _ ↦ Finset.mem_univ _) hm e hcard
  exact hne (hS.eq_of_extends (fun x ↦ (hagree x).trans (hc₁ x)) hc₁)

/-- If an extendable `Fin 3`-coloring `c₀` on `S` omits an induced path `f : pathGraph k ↪g G`
(`1 ≤ k`) each of whose vertices has at most one neighbor outside `Set.range f`, then `c₀` is not
a `3`-Sudoku coloring of `G`. -/
lemma not_isKSudokuColoring_three_of_pathGraph_emb {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} {c₀ : (G.induce S).Coloring (Fin 3)}
    (hext : G.IsExtendablePartialColoring c₀) {k : ℕ} (hk : 1 ≤ k) (f : pathGraph k ↪g G)
    (hfS : ∀ i : Fin k, f i ∉ S)
    (hnb : ∀ (i : Fin k) (y₁ y₂ : V),
      y₁ ∉ Set.range f → y₂ ∉ Set.range f → G.Adj (f i) y₁ → G.Adj (f i) y₂ → y₁ = y₂) :
    ¬ G.IsKSudokuColoring 3 c₀ := by
  classical
  cases nonempty_fintype V
  intro hS
  obtain ⟨c, hc⟩ := isExtendablePartialColoring_iff.mp hext
  let S' : Set V := (Set.range f)ᶜ
  have hmem_i : ∀ i : Fin k, f i ∈ S'ᶜ := fun i ↦ Set.notMem_compl_iff.mpr ⟨i, rfl⟩
  let eSymm : pathGraph k ≃g G.induce S'ᶜ :=
    { toFun := fun i ↦ ⟨f i, hmem_i i⟩
      invFun := fun x ↦ (Set.notMem_compl_iff.mp x.2).choose
      left_inv := fun i ↦ f.injective (Set.notMem_compl_iff.mp (hmem_i i)).choose_spec
      right_inv := fun x ↦ Subtype.ext (Set.notMem_compl_iff.mp x.2).choose_spec
      map_rel_iff' := @fun i j ↦ f.map_rel_iff }
  have hcard : ∀ x : (S'ᶜ : Set V),
      2 ≤ (G.availableColors Finset.univ S' c x.1).card := by
    rintro ⟨w, hw⟩
    obtain ⟨i, rfl⟩ := Set.notMem_compl_iff.mp hw
    have hge := G.card_availableColors_ge Finset.univ S' c (f i)
    have hflt_le : ((G.neighborFinset (f i)).filter (· ∈ S')).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
      obtain ⟨h₁, hy₁S'⟩ := Finset.mem_filter.mp hy₁
      obtain ⟨h₂, hy₂S'⟩ := Finset.mem_filter.mp hy₂
      exact hnb i y₁ y₂ hy₁S' hy₂S' ((G.mem_neighborFinset _ _).mp h₁)
        ((G.mem_neighborFinset _ _).mp h₂)
    have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
    change 2 ≤ (G.availableColors Finset.univ S' c (f i)).card
    omega
  obtain ⟨c₂, hc₂_ne, _, hc₂_S'⟩ :=
    exists_ne_coloring_of_iso_pathGraph (C := Finset.univ) (S := S') (c := c)
      (fun _ ↦ Finset.mem_univ _) hk eSymm.symm hcard
  have hc₂ : ∀ z : S, c₂ z.1 = c₀ z := fun ⟨z, hz⟩ ↦ by
    have hzS' : z ∈ S' := by
      rintro ⟨i, rfl⟩
      exact hfS i hz
    exact (hc₂_S' ⟨z, hzS'⟩).trans (hc ⟨z, hz⟩)
  exact hc₂_ne (hS.eq_of_extends hc₂ hc)

end ResidualPathObstructions

end Papers.arxiv_2505_04920
