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

public import Papers.arxiv_2505_04920.CliqueExtension

import Papers.arxiv_2505_04920.Forcing

/-!
# Connected $10$-Vertex Bipartite Counterexample to Clique-Apex Reverse Equality

Formalization under standard Lean axioms of a $10$-vertex, $14$-edge connected bipartite graph
`cliqueExtCounterexample` ($\chi(G) = \omega(G) = 2$) witnessing that attaching an apex vertex
joined to a maximum clique `{0, 5}` can strictly decrease the chromatic Sudoku number below
$\mathrm{sn}(G, 3)$:
- `kSudokuNumber_cliqueExtCounterexample_three`: `cliqueExtCounterexample.kSudokuNumber 3 = 4`.
- `chromaticSudokuNumber_attachGraph_cliqueExtCounterexample`:
  `(attachGraph ⊥ () {0, 5} cliqueExtCounterexample).chromaticSudokuNumber = 3`.
- `counterexample_cliqueExtension_chromaticSudokuNumber`: witnesses strict disequality `3 ≠ 4`
  against Theorem 3.6 and Corollary 3.7 of Nair, Lakshmanan S., and Arumugam (`arXiv:2505.04920v1`,
  `k-sudoku_number.tex`, lines 371--388).

## Main declarations

- `cliqueExtCounterexample`, `cliqueExtCounterexample_def`,
  `instDecidableRelCliqueExtCounterexampleAdj`, `connected_cliqueExtCounterexample`,
  `isBipartite_cliqueExtCounterexample`, `isNClique_cliqueExtCounterexample`,
  `chromaticNumber_cliqueExtCounterexample`, `cliqueNum_cliqueExtCounterexample`,
  `kSudokuNumber_cliqueExtCounterexample_three`,
  `chromaticSudokuNumber_attachGraph_cliqueExtCounterexample`,
  `counterexample_cliqueExtension_chromaticSudokuNumber`.

## Source correspondence

Witnesses the reverse-inequality counterexample for Theorem 3.6 and Corollary 3.7 of
`k-sudoku_number.tex` (`arXiv:2505.04920v1`, lines 371--388).

## Formalization Notes

Theorem 3.6 (lines 371--380) and Corollary 3.7 (lines 381--388) claim
$\mathrm{sn}(H) = \mathrm{sn}(G, \chi(G) + 1)$ whenever $\chi(G) = \omega(G)$ and $H$ joins a new
vertex $w$ to an $\omega(G)$-clique of $G$ (and in particular $\mathrm{sn}(H) = \mathrm{sn}(G, 3)$
when $G$ is bipartite and $w$ joins an edge of $G$). While $\mathrm{sn}(H) \le
\mathrm{sn}(G, \chi(G) + 1)$ holds in general, the reverse inequality fails on
`cliqueExtCounterexample` with maximum clique `{0, 5}`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

section Counterexample

/-- Connected `10`-vertex bipartite graph with bipartition `{0, 1, 2, 3, 4}` versus
`{5, 6, 7, 8, 9}` and `14` edges, witnessing strict inequality
`(attachGraph ⊥ () {0, 5} G).chromaticSudokuNumber = 3 < 4 = G.kSudokuNumber 3`. -/
def cliqueExtCounterexample : SimpleGraph (Fin 10) where
  Adj x y :=
    ((x.1 == 0 && (y.1 == 5 || y.1 == 7 || y.1 == 8)) ||
     (x.1 == 1 && (y.1 == 6 || y.1 == 7 || y.1 == 8)) ||
     (x.1 == 2 && (y.1 == 5 || y.1 == 6)) ||
     (x.1 == 3 && (y.1 == 6 || y.1 == 8 || y.1 == 9)) ||
     (x.1 == 4 && (y.1 == 6 || y.1 == 7 || y.1 == 9)) ||
     (y.1 == 0 && (x.1 == 5 || x.1 == 7 || x.1 == 8)) ||
     (y.1 == 1 && (x.1 == 6 || x.1 == 7 || x.1 == 8)) ||
     (y.1 == 2 && (x.1 == 5 || x.1 == 6)) ||
     (y.1 == 3 && (x.1 == 6 || x.1 == 8 || x.1 == 9)) ||
     (y.1 == 4 && (x.1 == 6 || x.1 == 7 || x.1 == 9))) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of adjacency in `cliqueExtCounterexample`. -/
lemma cliqueExtCounterexample_def (x y : Fin 10) :
    cliqueExtCounterexample.Adj x y ↔
      ((x.1 == 0 && (y.1 == 5 || y.1 == 7 || y.1 == 8)) ||
       (x.1 == 1 && (y.1 == 6 || y.1 == 7 || y.1 == 8)) ||
       (x.1 == 2 && (y.1 == 5 || y.1 == 6)) ||
       (x.1 == 3 && (y.1 == 6 || y.1 == 8 || y.1 == 9)) ||
       (x.1 == 4 && (y.1 == 6 || y.1 == 7 || y.1 == 9)) ||
       (y.1 == 0 && (x.1 == 5 || x.1 == 7 || x.1 == 8)) ||
       (y.1 == 1 && (x.1 == 6 || x.1 == 7 || x.1 == 8)) ||
       (y.1 == 2 && (x.1 == 5 || x.1 == 6)) ||
       (y.1 == 3 && (x.1 == 6 || x.1 == 8 || x.1 == 9)) ||
       (y.1 == 4 && (x.1 == 6 || x.1 == 7 || x.1 == 9))) = true := by
  unfold cliqueExtCounterexample; rfl

/-- Decidable adjacency instance for `cliqueExtCounterexample`. -/
instance instDecidableRelCliqueExtCounterexampleAdj : DecidableRel cliqueExtCounterexample.Adj :=
  fun x y ↦ decidable_of_iff _ (cliqueExtCounterexample_def x y).symm

private lemma fin10_cases (i : Fin 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  revert i; decide

private lemma cliqueExtAdj_zero (y : Fin 10) :
    cliqueExtCounterexample.Adj 0 y → y = 5 ∨ y = 7 ∨ y = 8 := by revert y; decide
private lemma cliqueExtAdj_one (y : Fin 10) :
    cliqueExtCounterexample.Adj 1 y → y = 6 ∨ y = 7 ∨ y = 8 := by revert y; decide
private lemma cliqueExtAdj_two (y : Fin 10) :
    cliqueExtCounterexample.Adj 2 y → y = 5 ∨ y = 6 := by revert y; decide
private lemma cliqueExtAdj_three (y : Fin 10) :
    cliqueExtCounterexample.Adj 3 y → y = 6 ∨ y = 8 ∨ y = 9 := by revert y; decide
private lemma cliqueExtAdj_four (y : Fin 10) :
    cliqueExtCounterexample.Adj 4 y → y = 6 ∨ y = 7 ∨ y = 9 := by revert y; decide
private lemma cliqueExtAdj_five (y : Fin 10) :
    cliqueExtCounterexample.Adj 5 y → y = 0 ∨ y = 2 := by revert y; decide
private lemma cliqueExtAdj_six (y : Fin 10) :
    cliqueExtCounterexample.Adj 6 y → y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by revert y; decide
private lemma cliqueExtAdj_seven (y : Fin 10) :
    cliqueExtCounterexample.Adj 7 y → y = 0 ∨ y = 1 ∨ y = 4 := by revert y; decide
private lemma cliqueExtAdj_eight (y : Fin 10) :
    cliqueExtCounterexample.Adj 8 y → y = 0 ∨ y = 1 ∨ y = 3 := by revert y; decide
private lemma cliqueExtAdj_nine (y : Fin 10) :
    cliqueExtCounterexample.Adj 9 y → y = 3 ∨ y = 4 := by revert y; decide

/-- `cliqueExtCounterexample` is connected. -/
theorem connected_cliqueExtCounterexample : cliqueExtCounterexample.Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨0, fun x ↦ ?_⟩
  have h05 : cliqueExtCounterexample.Reachable 0 5 := Adj.reachable (by decide)
  have h07 : cliqueExtCounterexample.Reachable 0 7 := Adj.reachable (by decide)
  have h08 : cliqueExtCounterexample.Reachable 0 8 := Adj.reachable (by decide)
  have h01 : cliqueExtCounterexample.Reachable 0 1 := h07.trans (Adj.reachable (by decide))
  have h03 : cliqueExtCounterexample.Reachable 0 3 := h08.trans (Adj.reachable (by decide))
  rcases fin10_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    [exact Reachable.refl 0; exact h01; exact h05.trans (Adj.reachable (by decide)); exact h03;
     exact h07.trans (Adj.reachable (by decide)); exact h05;
     exact h01.trans (Adj.reachable (by decide)); exact h07; exact h08;
     exact h03.trans (Adj.reachable (by decide))]

/-- `cliqueExtCounterexample` is bipartite. -/
theorem isBipartite_cliqueExtCounterexample : cliqueExtCounterexample.IsBipartite :=
  ⟨Coloring.mk (fun x ↦ if x.1 < 5 then 0 else 1) (by
    show ∀ ⦃x y : Fin 10⦄, cliqueExtCounterexample.Adj x y →
      (if x.1 < 5 then (0 : Fin 2) else 1) ≠ (if y.1 < 5 then 0 else 1)
    decide)⟩

/-- `{0, 5}` is a `2`-clique in `cliqueExtCounterexample`. -/
theorem isNClique_cliqueExtCounterexample :
    cliqueExtCounterexample.IsNClique 2 ({0, 5} : Finset (Fin 10)) :=
  (chromaticNumber_and_cliqueNum_of_isBipartite_of_adj isBipartite_cliqueExtCounterexample
    (by decide : cliqueExtCounterexample.Adj 0 5)).2.2

/-- The chromatic number of `cliqueExtCounterexample` is `2`. -/
theorem chromaticNumber_cliqueExtCounterexample : cliqueExtCounterexample.chromaticNumber = 2 :=
  (chromaticNumber_and_cliqueNum_of_isBipartite_of_adj isBipartite_cliqueExtCounterexample
    (by decide : cliqueExtCounterexample.Adj 0 5)).1

/-- The clique number of `cliqueExtCounterexample` is `2`. -/
theorem cliqueNum_cliqueExtCounterexample : cliqueExtCounterexample.cliqueNum = 2 :=
  (chromaticNumber_and_cliqueNum_of_isBipartite_of_adj isBipartite_cliqueExtCounterexample
    (by decide : cliqueExtCounterexample.Adj 0 5)).2.1

private def mkCliqueExtColoring (f : Fin 10 → Fin 3)
    (h : f 0 ≠ f 5 ∧ f 0 ≠ f 7 ∧ f 0 ≠ f 8 ∧ f 1 ≠ f 6 ∧ f 1 ≠ f 7 ∧ f 1 ≠ f 8 ∧
      f 2 ≠ f 5 ∧ f 2 ≠ f 6 ∧ f 3 ≠ f 6 ∧ f 3 ≠ f 8 ∧ f 3 ≠ f 9 ∧
      f 4 ≠ f 6 ∧ f 4 ≠ f 7 ∧ f 4 ≠ f 9) : cliqueExtCounterexample.Coloring (Fin 3) :=
  Coloring.mk f fun {x y} hxy ↦ by
    obtain ⟨h05, h07, h08, h16, h17, h18, h25, h26, h36, h38, h39, h46, h47, h49⟩ := h
    rcases fin10_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases cliqueExtAdj_zero y hxy with rfl | rfl | rfl <;> assumption
    · rcases cliqueExtAdj_one y hxy with rfl | rfl | rfl <;> assumption
    · rcases cliqueExtAdj_two y hxy with rfl | rfl <;> assumption
    · rcases cliqueExtAdj_three y hxy with rfl | rfl | rfl <;> assumption
    · rcases cliqueExtAdj_four y hxy with rfl | rfl | rfl <;> assumption
    · rcases cliqueExtAdj_five y hxy with rfl | rfl <;> exact Ne.symm ‹_›
    · rcases cliqueExtAdj_six y hxy with rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›
    · rcases cliqueExtAdj_seven y hxy with rfl | rfl | rfl <;> exact Ne.symm ‹_›
    · rcases cliqueExtAdj_eight y hxy with rfl | rfl | rfl <;> exact Ne.symm ‹_›
    · rcases cliqueExtAdj_nine y hxy with rfl | rfl <;> exact Ne.symm ‹_›

@[simp] private lemma mkCliqueExtColoring_apply (f : Fin 10 → Fin 3) (h) (i : Fin 10) :
    mkCliqueExtColoring f h i = f i := rfl

private def cliqueExtUpperColoring : cliqueExtCounterexample.Coloring (Fin 3) :=
  mkCliqueExtColoring
    (fun i ↦ match i.1 with | 0 | 1 | 2 | 4 => 2 | 3 | 5 | 7 => 1 | _ => 0) (by decide)

private def avoidTwo (x y : Fin 3) : Fin 3 :=
  if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else 2

private lemma avoidTwo_spec (x y : Fin 3) : avoidTwo x y ≠ x ∧ avoidTwo x y ≠ y := by
  revert x y; decide

private lemma forced_color {c : cliqueExtCounterexample.Coloring (Fin 3)} {v u₁ u₂ : Fin 10}
    {a b col : Fin 3} (hadj1 : cliqueExtCounterexample.Adj v u₁)
    (hadj2 : cliqueExtCounterexample.Adj v u₂) (hu1 : c u₁ = a) (hu2 : c u₂ = b)
    (hdistinct : a ≠ b ∧ a ≠ col ∧ b ≠ col) : c v = col :=
  fin_three_eq_of_ne_pair hdistinct.1
    (hu1 ▸ c.valid hadj1) (hu2 ▸ c.valid hadj2) hdistinct.2.1.symm hdistinct.2.2.symm

private lemma cliqueExt_unit_prop {c : cliqueExtCounterexample.Coloring (Fin 3)}
    (h0 : c 0 = 2) (h3 : c 3 = 1) (h5 : c 5 = 1) (h7 : c 7 = 1) :
    c = cliqueExtUpperColoring := by
  have h8 : c 8 = 0 := forced_color (by decide) (by decide) h0 h3 (by decide)
  have h1 : c 1 = 2 := forced_color (by decide) (by decide) h8 h7 (by decide)
  have h6 : c 6 = 0 := forced_color (by decide) (by decide) h1 h3 (by decide)
  have h2 : c 2 = 2 := forced_color (by decide) (by decide) h5 h6 (by decide)
  have h4 : c 4 = 2 := forced_color (by decide) (by decide) h6 h7 (by decide)
  have h9 : c 9 = 0 := forced_color (by decide) (by decide) h3 h4 (by decide)
  ext i
  rcases fin10_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    [exact congrArg Fin.val h0; exact congrArg Fin.val h1; exact congrArg Fin.val h2;
     exact congrArg Fin.val h3; exact congrArg Fin.val h4; exact congrArg Fin.val h5;
     exact congrArg Fin.val h6; exact congrArg Fin.val h7; exact congrArg Fin.val h8;
     exact congrArg Fin.val h9]

private lemma four_mem_contradiction {S : Set (Fin 10)} (hcard : S.ncard ≤ 3)
    {v₁ v₂ v₃ v₄ : Fin 10} (h1 : v₁ ∈ S) (h2 : v₂ ∈ S) (h3 : v₃ ∈ S) (h4 : v₄ ∈ S)
    (hne : v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄) : False := by
  have hsub : ({v₁, v₂, v₃, v₄} : Set (Fin 10)) ⊆ S := by
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
  rw [Set.ncard_insert_of_notMem (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Set.ncard_insert_of_notMem (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
    Set.ncard_pair hne.2.2.2.2.2] at hle
  omega

private lemma eq_triple_of_mem {S : Set (Fin 10)} (hcard : S.ncard ≤ 3)
    {v₁ v₂ v₃ : Fin 10} (h1 : v₁ ∈ S) (h2 : v₂ ∈ S) (h3 : v₃ ∈ S)
    (hne : v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃) : S = {v₁, v₂, v₃} := by
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite S)).symm
  · rintro x (rfl | rfl | rfl) <;> assumption
  · rw [Set.ncard_insert_of_notMem (by simp [hne.1, hne.2.1]), Set.ncard_pair hne.2.2]
    exact hcard

private lemma alt_coloring_contradiction {S : Set (Fin 10)}
    {c₀ : (cliqueExtCounterexample.induce S).Coloring (Fin 3)}
    (hS : cliqueExtCounterexample.IsKSudokuColoring 3 c₀)
    {c : cliqueExtCounterexample.Coloring (Fin 3)} (hc : ∀ x : S, c x.1 = c₀ x)
    (d : cliqueExtCounterexample.Coloring (Fin 3))
    (hagree : ∀ x ∈ S, d x = c x) {w : Fin 10} (hdiff : d w ≠ c w) : False :=
  hdiff (DFunLike.congr_fun (hS.eq_of_extends (fun z ↦ (hagree z.1 z.2).trans (hc z)) hc) w)

private lemma triple_alt_contradiction {S : Set (Fin 10)}
    {c₀ : (cliqueExtCounterexample.induce S).Coloring (Fin 3)}
    (hS : cliqueExtCounterexample.IsKSudokuColoring 3 c₀)
    {c : cliqueExtCounterexample.Coloring (Fin 3)} (hc : ∀ x : S, c x.1 = c₀ x)
    {v₁ v₂ v₃ w : Fin 10} (hSeq : S = {v₁, v₂, v₃})
    (d : cliqueExtCounterexample.Coloring (Fin 3))
    (h1 : d v₁ = c v₁) (h2 : d v₂ = c v₂) (h3 : d v₃ = c v₃) (hw : d w ≠ c w) : False := by
  refine alt_coloring_contradiction hS hc d ?_ hw
  rw [hSeq]
  rintro x (rfl | rfl | rfl) <;> assumption

private lemma neighbors_eq_helper {c : cliqueExtCounterexample.Coloring (Fin 3)} :
    ((c 5 = 1 ∧ c 7 = 1 ∧ c 8 = 1) → ∀ u, cliqueExtCounterexample.Adj 0 u → c u = 1) ∧
    (∀ b, (c 6 = b ∧ c 7 = b ∧ c 8 = b) → ∀ u, cliqueExtCounterexample.Adj 1 u → c u = b) ∧
    ((c 5 = 1 ∧ c 6 = 1) → ∀ u, cliqueExtCounterexample.Adj 2 u → c u = 1) ∧
    (∀ b, (c 6 = b ∧ c 8 = b ∧ c 9 = b) → ∀ u, cliqueExtCounterexample.Adj 3 u → c u = b) ∧
    (∀ b, (c 6 = b ∧ c 7 = b ∧ c 9 = b) → ∀ u, cliqueExtCounterexample.Adj 4 u → c u = b) ∧
    ((c 0 = 0 ∧ c 2 = 0) → ∀ u, cliqueExtCounterexample.Adj 5 u → c u = 0) ∧
    (∀ b, (c 1 = b ∧ c 2 = b ∧ c 3 = b ∧ c 4 = b) →
      ∀ u, cliqueExtCounterexample.Adj 6 u → c u = b) ∧
    ((c 0 = 0 ∧ c 1 = 0 ∧ c 4 = 0) → ∀ u, cliqueExtCounterexample.Adj 7 u → c u = 0) ∧
    ((c 0 = 0 ∧ c 1 = 0 ∧ c 3 = 0) → ∀ u, cliqueExtCounterexample.Adj 8 u → c u = 0) ∧
    (∀ b, (c 3 = b ∧ c 4 = b) → ∀ u, cliqueExtCounterexample.Adj 9 u → c u = b) :=
  ⟨fun ⟨_, _, _⟩ u hu ↦ by rcases cliqueExtAdj_zero u hu with rfl | rfl | rfl <;> assumption,
   fun _ ⟨_, _, _⟩ u hu ↦ by rcases cliqueExtAdj_one u hu with rfl | rfl | rfl <;> assumption,
   fun ⟨_, _⟩ u hu ↦ by rcases cliqueExtAdj_two u hu with rfl | rfl <;> assumption,
   fun _ ⟨_, _, _⟩ u hu ↦ by rcases cliqueExtAdj_three u hu with rfl | rfl | rfl <;> assumption,
   fun _ ⟨_, _, _⟩ u hu ↦ by rcases cliqueExtAdj_four u hu with rfl | rfl | rfl <;> assumption,
   fun ⟨_, _⟩ u hu ↦ by rcases cliqueExtAdj_five u hu with rfl | rfl <;> assumption,
   fun _ ⟨_, _, _, _⟩ u hu ↦ by
     rcases cliqueExtAdj_six u hu with rfl | rfl | rfl | rfl <;> assumption,
   fun ⟨_, _, _⟩ u hu ↦ by rcases cliqueExtAdj_seven u hu with rfl | rfl | rfl <;> assumption,
   fun ⟨_, _, _⟩ u hu ↦ by rcases cliqueExtAdj_eight u hu with rfl | rfl | rfl <;> assumption,
   fun _ ⟨_, _⟩ u hu ↦ by rcases cliqueExtAdj_nine u hu with rfl | rfl <;> assumption⟩

private lemma not_ncard_le_three_case_c6_zero {S : Set (Fin 10)} (hcard : S.ncard ≤ 3)
    {c₀ : (cliqueExtCounterexample.induce S).Coloring (Fin 3)}
    (hS : cliqueExtCounterexample.IsKSudokuColoring 3 c₀)
    {c : cliqueExtCounterexample.Coloring (Fin 3)} (hc : ∀ x : S, c x.1 = c₀ x)
    (h25 : (2 : Fin 10) ∈ S ∨ (5 : Fin 10) ∈ S)
    (hc0 : c 0 = 0) (hc5 : c 5 = 1) (hc6 : c 6 = 0) : False := by
  have hc7_ne0 : c 7 ≠ 0 := hc0 ▸ (c.valid (by decide : cliqueExtCounterexample.Adj 0 7)).symm
  have hc8_ne0 : c 8 ≠ 0 := hc0 ▸ (c.valid (by decide : cliqueExtCounterexample.Adj 0 8)).symm
  have hc1_ne0 : c 1 ≠ 0 := hc6 ▸ c.valid (by decide : cliqueExtCounterexample.Adj 1 6)
  have hc1_ne7 : c 1 ≠ c 7 := c.valid (by decide : cliqueExtCounterexample.Adj 1 7)
  have hc1_ne8 : c 1 ≠ c 8 := c.valid (by decide : cliqueExtCounterexample.Adj 1 8)
  have hc2 : c 2 = 2 := forced_color (by decide) (by decide) hc5 hc6 (by decide)
  rcases (by omega : c 7 = 1 ∨ c 7 = 2) with hc7 | hc7 <;>
    rcases (by omega : c 8 = 1 ∨ c 8 = 2) with hc8 | hc8
  · have hc1 : c 1 = 2 := by omega
    have hc3 : c 3 = 2 := forced_color (by decide) (by decide) hc6 hc8 (by decide)
    have hc4 : c 4 = 2 := forced_color (by decide) (by decide) hc6 hc7 (by decide)
    have hm0 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.1 ⟨hc5, hc7, hc8⟩)
    have hm6 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.2.2.2.2.2.2.1 2 ⟨hc1, hc2, hc3, hc4⟩)
    have hm9 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 2 ⟨hc3, hc4⟩)
    rw [eq_triple_of_mem hcard hm0 hm6 hm9 (by decide)] at h25
    revert h25; decide
  · omega
  · omega
  · have hc1 : c 1 = 1 := by omega
    have hc3 : c 3 = 1 := forced_color (by decide) (by decide) hc6 hc8 (by decide)
    have hc4 : c 4 = 1 := forced_color (by decide) (by decide) hc6 hc7 (by decide)
    have hm9 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 1 ⟨hc3, hc4⟩)
    have hc9_ne1 : c 9 ≠ 1 := hc3 ▸ (c.valid (by decide : cliqueExtCounterexample.Adj 3 9)).symm
    have h078 : (0 : Fin 10) ∈ S ∨ (7 : Fin 10) ∈ S ∨ (8 : Fin 10) ∈ S := by
      by_contra hnone; push Not at hnone
      let d := mkCliqueExtColoring
        (fun i ↦ match i.1 with | 0 | 2 => 2 | 1 | 3 | 4 | 5 => 1 | 9 => c 9 | _ => 0)
        (by rcases (by omega : c 9 = 0 ∨ c 9 = 2) with h9 | h9 <;> rw [h9] <;> decide)
      refine alt_coloring_contradiction hS hc d (fun x hx ↦ ?_) (w := 0) (by simp [d, hc0])
      rcases fin10_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        [exact absurd hx hnone.1; simp [d, hc1]; simp [d, hc2]; simp [d, hc3]; simp [d, hc4];
         simp [d, hc5]; simp [d, hc6]; exact absurd hx hnone.2.1; exact absurd hx hnone.2.2;
         simp [d]]
    have hc9_cases : c 9 = 0 ∨ c 9 = 2 := by omega
    rcases h25 with hm2 | hm5
    · rcases h078 with hm0 | hm7 | hm8
      · have hSeq := eq_triple_of_mem hcard hm0 hm2 hm9 (by decide)
        rcases hc9_cases with hc9 | hc9
        · exact triple_alt_contradiction hS hc hSeq (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 1 | 9 => 0 | 2 | 3 | 4 => 2 | _ => 1) (by decide))
            hc0.symm hc2.symm hc9.symm (w := 6) (by simp [hc6])
        · exact triple_alt_contradiction hS hc hSeq (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 1 | 3 | 4 => 0 | 5 | 6 => 1 | _ => 2) (by decide))
            hc0.symm hc2.symm hc9.symm (w := 6) (by simp [hc6])
      · have hSeq := eq_triple_of_mem hcard hm2 hm7 hm9 (by decide)
        rcases hc9_cases with hc9 | hc9
        · exact triple_alt_contradiction hS hc hSeq (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 1 | 3 | 4 => 1 | 2 | 7 => 2 | _ => 0) (by decide))
            hc2.symm hc7.symm hc9.symm (w := 5) (by simp [hc5])
        · exact triple_alt_contradiction hS hc hSeq (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 1 | 3 | 4 => 0 | 5 | 6 | 8 => 1 | _ => 2) (by decide))
            hc2.symm hc7.symm hc9.symm (w := 6) (by simp [hc6])
      · have hSeq := eq_triple_of_mem hcard hm2 hm8 hm9 (by decide)
        rcases hc9_cases with hc9 | hc9
        · exact triple_alt_contradiction hS hc hSeq (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 1 | 3 | 4 => 1 | 2 | 8 => 2 | _ => 0) (by decide))
            hc2.symm hc8.symm hc9.symm (w := 5) (by simp [hc5])
        · exact triple_alt_contradiction hS hc hSeq (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 1 | 3 | 4 => 0 | 5 | 6 | 7 => 1 | _ => 2) (by decide))
            hc2.symm hc8.symm hc9.symm (w := 6) (by simp [hc6])
    · have hsubS : S ⊆ {0, 5, 7, 8, 9} := by
        rcases h078 with hm0 | hm7 | hm8
        · rw [eq_triple_of_mem hcard hm0 hm5 hm9 (by decide)]
          rintro x (rfl | rfl | rfl) <;> simp
        · rw [eq_triple_of_mem hcard hm5 hm7 hm9 (by decide)]
          rintro x (rfl | rfl | rfl) <;> simp
        · rw [eq_triple_of_mem hcard hm5 hm8 hm9 (by decide)]
          rintro x (rfl | rfl | rfl) <;> simp
      rcases hc9_cases with hc9 | hc9
      · let d := mkCliqueExtColoring
          (fun i ↦ match i.1 with | 0 | 1 | 2 | 9 => 0 | 3 | 4 | 5 => 1 | _ => 2) (by decide)
        refine alt_coloring_contradiction hS hc d (fun x hx ↦ ?_) (w := 2) (by simp [d, hc2])
        rcases hsubS hx with rfl | rfl | rfl | rfl | rfl <;> simp [d, hc0, hc5, hc7, hc8, hc9]
      · let d := mkCliqueExtColoring
          (fun i ↦ match i.1 with | 0 | 1 | 2 | 3 | 4 => 0 | 5 => 1 | _ => 2) (by decide)
        refine alt_coloring_contradiction hS hc d (fun x hx ↦ ?_) (w := 2) (by simp [d, hc2])
        rcases hsubS hx with rfl | rfl | rfl | rfl | rfl <;> simp [d, hc0, hc5, hc7, hc8, hc9]

private lemma not_ncard_le_three_case_c6_one {S : Set (Fin 10)} (hcard : S.ncard ≤ 3)
    {c₀ : (cliqueExtCounterexample.induce S).Coloring (Fin 3)}
    (hS : cliqueExtCounterexample.IsKSudokuColoring 3 c₀)
    {c : cliqueExtCounterexample.Coloring (Fin 3)} (hc : ∀ x : S, c x.1 = c₀ x)
    (hc0 : c 0 = 0) (hc5 : c 5 = 1) (hc6 : c 6 = 1) : False := by
  have hm2 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
    (neighbors_eq_helper.2.2.1 ⟨hc5, hc6⟩)
  have hc7_ne0 : c 7 ≠ 0 := hc0 ▸ (c.valid (by decide : cliqueExtCounterexample.Adj 0 7)).symm
  have hc8_ne0 : c 8 ≠ 0 := hc0 ▸ (c.valid (by decide : cliqueExtCounterexample.Adj 0 8)).symm
  have hc1_ne1 : c 1 ≠ 1 := hc6 ▸ c.valid (by decide : cliqueExtCounterexample.Adj 1 6)
  have hc2_ne1 : c 2 ≠ 1 := hc6 ▸ c.valid (by decide : cliqueExtCounterexample.Adj 2 6)
  rcases (by omega : c 7 = 1 ∨ c 7 = 2) with hc7 | hc7 <;>
    rcases (by omega : c 8 = 1 ∨ c 8 = 2) with hc8 | hc8
  · have hm0 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.1 ⟨hc5, hc7, hc8⟩)
    have hm1 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.2.1 1 ⟨hc6, hc7, hc8⟩)
    have hSeq := eq_triple_of_mem hcard hm0 hm1 hm2 (by decide)
    have hc34_ne : c 3 ≠ c 4 := fun heq ↦ four_mem_contradiction hcard hm0 hm1 hm2
      (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 (c 3) ⟨rfl, heq.symm⟩)) (by decide)
    let d : cliqueExtCounterexample.Coloring (Fin 3) :=
      mkCliqueExtColoring
        (fun i ↦ match i.1 with | 0 | 3 | 4 => 0 | 1 => c 1 | 2 => c 2 | _ => 1)
        (by
          rcases (by omega : c 1 = 0 ∨ c 1 = 2) with h1 | h1 <;>
            rcases (by omega : c 2 = 0 ∨ c 2 = 2) with h2 | h2 <;> rw [h1, h2] <;> decide)
    by_cases hc30 : c 3 = 0
    · exact triple_alt_contradiction hS hc hSeq d hc0.symm rfl rfl (w := 4)
        (Ne.symm fun h ↦ hc34_ne (hc30.trans h.symm))
    · exact triple_alt_contradiction hS hc hSeq d hc0.symm rfl rfl (w := 3) (Ne.symm hc30)
  · have hc1 : c 1 = 0 := forced_color (by decide) (by decide) hc6 hc8 (by decide)
    have hc3 : c 3 = 0 := forced_color (by decide) (by decide) hc6 hc8 (by decide)
    have hm8 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.2.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc3⟩)
    have hc4_ne1 : c 4 ≠ 1 := hc6 ▸ c.valid (by decide : cliqueExtCounterexample.Adj 4 6)
    rcases (by omega : c 4 = 0 ∨ c 4 = 2) with hc4 | hc4
    · exact four_mem_contradiction hcard hm2
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc4⟩))
        hm8
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 0 ⟨hc3, hc4⟩))
        (by decide)
    · have hc9 : c 9 = 1 := forced_color (by decide) (by decide) hc3 hc4 (by decide)
      have hm4 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.2.1 1 ⟨hc6, hc7, hc9⟩)
      rcases (by omega : c 2 = 0 ∨ c 2 = 2) with hc2 | hc2
      · exact four_mem_contradiction hcard hm2 hm4
          (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
            (neighbors_eq_helper.2.2.2.2.2.1 ⟨hc0, hc2⟩))
          hm8 (by decide)
      · exact triple_alt_contradiction hS hc (eq_triple_of_mem hcard hm2 hm4 hm8 (by decide))
          (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 1 | 3 => 1 | 2 | 4 | 8 => 2 | _ => 0) (by decide))
          hc2.symm hc4.symm hc8.symm (w := 5) (by simp [hc5])
  · have hc1 : c 1 = 0 := forced_color (by decide) (by decide) hc6 hc7 (by decide)
    have hc4 : c 4 = 0 := forced_color (by decide) (by decide) hc6 hc7 (by decide)
    have hm7 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc4⟩)
    have hc3_ne1 : c 3 ≠ 1 := hc6 ▸ c.valid (by decide : cliqueExtCounterexample.Adj 3 6)
    rcases (by omega : c 3 = 0 ∨ c 3 = 2) with hc3 | hc3
    · exact four_mem_contradiction hcard hm2 hm7
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc3⟩))
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 0 ⟨hc3, hc4⟩))
        (by decide)
    · have hc9 : c 9 = 1 := forced_color (by decide) (by decide) hc3 hc4 (by decide)
      have hm3 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.1 1 ⟨hc6, hc8, hc9⟩)
      rcases (by omega : c 2 = 0 ∨ c 2 = 2) with hc2 | hc2
      · exact four_mem_contradiction hcard hm2 hm3
          (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
            (neighbors_eq_helper.2.2.2.2.2.1 ⟨hc0, hc2⟩))
          hm7 (by decide)
      · exact triple_alt_contradiction hS hc (eq_triple_of_mem hcard hm2 hm3 hm7 (by decide))
          (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 1 | 4 => 1 | 2 | 3 | 7 => 2 | _ => 0) (by decide))
          hc2.symm hc3.symm hc7.symm (w := 5) (by simp [hc5])
  · have hc1 : c 1 = 0 := forced_color (by decide) (by decide) hc6 hc7 (by decide)
    have hc3 : c 3 = 0 := forced_color (by decide) (by decide) hc6 hc8 (by decide)
    have hc4 : c 4 = 0 := forced_color (by decide) (by decide) hc6 hc7 (by decide)
    exact four_mem_contradiction hcard hm2
      (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc4⟩))
      (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc3⟩))
      (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 0 ⟨hc3, hc4⟩))
      (by decide)

private lemma not_ncard_le_three_case_c6_two {S : Set (Fin 10)} (hcard : S.ncard ≤ 3)
    {c₀ : (cliqueExtCounterexample.induce S).Coloring (Fin 3)}
    (hS : cliqueExtCounterexample.IsKSudokuColoring 3 c₀)
    {c : cliqueExtCounterexample.Coloring (Fin 3)} (hc : ∀ x : S, c x.1 = c₀ x)
    (hc0 : c 0 = 0) (hc5 : c 5 = 1) (hc6 : c 6 = 2) : False := by
  have hc2 : c 2 = 0 := forced_color (by decide) (by decide) hc5 hc6 (by decide)
  have hm5 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
    (neighbors_eq_helper.2.2.2.2.2.1 ⟨hc0, hc2⟩)
  have hc7_ne0 : c 7 ≠ 0 := hc0 ▸ (c.valid (by decide : cliqueExtCounterexample.Adj 0 7)).symm
  have hc8_ne0 : c 8 ≠ 0 := hc0 ▸ (c.valid (by decide : cliqueExtCounterexample.Adj 0 8)).symm
  have hc1_ne2 : c 1 ≠ 2 := hc6 ▸ c.valid (by decide : cliqueExtCounterexample.Adj 1 6)
  have hc3_ne2 : c 3 ≠ 2 := hc6 ▸ c.valid (by decide : cliqueExtCounterexample.Adj 3 6)
  have hc4_ne2 : c 4 ≠ 2 := hc6 ▸ c.valid (by decide : cliqueExtCounterexample.Adj 4 6)
  rcases (by omega : c 7 = 1 ∨ c 7 = 2) with hc7 | hc7 <;>
    rcases (by omega : c 8 = 1 ∨ c 8 = 2) with hc8 | hc8
  · have hc1 : c 1 = 0 := forced_color (by decide) (by decide) hc6 hc7 (by decide)
    have hc3 : c 3 = 0 := forced_color (by decide) (by decide) hc6 hc8 (by decide)
    have hc4 : c 4 = 0 := forced_color (by decide) (by decide) hc6 hc7 (by decide)
    exact four_mem_contradiction hcard
      (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc (neighbors_eq_helper.1 ⟨hc5, hc7, hc8⟩))
      hm5
      (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.2.2.2.1 0 ⟨hc1, hc2, hc3, hc4⟩))
      (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 0 ⟨hc3, hc4⟩))
      (by decide)
  · have hc1 : c 1 = 0 := forced_color (by decide) (by decide) hc6 hc7 (by decide)
    have hc4 : c 4 = 0 := forced_color (by decide) (by decide) hc6 hc7 (by decide)
    have hm7 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc4⟩)
    rcases (by omega : c 3 = 0 ∨ c 3 = 1) with hc3 | hc3
    · exact four_mem_contradiction hcard hm5 hm7
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc3⟩))
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 0 ⟨hc3, hc4⟩))
        (by decide)
    · have hc9 : c 9 = 2 := forced_color (by decide) (by decide) hc3 hc4 (by decide)
      have hm3 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.1 2 ⟨hc6, hc8, hc9⟩)
      exact triple_alt_contradiction hS hc (eq_triple_of_mem hcard hm3 hm5 hm7 (by decide))
          cliqueExtUpperColoring hc3.symm hc5.symm hc7.symm (w := 0)
          (by simp [cliqueExtUpperColoring, hc0])
  · have hc1 : c 1 = 0 := forced_color (by decide) (by decide) hc6 hc8 (by decide)
    have hc3 : c 3 = 0 := forced_color (by decide) (by decide) hc6 hc8 (by decide)
    have hm8 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.2.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc3⟩)
    rcases (by omega : c 4 = 0 ∨ c 4 = 1) with hc4 | hc4
    · exact four_mem_contradiction hcard hm5
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc4⟩))
        hm8
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 0 ⟨hc3, hc4⟩))
        (by decide)
    · have hc9 : c 9 = 2 := forced_color (by decide) (by decide) hc3 hc4 (by decide)
      have hm4 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.2.1 2 ⟨hc6, hc7, hc9⟩)
      exact triple_alt_contradiction hS hc (eq_triple_of_mem hcard hm4 hm5 hm8 (by decide))
          (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 1 | 2 | 3 => 2 | 4 | 5 | 8 => 1 | _ => 0) (by decide))
          hc4.symm hc5.symm hc8.symm (w := 0) (by simp [hc0])
  · have hm1 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
      (neighbors_eq_helper.2.1 2 ⟨hc6, hc7, hc8⟩)
    rcases (by omega : c 3 = 0 ∨ c 3 = 1) with hc3 | hc3 <;>
      rcases (by omega : c 4 = 0 ∨ c 4 = 1) with hc4 | hc4
    · have hm9 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 0 ⟨hc3, hc4⟩)
      have hc9_ne0 : c 9 ≠ 0 := hc3 ▸ (c.valid (by decide : cliqueExtCounterexample.Adj 3 9)).symm
      rcases (by omega : c 9 = 1 ∨ c 9 = 2) with hc9 | hc9
      · rcases (by omega : c 1 = 0 ∨ c 1 = 1) with hc1 | hc1
        · exact four_mem_contradiction hcard hm1 hm5
            (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
              (neighbors_eq_helper.2.2.2.2.2.2.2.1 ⟨hc0, hc1, hc4⟩))
            hm9 (by decide)
        · exact triple_alt_contradiction hS hc (eq_triple_of_mem hcard hm1 hm5 hm9 (by decide))
            (mkCliqueExtColoring
              (fun i ↦ match i.1 with | 0 | 2 | 3 | 4 => 2 | 1 | 5 | 9 => 1 | _ => 0) (by decide))
            hc1.symm hc5.symm hc9.symm (w := 0) (by simp [hc0])
      · exact four_mem_contradiction hcard hm1
          (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
            (neighbors_eq_helper.2.2.2.1 2 ⟨hc6, hc8, hc9⟩))
          hm5 hm9 (by decide)
    · have hc9 : c 9 = 2 := forced_color (by decide) (by decide) hc3 hc4 (by decide)
      exact four_mem_contradiction hcard hm1
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.1 2 ⟨hc6, hc8, hc9⟩))
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.2.1 2 ⟨hc6, hc7, hc9⟩))
        hm5 (by decide)
    · have hc9 : c 9 = 2 := forced_color (by decide) (by decide) hc3 hc4 (by decide)
      exact four_mem_contradiction hcard hm1
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.1 2 ⟨hc6, hc8, hc9⟩))
        (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
          (neighbors_eq_helper.2.2.2.2.1 2 ⟨hc6, hc7, hc9⟩))
        hm5 (by decide)
    · have hm9 := mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
        (neighbors_eq_helper.2.2.2.2.2.2.2.2.2 1 ⟨hc3, hc4⟩)
      have hc9_ne1 : c 9 ≠ 1 := hc3 ▸ (c.valid (by decide : cliqueExtCounterexample.Adj 3 9)).symm
      rcases (by omega : c 9 = 0 ∨ c 9 = 2) with hc9 | hc9
      · have hSeq := eq_triple_of_mem hcard hm1 hm5 hm9 (by decide)
        rcases (by omega : c 1 = 0 ∨ c 1 = 1) with hc1 | hc1
        · exact triple_alt_contradiction hS hc hSeq (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 1 | 2 | 9 => 0 | 3 | 4 => 2 | _ => 1) (by decide))
            hc1.symm hc5.symm hc9.symm (w := 6) (by simp [hc6])
        · exact triple_alt_contradiction hS hc hSeq (mkCliqueExtColoring
            (fun i ↦ match i.1 with | 0 | 6 | 9 => 0 | 1 | 3 | 4 | 5 => 1 | _ => 2) (by decide))
            hc1.symm hc5.symm hc9.symm (w := 6) (by simp [hc6])
      · exact four_mem_contradiction hcard hm1
          (mem_of_isKSudokuColoring_of_forall_adj_eq hS hc
            (neighbors_eq_helper.2.2.2.1 2 ⟨hc6, hc8, hc9⟩))
          hm5 hm9 (by decide)

/-- The `3`-Sudoku number of `cliqueExtCounterexample` is `4`. -/
theorem kSudokuNumber_cliqueExtCounterexample_three :
    cliqueExtCounterexample.kSudokuNumber 3 = 4 := by
  apply le_antisymm
  · let SG : Set (Fin 10) := {0, 3, 5, 7}
    have hSG : cliqueExtCounterexample.IsKSudokuColoring 3
        (cliqueExtUpperColoring.comap (Embedding.induce SG).toHom) := by
      rw [isKSudokuColoring_iff]
      refine ⟨cliqueExtUpperColoring, fun _ ↦ rfl, fun c' hc' ↦ ?_⟩
      exact cliqueExt_unit_prop
        (by simpa [cliqueExtUpperColoring] using hc' ⟨0, by simp [SG]⟩)
        (by simpa [cliqueExtUpperColoring] using hc' ⟨3, by simp [SG]⟩)
        (by simpa [cliqueExtUpperColoring] using hc' ⟨5, by simp [SG]⟩)
        (by simpa [cliqueExtUpperColoring] using hc' ⟨7, by simp [SG]⟩)
    have hle := kSudokuNumber_le_of_isKSudokuColoring hSG
    have hcard : SG.ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
        Set.ncard_pair (by decide)]
    exact hcard ▸ hle
  · rw [le_kSudokuNumber_iff (isBipartite_cliqueExtCounterexample.mono (by omega : 2 ≤ 3))]
    intro S c₀ hS
    by_contra hlt
    have hcard : S.ncard ≤ 3 := by omega
    obtain ⟨c_raw, hc_raw⟩ := isExtendablePartialColoring_iff.mp hS.isExtendablePartialColoring
    have hne05 : c_raw 0 ≠ c_raw 5 := c_raw.valid (by decide : cliqueExtCounterexample.Adj 0 5)
    let τ₁ := Equiv.swap (c_raw 0) 0
    let τ₂ := Equiv.swap (τ₁ (c_raw 5)) 1
    let σ := τ₁.trans τ₂
    have hτ₁_ne0 : τ₁ (c_raw 5) ≠ 0 := by
      have hne := τ₁.injective.ne hne05
      rw [Equiv.swap_apply_left] at hne
      exact hne.symm
    have hσ0 : σ (c_raw 0) = 0 := by
      change τ₂ (τ₁ (c_raw 0)) = 0
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hτ₁_ne0.symm (by decide)]
    have hσ5 : σ (c_raw 5) = 1 := by
      change τ₂ (τ₁ (c_raw 5)) = 1
      exact Equiv.swap_apply_left _ _
    let c₀' := (cliqueExtCounterexample.induce S).recolorOfEquiv σ c₀
    have hS' : cliqueExtCounterexample.IsKSudokuColoring 3 c₀' := hS.recolorOfEquiv σ
    let c := cliqueExtCounterexample.recolorOfEquiv σ c_raw
    have hc : ∀ x : S, c x.1 = c₀' x := fun x ↦ congrArg σ (hc_raw x)
    have hc0 : c 0 = 0 := hσ0
    have hc5 : c 5 = 1 := hσ5
    have h25 : (2 : Fin 10) ∈ S ∨ (5 : Fin 10) ∈ S := by
      by_contra hnot; push Not at hnot
      let a : Fin 3 := avoidTwo (c 2) (c 6)
      have ha2 : a ≠ c 2 := (avoidTwo_spec (c 2) (c 6)).1
      have ha6 : a ≠ c 6 := (avoidTwo_spec (c 2) (c 6)).2
      let b : Fin 3 := avoidTwo a (c 0)
      have hba : b ≠ a := (avoidTwo_spec a (c 0)).1
      have hb0 : b ≠ c 0 := (avoidTwo_spec a (c 0)).2
      let d : cliqueExtCounterexample.Coloring (Fin 3) :=
        Coloring.mk (fun z ↦ if z = 2 then a else if z = 5 then b else c z) fun {x y} hxy ↦ by
          by_cases hx2 : x = 2
          · subst hx2; rcases cliqueExtAdj_two y hxy with rfl | rfl
            · simp only [↓reduceIte, show ¬(5 : Fin 10) = 2 by decide]; exact hba.symm
            · simp only [↓reduceIte, show ¬(6 : Fin 10) = 2 by decide,
                show ¬(6 : Fin 10) = 5 by decide]; exact ha6
          · by_cases hy2 : y = 2
            · subst hy2; rcases cliqueExtAdj_two x hxy.symm with rfl | rfl
              · simp only [↓reduceIte, show ¬(5 : Fin 10) = 2 by decide]; exact hba
              · simp only [↓reduceIte, show ¬(6 : Fin 10) = 2 by decide,
                  show ¬(6 : Fin 10) = 5 by decide]; exact ha6.symm
            · by_cases hx5 : x = 5
              · subst hx5; rcases cliqueExtAdj_five y hxy with rfl | rfl
                · simp only [↓reduceIte, hx2, show ¬(0 : Fin 10) = 2 by decide,
                    show ¬(0 : Fin 10) = 5 by decide]; exact hb0
                · exact absurd rfl hy2
              · by_cases hy5 : y = 5
                · subst hy5; rcases cliqueExtAdj_five x hxy.symm with rfl | rfl
                  · simp only [↓reduceIte, show ¬(0 : Fin 10) = 2 by decide,
                      show ¬(0 : Fin 10) = 5 by decide, show ¬(5 : Fin 10) = 2 by decide]
                    exact hb0.symm
                  · exact absurd rfl hx2
                · simp [hx2, hy2, hx5, hy5, c.valid hxy]
      refine alt_coloring_contradiction hS' hc d (fun x hx ↦ ?_) (w := 2) ha2
      have hx2 : x ≠ 2 := fun h ↦ hnot.1 (h ▸ hx)
      have hx5 : x ≠ 5 := fun h ↦ hnot.2 (h ▸ hx)
      change (if x = 2 then a else if x = 5 then b else c x) = c x
      simp [hx2, hx5]
    rcases (by omega : c 6 = 0 ∨ c 6 = 1 ∨ c 6 = 2) with hc6 | hc6 | hc6
    · exact not_ncard_le_three_case_c6_zero hcard hS' hc h25 hc0 hc5 hc6
    · exact not_ncard_le_three_case_c6_one hcard hS' hc hc0 hc5 hc6
    · exact not_ncard_le_three_case_c6_two hcard hS' hc hc0 hc5 hc6

/-- Adding a new vertex joined to `{0, 5}` in `cliqueExtCounterexample` yields a graph whose
chromatic Sudoku number is `3`. -/
theorem chromaticSudokuNumber_attachGraph_cliqueExtCounterexample :
    (attachGraph (⊥ : SimpleGraph Unit) () ({0, 5} : Set (Fin 10))
      cliqueExtCounterexample).chromaticSudokuNumber = 3 := by
  let H := attachGraph (⊥ : SimpleGraph Unit) () ({0, 5} : Set (Fin 10)) cliqueExtCounterexample
  apply le_antisymm
  · have hχH : H.chromaticNumber = (3 : ℕ) := by
      simpa [H] using chromaticNumber_attachGraph_clique chromaticNumber_cliqueExtCounterexample
        isNClique_cliqueExtCounterexample
    rw [chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq hχH]
    let C : H.Coloring (Fin 3) :=
      Coloring.mk (Sum.elim (fun _ ↦ 0) cliqueExtUpperColoring) fun {p q} hpq ↦ by
        rcases p with ⟨⟨⟩⟩ | x <;> rcases q with ⟨⟨⟩⟩ | y
        · exact False.elim hpq
        · rcases hpq.2 with rfl | rfl <;> decide
        · rcases hpq.2 with rfl | rfl <;> decide
        · exact cliqueExtUpperColoring.valid hpq
    let SH : Set (Unit ⊕ Fin 10) := {Sum.inl (), Sum.inr 3, Sum.inr 7}
    have hSH : H.IsKSudokuColoring 3 (C.comap (Embedding.induce SH).toHom) := by
      rw [isKSudokuColoring_iff]
      refine ⟨C, fun _ ↦ rfl, fun C' hC' ↦ DFunLike.ext _ _ fun p ↦ ?_⟩
      have hw : C' (.inl ()) = 0 := hC' ⟨.inl (), by simp [SH]⟩
      have h3 : C' (.inr 3) = 1 := hC' ⟨.inr 3, by simp [SH]⟩
      have h7 : C' (.inr 7) = 1 := hC' ⟨.inr 7, by simp [SH]⟩
      have h0 : C' (.inr 0) = 2 := fin_three_eq_of_ne_pair (by decide : (0 : Fin 3) ≠ 1)
        (hw ▸ (C'.valid (show H.Adj (.inl ()) (.inr 0) by simp [H])).symm)
        (h7 ▸ C'.valid (show H.Adj (.inr 0) (.inr 7) from
          (by decide : cliqueExtCounterexample.Adj 0 7)))
        (by decide) (by decide)
      have h5 : C' (.inr 5) = 1 := fin_three_eq_of_ne_pair (by decide : (0 : Fin 3) ≠ 2)
        (hw ▸ (C'.valid (show H.Adj (.inl ()) (.inr 5) by simp [H])).symm)
        (h0 ▸ (C'.valid (show H.Adj (.inr 0) (.inr 5) from
          (by decide : cliqueExtCounterexample.Adj 0 5))).symm)
        (by decide) (by decide)
      have hc'_eq : C'.comap (attachGraphInrEmb (⊥ : SimpleGraph Unit) ()
          ({0, 5} : Set (Fin 10)) cliqueExtCounterexample).toHom = cliqueExtUpperColoring :=
        cliqueExt_unit_prop h0 h3 h5 h7
      rcases p with ⟨⟨⟩⟩ | x <;> [exact hw; exact DFunLike.congr_fun hc'_eq x]
    have hle := kSudokuNumber_le_of_isKSudokuColoring hSH
    have hcard : SH.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    exact hcard ▸ hle
  · have h := kSudokuNumber_three_le_chromaticSudokuNumber_attachGraph_edge_add_one
      isBipartite_cliqueExtCounterexample (by decide : cliqueExtCounterexample.Adj 0 5)
    rw [kSudokuNumber_cliqueExtCounterexample_three] at h
    omega

/-- Counterexample witnessing that for a connected bipartite graph `G` (`χ(G) = ω(G) = 2`) and a
maximum clique `{0, 5}` of size `ω(G)`, joining a new vertex to `{0, 5}` can strictly decrease the
chromatic Sudoku number below `G.kSudokuNumber (G.chromaticNumber.toNat + 1)`. -/
theorem counterexample_cliqueExtension_chromaticSudokuNumber :
    cliqueExtCounterexample.Connected ∧
      cliqueExtCounterexample.IsBipartite ∧
      cliqueExtCounterexample.chromaticNumber = cliqueExtCounterexample.cliqueNum ∧
      cliqueExtCounterexample.IsNClique cliqueExtCounterexample.cliqueNum
        ({0, 5} : Finset (Fin 10)) ∧
      (attachGraph (⊥ : SimpleGraph Unit) () ({0, 5} : Set (Fin 10))
        cliqueExtCounterexample).chromaticSudokuNumber ≠
          cliqueExtCounterexample.kSudokuNumber 3 := by
  refine ⟨connected_cliqueExtCounterexample, isBipartite_cliqueExtCounterexample, ?_, ?_, ?_⟩
  · simp [chromaticNumber_cliqueExtCounterexample, cliqueNum_cliqueExtCounterexample]
  · rw [cliqueNum_cliqueExtCounterexample]
    exact isNClique_cliqueExtCounterexample
  · rw [chromaticSudokuNumber_attachGraph_cliqueExtCounterexample,
      kSudokuNumber_cliqueExtCounterexample_three]
    decide

end Counterexample

end Papers.arxiv_2505_04920
