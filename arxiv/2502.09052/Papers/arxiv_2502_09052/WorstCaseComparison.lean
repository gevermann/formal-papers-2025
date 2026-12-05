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

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosSos
public import Papers.arxiv_2502_09052.Defs

import Papers.arxiv_2502_09052.ClassicalComparison
import Papers.arxiv_2502_09052.Theorem11
import Papers.arxiv_2502_09052.WorstCaseRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worst-Case Ratio Comparisons (Section 1.4)

This module formalizes the Section 1.4 comparison inequalities between worst-case bipartite Turán
ratios in Caro, Patkós, and Tuza (`arXiv:2502.09052`, `main.tex` lines 472–473), proved under
standard Lean axioms:

1. `gammaBCTree T ≤ gammaBTree T` for every tree `T` on a finite type with at least `3` vertices.
2. `gammaBC ≤ gammaB`.
3. `gammaBC ≤ 2 * gammaBToC`.
4. Under the explicit `Prop` hypothesis `(hES : SimpleGraph.ErdosSosConjecture)`:
   `T.extremalNumber (2 * n) ≤ (card W - 2) * n`, `gammaBCTree T ≤ gammaBToCTree T`, and
   `gammaBC ≤ gammaBToC`.

## Main declarations

- `Papers.arxiv_2502_09052.gammaBCTree_le_gammaBTree`: per-tree connected-to-unrestricted
  limsup inequality.
- `Papers.arxiv_2502_09052.gammaBC_le_gammaB`:
  worst-case inequality $\gamma_{b,c} \le \gamma_b$.
- `Papers.arxiv_2502_09052.gammaBC_le_two_mul_gammaBToC`: worst-case inequality
  $\gamma_{b,c} \le 2 \gamma_{b \leftrightarrow c}$.
- `Papers.arxiv_2502_09052.extremalNumber_two_mul_le_of_isTree_of_erdosSos`,
  `Papers.arxiv_2502_09052.gammaBCTree_le_gammaBToCTree_of_erdosSos`,
  `Papers.arxiv_2502_09052.gammaBC_le_gammaBToC_of_erdosSos`: Section 1.4 Erdős–Sós
  conditional implications.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.4
(lines 472–473).

## Formalization Notes

None.
-/

public section

open Filter Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Lightweight `[0, 2]` and `[0, 1]` Boundedness Helpers -/

section Helpers

private lemma gammaBTree_eventually_bounds {W : Type*} [Fintype W]
    (hW : 3 ≤ card W) {T : SimpleGraph W} (hT : T.IsTree) :
    (∀ᶠ (n : ℕ) in atTop, 0 ≤ (bipartiteExtremalNumberSymm n T : ℝ) /
      (((card W : ℝ) - 2) * (n : ℝ))) ∧
    (∀ᶠ (n : ℕ) in atTop, (bipartiteExtremalNumberSymm n T : ℝ) /
      (((card W : ℝ) - 2) * (n : ℝ)) ≤ 2) := by
  have hW_pos : (0 : ℝ) < (card W : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (card W : ℝ) := by exact_mod_cast hW
    linarith
  refine ⟨Eventually.of_forall fun _ ↦ by positivity,
    (eventually_ge_atTop (1 : ℕ)).mono fun (n : ℕ) hn1 ↦ ?_⟩
  rw [div_le_iff₀ (mul_pos hW_pos (Nat.cast_pos.mpr (by omega)))]
  have hgreed := bipartiteExtremalNumberSymm_le_two_mul_card_sub_two_mul hT (by omega) n
  have hreal : (bipartiteExtremalNumberSymm n T : ℝ) ≤ ((2 * (card W - 2) * n : ℕ) : ℝ) := by
    exact_mod_cast hgreed
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ card W)] at hreal
  push_cast at hreal
  linarith

private lemma gammaBCTree_eventually_bounds {W : Type*} [Fintype W]
    (hW : 3 ≤ card W) {T : SimpleGraph W} (hT : T.IsTree) :
    (∀ᶠ (n : ℕ) in atTop, 0 ≤ (bipartiteConnectedExtremalNumberSymm n T : ℝ) /
      (((card W : ℝ) - 2) * (n : ℝ))) ∧
    (∀ᶠ (n : ℕ) in atTop, (bipartiteConnectedExtremalNumberSymm n T : ℝ) /
      (((card W : ℝ) - 2) * (n : ℝ)) ≤ 2) := by
  have hW_pos : (0 : ℝ) < (card W : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (card W : ℝ) := by exact_mod_cast hW
    linarith
  refine ⟨Eventually.of_forall fun _ ↦ by positivity,
    (eventually_ge_atTop (1 : ℕ)).mono fun (n : ℕ) hn1 ↦ ?_⟩
  rw [div_le_iff₀ (mul_pos hW_pos (Nat.cast_pos.mpr (by omega)))]
  have hgreed := bipartiteExtremalNumberSymm_le_two_mul_card_sub_two_mul hT (by omega) n
  have hreal : (bipartiteConnectedExtremalNumberSymm n T : ℝ) ≤
      ((2 * (card W - 2) * n : ℕ) : ℝ) := by
    exact_mod_cast
      (bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber n n T).trans hgreed
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ card W)] at hreal
  push_cast at hreal
  linarith

private lemma gammaBToCTree_eventually_bounds {W : Type*} (T : SimpleGraph W) :
    (∀ᶠ (n : ℕ) in atTop,
      0 ≤ (bipartiteConnectedExtremalNumberSymm n T : ℝ) /
        (bipartiteExtremalNumberSymm n T : ℝ)) ∧
    (∀ᶠ (n : ℕ) in atTop,
      (bipartiteConnectedExtremalNumberSymm n T : ℝ) /
        (bipartiteExtremalNumberSymm n T : ℝ) ≤ 1) :=
  ⟨Eventually.of_forall fun _ ↦ by positivity, Eventually.of_forall fun n ↦ by
    by_cases h0 : bipartiteExtremalNumberSymm n T = 0
    · simp [h0]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
      exact_mod_cast bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber n n T⟩

private lemma gammaBTree_nonneg_le_two {W : Type*} [Fintype W]
    (hW : 3 ≤ card W) {T : SimpleGraph W} (hT : T.IsTree) :
    0 ≤ gammaBTree T ∧ gammaBTree T ≤ 2 :=
  ⟨limsup_nonneg_of_eventually (gammaBTree_eventually_bounds hW hT).1
      (gammaBTree_eventually_bounds hW hT).2,
    limsup_le_of_eventually (gammaBTree_eventually_bounds hW hT).1
      (gammaBTree_eventually_bounds hW hT).2⟩

private lemma gammaBCTree_nonneg_le_two {W : Type*} [Fintype W]
    (hW : 3 ≤ card W) {T : SimpleGraph W} (hT : T.IsTree) :
    0 ≤ gammaBCTree T ∧ gammaBCTree T ≤ 2 :=
  ⟨limsup_nonneg_of_eventually (gammaBCTree_eventually_bounds hW hT).1
      (gammaBCTree_eventually_bounds hW hT).2,
    limsup_le_of_eventually (gammaBCTree_eventually_bounds hW hT).1
      (gammaBCTree_eventually_bounds hW hT).2⟩

private lemma gammaBToCTree_nonneg_le_one {W : Type*} (T : SimpleGraph W) :
    0 ≤ gammaBToCTree T ∧ gammaBToCTree T ≤ 1 :=
  ⟨limsup_nonneg_of_eventually (gammaBToCTree_eventually_bounds T).1
      (gammaBToCTree_eventually_bounds T).2,
    limsup_le_of_eventually (gammaBToCTree_eventually_bounds T).1
      (gammaBToCTree_eventually_bounds T).2⟩

private lemma sInf_tree_bounds (φ : ∀ {m : ℕ}, SimpleGraph (Fin m) → ℝ) {B : ℝ}
    (hlo : ∀ {m : ℕ}, 3 ≤ m → ∀ (T : SimpleGraph (Fin m)), T.IsTree → 0 ≤ φ T)
    (hhi : ∀ {m : ℕ}, 3 ≤ m → ∀ (T : SimpleGraph (Fin m)), T.IsTree → φ T ≤ B)
    {k : ℕ} (hk : 3 ≤ k) :
    BddBelow { r : ℝ | ∃ T : TreeOfCardGe k, φ T.2.1 = r } ∧
    0 ≤ sInf { r : ℝ | ∃ T : TreeOfCardGe k, φ T.2.1 = r } ∧
    sInf { r : ℝ | ∃ T : TreeOfCardGe k, φ T.2.1 = r } ≤ B := by
  have hbdd : BddBelow { r : ℝ | ∃ T : TreeOfCardGe k, φ T.2.1 = r } :=
    ⟨0, by rintro r ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, rfl⟩; exact hlo (hk.trans hm_ge) T hT⟩
  have hmem : φ (pathGraph k) ∈ { r : ℝ | ∃ T : TreeOfCardGe k, φ T.2.1 = r } :=
    ⟨⟨k, ⟨pathGraph k, le_rfl, isTree_pathGraph.mpr (by omega)⟩⟩, rfl⟩
  refine ⟨hbdd, le_csInf ⟨φ (pathGraph k), hmem⟩ fun r ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, hEq⟩ ↦
      hEq ▸ hlo (hk.trans hm_ge) T hT,
    (csInf_le hbdd hmem).trans (hhi hk (pathGraph k) (isTree_pathGraph.mpr (by omega)))⟩

private lemma sInf_gammaBCTree_bounds {k : ℕ} (hk : 3 ≤ k) :
    BddBelow { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } ∧
    0 ≤ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } ∧
    sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } ≤ 2 :=
  sInf_tree_bounds (fun {_} T ↦ gammaBCTree T)
    (fun hm T hT ↦ (gammaBCTree_nonneg_le_two (by rw [Fintype.card_fin]; exact hm) hT).1)
    (fun hm T hT ↦ (gammaBCTree_nonneg_le_two (by rw [Fintype.card_fin]; exact hm) hT).2) hk

private lemma sInf_gammaBTree_bounds {k : ℕ} (hk : 3 ≤ k) :
    BddBelow { r : ℝ | ∃ T : TreeOfCardGe k, gammaBTree T.2.1 = r } ∧
    0 ≤ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBTree T.2.1 = r } ∧
    sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBTree T.2.1 = r } ≤ 2 :=
  sInf_tree_bounds (fun {_} T ↦ gammaBTree T)
    (fun hm T hT ↦ (gammaBTree_nonneg_le_two (by rw [Fintype.card_fin]; exact hm) hT).1)
    (fun hm T hT ↦ (gammaBTree_nonneg_le_two (by rw [Fintype.card_fin]; exact hm) hT).2) hk

private lemma sInf_gammaBToCTree_bounds {k : ℕ} (hk : 3 ≤ k) :
    BddBelow { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } ∧
    0 ≤ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } ∧
    sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } ≤ 1 :=
  sInf_tree_bounds (fun {_} T ↦ gammaBToCTree T)
    (fun _ T _ ↦ (gammaBToCTree_nonneg_le_one T).1)
    (fun _ T _ ↦ (gammaBToCTree_nonneg_le_one T).2) hk

end Helpers

/-! ### 2. Section 1.4 Comparison Theorems -/

section Comparisons

/-- **Section 1.4 per-tree comparison (`main.tex` line 472)**: for every tree `T` on at least `3`
vertices, `gammaBCTree T ≤ gammaBTree T`. -/
theorem gammaBCTree_le_gammaBTree {W : Type*} [Fintype W] (hW : 3 ≤ Fintype.card W)
    {T : SimpleGraph W} (hT : T.IsTree) :
    gammaBCTree T ≤ gammaBTree T := by
  have hW_nn : (0 : ℝ) ≤ (card W : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (card W : ℝ) := by exact_mod_cast hW
    linarith
  have hle : ∀ n : ℕ,
      (bipartiteConnectedExtremalNumberSymm n T : ℝ) / (((card W : ℝ) - 2) * (n : ℝ)) ≤
        (bipartiteExtremalNumberSymm n T : ℝ) / (((card W : ℝ) - 2) * (n : ℝ)) := fun n ↦ by
    apply div_le_div_of_nonneg_right _ (mul_nonneg hW_nn (Nat.cast_nonneg n))
    exact_mod_cast bipartiteConnectedExtremalNumber_le_bipartiteExtremalNumber n n T
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      (bipartiteConnectedExtremalNumberSymm n T : ℝ) / (((card W : ℝ) - 2) * (n : ℝ))) :=
    ⟨0, (gammaBCTree_eventually_bounds hW hT).1⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      (bipartiteExtremalNumberSymm n T : ℝ) / (((card W : ℝ) - 2) * (n : ℝ))) :=
    ⟨2, (gammaBTree_eventually_bounds hW hT).2⟩
  exact limsup_le_limsup (Eventually.of_forall hle) hlo.isCoboundedUnder_le hbdd

/-- **Section 1.4 comparison (`main.tex` line 472)**: `gammaBC ≤ gammaB`. -/
theorem gammaBC_le_gammaB : gammaBC ≤ gammaB := by
  have hseq : ∀ᶠ (k : ℕ) in atTop,
      sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } ≤
        sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBTree T.2.1 = r } :=
    (eventually_ge_atTop (3 : ℕ)).mono fun (k : ℕ) hk ↦
      le_csInf ⟨gammaBTree (pathGraph k),
        ⟨k, ⟨pathGraph k, le_rfl, isTree_pathGraph.mpr (by omega)⟩⟩, rfl⟩
        fun r ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, hEq⟩ ↦ by
          subst hEq
          have hcard : 3 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
          exact (csInf_le (sInf_gammaBCTree_bounds hk).1 ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, rfl⟩).trans
            (gammaBCTree_le_gammaBTree hcard hT)
  have h_lo : IsBoundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r }) :=
    ⟨0, (eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦ (sInf_gammaBCTree_bounds hk).2.1⟩
  have h_hi : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBTree T.2.1 = r }) :=
    ⟨2, (eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦ (sInf_gammaBTree_bounds hk).2.2⟩
  exact liminf_le_liminf hseq h_lo h_hi.isCoboundedUnder_ge

/-- **Section 1.4 comparison (`main.tex` line 473)**: `gammaBC ≤ 2 * gammaBToC`. -/
theorem gammaBC_le_two_mul_gammaBToC : gammaBC ≤ 2 * gammaBToC := by
  have hseq : ∀ᶠ (k : ℕ) in atTop,
      sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } ≤
        2 * sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } :=
    (eventually_ge_atTop (3 : ℕ)).mono fun (k : ℕ) hk ↦ by
      rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
      refine le_csInf ⟨gammaBToCTree (pathGraph k),
        ⟨k, ⟨pathGraph k, le_rfl, isTree_pathGraph.mpr (by omega)⟩⟩, rfl⟩
        fun r ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, hEq⟩ ↦ ?_
      subst hEq
      rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
      exact (csInf_le (sInf_gammaBCTree_bounds hk).1 ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, rfl⟩).trans
        (gammaBCTree_le_two_mul_gammaBToCTree (hk.trans hm_ge) hT)
  have hu_lo : ∀ᶠ (k : ℕ) in atTop,
      0 ≤ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } :=
    (eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦ (sInf_gammaBToCTree_bounds hk).2.1
  have hu_hi : ∀ᶠ (k : ℕ) in atTop,
      sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } ≤ 1 :=
    (eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦ (sInf_gammaBToCTree_bounds hk).2.2
  have h_bdd_hi : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
      2 * sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r }) :=
    ⟨2, hu_hi.mono fun _ hk ↦ mul_le_of_le_one_right (by norm_num) hk⟩
  calc gammaBC ≤ liminf (fun k : ℕ ↦
        2 * sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r }) atTop :=
        liminf_le_liminf hseq
          ⟨0, (eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦ (sInf_gammaBCTree_bounds hk).2.1⟩
          h_bdd_hi.isCoboundedUnder_ge
    _ = 2 * gammaBToC :=
        liminf_const_mul_of_pos (B := 1) (by norm_num : (0 : ℝ) < 2) hu_lo hu_hi

/-- **Section 1.4 conditional classical tree bound (`main.tex` line 473)**: assuming
`SimpleGraph.ErdosSosConjecture`, `ex(2n, T) ≤ (|W| - 2) * n` for every tree `T` on `W`
(`2 ≤ card W`). -/
theorem extremalNumber_two_mul_le_of_isTree_of_erdosSos
    (hES : SimpleGraph.ErdosSosConjecture)
    {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (hW : 2 ≤ Fintype.card W) (n : ℕ) :
    T.extremalNumber (2 * n) ≤ (Fintype.card W - 2) * n := by
  have h2 := SimpleGraph.two_mul_extremalNumber_le_of_isTree hES hT hW (2 * n)
  rw [show (Fintype.card W - 2) * (2 * n) = 2 * ((Fintype.card W - 2) * n) by ring] at h2
  omega

/-- **Section 1.4 conditional per-tree comparison (`main.tex` line 473)**: assuming
`SimpleGraph.ErdosSosConjecture`, `gammaBCTree T ≤ gammaBToCTree T` for every tree `T` on at
least `3` vertices. -/
theorem gammaBCTree_le_gammaBToCTree_of_erdosSos
    (hES : SimpleGraph.ErdosSosConjecture)
    {W : Type*} [Fintype W] (hW : 3 ≤ Fintype.card W)
    {T : SimpleGraph W} (hT : T.IsTree) :
    gammaBCTree T ≤ gammaBToCTree T := by
  classical
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      (bipartiteConnectedExtremalNumberSymm n T : ℝ) / (((card W : ℝ) - 2) * (n : ℝ))) :=
    ⟨0, (gammaBCTree_eventually_bounds hW hT).1⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      (bipartiteConnectedExtremalNumberSymm n T : ℝ) / (bipartiteExtremalNumberSymm n T : ℝ)) :=
    ⟨1, (gammaBToCTree_eventually_bounds T).2⟩
  refine limsup_le_limsup ?_ hlo.isCoboundedUnder_le hbdd
  refine (eventually_ge_atTop (card W + 1)).mono fun (n : ℕ) hn ↦ ?_
  have hedge : 2 ≤ #T.edgeFinset := by
    have hc := hT.card_edgeFinset
    omega
  have hdeg : ∀ w : W, T.degree w - 1 ≤ n := fun w ↦ by
    have hw := T.degree_lt_card_verts w
    omega
  have hex_nat : 0 < bipartiteExtremalNumberSymm n T := by
    have hlb := bipartiteExtremalNumberSymm_ge_self_of_two_le_edges hedge hdeg
    omega
  have hex_pos : (0 : ℝ) < (bipartiteExtremalNumberSymm n T : ℝ) :=
    Nat.cast_pos.mpr hex_nat
  have hupper : (bipartiteExtremalNumberSymm n T : ℝ) ≤ ((card W : ℝ) - 2) * (n : ℝ) := by
    have hnat : bipartiteExtremalNumberSymm n T ≤ (card W - 2) * n :=
      (bipartiteExtremalNumberSymm_le_extremalNumber n T).trans
        (extremalNumber_two_mul_le_of_isTree_of_erdosSos hES hT (by omega) n)
    have hreal : (bipartiteExtremalNumberSymm n T : ℝ) ≤ (((card W - 2) * n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ card W)] at hreal
    push_cast at hreal
    exact hreal
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hex_pos hupper

/-- **Section 1.4 conditional worst-case comparison (`main.tex` line 473)**: assuming
`SimpleGraph.ErdosSosConjecture`, `gammaBC ≤ gammaBToC`. -/
theorem gammaBC_le_gammaBToC_of_erdosSos
    (hES : SimpleGraph.ErdosSosConjecture) :
    gammaBC ≤ gammaBToC := by
  have hseq : ∀ᶠ (k : ℕ) in atTop,
      sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r } ≤
        sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r } :=
    (eventually_ge_atTop (3 : ℕ)).mono fun (k : ℕ) hk ↦
      le_csInf ⟨gammaBToCTree (pathGraph k),
        ⟨k, ⟨pathGraph k, le_rfl, isTree_pathGraph.mpr (by omega)⟩⟩, rfl⟩
        fun r ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, hEq⟩ ↦ by
          subst hEq
          have hcard : 3 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
          exact (csInf_le (sInf_gammaBCTree_bounds hk).1 ⟨⟨m, ⟨T, hm_ge, hT⟩⟩, rfl⟩).trans
            (gammaBCTree_le_gammaBToCTree_of_erdosSos hES hcard hT)
  have h_lo : IsBoundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBCTree T.2.1 = r }) :=
    ⟨0, (eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦ (sInf_gammaBCTree_bounds hk).2.1⟩
  have h_hi : IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ sInf { r : ℝ | ∃ T : TreeOfCardGe k, gammaBToCTree T.2.1 = r }) :=
    ⟨1, (eventually_ge_atTop (3 : ℕ)).mono fun _ hk ↦ (sInf_gammaBToCTree_bounds hk).2.2⟩
  exact liminf_le_liminf hseq h_lo h_hi.isCoboundedUnder_ge

end Comparisons

end Papers.arxiv_2502_09052
