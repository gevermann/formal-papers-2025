module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxi Nie, Yibo Ren, Hehui Wu,
   "Decomposition of Cliques into $k$-Star-Forests", arXiv:2509.18567,
   https://arxiv.org/abs/2509.18567. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18567.LowerBounds
public import Papers.arxiv_2509_18567.Case12mAdd4

import Mathlib.Algebra.Order.Floor.Defs

/-!
# Concrete Counterexamples to Literal Claims and Diagrams in `arXiv:2509.18567`

This module formalizes (under standard Lean axioms) explicit, self-contained `SimpleGraph`
counterexamples documenting statement and diagram discrepancies in
`main.tex` (under all standing assumptions of the paper).

## Main declarations

- **Boundary counterexample for `F_2(3)`**:
  `Papers.arxiv_2509_18567.erratum_thm2Forest_three`.
- **Counterexample to broken-double-star uniqueness at `n = 4` (`t = 2`)**:
  `Papers.arxiv_2509_18567.counterexampleFour`,
  `Papers.arxiv_2509_18567.counterexampleFour_def`,
  `Papers.arxiv_2509_18567.counterexampleFour_zero`,
  `Papers.arxiv_2509_18567.counterexampleFour_one`,
  `Papers.arxiv_2509_18567.counterexampleFour_two`,
  `Papers.arxiv_2509_18567.erratum_brokenDoubleStar_four`.
- **Counterexample to broken-double-star uniqueness at `n = 8` (`t = 4`)**:
  `Papers.arxiv_2509_18567.bit8`,
  `Papers.arxiv_2509_18567.bit8_def`,
  `Papers.arxiv_2509_18567.bit8_eq_one_iff`,
  `Papers.arxiv_2509_18567.bit8_eq_zero_iff`,
  `Papers.arxiv_2509_18567.counterexampleEight`,
  `Papers.arxiv_2509_18567.counterexampleEight_def`,
  `Papers.arxiv_2509_18567.counterexampleEight_castSucc`,
  `Papers.arxiv_2509_18567.counterexampleEight_last`,
  `Papers.arxiv_2509_18567.erratum_brokenDoubleStar_eight`.
- **Counterexamples to literal Section 3 long-distance text and diagrams**:
  `Papers.arxiv_2509_18567.literalLongDistX00`,
  `Papers.arxiv_2509_18567.literalLongDistX00_def`,
  `Papers.arxiv_2509_18567.literalLongDistX10`,
  `Papers.arxiv_2509_18567.literalLongDistX10_def`,
  `Papers.arxiv_2509_18567.literalDiagramX00`,
  `Papers.arxiv_2509_18567.literalDiagramX00_def`,
  `Papers.arxiv_2509_18567.literalDiagramX10`,
  `Papers.arxiv_2509_18567.literalDiagramX10_def`,
  `Papers.arxiv_2509_18567.erratum_sec4Star_literal_failures`.

## Source correspondence

Corresponds to the source statements and diagrams in `main.tex`:
- `\label{thm:2-forest}` (lines 68–70): `erratum_thm2Forest_three`.
- `\label{thm:broken double star}` (lines 74–77): `erratum_brokenDoubleStar_four` (`n = 4`, `t = 2`)
  and `erratum_brokenDoubleStar_eight` (`n = 8`, `t = 4`).
- `\label{subsec:short-dist}` (lines 489–495), `\label{subsec:long-dist}` (line 539), and
  `\label{fig:long-distance-distribution}` (lines 626–651 and 687–691):
  `erratum_sec4Star_literal_failures`.

## Formalization Notes

- **Section 1, `\label{thm:2-forest}` (lines 68–70)**: The theorem claims `F_2(n) = \lceil 3n/4
  \rceil` for all `n ≥ 3`, whereas `F_2(3) = 2 < 3 = \lceil 9/4 \rceil`
  (`erratum_thm2Forest_three`).
- **Section 1, `\label{thm:broken double star}` (lines 74–77)**: The theorem claims that for any
  even `n = 2t`, every decomposition of `K_n` into `t + 1` star forests is isomorphic to the broken
  double star decomposition. This fails at `n = 4` (`t = 2`), where `K_4` admits the decomposition
  `K_{1,3} ⊔ K_{1,2} ⊔ K_2` with component counts `(1, 1, 1)` rather than `(2, 2, 2)`
  (`erratum_brokenDoubleStar_four`), and also fails at `n = 8` (`t = 4`) even though the component
  counts `(4, 2, 2, 2, 2)` are forced: flipping the orientation of the `(1, 3)` pair produces a
  valid edge-disjoint decomposition of `K_8` into `5` star forests not isomorphic to
  `brokenDoubleStar 4` (`erratum_brokenDoubleStar_eight`).
- **Section 3, `\label{subsec:long-dist}` (line 539) and
  `\label{fig:long-distance-distribution}` (lines 630–631, 649, 651)**:
  1. Line 539 writes the center `C_k(i+2)` instead of `C_k(i)` in `S_{X_{ki}}`, which together with
     `C_k(i)—C_k(i+2)` and `A_k(i+1)—C_k(i)` from line 493 creates a `4`-vertex path
     (`A_0(1)—C_0(0)—C_0(2)—B_1(0)` at `m = 2, k = 0, i = 0, l = 1` in `literalLongDistX00`, and
     `A_1(1)—C_1(0)—C_1(2)—B_2(0)` at `m = 3, k = 1, i = 0, j = 0, l = 2` in `literalLongDistX10`
     where both union ranges are nonempty).
  2. Under the paper's `(0, 1, 2, 3) = (t - 2, t - 1, t, t + 1)` diagram calibration (lines
     687–691), Diagram 2 (lines 649 and 651, `i = 1, m = 2, t = 0`, interpreting the `A_1(0)` cyan
     arrows as `S_{X_{0,0}}` per line 553) assigns `A_2(1)` to both `C_0(0)` and `A_1(0)`, forming
     the `P_5` `C_0(2)—C_0(0)—A_2(1)—A_1(0)—A_1(2)` (`literalDiagramX00`), and Diagram 1 (lines
     630–631 at `i = j = 1`) puts `B_0(1)—B_1(0)` (at `t = 1`) and `B_0(2)—C_1(0)` (at `t = 2`) in
     `S_{X_{1,0}}`, forming `P_5` paths `A_1(3)—A_1(0)—B_0(1)—B_1(0)—B_1(2)` and
     `A_1(3)—A_1(0)—B_0(2)—C_1(0)—C_1(2)` with lines 491–493 (`literalDiagramX10`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_18567

/-! ### 1. Boundary Counterexample for `F_2(3)` -/

/-- Counterexample showing `F_2(3) = 2 ≠ 3 = ⌈3 * 3 / 4⌉`, refuting the lower bound `n ≥ 3` in
`F_2(n) = ⌈3n / 4⌉`. -/
theorem erratum_thm2Forest_three :
    SimpleGraph.completeKStarForestNumber 2 3 = 2 ∧
      Nat.ceil ((3 * (3 : ℝ)) / 4) = 3 ∧
      SimpleGraph.completeKStarForestNumber 2 3 ≠ Nat.ceil ((3 * (3 : ℝ)) / 4) := by
  have hF : SimpleGraph.completeKStarForestNumber 2 3 = 2 :=
    completeKStarForestNumber_two_three_eq_two
  have hceil : Nat.ceil ((3 * (3 : ℝ)) / 4) = 3 := by
    refine le_antisymm (Nat.ceil_le.mpr ?_) ?_
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by decide : 3 * 3 ≤ 3 * 4)
    · by_contra hlt
      have hle : Nat.ceil ((3 * (3 : ℝ)) / 4) ≤ 2 := by omega
      have hreal : (3 * (3 : ℝ)) / 4 ≤ ((2 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
      rw [div_le_iff₀ (by positivity)] at hreal
      have hnat : 3 * 3 ≤ 2 * 4 := by exact_mod_cast hreal
      omega
  exact ⟨hF, hceil, by omega⟩

/-! ### 2. Counterexample to Broken Double Star Uniqueness at `n = 4` (`t = 2`) -/

/-- The `3`-forest decomposition `(K_{1,3}, K_{1,2}, K_2)` of `K_4`. -/
def counterexampleFour : Fin 3 → SimpleGraph (Fin 4)
  | 0 => SimpleGraph.starForestOfMap {0} (fun _ ↦ 0)
  | 1 => SimpleGraph.starForestOfMap {1} (fun x ↦ if x = 2 ∨ x = 3 then 1 else 0)
  | 2 => SimpleGraph.starForestOfMap {2} (fun x ↦ if x = 3 then 2 else 0)

/-- Definitional expansion of `counterexampleFour`. -/
lemma counterexampleFour_def (i : Fin 3) :
    counterexampleFour i = match i with
      | 0 => SimpleGraph.starForestOfMap {0} (fun _ ↦ 0)
      | 1 => SimpleGraph.starForestOfMap {1} (fun x ↦ if x = 2 ∨ x = 3 then 1 else 0)
      | 2 => SimpleGraph.starForestOfMap {2} (fun x ↦ if x = 3 then 2 else 0) := by
  fin_cases i <;> rfl

/-- Formula for `counterexampleFour` at index `0`. -/
lemma counterexampleFour_zero :
    counterexampleFour 0 = SimpleGraph.starForestOfMap {0} (fun _ ↦ 0) := by rfl

/-- Formula for `counterexampleFour` at index `1`. -/
lemma counterexampleFour_one :
    counterexampleFour 1 =
      SimpleGraph.starForestOfMap {1} (fun x ↦ if x = 2 ∨ x = 3 then 1 else 0) := by rfl

/-- Formula for `counterexampleFour` at index `2`. -/
lemma counterexampleFour_two :
    counterexampleFour 2 =
      SimpleGraph.starForestOfMap {2} (fun x ↦ if x = 3 then 2 else 0) := by rfl

private lemma ncard_nontrivialComponents_eq_one_of_single_star {V : Type*} {H : SimpleGraph V}
    (c l : V) (hcl : H.Adj c l) (hall : ∀ u v : V, H.Adj u v → u = c ∨ v = c) :
    H.nontrivialComponents.ncard = 1 := by
  have heq : H.nontrivialComponents = {H.connectedComponentMk c} := by
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨SimpleGraph.mem_nontrivialComponents_iff_exists_adj.mpr ⟨c, l, hcl, rfl⟩, ?_⟩
    intro C hC
    obtain ⟨u, v, huv, rfl⟩ := SimpleGraph.mem_nontrivialComponents_iff_exists_adj.mp hC
    rcases hall u v huv with rfl | rfl
    · rfl
    · exact SimpleGraph.ConnectedComponent.sound huv.reachable
  rw [heq, Set.ncard_singleton]

private lemma ncard_nontrivialComponents_eq_two_of_two_stars {V : Type*} {H : SimpleGraph V}
    (c₁ l₁ c₂ l₂ : V) (S₁ S₂ : Set V) (hdisj : Disjoint S₁ S₂)
    (hc₁ : c₁ ∈ S₁) (hc₂ : c₂ ∈ S₂) (hl₁ : l₁ ∈ S₁) (hl₂ : l₂ ∈ S₂)
    (hadj₁ : H.Adj c₁ l₁) (hadj₂ : H.Adj c₂ l₂)
    (hall : ∀ u v : V, H.Adj u v →
      ((u = c₁ ∧ v = l₁) ∨ (u = l₁ ∧ v = c₁)) ∨
      ((u = c₂ ∧ v = l₂) ∨ (u = l₂ ∧ v = c₂))) :
    H.nontrivialComponents.ncard = 2 := by
  have hwalk_S₁ : ∀ {x y : V}, H.Walk x y → x ∈ S₁ → y ∈ S₁ := by
    intro x y q hx
    induction q with
    | nil => exact hx
    | @cons a b d hab _ ih =>
      apply ih
      rcases hall a b hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hl₁
      · exact hc₁
      · exact absurd (Set.disjoint_left.mp hdisj hx hc₂) id
      · exact absurd (Set.disjoint_left.mp hdisj hx hl₂) id
  have hne : H.connectedComponentMk c₁ ≠ H.connectedComponentMk c₂ := by
    intro heq
    obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact heq
    exact Set.disjoint_left.mp hdisj (hwalk_S₁ q hc₁) hc₂
  have hset : H.nontrivialComponents = {H.connectedComponentMk c₁, H.connectedComponentMk c₂} := by
    ext C
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hC
      obtain ⟨u, v, huv, rfl⟩ := SimpleGraph.mem_nontrivialComponents_iff_exists_adj.mp hC
      rcases hall u v huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inl (SimpleGraph.ConnectedComponent.sound hadj₁.symm.reachable)
      · exact Or.inr rfl
      · exact Or.inr (SimpleGraph.ConnectedComponent.sound hadj₂.symm.reachable)
    · rintro (rfl | rfl)
      · exact SimpleGraph.mem_nontrivialComponents_iff_exists_adj.mpr ⟨c₁, l₁, hadj₁, rfl⟩
      · exact SimpleGraph.mem_nontrivialComponents_iff_exists_adj.mpr ⟨c₂, l₂, hadj₂, rfl⟩
  rw [hset, Set.ncard_pair hne]

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Counterexample at `n = 4` (`t = 2`): `counterexampleFour` is a pairwise edge-disjoint
decomposition of `K_4` into `3` star forests, each with `1` nontrivial star component, whereas
every forest of `brokenDoubleStar 2` has `2` nontrivial components, so `counterexampleFour` is
not isomorphic to `brokenDoubleStar 2`. -/
theorem erratum_brokenDoubleStar_four :
    (∀ i, (counterexampleFour i).IsStarForest) ∧
      (⨆ i, counterexampleFour i = ⊤) ∧
      Pairwise (fun i j ↦
        Disjoint (counterexampleFour i).edgeSet (counterexampleFour j).edgeSet) ∧
      (∀ i : Fin 3, (counterexampleFour i).nontrivialComponents.ncard = 1) ∧
      (∀ j : Fin 3, (brokenDoubleStar 2 j).nontrivialComponents.ncard = 2) ∧
      ¬ ∃ (e : Fin 4 ≃ Fin 4) (σ : Fin 3 ≃ Fin 3),
        ∀ i u v, (counterexampleFour i).Adj u v ↔ (brokenDoubleStar 2 (σ i)).Adj (e u) (e v) := by
  have hSF : ∀ i, (counterexampleFour i).IsStarForest := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [counterexampleFour_zero]
      exact (SimpleGraph.isKStarForest_starForestOfMap _ _).isStarForest
    · rw [counterexampleFour_one]
      exact (SimpleGraph.isKStarForest_starForestOfMap _ _).isStarForest
    · rw [counterexampleFour_two]
      exact (SimpleGraph.isKStarForest_starForestOfMap _ _).isStarForest
  have hSup : ⨆ i, counterexampleFour i = ⊤ := by
    ext u v
    rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact (counterexampleFour i).ne_of_adj hi
    · intro huv
      rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases v with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · exact ⟨0, by rw [counterexampleFour_zero, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact ⟨0, by rw [counterexampleFour_zero, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact ⟨0, by rw [counterexampleFour_zero, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact ⟨0, by rw [counterexampleFour_zero, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact absurd rfl huv
      · exact ⟨1, by rw [counterexampleFour_one, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact ⟨1, by rw [counterexampleFour_one, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact ⟨0, by rw [counterexampleFour_zero, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact ⟨1, by rw [counterexampleFour_one, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact absurd rfl huv
      · exact ⟨2, by rw [counterexampleFour_two, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact ⟨0, by rw [counterexampleFour_zero, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact ⟨1, by rw [counterexampleFour_one, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact ⟨2, by rw [counterexampleFour_two, SimpleGraph.starForestOfMap_adj]; decide⟩
      · exact absurd rfl huv
  have hDisj : Pairwise (fun i j ↦
      Disjoint (counterexampleFour i).edgeSet (counterexampleFour j).edgeSet) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v =>
      change (counterexampleFour i).Adj u v at hei
      change (counterexampleFour j).Adj u v at hej
      rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hij
        | (fin_cases u <;> fin_cases v <;>
            simp_all [counterexampleFour_zero, counterexampleFour_one, counterexampleFour_two])
  have hnc_ce : ∀ i : Fin 3, (counterexampleFour i).nontrivialComponents.ncard = 1 := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · refine ncard_nontrivialComponents_eq_one_of_single_star 0 1 ?_ ?_
      · rw [counterexampleFour_zero, SimpleGraph.starForestOfMap_adj]; decide
      · intro u v huv
        rw [counterexampleFour_zero, SimpleGraph.starForestOfMap_adj] at huv
        fin_cases u <;> fin_cases v <;> simp_all
    · refine ncard_nontrivialComponents_eq_one_of_single_star 1 2 ?_ ?_
      · rw [counterexampleFour_one, SimpleGraph.starForestOfMap_adj]; decide
      · intro u v huv
        rw [counterexampleFour_one, SimpleGraph.starForestOfMap_adj] at huv
        fin_cases u <;> fin_cases v <;> simp_all
    · refine ncard_nontrivialComponents_eq_one_of_single_star 2 3 ?_ ?_
      · rw [counterexampleFour_two, SimpleGraph.starForestOfMap_adj]; decide
      · intro u v huv
        rw [counterexampleFour_two, SimpleGraph.starForestOfMap_adj] at huv
        fin_cases u <;> fin_cases v <;> simp_all
  have hnc_bds : ∀ j : Fin 3, (brokenDoubleStar 2 j).nontrivialComponents.ncard = 2 := fun j ↦ by
    rcases fin3_cases j with rfl | rfl | rfl
    · change (brokenDoubleStar 2 (0 : Fin 2).castSucc).nontrivialComponents.ncard = 2
      rw [brokenDoubleStar_castSucc]
      refine ncard_nontrivialComponents_eq_two_of_two_stars 0 1 2 3 {0, 1} {2, 3}
        (Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by fin_cases x <;> simp_all)
        (by simp) (by simp) (by simp) (by simp)
        (by rw [SimpleGraph.starForestOfMap_adj]; decide)
        (by rw [SimpleGraph.starForestOfMap_adj]; decide) ?_
      intro u v huv
      rw [SimpleGraph.starForestOfMap_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all
    · change (brokenDoubleStar 2 (1 : Fin 2).castSucc).nontrivialComponents.ncard = 2
      rw [brokenDoubleStar_castSucc]
      refine ncard_nontrivialComponents_eq_two_of_two_stars 1 2 3 0 {1, 2} {3, 0}
        (Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by fin_cases x <;> simp_all)
        (by simp) (by simp) (by simp) (by simp)
        (by rw [SimpleGraph.starForestOfMap_adj]; decide)
        (by rw [SimpleGraph.starForestOfMap_adj]; decide) ?_
      intro u v huv
      rw [SimpleGraph.starForestOfMap_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all
    · change (brokenDoubleStar 2 (Fin.last 2)).nontrivialComponents.ncard = 2
      rw [brokenDoubleStar_last]
      refine ncard_nontrivialComponents_eq_two_of_two_stars 0 2 1 3 {0, 2} {1, 3}
        (Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by fin_cases x <;> simp_all)
        (by simp) (by simp) (by simp) (by simp)
        (by rw [SimpleGraph.starForestOfMap_adj]; decide)
        (by rw [SimpleGraph.starForestOfMap_adj]; decide) ?_
      intro u v huv
      rw [SimpleGraph.starForestOfMap_adj] at huv
      fin_cases u <;> fin_cases v <;> simp_all
  have hnot_iso : ¬ ∃ (e : Fin 4 ≃ Fin 4) (σ : Fin 3 ≃ Fin 3),
      ∀ i u v, (counterexampleFour i).Adj u v ↔ (brokenDoubleStar 2 (σ i)).Adj (e u) (e v) := by
    rintro ⟨e, σ, h⟩
    have hiso : counterexampleFour 0 ≃g brokenDoubleStar 2 (σ 0) :=
      { toEquiv := e
        map_rel_iff' := fun {u v} ↦ (h 0 u v).symm }
    have h1_ce : (counterexampleFour 0).IsKStarForest 1 := by
      rw [counterexampleFour_zero]
      exact SimpleGraph.isKStarForest_starForestOfMap_of_le _ _ (by decide)
    have h1_bds : (brokenDoubleStar 2 (σ 0)).IsKStarForest 1 :=
      (hiso.isKStarForest_iff 1).mp h1_ce
    have henc := h1_bds.encard_nontrivialComponents_le
    have hfin := Set.finite_of_encard_le_coe henc
    rw [← hfin.cast_ncard_eq] at henc
    have hle1 : (brokenDoubleStar 2 (σ 0)).nontrivialComponents.ncard ≤ 1 := Nat.cast_le.mp henc
    have heq2 := hnc_bds (σ 0)
    omega
  exact ⟨hSF, hSup, hDisj, hnc_ce, hnc_bds, hnot_iso⟩

/-! ### 3. Counterexample to Broken Double Star Uniqueness at `n = 8` (`t = 4`) -/

/-- Orientation bit table on `Fin 4 × Fin 4` flipping the `(1, 3)` pair relative to the
standard broken double star orientation. -/
def bit8 (i j : Fin 4) : Fin 2 :=
  if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0

/-- Definitional expansion of `bit8`. -/
lemma bit8_def (i j : Fin 4) :
    bit8 i j = if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0 := by rfl

/-- Evaluation of `bit8` on the flipped `(1, 3)` pair. -/
@[simp, grind =]
lemma bit8_eq_one_iff (i j : Fin 4) :
    bit8 i j = 1 ↔ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
  rw [bit8_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Evaluation of `bit8` off the flipped `(1, 3)` pair. -/
@[simp, grind =]
lemma bit8_eq_zero_iff (i j : Fin 4) :
    bit8 i j = 0 ↔ ¬ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) := by
  rw [bit8_def]
  split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- The `5`-forest decomposition of `K_8` on `Fin 4 × Fin 2` obtained by flipping the `(1, 3)`
orientation relative to the broken double star `brokenDoubleStar 4`. -/
def counterexampleEight : Fin 5 → SimpleGraph (Fin 4 × Fin 2) :=
  fun i ↦
    if h : i.val < 4 then
      let i' : Fin 4 := ⟨i.val, h⟩
      SimpleGraph.starForestOfMap {(i', 0), (i', 1)} fun p ↦
        if p.1 < i' then (i', if p.2 = bit8 p.1 i' then 1 else 0)
        else if i' < p.1 then (i', if p.2 = bit8 i' p.1 then 0 else 1)
        else (i', p.2)
    else
      SimpleGraph.starForestOfMap (Finset.univ.image fun k : Fin 4 ↦ (k, (0 : Fin 2)))
        fun p ↦ (p.1, (0 : Fin 2))

/-- Definitional expansion of `counterexampleEight`. -/
lemma counterexampleEight_def (i : Fin 5) :
    counterexampleEight i =
      if h : i.val < 4 then
        let i' : Fin 4 := ⟨i.val, h⟩
        SimpleGraph.starForestOfMap {(i', 0), (i', 1)} fun p ↦
          if p.1 < i' then (i', if p.2 = bit8 p.1 i' then 1 else 0)
          else if i' < p.1 then (i', if p.2 = bit8 i' p.1 then 0 else 1)
          else (i', p.2)
      else
        SimpleGraph.starForestOfMap (Finset.univ.image fun k : Fin 4 ↦ (k, (0 : Fin 2)))
          fun p ↦ (p.1, (0 : Fin 2)) := by rfl

/-- Formula for `counterexampleEight` at index `i.castSucc` (`i : Fin 4`). -/
lemma counterexampleEight_castSucc (i : Fin 4) :
    counterexampleEight i.castSucc =
      SimpleGraph.starForestOfMap {(i, 0), (i, 1)} fun p ↦
        if p.1 < i then (i, if p.2 = bit8 p.1 i then 1 else 0)
        else if i < p.1 then (i, if p.2 = bit8 i p.1 then 0 else 1)
        else (i, p.2) := by
  dsimp only [counterexampleEight]
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

/-- Formula for `counterexampleEight` at the matching index `Fin.last 4`. -/
lemma counterexampleEight_last :
    counterexampleEight (Fin.last 4) =
      SimpleGraph.starForestOfMap (Finset.univ.image fun k : Fin 4 ↦ (k, (0 : Fin 2)))
        fun p ↦ (p.1, (0 : Fin 2)) := by
  dsimp only [counterexampleEight]
  split_ifs with h
  · simp only [Fin.val_last, lt_self_iff_false] at h
  · rfl

private lemma fin2_ne_ite_self (s₁ s₂ b : Fin 2)
    (h₁ : s₁ = if s₂ = b then 0 else 1) (h₂ : s₂ = if s₁ = b then 1 else 0) : False := by
  revert s₁ s₂ b h₁ h₂
  decide

private lemma fin2_eq_ite_of_ne (s₁ s₂ b : Fin 2)
    (h : s₁ ≠ if s₂ = b then 0 else 1) : s₂ = if s₁ = b then 1 else 0 := by
  revert s₁ s₂ b h
  decide

private lemma counterexampleEight_castSucc_adj_of_lt {i a b : Fin 4} (hab : a < b)
    (s₁ s₂ : Fin 2) :
    (counterexampleEight i.castSucc).Adj (a, s₁) (b, s₂) ↔
      (i = a ∧ s₁ = if s₂ = bit8 a b then 0 else 1) ∨
      (i = b ∧ s₂ = if s₁ = bit8 a b then 1 else 0) := by
  rw [counterexampleEight_castSucc, SimpleGraph.starForestOfMap_adj]
  have hne : (a, s₁) ≠ (b, s₂) := fun h ↦ hab.ne (congrArg Prod.fst h)
  constructor
  · rintro ⟨_, h⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨⟨hai, _⟩ | ⟨hai, _⟩, _, hπ⟩ | ⟨⟨hbi, _⟩ | ⟨hbi, _⟩, _, hπ⟩
    · subst hai
      have hnb : ¬ b < a := not_lt_of_gt hab
      simp only [hnb, ↓reduceIte, hab, Prod.mk.injEq] at hπ
      exact Or.inl ⟨rfl, hπ.2.symm⟩
    · subst hai
      have hnb : ¬ b < a := not_lt_of_gt hab
      simp only [hnb, ↓reduceIte, hab, Prod.mk.injEq] at hπ
      exact Or.inl ⟨rfl, hπ.2.symm⟩
    · subst hbi
      simp only [hab, ↓reduceIte, Prod.mk.injEq] at hπ
      exact Or.inr ⟨rfl, hπ.2.symm⟩
    · subst hbi
      simp only [hab, ↓reduceIte, Prod.mk.injEq] at hπ
      exact Or.inr ⟨rfl, hπ.2.symm⟩
  · rintro (⟨rfl, hs₁⟩ | ⟨rfl, hs₂⟩)
    · refine ⟨hne, Or.inl ⟨?_, ?_, ?_⟩⟩
      · fin_cases s₁ <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨hba, _⟩ | ⟨hba, _⟩) <;> exact hab.ne hba.symm
      · have hnb : ¬ b < i := not_lt_of_gt hab
        simp [hnb, hab, hs₁]
    · refine ⟨hne, Or.inr ⟨?_, ?_, ?_⟩⟩
      · fin_cases s₂ <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨hai, _⟩ | ⟨hai, _⟩) <;> exact hab.ne hai
      · simp [hab, hs₂]

private lemma counterexampleEight_castSucc_fst_ne {i a b : Fin 4} {s₁ s₂ : Fin 2}
    (hadj : (counterexampleEight i.castSucc).Adj (a, s₁) (b, s₂)) : a ≠ b := by
  intro hab
  subst hab
  rw [counterexampleEight_castSucc, SimpleGraph.starForestOfMap_adj] at hadj
  rcases hadj.2 with ⟨haR, hbR, _⟩ | ⟨hbR, haR, _⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at haR hbR
    rcases haR with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_cases s₂ <;> simp at hbR
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at haR hbR
    rcases hbR with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_cases s₁ <;> simp at haR

private lemma counterexampleEight_last_adj_iff (a b : Fin 4) (s₁ s₂ : Fin 2) :
    (counterexampleEight (Fin.last 4)).Adj (a, s₁) (b, s₂) ↔ a = b ∧ s₁ ≠ s₂ := by
  rw [counterexampleEight_last, SimpleGraph.starForestOfMap_adj]
  constructor
  · rintro ⟨hne, ⟨_, _, hk⟩ | ⟨_, _, hk⟩⟩
    · have hab : a = b := (congrArg Prod.fst hk).symm
      exact ⟨hab, fun hs ↦ hne (Prod.ext hab hs)⟩
    · have hab : a = b := congrArg Prod.fst hk
      exact ⟨hab, fun hs ↦ hne (Prod.ext hab hs)⟩
  · rintro ⟨rfl, hne⟩
    have hs : (s₁ = 0 ∧ s₂ = 1) ∨ (s₁ = 1 ∧ s₂ = 0) := by
      fin_cases s₁ <;> fin_cases s₂ <;> simp_all
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp, Or.inl ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ?_, rfl⟩⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      rintro ⟨_, _, h⟩
      cases h
    · refine ⟨by simp, Or.inr ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ?_, rfl⟩⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      rintro ⟨_, _, h⟩
      cases h

private lemma counterexampleEight_unique {u v : Fin 4 × Fin 2} {i j : Fin 5}
    (hi : (counterexampleEight i).Adj u v) (hj : (counterexampleEight j).Adj u v) : i = j := by
  rcases u with ⟨a, s₁⟩
  rcases v with ⟨b, s₂⟩
  by_cases hi4 : i.val < 4 <;> by_cases hj4 : j.val < 4
  · have hieq : i = (⟨i.val, hi4⟩ : Fin 4).castSucc := Fin.ext rfl
    have hjeq : j = (⟨j.val, hj4⟩ : Fin 4).castSucc := Fin.ext rfl
    rw [hieq] at hi
    rw [hjeq] at hj
    have hne : a ≠ b := counterexampleEight_castSucc_fst_ne hi
    have hwlog : ∀ {x y : Fin 4} {sx sy : Fin 2} {k₁ k₂ : Fin 4}, x < y →
        (counterexampleEight k₁.castSucc).Adj (x, sx) (y, sy) →
        (counterexampleEight k₂.castSucc).Adj (x, sx) (y, sy) → k₁ = k₂ := by
      intro x y sx sy k₁ k₂ hxy hk₁ hk₂
      rw [counterexampleEight_castSucc_adj_of_lt hxy] at hk₁ hk₂
      rcases hk₁ with ⟨rfl, hs₁⟩ | ⟨rfl, hs₁⟩ <;> rcases hk₂ with ⟨rfl, hs₂⟩ | ⟨rfl, hs₂⟩
      · rfl
      · exact False.elim (fin2_ne_ite_self sx sy (bit8 _ _) hs₁ hs₂)
      · exact False.elim (fin2_ne_ite_self sx sy (bit8 _ _) hs₂ hs₁)
      · rfl
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact hieq.trans ((congrArg Fin.castSucc (hwlog hab hi hj)).trans hjeq.symm)
    · exact hieq.trans ((congrArg Fin.castSucc (hwlog hba hi.symm hj.symm)).trans hjeq.symm)
  · have hieq : i = (⟨i.val, hi4⟩ : Fin 4).castSucc := Fin.ext rfl
    have hjeq : j = Fin.last 4 := Fin.ext (by simp; omega)
    rw [hieq] at hi
    rw [hjeq] at hj
    rw [counterexampleEight_last_adj_iff] at hj
    exact absurd hj.1 (counterexampleEight_castSucc_fst_ne hi)
  · have hieq : i = Fin.last 4 := Fin.ext (by simp; omega)
    have hjeq : j = (⟨j.val, hj4⟩ : Fin 4).castSucc := Fin.ext rfl
    rw [hieq] at hi
    rw [hjeq] at hj
    rw [counterexampleEight_last_adj_iff] at hi
    exact absurd hi.1 (counterexampleEight_castSucc_fst_ne hj)
  · exact Fin.ext (by omega)

private lemma eq_of_mem_three_pairwise_ne {α : Type*}
    {v₁ v₂ v₃ a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a = v₁ ∨ a = v₂ ∨ a = v₃) (hb : b = v₁ ∨ b = v₂ ∨ b = v₃)
    (hc : c = v₁ ∨ c = v₂ ∨ c = v₃) :
    (a = v₁ ∧ (b = v₂ ∨ b = v₃) ∧ (c = v₂ ∨ c = v₃)) ∨
    (b = v₁ ∧ (a = v₂ ∨ a = v₃) ∧ (c = v₂ ∨ c = v₃)) ∨
    (c = v₁ ∧ (a = v₂ ∨ a = v₃) ∧ (b = v₂ ∨ b = v₃)) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> simp_all

private lemma brokenDoubleStar_four_last_unique_adj {v x y : Fin 8}
    (hx : (brokenDoubleStar 4 (Fin.last 4)).Adj v x)
    (hy : (brokenDoubleStar 4 (Fin.last 4)).Adj v y) : x = y := by
  rw [brokenDoubleStar_last, SimpleGraph.starForestOfMap_adj] at hx hy
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  rcases hx.2 with ⟨⟨k, hkv⟩, hnx, hπx⟩ | ⟨⟨k, _⟩, hnv₁, hπvx⟩ <;>
    rcases hy.2 with ⟨⟨l, hlv⟩, hny, hπy⟩ | ⟨⟨l, _⟩, hnv₂, hπvy⟩
  · have hx4 : 4 ≤ x.val := by
      by_contra hlt
      exact hnx ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩
    have hy4 : 4 ≤ y.val := by
      by_contra hlt
      exact hny ⟨⟨y.val, by omega⟩, Fin.ext rfl⟩
    have hpx := congrArg Fin.val (hπx.trans hπy.symm)
    simp only [hx4, hy4, ite_true] at hpx
    exact Fin.ext (by omega)
  · exact absurd ⟨k, hkv⟩ hnv₂
  · exact absurd ⟨l, hlv⟩ hnv₁
  · exact hπvx.symm.trans hπvy

private lemma brokenDoubleStar_four_center_case {i i' : Fin 4} {v v₁ v₂ v₃ a b c : Fin 8}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnb : ∀ x : Fin 8, (brokenDoubleStar 4 i.castSucc).Adj v x → x = v₁ ∨ x = v₂ ∨ x = v₃)
    (hadj₁₂ : (brokenDoubleStar 4 i'.castSucc).Adj v₁ v₂)
    (hadj₁₃ : (brokenDoubleStar 4 i'.castSucc).Adj v₁ v₃)
    (ha : (brokenDoubleStar 4 i.castSucc).Adj v a)
    (hb : (brokenDoubleStar 4 i.castSucc).Adj v b)
    (hc : (brokenDoubleStar 4 i.castSucc).Adj v c) :
    ∃ j' : Fin 5,
      ((brokenDoubleStar 4 j').Adj a b ∧ (brokenDoubleStar 4 j').Adj a c) ∨
      ((brokenDoubleStar 4 j').Adj b a ∧ (brokenDoubleStar 4 j').Adj b c) ∨
      ((brokenDoubleStar 4 j').Adj c a ∧ (brokenDoubleStar 4 j').Adj c b) := by
  rcases eq_of_mem_three_pairwise_ne hab hac hbc (hnb a ha) (hnb b hb) (hnb c hc) with
    ⟨rfl, hb', hc'⟩ | ⟨rfl, ha', hc'⟩ | ⟨rfl, ha', hb'⟩
  · refine ⟨i'.castSucc, Or.inl ⟨?_, ?_⟩⟩
    · rcases hb' with rfl | rfl <;> assumption
    · rcases hc' with rfl | rfl <;> assumption
  · refine ⟨i'.castSucc, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · rcases ha' with rfl | rfl <;> assumption
    · rcases hc' with rfl | rfl <;> assumption
  · refine ⟨i'.castSucc, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
    · rcases ha' with rfl | rfl <;> assumption
    · rcases hb' with rfl | rfl <;> assumption

private lemma brokenDoubleStar_four_degThree_pair_same_forest
    {j : Fin 5} {v a b c : Fin 8} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (brokenDoubleStar 4 j).Adj v a) (hb : (brokenDoubleStar 4 j).Adj v b)
    (hc : (brokenDoubleStar 4 j).Adj v c) :
    ∃ j' : Fin 5,
      ((brokenDoubleStar 4 j').Adj a b ∧ (brokenDoubleStar 4 j').Adj a c) ∨
      ((brokenDoubleStar 4 j').Adj b a ∧ (brokenDoubleStar 4 j').Adj b c) ∨
      ((brokenDoubleStar 4 j').Adj c a ∧ (brokenDoubleStar 4 j').Adj c b) := by
  by_cases hj : j.val < 4
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 4, j = i.castSucc := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    let R : Finset (Fin 8) := {⟨i.val, by omega⟩, ⟨i.val + 4, by omega⟩}
    by_cases hv : v ∈ R
    · rcases fin4_cases i with rfl | rfl | rfl | rfl
      · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · refine brokenDoubleStar_four_center_case hab hac hbc
            (i' := (1 : Fin 4)) (v₁ := 1) (v₂ := 2) (v₃ := 3) ?_ ?_ ?_ ha hb hc
          · intro x hx
            rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj] at hx
            revert x hx; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
        · refine brokenDoubleStar_four_center_case hab hac hbc
            (i' := (1 : Fin 4)) (v₁ := 5) (v₂ := 6) (v₃ := 7) ?_ ?_ ?_ ha hb hc
          · intro x hx
            rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj] at hx
            revert x hx; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
      · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · refine brokenDoubleStar_four_center_case hab hac hbc
            (i' := (2 : Fin 4)) (v₁ := 2) (v₂ := 3) (v₃ := 4) ?_ ?_ ?_ ha hb hc
          · intro x hx
            rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj] at hx
            revert x hx; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
        · refine brokenDoubleStar_four_center_case hab hac hbc
            (i' := (2 : Fin 4)) (v₁ := 6) (v₂ := 7) (v₃ := 0) ?_ ?_ ?_ ha hb hc
          · intro x hx
            rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj] at hx
            revert x hx; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
      · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · refine brokenDoubleStar_four_center_case hab hac hbc
            (i' := (3 : Fin 4)) (v₁ := 3) (v₂ := 4) (v₃ := 5) ?_ ?_ ?_ ha hb hc
          · intro x hx
            rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj] at hx
            revert x hx; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
        · refine brokenDoubleStar_four_center_case hab hac hbc
            (i' := (3 : Fin 4)) (v₁ := 7) (v₂ := 0) (v₃ := 1) ?_ ?_ ?_ ha hb hc
          · intro x hx
            rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj] at hx
            revert x hx; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
      · simp only [R, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · refine brokenDoubleStar_four_center_case hab hac hbc
            (i' := (0 : Fin 4)) (v₁ := 4) (v₂ := 5) (v₃ := 6) ?_ ?_ ?_ ha hb hc
          · intro x hx
            rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj] at hx
            revert x hx; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
        · refine brokenDoubleStar_four_center_case hab hac hbc
            (i' := (0 : Fin 4)) (v₁ := 0) (v₂ := 1) (v₃ := 2) ?_ ?_ ?_ ha hb hc
          · intro x hx
            rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj] at hx
            revert x hx; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
          · rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj]; decide
    · exfalso
      rw [brokenDoubleStar_castSucc, SimpleGraph.starForestOfMap_adj] at ha hb
      rcases ha.2 with ⟨hva, _⟩ | ⟨_, _, hπa⟩
      · exact hv hva
      · rcases hb.2 with ⟨hvb, _⟩ | ⟨_, _, hπb⟩
        · exact hv hvb
        · exact hab (hπa.symm.trans hπb)
  · have hjL : j = Fin.last 4 := Fin.ext (by simp; omega)
    rw [hjL] at ha hb
    exact absurd (brokenDoubleStar_four_last_unique_adj ha hb) hab

/-- Counterexample at `n = 8` (`t = 4`): `counterexampleEight` is a pairwise edge-disjoint
decomposition of `K_8` into `5` star forests that is not isomorphic to `brokenDoubleStar 4`. -/
theorem erratum_brokenDoubleStar_eight :
    (∀ i, (counterexampleEight i).IsStarForest) ∧
      (⨆ i, counterexampleEight i = ⊤) ∧
      Pairwise (fun i j ↦
        Disjoint (counterexampleEight i).edgeSet (counterexampleEight j).edgeSet) ∧
      ¬ ∃ (e : Fin 4 × Fin 2 ≃ Fin 8) (σ : Fin 5 ≃ Fin 5),
        ∀ i u v,
          (counterexampleEight i).Adj u v ↔ (brokenDoubleStar 4 (σ i)).Adj (e u) (e v) := by
  have hSF : ∀ i, (counterexampleEight i).IsStarForest := fun i ↦ by
    by_cases hi : i.val < 4
    · have hieq : i = (⟨i.val, hi⟩ : Fin 4).castSucc := Fin.ext rfl
      rw [hieq, counterexampleEight_castSucc]
      exact (SimpleGraph.isKStarForest_starForestOfMap _ _).isStarForest
    · have hieq : i = Fin.last 4 := Fin.ext (by simp; omega)
      rw [hieq, counterexampleEight_last]
      exact (SimpleGraph.isKStarForest_starForestOfMap _ _).isStarForest
  have hSup : ⨆ i, counterexampleEight i = ⊤ := by
    ext ⟨a, s₁⟩ ⟨b, s₂⟩
    rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ (counterexampleEight i).ne_of_adj hi, fun hne ↦ ?_⟩
    have hlt : ∀ {x y : Fin 4} {sx sy : Fin 2}, x < y →
        ∃ i : Fin 5, (counterexampleEight i).Adj (x, sx) (y, sy) := by
      intro x y sx sy hxy
      by_cases hs : sx = if sy = bit8 x y then 0 else 1
      · exact ⟨x.castSucc, (counterexampleEight_castSucc_adj_of_lt hxy sx sy).mpr
          (Or.inl ⟨rfl, hs⟩)⟩
      · exact ⟨y.castSucc, (counterexampleEight_castSucc_adj_of_lt hxy sx sy).mpr
          (Or.inr ⟨rfl, fin2_eq_ite_of_ne sx sy (bit8 x y) hs⟩)⟩
    by_cases hab : a = b
    · subst hab
      have hs : s₁ ≠ s₂ := fun h ↦ hne (congrArg (a, ·) h)
      exact ⟨Fin.last 4, (counterexampleEight_last_adj_iff a a s₁ s₂).mpr ⟨rfl, hs⟩⟩
    · rcases lt_or_gt_of_ne hab with h | h
      · exact hlt h
      · obtain ⟨i, hi⟩ := hlt h
        exact ⟨i, hi.symm⟩
  have hDisj : Pairwise (fun i j ↦
      Disjoint (counterexampleEight i).edgeSet (counterexampleEight j).edgeSet) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v => exact hij (counterexampleEight_unique hei hej)
  have hnot_iso : ¬ ∃ (e : Fin 4 × Fin 2 ≃ Fin 8) (σ : Fin 5 ≃ Fin 5),
      ∀ i u v, (counterexampleEight i).Adj u v ↔ (brokenDoubleStar 4 (σ i)).Adj (e u) (e v) := by
    rintro ⟨e, σ, h⟩
    have h01 : (counterexampleEight 0).Adj (0, 0) (1, 0) := by
      change (counterexampleEight (0 : Fin 4).castSucc).Adj (0, 0) (1, 0)
      rw [counterexampleEight_castSucc_adj_of_lt (by decide : (0 : Fin 4) < 1)]
      exact Or.inl ⟨rfl, by decide⟩
    have h02 : (counterexampleEight 0).Adj (0, 0) (2, 0) := by
      change (counterexampleEight (0 : Fin 4).castSucc).Adj (0, 0) (2, 0)
      rw [counterexampleEight_castSucc_adj_of_lt (by decide : (0 : Fin 4) < 2)]
      exact Or.inl ⟨rfl, by decide⟩
    have h03 : (counterexampleEight 0).Adj (0, 0) (3, 0) := by
      change (counterexampleEight (0 : Fin 4).castSucc).Adj (0, 0) (3, 0)
      rw [counterexampleEight_castSucc_adj_of_lt (by decide : (0 : Fin 4) < 3)]
      exact Or.inl ⟨rfl, by decide⟩
    have h12 : (counterexampleEight 1).Adj (1, 0) (2, 0) := by
      change (counterexampleEight (1 : Fin 4).castSucc).Adj (1, 0) (2, 0)
      rw [counterexampleEight_castSucc_adj_of_lt (by decide : (1 : Fin 4) < 2)]
      exact Or.inl ⟨rfl, by decide⟩
    have h13 : (counterexampleEight 3).Adj (1, 0) (3, 0) := by
      change (counterexampleEight (3 : Fin 4).castSucc).Adj (1, 0) (3, 0)
      rw [counterexampleEight_castSucc_adj_of_lt (by decide : (1 : Fin 4) < 3)]
      exact Or.inr ⟨rfl, by decide⟩
    have h23 : (counterexampleEight 2).Adj (2, 0) (3, 0) := by
      change (counterexampleEight (2 : Fin 4).castSucc).Adj (2, 0) (3, 0)
      rw [counterexampleEight_castSucc_adj_of_lt (by decide : (2 : Fin 4) < 3)]
      exact Or.inl ⟨rfl, by decide⟩
    have hab : e (1, 0) ≠ e (2, 0) := e.injective.ne (by decide)
    have hac : e (1, 0) ≠ e (3, 0) := e.injective.ne (by decide)
    have hbc : e (2, 0) ≠ e (3, 0) := e.injective.ne (by decide)
    obtain ⟨j', hj'⟩ := brokenDoubleStar_four_degThree_pair_same_forest hab hac hbc
      ((h 0 _ _).mp h01) ((h 0 _ _).mp h02) ((h 0 _ _).mp h03)
    let i' : Fin 5 := σ.symm j'
    have hi'j : σ i' = j' := σ.apply_symm_apply j'
    rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha1 : (counterexampleEight i').Adj (1, 0) (2, 0) := (h i' _ _).mpr (hi'j ▸ h1)
      have ha2 : (counterexampleEight i').Adj (1, 0) (3, 0) := (h i' _ _).mpr (hi'j ▸ h2)
      have h1eq : i' = 1 := counterexampleEight_unique ha1 h12
      have h3eq : i' = 3 := counterexampleEight_unique ha2 h13
      exact absurd (h1eq.symm.trans h3eq) (by decide)
    · have ha1 : (counterexampleEight i').Adj (2, 0) (1, 0) := (h i' _ _).mpr (hi'j ▸ h1)
      have ha2 : (counterexampleEight i').Adj (2, 0) (3, 0) := (h i' _ _).mpr (hi'j ▸ h2)
      have h1eq : i' = 1 := counterexampleEight_unique ha1.symm h12
      have h2eq : i' = 2 := counterexampleEight_unique ha2 h23
      exact absurd (h1eq.symm.trans h2eq) (by decide)
    · have ha1 : (counterexampleEight i').Adj (3, 0) (1, 0) := (h i' _ _).mpr (hi'j ▸ h1)
      have ha2 : (counterexampleEight i').Adj (3, 0) (2, 0) := (h i' _ _).mpr (hi'j ▸ h2)
      have h3eq : i' = 3 := counterexampleEight_unique ha1.symm h13
      have h2eq : i' = 2 := counterexampleEight_unique ha2.symm h23
      exact absurd (h3eq.symm.trans h2eq) (by decide)
  exact ⟨hSF, hSup, hDisj, hnot_iso⟩

/-! ### 4. Counterexamples to Literal Section 3 Formulas and Diagrams -/

private lemma not_isStarForest_of_path4 {V : Type*} {H : SimpleGraph V} {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) :
    ¬ H.IsStarForest := by
  intro hSF
  obtain ⟨R, hR⟩ := SimpleGraph.isStarForest_iff_exists_centers.mp hSF
  rcases hR b c hbc with ⟨_, hcw⟩ | ⟨_, hbw⟩
  · exact hbd (hcw d hcd).symm
  · exact hac (hbw a hab.symm)

/-- Subgraph on `V12m4 2` combining the literal short-distance star of `C_0(0)` in `S_{X_{0,0}}`
with the literal long-distance star centered at `C_0(2)` (`k = 0, i = 0, l = 1`). -/
def literalLongDistX00 : SimpleGraph (V12m4 2) :=
  SimpleGraph.fromEdgeSet
    {s(.A 0 1, .C 0 0), s(.B 0 1, .C 0 0), s(.C 0 3, .C 0 0), s(.C 0 2, .C 0 0),
     s(.A 1 3, .C 0 0), s(.C 0 2, .A 2 3), s(.C 0 2, .B 1 0), s(.C 0 2, .C 1 0)}

/-- Definitional expansion of `literalLongDistX00`. -/
lemma literalLongDistX00_def :
    literalLongDistX00 = SimpleGraph.fromEdgeSet
      {s(.A 0 1, .C 0 0), s(.B 0 1, .C 0 0), s(.C 0 3, .C 0 0), s(.C 0 2, .C 0 0),
       s(.A 1 3, .C 0 0), s(.C 0 2, .A 2 3), s(.C 0 2, .B 1 0), s(.C 0 2, .C 1 0)} := by rfl

/-- Subgraph on `V12m4 3` combining the literal short-distance star of `C_1(0)` in `S_{X_{1,0}}`
with the literal long-distance star centered at `C_1(2)` (`k = 1, i = 0, j = 0, l = 2`, where
both union ranges are nonempty). -/
def literalLongDistX10 : SimpleGraph (V12m4 3) :=
  SimpleGraph.fromEdgeSet
    {s(.A 1 1, .C 1 0), s(.B 1 1, .C 1 0), s(.C 1 3, .C 1 0), s(.C 1 2, .C 1 0),
     s(.A 2 3, .C 1 0), s(.C 1 2, .A 0 0), s(.C 1 2, .B 0 0), s(.C 1 2, .C 0 1),
     s(.C 1 2, .A 3 3), s(.C 1 2, .B 2 0), s(.C 1 2, .C 2 0)}

/-- Definitional expansion of `literalLongDistX10`. -/
lemma literalLongDistX10_def :
    literalLongDistX10 = SimpleGraph.fromEdgeSet
      {s(.A 1 1, .C 1 0), s(.B 1 1, .C 1 0), s(.C 1 3, .C 1 0), s(.C 1 2, .C 1 0),
       s(.A 2 3, .C 1 0), s(.C 1 2, .A 0 0), s(.C 1 2, .B 0 0), s(.C 1 2, .C 0 1),
       s(.C 1 2, .A 3 3), s(.C 1 2, .B 2 0), s(.C 1 2, .C 2 0)} := by rfl

/-- Subgraph on `V12m4 2` combining the literal short-distance stars of `C_0(0)` and `A_1(0)` in
`S_{X_{0,0}}` with the literal `A_1(0), C_0(0) → A_2(1)` edges of the terminal-block
long-distance diagram (`i = 1, t = 0`). -/
def literalDiagramX00 : SimpleGraph (V12m4 2) :=
  SimpleGraph.fromEdgeSet
    {s(.A 0 1, .C 0 0), s(.B 0 1, .C 0 0), s(.C 0 3, .C 0 0), s(.C 0 2, .C 0 0),
     s(.A 1 3, .C 0 0), s(.A 1 2, .A 1 0), s(.B 1 3, .A 1 0), s(.B 1 1, .A 1 0),
     s(.C 1 0, .A 1 0), s(.C 1 2, .A 1 0), s(.A 1 0, .A 2 0), s(.A 1 0, .A 2 1),
     s(.C 0 0, .A 2 1)}

/-- Definitional expansion of `literalDiagramX00`. -/
lemma literalDiagramX00_def :
    literalDiagramX00 = SimpleGraph.fromEdgeSet
      {s(.A 0 1, .C 0 0), s(.B 0 1, .C 0 0), s(.C 0 3, .C 0 0), s(.C 0 2, .C 0 0),
       s(.A 1 3, .C 0 0), s(.A 1 2, .A 1 0), s(.B 1 3, .A 1 0), s(.B 1 1, .A 1 0),
       s(.C 1 0, .A 1 0), s(.C 1 2, .A 1 0), s(.A 1 0, .A 2 0), s(.A 1 0, .A 2 1),
       s(.C 0 0, .A 2 1)} := by rfl

/-- Subgraph on `V12m4 2` combining the literal short-distance stars of `A_1(0)`, `B_1(0)`, and
`C_1(0)` in `S_{X_{1,0}}` with the literal `B_0(1) ← B_1(0)` (`t = 1`) and `B_0(2) ← C_1(0)`
(`t = 2`) edges of the middle-block long-distance diagram (`i = j = 1`). -/
def literalDiagramX10 : SimpleGraph (V12m4 2) :=
  SimpleGraph.fromEdgeSet
    {s(.A 1 3, .A 1 0), s(.B 0 1, .A 1 0), s(.B 0 2, .A 1 0), s(.C 0 3, .A 1 0),
     s(.C 0 2, .A 1 0), s(.A 1 2, .B 1 0), s(.B 1 3, .B 1 0), s(.B 1 2, .B 1 0),
     s(.C 1 1, .B 1 0), s(.A 2 1, .B 1 0), s(.A 1 1, .C 1 0), s(.B 1 1, .C 1 0),
     s(.C 1 3, .C 1 0), s(.C 1 2, .C 1 0), s(.A 2 3, .C 1 0), s(.B 0 1, .B 1 0),
     s(.B 0 2, .C 1 0)}

/-- Definitional expansion of `literalDiagramX10`. -/
lemma literalDiagramX10_def :
    literalDiagramX10 = SimpleGraph.fromEdgeSet
      {s(.A 1 3, .A 1 0), s(.B 0 1, .A 1 0), s(.B 0 2, .A 1 0), s(.C 0 3, .A 1 0),
       s(.C 0 2, .A 1 0), s(.A 1 2, .B 1 0), s(.B 1 3, .B 1 0), s(.B 1 2, .B 1 0),
       s(.C 1 1, .B 1 0), s(.A 2 1, .B 1 0), s(.A 1 1, .C 1 0), s(.B 1 1, .C 1 0),
       s(.C 1 3, .C 1 0), s(.C 1 2, .C 1 0), s(.A 2 3, .C 1 0), s(.B 0 1, .B 1 0),
       s(.B 0 2, .C 1 0)} := by rfl

/-- None of the literal long-distance text or diagram graphs `literalLongDistX00`,
`literalLongDistX10`, `literalDiagramX00`, or `literalDiagramX10` is a star forest, because each
contains an explicit `4`-vertex path (`P_4` or `P_5`). -/
theorem erratum_sec4Star_literal_failures :
    ¬ literalLongDistX00.IsStarForest ∧
      ¬ literalLongDistX10.IsStarForest ∧
      ¬ literalDiagramX00.IsStarForest ∧
      ¬ literalDiagramX10.IsStarForest := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine not_isStarForest_of_path4 (a := .A 0 1) (b := .C 0 0) (c := .C 0 2) (d := .B 1 0)
      (by simp) (by simp) ?_ ?_ ?_
    · rw [literalLongDistX00_def, SimpleGraph.fromEdgeSet_adj]; simp
    · rw [literalLongDistX00_def, SimpleGraph.fromEdgeSet_adj]
      simp [show (0 : ZMod 4) ≠ 2 by decide]
    · rw [literalLongDistX00_def, SimpleGraph.fromEdgeSet_adj]; simp
  · refine not_isStarForest_of_path4 (a := .A 1 1) (b := .C 1 0) (c := .C 1 2) (d := .B 2 0)
      (by simp) (by simp) ?_ ?_ ?_
    · rw [literalLongDistX10_def, SimpleGraph.fromEdgeSet_adj]; simp
    · rw [literalLongDistX10_def, SimpleGraph.fromEdgeSet_adj]
      simp [show (0 : ZMod 4) ≠ 2 by decide]
    · rw [literalLongDistX10_def, SimpleGraph.fromEdgeSet_adj]; simp
  · refine not_isStarForest_of_path4 (a := .C 0 2) (b := .C 0 0) (c := .A 2 1) (d := .A 1 0)
      (by simp) (by simp) ?_ ?_ ?_
    · rw [literalDiagramX00_def, SimpleGraph.fromEdgeSet_adj]
      simp [show (2 : ZMod 4) ≠ 0 by decide]
    · rw [literalDiagramX00_def, SimpleGraph.fromEdgeSet_adj]; simp
    · rw [literalDiagramX00_def, SimpleGraph.fromEdgeSet_adj]; simp
  · refine not_isStarForest_of_path4 (a := .A 1 3) (b := .A 1 0) (c := .B 0 1) (d := .B 1 0)
      (by simp) (by simp) ?_ ?_ ?_
    · rw [literalDiagramX10_def, SimpleGraph.fromEdgeSet_adj]
      simp [show (3 : ZMod 4) ≠ 0 by decide]
    · rw [literalDiagramX10_def, SimpleGraph.fromEdgeSet_adj]; simp
    · rw [literalDiagramX10_def, SimpleGraph.fromEdgeSet_adj]; simp

end Papers.arxiv_2509_18567
