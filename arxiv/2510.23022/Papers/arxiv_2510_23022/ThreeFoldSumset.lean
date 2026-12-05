module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "Possible Sizes of
   Sumsets", arXiv:2510.23022, https://arxiv.org/abs/2510.23022, DOI:
   https://doi.org/10.19086/da.165102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23022.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Range of Three-Fold Sumset Sizes

Formalization of Section 3 of Isaac Rajagopal, *Possible Sizes of Sumsets* (`arXiv:2510.23022`,
Discrete Analysis 2026), proving Theorem `thmh3`: for every `k > 2`,
`Finset.sumsetSizeSet ℤ 3 k = {3 * k - 2} ∪ Set.Icc (3 * k) (Nat.choose (k + 2) 3)`.

## Main declarations

* `Papers.arxiv_2510_23022.graphRep`
* `Papers.arxiv_2510_23022.sumsetVertexSet`
* `Papers.arxiv_2510_23022.sumsetGraph`
* `Papers.arxiv_2510_23022.sumsetVertexSet_three_witness`
* `Papers.arxiv_2510_23022.lemmanew`
* `Papers.arxiv_2510_23022.thmh3_graph_connected`
* `Papers.arxiv_2510_23022.thmh3`
* `Papers.arxiv_2510_23022.rajagopalThreeFoldRange_holds`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022), Section 1 and
Section 3:
* Graph representation `g(A) = (|2A|, |3A|)` and `k`-sumset graph `G_k` (L358-361): `graphRep`,
  `sumsetVertexSet`, `sumsetGraph`.
* Figure `fig2` / path illustration and small vertex checks (L364-410):
  `sumsetVertexSet_three_witness`, `sumsetVertexSet_six_witness`.
* Lemma `lemmanew` (L412-429): `lemmanew`.
* Inductive path lifting and proof of Theorem `thmh3` (L290-292, L431-451):
  `thmh3_graph_connected`, `thmh3`, `rajagopalThreeFoldRange_holds`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2510_23022

section SumsetGraph

/-- The graph representation `g(A) = (|2A|, |3A|)` of a finite set of integers `A`. -/
def graphRep (A : Finset ℤ) : ℕ × ℕ :=
  ((2 • A).card, (3 • A).card)

/-- Unapplied definitional equation for `graphRep`. -/
theorem graphRep_def : graphRep = fun A ↦ ((2 • A).card, (3 • A).card) := by rfl

/-- Evaluation of `graphRep` on a finite set `A : Finset ℤ`. -/
@[simp, grind =]
theorem graphRep_apply (A : Finset ℤ) : graphRep A = ((2 • A).card, (3 • A).card) := by rfl

/-- The vertex set `V_k` of the `k`-sumset graph, consisting of all pairs `(|2A|, |3A|)` as `A`
ranges over `k`-element finite sets of integers. -/
def sumsetVertexSet (k : ℕ) : Set (ℕ × ℕ) :=
  {v | ∃ A : Finset ℤ, A.card = k ∧ graphRep A = v}

/-- Unapplied definitional equation for `sumsetVertexSet`. -/
theorem sumsetVertexSet_def :
    sumsetVertexSet = fun k ↦ {v | ∃ A : Finset ℤ, A.card = k ∧ graphRep A = v} := by rfl

/-- Membership criterion for `sumsetVertexSet k`. -/
@[simp, grind =]
theorem mem_sumsetVertexSet_iff {k : ℕ} {v : ℕ × ℕ} :
    v ∈ sumsetVertexSet k ↔ ∃ A : Finset ℤ, A.card = k ∧ graphRep A = v := Iff.rfl

/-- The `k`-sumset graph on `sumsetVertexSet k`, connecting distinct vertices `(x, y)` and
`(x', y')` when `|x - x'| ≤ 1` and `|y - y'| ≤ 1`. -/
def sumsetGraph (k : ℕ) : SimpleGraph (sumsetVertexSet k) where
  Adj u v :=
    u ≠ v ∧ Int.natAbs ((u.1.1 : ℤ) - v.1.1) ≤ 1 ∧ Int.natAbs ((u.1.2 : ℤ) - v.1.2) ≤ 1
  symm := ⟨fun u v h ↦ by
    refine ⟨h.1.symm, ?_, ?_⟩
    · rw [← neg_sub, Int.natAbs_neg]; exact h.2.1
    · rw [← neg_sub, Int.natAbs_neg]; exact h.2.2⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Adjacency criterion in `sumsetGraph k`. -/
@[simp, grind =]
theorem sumsetGraph_adj_iff {k : ℕ} {u v : sumsetVertexSet k} :
    (sumsetGraph k).Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.1.1 : ℤ) - v.1.1) ≤ 1 ∧ Int.natAbs ((u.1.2 : ℤ) - v.1.2) ≤ 1 :=
  Iff.rfl

/-- Nonemptiness and adjacency witness on `sumsetVertexSet 3`: `{0, 1, 3}` and `{0, 1, 4}`
realize `(6, 9)` and `(6, 10)` respectively. -/
theorem sumsetVertexSet_three_witness :
    (6, 9) ∈ sumsetVertexSet 3 ∧ (6, 10) ∈ sumsetVertexSet 3 := by
  refine ⟨⟨{0, 1, 3}, by decide, by rw [graphRep_apply]; decide⟩,
    ⟨{0, 1, 4}, by decide, by rw [graphRep_apply]; decide⟩⟩

end SumsetGraph

section IntervalSumsets

private lemma two_smul_eq_add (A : Finset ℤ) : 2 • A = A + A :=
  two_nsmul A

private lemma three_smul_eq_add (A : Finset ℤ) : 3 • A = A + A + A := by
  rw [succ_nsmul, two_nsmul]

private lemma image_add_Icc (a b c : ℤ) :
    (Finset.Icc a b).image (· + c) = Finset.Icc (a + c) (b + c) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    omega
  · intro hz
    exact ⟨z - c, ⟨by omega, by omega⟩, by omega⟩

private lemma two_smul_union_singleton (S : Finset ℤ) (x : ℤ) :
    2 • (S ∪ {x}) = 2 • S ∪ S.image (· + x) ∪ {2 * x} := by
  ext z
  simp only [two_smul_eq_add, Finset.mem_add, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left; left; exact ⟨a, ha, b, hb, rfl⟩
    · left; right; exact ⟨a, ha, by rw [hb]⟩
    · left; right; exact ⟨b, hb, by rw [ha, add_comm]⟩
    · right; rw [ha, hb]; ring
  · rintro ((⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, rfl⟩) | rfl)
    · exact ⟨a, Or.inl ha, b, Or.inl hb, rfl⟩
    · exact ⟨a, Or.inl ha, x, Or.inr rfl, rfl⟩
    · exact ⟨x, Or.inr rfl, x, Or.inr rfl, by ring⟩

private lemma three_smul_union_singleton (S : Finset ℤ) (x : ℤ) :
    3 • (S ∪ {x}) =
      3 • S ∪ (2 • S).image (· + x) ∪ S.image (· + 2 * x) ∪ {3 * x} := by
  ext z
  simp only [three_smul_eq_add, Finset.mem_add, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image, two_smul_eq_add]
  constructor
  · rintro ⟨u, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    · left; left; left; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    · left; left; right; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by rw [hc]⟩
    · left; left; right; exact ⟨a + c, ⟨a, ha, c, hc, rfl⟩, by rw [hb]; ring⟩
    · left; right; exact ⟨a, ha, by rw [hb, hc]; ring⟩
    · left; left; right; exact ⟨b + c, ⟨b, hb, c, hc, rfl⟩, by rw [ha]; ring⟩
    · left; right; exact ⟨b, hb, by rw [ha, hc]; ring⟩
    · left; right; exact ⟨c, hc, by rw [ha, hb]; ring⟩
    · right; rw [ha, hb, hc]; ring
  · rintro (((⟨u, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩ |
        ⟨u, ⟨a, ha, b, hb, rfl⟩, rfl⟩) | ⟨a, ha, rfl⟩) | rfl)
    · exact ⟨a + b, ⟨a, Or.inl ha, b, Or.inl hb, rfl⟩, c, Or.inl hc, rfl⟩
    · exact ⟨a + b, ⟨a, Or.inl ha, b, Or.inl hb, rfl⟩, x, Or.inr rfl, rfl⟩
    · exact ⟨a + x, ⟨a, Or.inl ha, x, Or.inr rfl, rfl⟩, x, Or.inr rfl, by ring⟩
    · exact ⟨x + x, ⟨x, Or.inr rfl, x, Or.inr rfl, rfl⟩, x, Or.inr rfl, by ring⟩

private lemma card_union_of_lt {A B : Finset ℤ} (h : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    (A ∪ B).card = A.card + B.card :=
  Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun x hxA hxB ↦ (h x hxA x hxB).false)

private lemma two_smul_coreA {k : ℕ} (hk : 4 ≤ k) :
    2 • ({0} ∪ Finset.Icc 2 ((k : ℤ) - 1)) = {0} ∪ Finset.Icc 2 (2 * (k : ℤ) - 2) := by
  have hI : Finset.Icc 2 ((k : ℤ) - 1) + Finset.Icc 2 ((k : ℤ) - 1) =
      Finset.Icc 4 (2 * (k : ℤ) - 2) := by
    rw [PaperLib.Finset.Icc_add_Icc_int (by omega) (by omega)]
    congr 1; ring
  ext z
  simp only [two_smul_eq_add, Finset.mem_add, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> omega
  · rintro (rfl | hz)
    · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, rfl⟩
    · by_cases hz1 : z ≤ (k : ℤ) - 1
      · exact ⟨0, Or.inl rfl, z, Or.inr ⟨hz.1, hz1⟩, zero_add z⟩
      · have hmem : z ∈ Finset.Icc 4 (2 * (k : ℤ) - 2) := Finset.mem_Icc.mpr ⟨by omega, hz.2⟩
        rw [← hI, Finset.mem_add] at hmem
        obtain ⟨a, ha, b, hb, rfl⟩ := hmem
        exact ⟨a, Or.inr (Finset.mem_Icc.mp ha), b, Or.inr (Finset.mem_Icc.mp hb), rfl⟩

private lemma three_smul_coreA {k : ℕ} (hk : 4 ≤ k) :
    3 • ({0} ∪ Finset.Icc 2 ((k : ℤ) - 1)) = {0} ∪ Finset.Icc 2 (3 * (k : ℤ) - 3) := by
  have hI : Finset.Icc 2 (2 * (k : ℤ) - 2) + Finset.Icc 2 ((k : ℤ) - 1) =
      Finset.Icc 4 (3 * (k : ℤ) - 3) := by
    rw [PaperLib.Finset.Icc_add_Icc_int (by omega) (by omega)]
    congr 1; ring
  rw [succ_nsmul, two_smul_coreA hk]
  ext z
  simp only [Finset.mem_add, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> omega
  · rintro (rfl | hz)
    · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, rfl⟩
    · by_cases hz1 : z ≤ 2 * (k : ℤ) - 2
      · exact ⟨z, Or.inr ⟨hz.1, hz1⟩, 0, Or.inl rfl, add_zero z⟩
      · have hmem : z ∈ Finset.Icc 4 (3 * (k : ℤ) - 3) := Finset.mem_Icc.mpr ⟨by omega, hz.2⟩
        rw [← hI, Finset.mem_add] at hmem
        obtain ⟨a, ha, b, hb, rfl⟩ := hmem
        exact ⟨a, Or.inr (Finset.mem_Icc.mp ha), b, Or.inr (Finset.mem_Icc.mp hb), rfl⟩

private lemma two_smul_coreB {k : ℕ} (hk : 5 ≤ k) :
    2 • (Finset.Icc 0 1 ∪ Finset.Icc 3 ((k : ℤ) - 1)) = Finset.Icc 0 (2 * (k : ℤ) - 2) := by
  have hI0 : Finset.Icc (0 : ℤ) 1 + Finset.Icc (0 : ℤ) 1 = Finset.Icc 0 2 :=
    PaperLib.Finset.Icc_add_Icc_int (by omega) (by omega)
  have hI1 : Finset.Icc (0 : ℤ) 1 + Finset.Icc 3 ((k : ℤ) - 1) = Finset.Icc 3 (k : ℤ) := by
    rw [PaperLib.Finset.Icc_add_Icc_int (by omega) (by omega)]
    congr 1; ring
  have hI2 : Finset.Icc 3 ((k : ℤ) - 1) + Finset.Icc 3 ((k : ℤ) - 1) =
      Finset.Icc 6 (2 * (k : ℤ) - 2) := by
    rw [PaperLib.Finset.Icc_add_Icc_int (by omega) (by omega)]
    congr 1; ring
  ext z
  simp only [two_smul_eq_add, Finset.mem_add, Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
  · intro hz
    by_cases hz2 : z ≤ 2
    · have hmem : z ∈ Finset.Icc (0 : ℤ) 2 := Finset.mem_Icc.mpr ⟨hz.1, hz2⟩
      rw [← hI0, Finset.mem_add] at hmem
      obtain ⟨a, ha, b, hb, rfl⟩ := hmem
      exact ⟨a, Or.inl (Finset.mem_Icc.mp ha), b, Or.inl (Finset.mem_Icc.mp hb), rfl⟩
    · by_cases hzk : z ≤ (k : ℤ)
      · have hmem : z ∈ Finset.Icc 3 (k : ℤ) := Finset.mem_Icc.mpr ⟨by omega, hzk⟩
        rw [← hI1, Finset.mem_add] at hmem
        obtain ⟨a, ha, b, hb, rfl⟩ := hmem
        exact ⟨a, Or.inl (Finset.mem_Icc.mp ha), b, Or.inr (Finset.mem_Icc.mp hb), rfl⟩
      · have hmem : z ∈ Finset.Icc 6 (2 * (k : ℤ) - 2) :=
          Finset.mem_Icc.mpr ⟨by omega, hz.2⟩
        rw [← hI2, Finset.mem_add] at hmem
        obtain ⟨a, ha, b, hb, rfl⟩ := hmem
        exact ⟨a, Or.inr (Finset.mem_Icc.mp ha), b, Or.inr (Finset.mem_Icc.mp hb), rfl⟩

private lemma three_smul_coreB {k : ℕ} (hk : 5 ≤ k) :
    3 • (Finset.Icc 0 1 ∪ Finset.Icc 3 ((k : ℤ) - 1)) = Finset.Icc 0 (3 * (k : ℤ) - 3) := by
  have hI0 : Finset.Icc 0 (2 * (k : ℤ) - 2) + Finset.Icc (0 : ℤ) 1 =
      Finset.Icc 0 (2 * (k : ℤ) - 1) := by
    rw [PaperLib.Finset.Icc_add_Icc_int (by omega) (by omega)]
    congr 1; ring
  have hI1 : Finset.Icc 0 (2 * (k : ℤ) - 2) + Finset.Icc 3 ((k : ℤ) - 1) =
      Finset.Icc 3 (3 * (k : ℤ) - 3) := by
    rw [PaperLib.Finset.Icc_add_Icc_int (by omega) (by omega)]
    congr 1; ring
  rw [succ_nsmul, two_smul_coreB hk]
  ext z
  simp only [Finset.mem_add, Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases hb with hb | hb <;> omega
  · intro hz
    by_cases hz2 : z ≤ 2 * (k : ℤ) - 1
    · have hmem : z ∈ Finset.Icc 0 (2 * (k : ℤ) - 1) := Finset.mem_Icc.mpr ⟨hz.1, hz2⟩
      rw [← hI0, Finset.mem_add] at hmem
      obtain ⟨a, ha, b, hb, rfl⟩ := hmem
      exact ⟨a, Finset.mem_Icc.mp ha, b, Or.inl (Finset.mem_Icc.mp hb), rfl⟩
    · have hmem : z ∈ Finset.Icc 3 (3 * (k : ℤ) - 3) := Finset.mem_Icc.mpr ⟨by omega, hz.2⟩
      rw [← hI1, Finset.mem_add] at hmem
      obtain ⟨a, ha, b, hb, rfl⟩ := hmem
      exact ⟨a, Finset.mem_Icc.mp ha, b, Or.inr (Finset.mem_Icc.mp hb), rfl⟩

end IntervalSumsets

section LemmaNew

private def famA (k a : ℕ) : Finset ℤ :=
  {0} ∪ Finset.Icc 2 ((k : ℤ) - 1) ∪ {(k : ℤ) + (a : ℤ)}

private def famB (k b : ℕ) : Finset ℤ :=
  Finset.Icc 0 1 ∪ Finset.Icc 3 ((k : ℤ) - 1) ∪ {(k : ℤ) + (b : ℤ)}

private def famB2' : Finset ℤ := {0, 1, 4, 5}

private lemma famA_card {k : ℕ} (hk : 4 ≤ k) (a : ℕ) : (famA k a).card = k := by
  unfold famA
  rw [card_union_of_lt, card_union_of_lt]
  · simp only [Finset.card_singleton, Int.card_Icc]
    omega
  · simp only [Finset.mem_singleton, Finset.mem_Icc]
    rintro x rfl y hy
    omega
  · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    rintro x (rfl | hx) y rfl <;> omega

private lemma famB_card {k : ℕ} (hk : 4 ≤ k) (b : ℕ) : (famB k b).card = k := by
  unfold famB
  rw [card_union_of_lt, card_union_of_lt]
  · simp only [Finset.card_singleton, Int.card_Icc]
    omega
  · simp only [Finset.mem_Icc]
    intro x hx y hy
    omega
  · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    rintro x (hx | hx) y rfl <;> omega

private lemma two_smul_famA_eq {k : ℕ} (hk : 4 ≤ k) (a : ℕ) :
    2 • famA k a =
      {0} ∪ Finset.Icc 2 (2 * (k : ℤ) - 2) ∪
        {(k : ℤ) + a} ∪ Finset.Icc ((k : ℤ) + a + 2) (2 * (k : ℤ) + a - 1) ∪
        {2 * (k : ℤ) + 2 * a} := by
  unfold famA
  rw [two_smul_union_singleton, two_smul_coreA hk, Finset.image_union, Finset.image_singleton,
    image_add_Icc]
  ext z
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
  constructor <;> intro hz <;> rcases hz with (((hz | hz) | hz) | hz) | hz <;> omega

private lemma three_smul_famA_eq {k : ℕ} (hk : 4 ≤ k) (a : ℕ) :
    3 • famA k a =
      ({0} ∪ Finset.Icc 2 (3 * (k : ℤ) - 3)) ∪
        ({(k : ℤ) + a} ∪ Finset.Icc ((k : ℤ) + a + 2) (3 * (k : ℤ) + a - 2)) ∪
        ({2 * (k : ℤ) + 2 * a} ∪
          Finset.Icc (2 * (k : ℤ) + 2 * a + 2) (3 * (k : ℤ) + 2 * a - 1)) ∪
        {3 * (k : ℤ) + 3 * a} := by
  unfold famA
  rw [three_smul_union_singleton, three_smul_coreA hk, two_smul_coreA hk,
    Finset.image_union, Finset.image_union, Finset.image_singleton, Finset.image_singleton,
    image_add_Icc, image_add_Icc]
  ext z
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
  omega

private lemma two_smul_famB_eq {k : ℕ} (hk : 5 ≤ k) (b : ℕ) :
    2 • famB k b =
      Finset.Icc 0 (2 * (k : ℤ) - 2) ∪
        Finset.Icc ((k : ℤ) + b) ((k : ℤ) + b + 1) ∪
        Finset.Icc ((k : ℤ) + b + 3) (2 * (k : ℤ) + b - 1) ∪
        {2 * (k : ℤ) + 2 * b} := by
  unfold famB
  rw [two_smul_union_singleton, two_smul_coreB hk, Finset.image_union,
    image_add_Icc, image_add_Icc]
  ext z
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
  omega

private lemma three_smul_famB_eq {k : ℕ} (hk : 5 ≤ k) (b : ℕ) :
    3 • famB k b =
      Finset.Icc 0 (3 * (k : ℤ) - 3) ∪
        Finset.Icc ((k : ℤ) + b) (3 * (k : ℤ) + b - 2) ∪
        Finset.Icc (2 * (k : ℤ) + 2 * b) (2 * (k : ℤ) + 2 * b + 1) ∪
        Finset.Icc (2 * (k : ℤ) + 2 * b + 3) (3 * (k : ℤ) + 2 * b - 1) ∪
        {3 * (k : ℤ) + 3 * b} := by
  unfold famB
  rw [three_smul_union_singleton, three_smul_coreB hk, two_smul_coreB hk,
    Finset.image_union, image_add_Icc, image_add_Icc, image_add_Icc]
  ext z
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
  omega

private lemma graphRep_famA_le {k a : ℕ} (hk : 4 ≤ k) (ha : a ≤ k - 3) :
    graphRep (famA k a) = (2 * k + a, 3 * k + 2 * a) := by
  have h2 : 2 • famA k a =
      {0} ∪ Finset.Icc 2 (2 * (k : ℤ) + a - 1) ∪ {2 * (k : ℤ) + 2 * a} := by
    rw [two_smul_famA_eq hk a]
    ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  have h3 : 3 • famA k a =
      {0} ∪ Finset.Icc 2 (3 * (k : ℤ) + 2 * a - 1) ∪ {3 * (k : ℤ) + 3 * a} := by
    rw [three_smul_famA_eq hk a]
    ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  rw [graphRep_apply, h2, h3]
  congr 1
  · rw [card_union_of_lt, card_union_of_lt]
    · simp only [Finset.card_singleton, Int.card_Icc]; omega
    · simp only [Finset.mem_singleton, Finset.mem_Icc]; rintro x rfl y hy; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (rfl | hx) y rfl <;> omega
  · rw [card_union_of_lt, card_union_of_lt]
    · simp only [Finset.card_singleton, Int.card_Icc]; omega
    · simp only [Finset.mem_singleton, Finset.mem_Icc]; rintro x rfl y hy; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (rfl | hx) y rfl <;> omega

private lemma graphRep_famA_mid {k : ℕ} (hk : 4 ≤ k) :
    graphRep (famA k (k - 2)) = (3 * k - 3, 5 * k - 5) := by
  have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  have h2 : 2 • famA k (k - 2) =
      {0} ∪ Finset.Icc 2 (2 * (k : ℤ) - 2) ∪
        Finset.Icc (2 * (k : ℤ)) (3 * (k : ℤ) - 3) ∪ {4 * (k : ℤ) - 4} := by
    rw [two_smul_famA_eq hk (k - 2), hk2]
    ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  have h3 : 3 • famA k (k - 2) =
      {0} ∪ Finset.Icc 2 (4 * (k : ℤ) - 4) ∪
        Finset.Icc (4 * (k : ℤ) - 2) (5 * (k : ℤ) - 5) ∪ {6 * (k : ℤ) - 6} := by
    rw [three_smul_famA_eq hk (k - 2), hk2]
    ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  rw [graphRep_apply, h2, h3]
  congr 1
  · rw [card_union_of_lt, card_union_of_lt, card_union_of_lt]
    · simp only [Finset.card_singleton, Int.card_Icc]; omega
    · simp only [Finset.mem_singleton, Finset.mem_Icc]; rintro x rfl y hy; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (rfl | hx) y hy <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x ((rfl | hx) | hx) y rfl <;> omega
  · rw [card_union_of_lt, card_union_of_lt, card_union_of_lt]
    · simp only [Finset.card_singleton, Int.card_Icc]; omega
    · simp only [Finset.mem_singleton, Finset.mem_Icc]; rintro x rfl y hy; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (rfl | hx) y hy <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x ((rfl | hx) | hx) y rfl <;> omega

private lemma graphRep_famA_ge {k a : ℕ} (hk : 4 ≤ k) (ha1 : k - 1 ≤ a) (ha2 : a ≤ 2 * k - 4) :
    graphRep (famA k a) = (3 * k - 2, 4 * k - 2 + a) := by
  have h2 : 2 • famA k a =
      {0} ∪ Finset.Icc 2 (2 * (k : ℤ) - 2) ∪
        {(k : ℤ) + a} ∪ Finset.Icc ((k : ℤ) + a + 2) (2 * (k : ℤ) + a - 1) ∪
        {2 * (k : ℤ) + 2 * a} := two_smul_famA_eq hk a
  have h3 : 3 • famA k a =
      {0} ∪ Finset.Icc 2 (3 * (k : ℤ) + a - 2) ∪
        {2 * (k : ℤ) + 2 * a} ∪
        Finset.Icc (2 * (k : ℤ) + 2 * a + 2) (3 * (k : ℤ) + 2 * a - 1) ∪
        {3 * (k : ℤ) + 3 * a} := by
    rw [three_smul_famA_eq hk a]
    ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  rw [graphRep_apply, h2, h3]
  congr 1
  · rw [card_union_of_lt, card_union_of_lt, card_union_of_lt, card_union_of_lt]
    · simp only [Finset.card_singleton, Int.card_Icc]; omega
    · simp only [Finset.mem_singleton, Finset.mem_Icc]; rintro x rfl y hy; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (rfl | hx) y rfl <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x ((rfl | hx) | rfl) y hy <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (((rfl | hx) | rfl) | hx) y rfl <;> omega
  · rw [card_union_of_lt, card_union_of_lt, card_union_of_lt, card_union_of_lt]
    · simp only [Finset.card_singleton, Int.card_Icc]; omega
    · simp only [Finset.mem_singleton, Finset.mem_Icc]; rintro x rfl y hy; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (rfl | hx) y rfl <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x ((rfl | hx) | rfl) y hy <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (((rfl | hx) | rfl) | hx) y rfl <;> omega

private lemma graphRep_famA_end {k : ℕ} (hk : 4 ≤ k) :
    graphRep (famA k (2 * k - 2)) = (3 * k - 2, 6 * k - 5) := by
  have hk2 : ((2 * k - 2 : ℕ) : ℤ) = 2 * (k : ℤ) - 2 := by omega
  have h2 : 2 • famA k (2 * k - 2) =
      {0} ∪ Finset.Icc 2 (2 * (k : ℤ) - 2) ∪
        {3 * (k : ℤ) - 2} ∪ Finset.Icc (3 * (k : ℤ)) (4 * (k : ℤ) - 3) ∪
        {6 * (k : ℤ) - 4} := by
    rw [two_smul_famA_eq hk (2 * k - 2), hk2]
    ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  have h3 : 3 • famA k (2 * k - 2) =
      {0} ∪ Finset.Icc 2 (3 * (k : ℤ) - 3) ∪
        {3 * (k : ℤ) - 2} ∪ Finset.Icc (3 * (k : ℤ)) (5 * (k : ℤ) - 4) ∪
        {6 * (k : ℤ) - 4} ∪ Finset.Icc (6 * (k : ℤ) - 2) (7 * (k : ℤ) - 5) ∪
        {9 * (k : ℤ) - 6} := by
    rw [three_smul_famA_eq hk (2 * k - 2), hk2]
    ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  rw [graphRep_apply, h2, h3]
  congr 1
  · rw [card_union_of_lt, card_union_of_lt, card_union_of_lt, card_union_of_lt]
    · simp only [Finset.card_singleton, Int.card_Icc]; omega
    · simp only [Finset.mem_singleton, Finset.mem_Icc]; rintro x rfl y hy; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (rfl | hx) y rfl <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x ((rfl | hx) | rfl) y hy <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (((rfl | hx) | rfl) | hx) y rfl <;> omega
  · rw [card_union_of_lt, card_union_of_lt, card_union_of_lt, card_union_of_lt,
      card_union_of_lt, card_union_of_lt]
    · simp only [Finset.card_singleton, Int.card_Icc]; omega
    · simp only [Finset.mem_singleton, Finset.mem_Icc]; rintro x rfl y hy; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (rfl | hx) y rfl <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x ((rfl | hx) | rfl) y hy <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (((rfl | hx) | rfl) | hx) y rfl <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x ((((rfl | hx) | rfl) | hx) | rfl) y hy <;> omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (((((rfl | hx) | rfl) | hx) | rfl) | hx) y rfl <;> omega

private lemma graphRep_famB_le {k b : ℕ} (hk : 4 ≤ k) (hb : b ≤ k - 4) :
    graphRep (famB k b) = (2 * k + 1 + b, 3 * k + 1 + 2 * b) := by
  rcases eq_or_lt_of_le hk with rfl | hk5
  · have hb0 : b = 0 := by omega
    subst hb0
    have h4 : famB 4 0 = {0, 1, 3, 4} := by decide
    rw [h4, graphRep_apply]
    decide
  · have h2 : 2 • famB k b =
        Finset.Icc 0 (2 * (k : ℤ) + b - 1) ∪ {2 * (k : ℤ) + 2 * b} := by
      rw [two_smul_famB_eq hk5 b]
      ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
    have h3 : 3 • famB k b =
        Finset.Icc 0 (3 * (k : ℤ) + 2 * b - 1) ∪ {3 * (k : ℤ) + 3 * b} := by
      rw [three_smul_famB_eq hk5 b]
      ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [graphRep_apply, h2, h3]
    congr 1
    · rw [card_union_of_lt]
      · simp only [Finset.card_singleton, Int.card_Icc]; omega
      · simp only [Finset.mem_Icc, Finset.mem_singleton]; rintro x hx y rfl; omega
    · rw [card_union_of_lt]
      · simp only [Finset.card_singleton, Int.card_Icc]; omega
      · simp only [Finset.mem_Icc, Finset.mem_singleton]; rintro x hx y rfl; omega

private lemma graphRep_famB_high {k : ℕ} (hk : 5 ≤ k) :
    graphRep (famB k (k - 2)) = (3 * k - 2, 5 * k - 4) := by
  have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  have h2 : 2 • famB k (k - 2) =
      Finset.Icc 0 (2 * (k : ℤ) - 1) ∪
        Finset.Icc (2 * (k : ℤ) + 1) (3 * (k : ℤ) - 3) ∪ {4 * (k : ℤ) - 4} := by
    rw [two_smul_famB_eq hk (k - 2), hk2]
    ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  have h3 : 3 • famB k (k - 2) =
      Finset.Icc 0 (4 * (k : ℤ) - 3) ∪
        Finset.Icc (4 * (k : ℤ) - 1) (5 * (k : ℤ) - 5) ∪ {6 * (k : ℤ) - 6} := by
    rw [three_smul_famB_eq hk (k - 2), hk2]
    ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
  rw [graphRep_apply, h2, h3]
  congr 1
  · rw [card_union_of_lt, card_union_of_lt]
    · simp only [Finset.card_singleton, Int.card_Icc]; omega
    · simp only [Finset.mem_Icc]; intro x hx y hy; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (hx | hx) y rfl <;> omega
  · rw [card_union_of_lt, card_union_of_lt]
    · simp only [Finset.card_singleton, Int.card_Icc]; omega
    · simp only [Finset.mem_Icc]; intro x hx y hy; omega
    · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      rintro x (hx | hx) y rfl <;> omega

private lemma famB2'_props : famB2'.card = 4 ∧ graphRep famB2' = (9, 16) := by
  refine ⟨by decide, ?_⟩
  rw [graphRep_apply]
  decide

private lemma adj_of_coords {k : ℕ} {u v : sumsetVertexSet k}
    (hne : u.1 ≠ v.1)
    (hx : Int.natAbs ((u.1.1 : ℤ) - v.1.1) ≤ 1)
    (hy : Int.natAbs ((u.1.2 : ℤ) - v.1.2) ≤ 1) :
    (sumsetGraph k).Adj u v :=
  sumsetGraph_adj_iff.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), hx, hy⟩

/-- Explicit path in `sumsetGraph k` from `(2 * k, 3 * k)` to `(3 * k - 2, 6 * k - 5)` for
every `k ≥ 4`. -/
theorem lemmanew {k : ℕ} (hk : 4 ≤ k) :
    ∃ (u v : sumsetVertexSet k),
      u.1 = (2 * k, 3 * k) ∧ v.1 = (3 * k - 2, 6 * k - 5) ∧ (sumsetGraph k).Reachable u v := by
  let vA : ℕ → sumsetVertexSet k := fun a ↦
    ⟨graphRep (famA k a), famA k a, famA_card hk a, rfl⟩
  let vB : ℕ → sumsetVertexSet k := fun b ↦
    ⟨graphRep (famB k b), famB k b, famB_card hk b, rfl⟩
  have hA0 : (vA 0).1 = (2 * k, 3 * k) := by
    simpa [vA] using graphRep_famA_le hk (Nat.zero_le (k - 3))
  have hAend : (vA (2 * k - 2)).1 = (3 * k - 2, 6 * k - 5) :=
    graphRep_famA_end hk
  have hchain1 : ∀ n : ℕ, n ≤ k - 4 → (sumsetGraph k).Reachable (vA 0) (vA n) := by
    intro n hn
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      have hm_le : m ≤ k - 4 := Nat.le_of_succ_le hn
      have hm1_le : m + 1 ≤ k - 3 := by omega
      have hAm : (vA m).1 = (2 * k + m, 3 * k + 2 * m) :=
        graphRep_famA_le hk (by omega)
      have hBm : (vB m).1 = (2 * k + 1 + m, 3 * k + 1 + 2 * m) :=
        graphRep_famB_le hk hm_le
      have hAm1 : (vA (m + 1)).1 = (2 * k + (m + 1), 3 * k + 2 * (m + 1)) :=
        graphRep_famA_le hk hm1_le
      have hAB : (sumsetGraph k).Adj (vA m) (vB m) :=
        adj_of_coords (by rw [hAm, hBm]; intro h; injection h with h1; omega)
          (by rw [hAm, hBm]; dsimp; omega) (by rw [hAm, hBm]; dsimp; omega)
      have hBA : (sumsetGraph k).Adj (vB m) (vA (m + 1)) :=
        adj_of_coords (by rw [hBm, hAm1]; intro h; injection h with _ h2; omega)
          (by rw [hBm, hAm1]; dsimp; omega) (by rw [hBm, hAm1]; dsimp; omega)
      exact ((ih hm_le).trans hAB.reachable).trans hBA.reachable
  have hr_k4 : (sumsetGraph k).Reachable (vA 0) (vA (k - 4)) :=
    hchain1 (k - 4) le_rfl
  have hr_k3 : (sumsetGraph k).Reachable (vA (k - 4)) (vA (k - 3)) := by
    have hA_lo : (vA (k - 4)).1 = (2 * k + (k - 4), 3 * k + 2 * (k - 4)) :=
      graphRep_famA_le hk (by omega)
    have hB_lo : (vB (k - 4)).1 = (2 * k + 1 + (k - 4), 3 * k + 1 + 2 * (k - 4)) :=
      graphRep_famB_le hk le_rfl
    have hA_hi : (vA (k - 3)).1 = (2 * k + (k - 3), 3 * k + 2 * (k - 3)) :=
      graphRep_famA_le hk le_rfl
    have h1 : (sumsetGraph k).Adj (vA (k - 4)) (vB (k - 4)) :=
      adj_of_coords (by rw [hA_lo, hB_lo]; intro h; injection h with h1; omega)
        (by rw [hA_lo, hB_lo]; dsimp; omega) (by rw [hA_lo, hB_lo]; dsimp; omega)
    have h2 : (sumsetGraph k).Adj (vB (k - 4)) (vA (k - 3)) :=
      adj_of_coords (by rw [hB_lo, hA_hi]; intro h; injection h with _ h2; omega)
        (by rw [hB_lo, hA_hi]; dsimp; omega) (by rw [hB_lo, hA_hi]; dsimp; omega)
    exact h1.reachable.trans h2.reachable
  have hr_k2 : (sumsetGraph k).Reachable (vA (k - 3)) (vA (k - 2)) := by
    have h1 : (vA (k - 3)).1 = (2 * k + (k - 3), 3 * k + 2 * (k - 3)) :=
      graphRep_famA_le hk le_rfl
    have h2 : (vA (k - 2)).1 = (3 * k - 3, 5 * k - 5) := graphRep_famA_mid hk
    exact (adj_of_coords (by rw [h1, h2]; intro h; injection h with _ hc; omega)
      (by rw [h1, h2]; dsimp; omega) (by rw [h1, h2]; dsimp; omega)).reachable
  have hr_k1 : (sumsetGraph k).Reachable (vA (k - 2)) (vA (k - 1)) := by
    have hA_lo : (vA (k - 2)).1 = (3 * k - 3, 5 * k - 5) := graphRep_famA_mid hk
    have hA_hi : (vA (k - 1)).1 = (3 * k - 2, 4 * k - 2 + (k - 1)) :=
      graphRep_famA_ge hk le_rfl (by omega)
    rcases eq_or_lt_of_le hk with rfl | hk5
    · let vBstar : sumsetVertexSet 4 :=
        ⟨graphRep famB2', famB2', famB2'_props.1, rfl⟩
      have hBs : vBstar.1 = (9, 16) := famB2'_props.2
      have h1 : (sumsetGraph 4).Adj (vA 2) vBstar :=
        adj_of_coords (by rw [hA_lo, hBs]; decide)
          (by rw [hA_lo, hBs]; decide) (by rw [hA_lo, hBs]; decide)
      have h2 : (sumsetGraph 4).Adj vBstar (vA 3) :=
        adj_of_coords (by rw [hBs, hA_hi]; decide)
          (by rw [hBs, hA_hi]; decide) (by rw [hBs, hA_hi]; decide)
      exact h1.reachable.trans h2.reachable
    · have hBs : (vB (k - 2)).1 = (3 * k - 2, 5 * k - 4) := graphRep_famB_high hk5
      have h1 : (sumsetGraph k).Adj (vA (k - 2)) (vB (k - 2)) :=
        adj_of_coords (by rw [hA_lo, hBs]; intro h; injection h with h1; omega)
          (by rw [hA_lo, hBs]; dsimp; omega) (by rw [hA_lo, hBs]; dsimp; omega)
      have h2 : (sumsetGraph k).Adj (vB (k - 2)) (vA (k - 1)) :=
        adj_of_coords (by rw [hBs, hA_hi]; intro h; injection h with _ h2; omega)
          (by rw [hBs, hA_hi]; dsimp; omega) (by rw [hBs, hA_hi]; dsimp; omega)
      exact h1.reachable.trans h2.reachable
  have hr_top : (sumsetGraph k).Reachable (vA (k - 1)) (vA (2 * k - 4)) := by
    have hstep : ∀ a : ℕ, k - 1 ≤ a → a ≤ 2 * k - 4 →
        (sumsetGraph k).Reachable (vA (k - 1)) (vA a) := by
      intro a ha1 ha2
      induction a, ha1 using Nat.le_induction with
      | base => exact SimpleGraph.Reachable.refl _
      | succ m hm1 ih =>
        have hm2 : m ≤ 2 * k - 4 := Nat.le_of_succ_le ha2
        have hm_eq : (vA m).1 = (3 * k - 2, 4 * k - 2 + m) :=
          graphRep_famA_ge hk hm1 hm2
        have hm1_eq : (vA (m + 1)).1 = (3 * k - 2, 4 * k - 2 + (m + 1)) :=
          graphRep_famA_ge hk (by omega) ha2
        have hadj : (sumsetGraph k).Adj (vA m) (vA (m + 1)) :=
          adj_of_coords (by rw [hm_eq, hm1_eq]; intro h; injection h with _ h2; omega)
            (by rw [hm_eq, hm1_eq]; dsimp; omega) (by rw [hm_eq, hm1_eq]; dsimp; omega)
        exact (ih hm2).trans hadj.reachable
    exact hstep (2 * k - 4) (by omega) le_rfl
  have hr_end : (sumsetGraph k).Reachable (vA (2 * k - 4)) (vA (2 * k - 2)) := by
    have h1 : (vA (2 * k - 4)).1 = (3 * k - 2, 4 * k - 2 + (2 * k - 4)) :=
      graphRep_famA_ge hk (by omega) le_rfl
    exact (adj_of_coords (by rw [h1, hAend]; intro h; injection h with _ h2; omega)
      (by rw [h1, hAend]; dsimp; omega) (by rw [h1, hAend]; dsimp; omega)).reachable
  refine ⟨vA 0, vA (2 * k - 2), hA0, hAend, ?_⟩
  exact ((((hr_k4.trans hr_k3).trans hr_k2).trans hr_k1).trans hr_top).trans hr_end

end LemmaNew

section MainThreeFold

private lemma sumsetVertexSet_step {k : ℕ} (hk : 4 ≤ k) (u : sumsetVertexSet (k - 1)) :
    (u.1.1 + k, u.1.1 + u.1.2 + k - 1) ∈ sumsetVertexSet k ∧
      (u.1.1 + k, u.1.1 + u.1.2 + k) ∈ sumsetVertexSet k := by
  obtain ⟨B, hBcard, hBrep⟩ := u.2
  have hB2 : 2 ≤ B.card := by omega
  obtain ⟨A, hAnorm, hBA⟩ := PaperLib.Finset.exists_isNormalized_isAffineEquiv hB2
  have hAcard : A.card = k - 1 := hBA.card_eq.symm.trans hBcard
  have hA2 : (2 • A).card = u.1.1 := by
    have hfst := congrArg Prod.fst hBrep
    simpa [graphRep_apply] using (hBA.card_nsmul_eq 2).symm.trans hfst
  have hA3 : (3 • A).card = u.1.2 := by
    have hsnd := congrArg Prod.snd hBrep
    simpa [graphRep_apply] using (hBA.card_nsmul_eq 3).symm.trans hsnd
  have hAne : A.Nonempty := hAnorm.nonempty
  have h0A : (0 : ℤ) ∈ A := hAnorm.zero_mem
  let d : ℤ := A.max' hAne
  have hd_mem : d ∈ A := Finset.max'_mem A hAne
  have hd_pos : 0 < d := hAnorm.max'_pos
  have hA_bounds : ∀ x ∈ A, 0 ≤ x ∧ x ≤ d := fun x hx ↦
    ⟨hAnorm.nonneg hx, Finset.le_max' A x hx⟩
  have h2A_bounds : ∀ z ∈ 2 • A, 0 ≤ z ∧ z ≤ 2 * d := by
    intro z hz
    rw [two_smul_eq_add, Finset.mem_add] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have hx' := hA_bounds x hx
    have hy' := hA_bounds y hy
    omega
  have h3A_bounds : ∀ z ∈ 3 • A, 0 ≤ z ∧ z ≤ 3 * d := by
    intro z hz
    rw [three_smul_eq_add, Finset.mem_add] at hz
    obtain ⟨w, hw, z', hz', rfl⟩ := hz
    rw [Finset.mem_add] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := hw
    have hx' := hA_bounds x hx
    have hy' := hA_bounds y hy
    have hz'' := hA_bounds z' hz'
    omega
  let A1 : Finset ℤ := A ∪ {3 * d}
  let A2 : Finset ℤ := A ∪ {3 * d + 1}
  have hA1_card : A1.card = k := by
    dsimp [A1]
    rw [card_union_of_lt (fun x hx y hy ↦ by
      rw [Finset.mem_singleton] at hy; subst hy; linarith [(hA_bounds x hx).2])]
    simp only [Finset.card_singleton]; omega
  have hA2_card : A2.card = k := by
    dsimp [A2]
    rw [card_union_of_lt (fun x hx y hy ↦ by
      rw [Finset.mem_singleton] at hy; subst hy; linarith [(hA_bounds x hx).2])]
    simp only [Finset.card_singleton]; omega
  have hinj : ∀ c : ℤ, Function.Injective (fun x : ℤ ↦ x + c) :=
    fun c x y h ↦ add_right_cancel h
  have h2A1_card : (2 • A1).card = u.1.1 + k := by
    dsimp [A1]
    rw [two_smul_union_singleton, card_union_of_lt, card_union_of_lt,
      Finset.card_image_of_injective _ (hinj _), Finset.card_singleton, hA2, hAcard]
    · omega
    · intro x hx y hy
      rw [Finset.mem_image] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      linarith [(h2A_bounds x hx).2, (hA_bounds a ha).1]
    · intro x hx y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · linarith [(h2A_bounds x hx).2]
      · rw [Finset.mem_image] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        linarith [(hA_bounds a ha).2]
  have h2A2_card : (2 • A2).card = u.1.1 + k := by
    dsimp [A2]
    rw [two_smul_union_singleton, card_union_of_lt, card_union_of_lt,
      Finset.card_image_of_injective _ (hinj _), Finset.card_singleton, hA2, hAcard]
    · omega
    · intro x hx y hy
      rw [Finset.mem_image] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      linarith [(h2A_bounds x hx).2, (hA_bounds a ha).1]
    · intro x hx y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · linarith [(h2A_bounds x hx).2]
      · rw [Finset.mem_image] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        linarith [(hA_bounds a ha).2]
  have h3A2_card : (3 • A2).card = u.1.1 + u.1.2 + k := by
    dsimp [A2]
    rw [three_smul_union_singleton, card_union_of_lt, card_union_of_lt, card_union_of_lt,
      Finset.card_image_of_injective _ (hinj _), Finset.card_image_of_injective _ (hinj _),
      Finset.card_singleton, hA3, hA2, hAcard]
    · omega
    · intro x hx y hy
      rw [Finset.mem_image] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      linarith [(h3A_bounds x hx).2, (h2A_bounds w hw).1]
    · intro x hx y hy
      rw [Finset.mem_image] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · linarith [(h3A_bounds x hx).2, (hA_bounds a ha).1]
      · rw [Finset.mem_image] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        linarith [(h2A_bounds w hw).2, (hA_bounds a ha).1]
    · intro x hx y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      simp only [Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · linarith [(h3A_bounds x hx).2]
      · rw [Finset.mem_image] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        linarith [(h2A_bounds w hw).2]
      · rw [Finset.mem_image] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        linarith [(hA_bounds a ha).2]
  have h3A1_card : (3 • A1).card = u.1.1 + u.1.2 + k - 1 := by
    dsimp [A1]
    rw [three_smul_union_singleton, card_union_of_lt, card_union_of_lt]
    · have hinter : 3 • A ∩ (2 • A).image (· + 3 * d) = {3 * d} := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨hz3, w, hw, rfl⟩
          linarith [(h3A_bounds (w + 3 * d) hz3).2, (h2A_bounds w hw).1]
        · rintro rfl
          refine ⟨?_, 0, ?_, by ring⟩
          · rw [three_smul_eq_add, show 3 * d = d + d + d by ring]
            exact Finset.add_mem_add (Finset.add_mem_add hd_mem hd_mem) hd_mem
          · rw [two_smul_eq_add]
            exact Finset.add_mem_add h0A h0A
      have hU := Finset.card_union_add_card_inter (3 • A) ((2 • A).image (· + 3 * d))
      rw [hinter, Finset.card_singleton, Finset.card_image_of_injective _ (hinj _), hA3, hA2] at hU
      have hpos2 : 1 ≤ u.1.1 := by
        rw [← hA2]
        exact Finset.card_pos.mpr ⟨0, by rw [two_smul_eq_add]; exact Finset.add_mem_add h0A h0A⟩
      have hpos3 : 1 ≤ u.1.2 := by
        rw [← hA3]
        exact Finset.card_pos.mpr
          ⟨0, by rw [three_smul_eq_add]; exact Finset.add_mem_add (Finset.add_mem_add h0A h0A) h0A⟩
      rw [Finset.card_image_of_injective _ (hinj _), Finset.card_singleton, hAcard]
      omega
    · intro x hx y hy
      rw [Finset.mem_image] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · linarith [(h3A_bounds x hx).2, (hA_bounds a ha).1]
      · rw [Finset.mem_image] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        linarith [(h2A_bounds w hw).2, (hA_bounds a ha).1]
    · intro x hx y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      simp only [Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · linarith [(h3A_bounds x hx).2]
      · rw [Finset.mem_image] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        linarith [(h2A_bounds w hw).2]
      · rw [Finset.mem_image] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        linarith [(hA_bounds a ha).2]
  exact ⟨⟨A1, hA1_card, by rw [graphRep_apply, h2A1_card, h3A1_card]⟩,
    ⟨A2, hA2_card, by rw [graphRep_apply, h2A2_card, h3A2_card]⟩⟩

private def phi1 (k : ℕ) (hk : 4 ≤ k) (u : sumsetVertexSet (k - 1)) : sumsetVertexSet k :=
  ⟨(u.1.1 + k, u.1.1 + u.1.2 + k - 1), (sumsetVertexSet_step hk u).1⟩

private def phi2 (k : ℕ) (hk : 4 ≤ k) (u : sumsetVertexSet (k - 1)) : sumsetVertexSet k :=
  ⟨(u.1.1 + k, u.1.1 + u.1.2 + k), (sumsetVertexSet_step hk u).2⟩

private lemma phi2_reachable_of_adj {k : ℕ} (hk : 4 ≤ k) {u v : sumsetVertexSet (k - 1)}
    (huv : (sumsetGraph (k - 1)).Adj u v) :
    (sumsetGraph k).Reachable (phi2 k hk u) (phi2 k hk v) := by
  rw [sumsetGraph_adj_iff] at huv
  obtain ⟨hne, hx, hy⟩ := huv
  have hne_coords : u.1 ≠ v.1 := fun h ↦ hne (Subtype.ext h)
  have hdx : Int.natAbs ((u.1.1 : ℤ) - v.1.1) ≤ 1 := hx
  have hdy : Int.natAbs ((u.1.2 : ℤ) - v.1.2) ≤ 1 := hy
  by_cases hsum : Int.natAbs (((u.1.1 : ℤ) - v.1.1) + ((u.1.2 : ℤ) - v.1.2)) ≤ 1
  · have hadj : (sumsetGraph k).Adj (phi2 k hk u) (phi2 k hk v) :=
      adj_of_coords
        (by
          dsimp [phi2]
          intro h
          injection h with h1 h2
          exact hne_coords (Prod.ext (by omega) (by omega)))
        (by dsimp [phi2]; omega)
        (by dsimp [phi2]; omega)
    exact hadj.reachable
  · have hcases : ((u.1.1 : ℤ) - v.1.1 = 1 ∧ (u.1.2 : ℤ) - v.1.2 = 1) ∨
        ((u.1.1 : ℤ) - v.1.1 = -1 ∧ (u.1.2 : ℤ) - v.1.2 = -1) := by omega
    rcases hcases with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
    · have h1 : (sumsetGraph k).Adj (phi2 k hk u) (phi1 k hk u) :=
        adj_of_coords (by dsimp [phi2, phi1]; intro h; injection h with _ h2; omega)
          (by dsimp [phi2, phi1]; omega) (by dsimp [phi2, phi1]; omega)
      have h2 : (sumsetGraph k).Adj (phi1 k hk u) (phi2 k hk v) :=
        adj_of_coords (by dsimp [phi1, phi2]; intro h; injection h with h1 _; omega)
          (by dsimp [phi1, phi2]; omega) (by dsimp [phi1, phi2]; omega)
      exact h1.reachable.trans h2.reachable
    · have h1 : (sumsetGraph k).Adj (phi2 k hk u) (phi1 k hk v) :=
        adj_of_coords (by dsimp [phi2, phi1]; intro h; injection h with h1 _; omega)
          (by dsimp [phi2, phi1]; omega) (by dsimp [phi2, phi1]; omega)
      have h2 : (sumsetGraph k).Adj (phi1 k hk v) (phi2 k hk v) :=
        adj_of_coords (by dsimp [phi1, phi2]; intro h; injection h with _ h2; omega)
          (by dsimp [phi1, phi2]; omega) (by dsimp [phi1, phi2]; omega)
      exact h1.reachable.trans h2.reachable

private lemma phi2_reachable_of_reachable {k : ℕ} (hk : 4 ≤ k) {u v : sumsetVertexSet (k - 1)}
    (huv : (sumsetGraph (k - 1)).Reachable u v) :
    (sumsetGraph k).Reachable (phi2 k hk u) (phi2 k hk v) := by
  obtain ⟨w⟩ := huv
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (phi2_reachable_of_adj hk hadj).trans ih

/-- For every `k ≥ 3`, the vertices `(2 * k, 3 * k)` and
`(Nat.choose (k + 1) 2, Nat.choose (k + 2) 3)` are connected in `sumsetGraph k`. -/
theorem thmh3_graph_connected {k : ℕ} (hk : 3 ≤ k) :
    ∃ (u v : sumsetVertexSet k),
      u.1 = (2 * k, 3 * k) ∧
      v.1 = (Nat.choose (k + 1) 2, Nat.choose (k + 2) 3) ∧
      (sumsetGraph k).Reachable u v := by
  induction k, hk using Nat.le_induction with
  | base =>
    let u : sumsetVertexSet 3 := ⟨(6, 9), sumsetVertexSet_three_witness.1⟩
    let v : sumsetVertexSet 3 := ⟨(6, 10), sumsetVertexSet_three_witness.2⟩
    have hadj : (sumsetGraph 3).Adj u v :=
      adj_of_coords (by decide) (by decide) (by decide)
    exact ⟨u, v, rfl, by decide, hadj.reachable⟩
  | succ m hm ih =>
    have hm1 : 4 ≤ m + 1 := by omega
    obtain ⟨u', v', hu', hv', hreach'⟩ := ih
    have hphi : (sumsetGraph (m + 1)).Reachable (phi2 (m + 1) hm1 u') (phi2 (m + 1) hm1 v') :=
      phi2_reachable_of_reachable hm1 hreach'
    have hu_phi : (phi2 (m + 1) hm1 u').1 = (3 * (m + 1) - 2, 6 * (m + 1) - 5) := by
      dsimp [phi2]
      have h1 := congrArg Prod.fst hu'
      have h2 := congrArg Prod.snd hu'
      dsimp at h1 h2
      ext <;> dsimp <;> omega
    have hv_phi : (phi2 (m + 1) hm1 v').1 =
        (Nat.choose (m + 2) 2, Nat.choose (m + 3) 3) := by
      dsimp [phi2]
      have h1 := congrArg Prod.fst hv'
      have h2 := congrArg Prod.snd hv'
      dsimp at h1 h2
      have hc1 : Nat.choose (m + 2) 2 = Nat.choose (m + 1) 2 + (m + 1) := by
        rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]; ring
      have hc2 : Nat.choose (m + 3) 3 = Nat.choose (m + 1) 2 + Nat.choose (m + 2) 3 + (m + 1) := by
        rw [Nat.choose_succ_succ (m + 2) 2, hc1]; ring
      ext <;> dsimp <;> omega
    obtain ⟨u0, umid, hu0, humid, hlem⟩ := lemmanew hm1
    have hmid_eq : umid = phi2 (m + 1) hm1 u' := Subtype.ext (humid.trans hu_phi.symm)
    rw [hmid_eq] at hlem
    exact ⟨u0, phi2 (m + 1) hm1 v', hu0, hv_phi, hlem.trans hphi⟩

/-- Nonemptiness witness for `sumsetVertexSet 6`: both `(12, 18)` and `(21, 56)` belong to
`sumsetVertexSet 6`. -/
theorem sumsetVertexSet_six_witness :
    (12, 18) ∈ sumsetVertexSet 6 ∧ (21, 56) ∈ sumsetVertexSet 6 := by
  obtain ⟨u, v, hu, hv, _⟩ := thmh3_graph_connected (k := 6) (by omega)
  have hu' : u.1 = (12, 18) := by simpa using hu
  have hv' : v.1 = (21, 56) := by
    rw [hv]
    decide
  exact ⟨hu' ▸ u.2, hv' ▸ v.2⟩

private lemma exists_vertex_snd_eq_of_walk {k : ℕ} {u v : sumsetVertexSet k}
    (w : (sumsetGraph k).Walk u v) (t : ℕ) (hlo : u.1.2 ≤ t) (hhi : t ≤ v.1.2) :
    ∃ p : sumsetVertexSet k, p.1.2 = t := by
  revert hlo hhi
  induction w with
  | @nil a => intro hlo hhi; exact ⟨a, by omega⟩
  | @cons a b c hadj _ ih =>
    intro hlo hhi
    by_cases hEq : t = a.1.2
    · exact ⟨a, hEq.symm⟩
    · rw [sumsetGraph_adj_iff] at hadj
      have hle : b.1.2 ≤ t := by
        have hab := hadj.2.2
        omega
      exact ih hle hhi

/-- Exact three-fold sumset size range (Theorem `thmh3`): for every `k > 2`,
`Finset.sumsetSizeSet ℤ 3 k = {3 * k - 2} ∪ Set.Icc (3 * k) (Nat.choose (k + 2) 3)`. -/
theorem thmh3 {k : ℕ} (hk : 2 < k) :
    Finset.sumsetSizeSet ℤ 3 k = {3 * k - 2} ∪ Set.Icc (3 * k) (Nat.choose (k + 2) 3) := by
  refine Set.Subset.antisymm (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have hbound := (trivial_bound (h := 3) (k := k) (by omega)).1 ht
    have hnot : 3 * k - 1 ∉ Finset.sumsetSizeSet ℤ 3 k := fun hmem ↦
      Set.disjoint_left.mp (Finset.disjoint_Icc_sumsetSizeSet_int 3 k)
        (by simp only [Set.mem_Icc, PNat.val_ofNat]; omega) hmem
    simp only [Set.mem_Icc, PNat.val_ofNat] at hbound
    have hne : t ≠ 3 * k - 1 := fun h ↦ hnot (h ▸ ht)
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
    rw [show 3 + k - 1 = k + 2 by omega] at hbound
    omega
  · simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc] at ht
    rcases ht with rfl | ⟨hlo, hhi⟩
    · have hlow := lower_endpoint_mem_sumsetSizeSet (h := 3) (k := k) (by omega)
      simpa [show 3 * k - 3 + 1 = 3 * k - 2 by omega] using hlow
    · obtain ⟨u, v, hu, hv, hreach⟩ := thmh3_graph_connected (k := k) (by omega)
      obtain ⟨w⟩ := hreach
      have hu2 : u.1.2 = 3 * k := by simpa using congrArg Prod.snd hu
      have hv2 : v.1.2 = Nat.choose (k + 2) 3 := by simpa using congrArg Prod.snd hv
      obtain ⟨p, hp⟩ := exists_vertex_snd_eq_of_walk w t (hu2 ▸ hlo) (hv2 ▸ hhi)
      obtain ⟨A, hAcard, hArep⟩ := p.2
      have hcard3 : (Finset.pnatSumset 3 A).card = t := by
        rw [Finset.pnatSumset_eq_nsmul]
        have hsnd := congrArg Prod.snd hArep
        simpa [graphRep_apply, hp] using hsnd
      exact ⟨A, hAcard, hcard3⟩

/-- `Finset.RajagopalThreeFoldRange` holds unconditionally. -/
theorem rajagopalThreeFoldRange_holds : Finset.RajagopalThreeFoldRange :=
  Finset.rajagopalThreeFoldRange_iff.mpr fun _ hk ↦ thmh3 hk

end MainThreeFold

end Papers.arxiv_2510_23022
