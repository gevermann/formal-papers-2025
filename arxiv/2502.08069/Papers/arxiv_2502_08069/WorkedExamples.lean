module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Da Silva, Emma Naguit, Jenna
   Rajchgot, "A note on toric ideals of graphs and Knutson-Miller-Yong decompositions",
   arXiv:2502.08069, https://arxiv.org/abs/2502.08069, DOI:
   https://doi.org/10.1142/s0219498828500727. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2502_08069.ExampleTwoFourCycles

import Mathlib.Data.Fin.VecNotation

/-!
# Worked Examples 3.5, 3.7, and 3.8 and Joint Intended-Domain Witnesses

This module formalizes the three Section 3 worked examples (extended bow-tie, `K₄`, and bow-tie)
from `RevisedManuscript.tex` (`arXiv:2502.08069v2`) inside
`namespace Papers.«arxiv-2502.08069»` under standard Lean axioms, providing explicit comparisons
between the toric chromatic bound `|ℰ| + 3` and the greedy degree bound `Δ_G + 1` as well as
joint intended-domain witnesses for the main theorems:

1. **Extended bow-tie (`extendedBowTieGraph`)**: Two triangles joined by a path of length `2`.
   `I_G = ⟨e₁e₄²e₆e₇ - e₂e₃e₅²e₈⟩` is principal, `in_<(I_G) = ⟨e₁e₄²e₆e₇⟩` under a lex order
   with `e₁` greatest, `{e₁}` is minimal, `χ(G) = 3 ≤ 4`, and `Δ_G + 1 = 4`.
2. **Complete graph `K₄` (`⊤ : SimpleGraph (Fin 4)`)**:
   `{e₁e₅ - e₃e₆, e₂e₄ - e₃e₆}` is a Gröbner basis of `I_{K₄}` under the lex order
   `e₁ > e₂ > e₃ > e₄ > e₅ > e₆`, `in_<(I_{K₄}) = ⟨e₁e₅, e₂e₄⟩`, `{e₁, e₂}` is minimal (yielding
   `χ(K₄) ≤ 5`), `χ(K₄) = 4`, `Δ_{K₄} + 1 = 4`, `height(I_{K₄}) = 2`, and `e₁` defines a
   nondegenerate KMY decomposition preserving non-bipartiteness.
3. **Bow-tie (`bowTieGraph`)**: Two triangles sharing a vertex.
   `I_G = ⟨e₁e₄e₅ - e₂e₃e₆⟩` is principal, Corollary 3.3 yields `χ(G) ≤ 4`, `χ(G) = 3`, and
   `Δ_G + 1 = 5`, showing that the toric chromatic bound strictly improves on `Δ_G + 1`.

## Main declarations

* `extendedBowTieGraph`, `extendedBowTieGraph_def`, `extendedBowTieGraph_adj`,
  `example_extendedBowTie`.
* `example_completeGraph_four`.
* `bowTieGraph`, `bowTieGraph_def`, `bowTieGraph_adj`, `example_bowTie`.

## Source correspondence

* `RevisedManuscript.tex` (`arXiv:2502.08069v2`), Section 3:
  * Extended bow-tie example: `extendedBowTieGraph`, `example_extendedBowTie`.
  * `K₄` example: `example_completeGraph_four`.
  * Bow-tie example: `bowTieGraph`, `example_bowTie`.
-/

public section

namespace Papers.arxiv_2502_08069

open SimpleGraph
open scoped MonomialOrder

private lemma triangle_not_colorable_two {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : ¬ G.Colorable 2 := by
  rintro ⟨f⟩
  have h1 := f.valid hab
  have h2 := f.valid hbc
  have h3 := f.valid hca
  have ha := (f a).2; have hb := (f b).2; have hc := (f c).2
  omega

private lemma chromaticNumber_eq_three_of_triangle_and_colorable {V : Type*} {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) (hcol : G.Colorable 3) :
    G.chromaticNumber = 3 := by
  refine le_antisymm hcol.chromaticNumber_le ?_
  by_contra hlt
  have hle2 : G.chromaticNumber ≤ 2 := Order.le_of_lt_add_one (not_le.mp hlt)
  exact triangle_not_colorable_two hab hbc hca
    (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle2)

private lemma injective_vecCons_subtype {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : Fin n → G.edgeSet)
    (h : (List.ofFn (fun i ↦ (f i).1)).Nodup) :
    Function.Injective f := by
  intro i j hij
  have hv : (f i).1 = (f j).1 := congrArg Subtype.val hij
  have hget : (List.ofFn (fun k ↦ (f k).1))[i.1]'(by simp) =
      (List.ofFn (fun k ↦ (f k).1))[j.1]'(by simp) := by
    simpa using hv
  have hfin : (⟨i.1, by simp⟩ : Fin (List.ofFn (fun k ↦ (f k).1)).length) = ⟨j.1, by simp⟩ :=
    (List.nodup_iff_injective_getElem.mp h) hget
  exact Fin.ext (Fin.mk.inj hfin)

private lemma linearCombination_edgeExponent_eq_sum {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (eqv : Fin n ≃ G.edgeSet) (u : G.edgeSet →₀ ℕ) :
    Finsupp.linearCombination ℕ G.edgeExponent u =
      ∑ i : Fin n, u (eqv i) • G.edgeExponent (eqv i) := by
  classical
  have hu_eq : u = ∑ i : Fin n, Finsupp.single (eqv i) (u (eqv i)) := by
    ext x
    obtain ⟨j, rfl⟩ := eqv.surjective x
    change u (eqv j) =
      (Finsupp.applyAddHom (eqv j)) (∑ i : Fin n, Finsupp.single (eqv i) (u (eqv i)))
    rw [map_sum]
    simp [Finsupp.applyAddHom_apply, Finsupp.single_apply, eqv.injective.eq_iff]
  conv_lhs => rw [hu_eq]
  simp [map_sum, Finsupp.linearCombination_single]

private lemma edgeExponent_eq_single_add_single {V : Type*} {G : SimpleGraph V}
    {e x : G.edgeSet} {a b : V} (hx : x = e) (he : e.1 = s(a, b)) :
    G.edgeExponent x = Finsupp.single a 1 + Finsupp.single b 1 := by
  rw [hx, SimpleGraph.edgeExponent_apply, he]
  exact SimpleGraph.edgeSym2Exponent_mk a b

private lemma linearCombination_edgeExponent_fin6 {V : Type*} {G : SimpleGraph V}
    (eqv : Fin 6 ≃ G.edgeSet) {e₀ e₁ e₂ e₃ e₄ e₅ : G.edgeSet}
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ : V}
    (h₀ : eqv 0 = e₀) (he₀ : e₀.1 = s(a₀, b₀))
    (h₁ : eqv 1 = e₁) (he₁ : e₁.1 = s(a₁, b₁))
    (h₂ : eqv 2 = e₂) (he₂ : e₂.1 = s(a₂, b₂))
    (h₃ : eqv 3 = e₃) (he₃ : e₃.1 = s(a₃, b₃))
    (h₄ : eqv 4 = e₄) (he₄ : e₄.1 = s(a₄, b₄))
    (h₅ : eqv 5 = e₅) (he₅ : e₅.1 = s(a₅, b₅))
    (u : G.edgeSet →₀ ℕ) :
    Finsupp.linearCombination ℕ G.edgeExponent u =
      u (eqv 0) • (Finsupp.single a₀ 1 + Finsupp.single b₀ 1) +
      u (eqv 1) • (Finsupp.single a₁ 1 + Finsupp.single b₁ 1) +
      u (eqv 2) • (Finsupp.single a₂ 1 + Finsupp.single b₂ 1) +
      u (eqv 3) • (Finsupp.single a₃ 1 + Finsupp.single b₃ 1) +
      u (eqv 4) • (Finsupp.single a₄ 1 + Finsupp.single b₄ 1) +
      u (eqv 5) • (Finsupp.single a₅ 1 + Finsupp.single b₅ 1) := by
  rw [linearCombination_edgeExponent_eq_sum eqv u, Fin.sum_univ_six,
    edgeExponent_eq_single_add_single h₀ he₀,
    edgeExponent_eq_single_add_single h₁ he₁,
    edgeExponent_eq_single_add_single h₂ he₂,
    edgeExponent_eq_single_add_single h₃ he₃,
    edgeExponent_eq_single_add_single h₄ he₄,
    edgeExponent_eq_single_add_single h₅ he₅]

private lemma single2_le {ι : Type*} {a b : ι} (hab : a ≠ b)
    {w : ι →₀ ℕ} (ha : 1 ≤ w a) (hb : 1 ≤ w b) :
    Finsupp.single a 1 + Finsupp.single b 1 ≤ w := by
  classical
  intro x
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : a = x
  · subst h1; simp [hab.symm, ha]
  · by_cases h2 : b = x
    · subst h2; simp [h1, hb]
    · simp [h1, h2]

private lemma single3_le {ι : Type*} {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {w : ι →₀ ℕ} (ha : 1 ≤ w a) (hb : 1 ≤ w b) (hc : 1 ≤ w c) :
    Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 ≤ w := by
  classical
  intro x
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : a = x
  · subst h1; simp [hab.symm, hac.symm, ha]
  · by_cases h2 : b = x
    · subst h2; simp [h1, hbc.symm, hb]
    · by_cases h3 : c = x
      · subst h3; simp [h1, h2, hc]
      · simp [h1, h2, h3]

private lemma single4_le {ι : Type*} {a b c d : ι} {ca cb cc cd : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {w : ι →₀ ℕ} (ha : ca ≤ w a) (hb : cb ≤ w b) (hc : cc ≤ w c) (hd : cd ≤ w d) :
    Finsupp.single a ca + Finsupp.single b cb + Finsupp.single c cc + Finsupp.single d cd ≤ w := by
  classical
  intro x
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : a = x
  · subst h1; simp [hab.symm, hac.symm, had.symm, ha]
  · by_cases h2 : b = x
    · subst h2; simp [h1, hbc.symm, hbd.symm, hb]
    · by_cases h3 : c = x
      · subst h3; simp [h1, h2, hcd.symm, hc]
      · by_cases h4 : d = x
        · subst h4; simp [h1, h2, h3, hd]
        · simp [h1, h2, h3, h4]

private lemma extendedBowTie_primitive_cases (u v : Fin 8 → ℕ)
    (hne : ∃ i, u i ≠ v i) (hd : ∀ i, u i = 0 ∨ v i = 0)
    (hv0 : u 0 + u 1 = v 0 + v 1)
    (hv1 : u 0 + u 2 = v 0 + v 2)
    (hv2 : u 1 + u 2 + u 3 = v 1 + v 2 + v 3)
    (hv3 : u 3 + u 4 = v 3 + v 4)
    (hv4 : u 4 + u 5 + u 6 = v 4 + v 5 + v 6)
    (hv5 : u 5 + u 7 = v 5 + v 7)
    (hv6 : u 6 + u 7 = v 6 + v 7) :
    (1 ≤ u 0 ∧ 2 ≤ u 3 ∧ 1 ≤ u 5 ∧ 1 ≤ u 6 ∧ 1 ≤ v 1 ∧ 1 ≤ v 2 ∧ 2 ≤ v 4 ∧ 1 ≤ v 7) ∨
    (1 ≤ v 0 ∧ 2 ≤ v 3 ∧ 1 ≤ v 5 ∧ 1 ≤ v 6 ∧ 1 ≤ u 1 ∧ 1 ≤ u 2 ∧ 2 ≤ u 4 ∧ 1 ≤ u 7) := by
  by_cases hu0 : 0 < u 0
  · left
    have h0 : v 0 = 0 := by have := hd 0; omega
    have h1 : u 1 = 0 ∧ v 1 = u 0 := by have := hd 1; omega
    have h2 : u 2 = 0 ∧ v 2 = u 0 := by have := hd 2; omega
    have h3 : v 3 = 0 ∧ u 3 = 2 * u 0 := by have := hd 3; omega
    have h4 : u 4 = 0 ∧ v 4 = 2 * u 0 := by have := hd 4; omega
    have h56 : u 5 + u 6 = 2 * u 0 + v 5 + v 6 := by omega
    have h57 : u 5 = u 6 ∧ v 5 = v 6 := by
      have := hd 5; have := hd 6; have := hd 7; omega
    have h5 : v 5 = 0 ∧ u 5 = u 0 := by have := hd 5; omega
    have h6 : v 6 = 0 ∧ u 6 = u 0 := by have := hd 6; omega
    have h7 : u 7 = 0 ∧ v 7 = u 0 := by have := hd 7; omega
    omega
  · by_cases hv0' : 0 < v 0
    · right
      have h0 : u 0 = 0 := by have := hd 0; omega
      have h1 : v 1 = 0 ∧ u 1 = v 0 := by have := hd 1; omega
      have h2 : v 2 = 0 ∧ u 2 = v 0 := by have := hd 2; omega
      have h3 : u 3 = 0 ∧ v 3 = 2 * v 0 := by have := hd 3; omega
      have h4 : v 4 = 0 ∧ u 4 = 2 * v 0 := by have := hd 4; omega
      have h56 : v 5 + v 6 = 2 * v 0 + u 5 + u 6 := by omega
      have h57 : u 5 = u 6 ∧ v 5 = v 6 := by
        have := hd 5; have := hd 6; have := hd 7; omega
      have h5 : u 5 = 0 ∧ v 5 = v 0 := by have := hd 5; omega
      have h6 : u 6 = 0 ∧ v 6 = v 0 := by have := hd 6; omega
      have h7 : v 7 = 0 ∧ u 7 = v 0 := by have := hd 7; omega
      omega
    · exfalso
      rcases hne with ⟨i, hi⟩
      have h0 : u 0 = 0 ∧ v 0 = 0 := by omega
      have h1 : u 1 = 0 ∧ v 1 = 0 := by have := hd 1; omega
      have h2 : u 2 = 0 ∧ v 2 = 0 := by have := hd 2; omega
      have h3 : u 3 = 0 ∧ v 3 = 0 := by have := hd 3; omega
      have h4 : u 4 = 0 ∧ v 4 = 0 := by have := hd 4; omega
      have h5 : u 5 = 0 ∧ v 5 = 0 := by
        have := hd 5; have := hd 6; have := hd 7; omega
      have h6 : u 6 = 0 ∧ v 6 = 0 := by have := hd 6; omega
      have h7 : u 7 = 0 ∧ v 7 = 0 := by have := hd 7; omega
      match i with
      | 0 => exact hi (by rw [h0.1, h0.2])
      | 1 => exact hi (by rw [h1.1, h1.2])
      | 2 => exact hi (by rw [h2.1, h2.2])
      | 3 => exact hi (by rw [h3.1, h3.2])
      | 4 => exact hi (by rw [h4.1, h4.2])
      | 5 => exact hi (by rw [h5.1, h5.2])
      | 6 => exact hi (by rw [h6.1, h6.2])
      | 7 => exact hi (by rw [h7.1, h7.2])

private lemma completeFour_primitive_cases (u v : Fin 6 → ℕ)
    (hne : ∃ i, u i ≠ v i) (hd : ∀ i, u i = 0 ∨ v i = 0)
    (hv0 : u 0 + u 1 + u 5 = v 0 + v 1 + v 5)
    (hv1 : u 0 + u 2 + u 3 = v 0 + v 2 + v 3)
    (hv2 : u 1 + u 2 + u 4 = v 1 + v 2 + v 4)
    (hv3 : u 3 + u 4 + u 5 = v 3 + v 4 + v 5) :
    (1 ≤ u 0 ∧ 1 ≤ u 4 ∧ 1 ≤ v 2 ∧ 1 ≤ v 5) ∨
    (1 ≤ v 0 ∧ 1 ≤ v 4 ∧ 1 ≤ u 2 ∧ 1 ≤ u 5) ∨
    (1 ≤ u 1 ∧ 1 ≤ u 3 ∧ 1 ≤ v 2 ∧ 1 ≤ v 5) ∨
    (1 ≤ v 1 ∧ 1 ≤ v 3 ∧ 1 ≤ u 2 ∧ 1 ≤ u 5) ∨
    (1 ≤ u 0 ∧ 1 ≤ u 4 ∧ 1 ≤ v 1 ∧ 1 ≤ v 3) ∨
    (1 ≤ v 0 ∧ 1 ≤ v 4 ∧ 1 ≤ u 1 ∧ 1 ≤ u 3) := by
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
  have hd3 := hd 3; have hd4 := hd 4; have hd5 := hd 5
  by_cases hu0 : 0 < u 0
  · by_cases hv2' : 0 < v 2
    · left; omega
    · right; right; right; right; left; omega
  · by_cases hv0' : 0 < v 0
    · by_cases hu2 : 0 < u 2
      · right; left; omega
      · right; right; right; right; right; omega
    · by_cases hu1 : 0 < u 1
      · right; right; left; omega
      · by_cases hv1' : 0 < v 1
        · right; right; right; left; omega
        · exfalso
          rcases hne with ⟨i, hi⟩
          have h0 : u 0 = v 0 := by omega
          have h1 : u 1 = v 1 := by omega
          have h2 : u 2 = v 2 := by omega
          have h3 : u 3 = v 3 := by omega
          have h4 : u 4 = v 4 := by omega
          have h5 : u 5 = v 5 := by omega
          fin_cases i <;> exact hi (by assumption)

private lemma bowTie_primitive_cases (u v : Fin 6 → ℕ)
    (hne : ∃ i, u i ≠ v i) (hd : ∀ i, u i = 0 ∨ v i = 0)
    (hv0 : u 0 + u 1 = v 0 + v 1)
    (hv1 : u 0 + u 2 = v 0 + v 2)
    (hv2 : u 1 + u 2 + u 3 + u 4 = v 1 + v 2 + v 3 + v 4)
    (hv3 : u 3 + u 5 = v 3 + v 5)
    (hv4 : u 4 + u 5 = v 4 + v 5) :
    (1 ≤ u 0 ∧ 1 ≤ u 3 ∧ 1 ≤ u 4 ∧ 1 ≤ v 1 ∧ 1 ≤ v 2 ∧ 1 ≤ v 5) ∨
    (1 ≤ v 0 ∧ 1 ≤ v 3 ∧ 1 ≤ v 4 ∧ 1 ≤ u 1 ∧ 1 ≤ u 2 ∧ 1 ≤ u 5) := by
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
  have hd3 := hd 3; have hd4 := hd 4; have hd5 := hd 5
  by_cases hu0 : 0 < u 0
  · left; omega
  · by_cases hv0' : 0 < v 0
    · right; omega
    · exfalso
      rcases hne with ⟨i, hi⟩
      have h0 : u 0 = v 0 := by omega
      have h1 : u 1 = v 1 := by omega
      have h2 : u 2 = v 2 := by omega
      have h3 : u 3 = v 3 := by omega
      have h4 : u 4 = v 4 := by omega
      have h5 : u 5 = v 5 := by omega
      fin_cases i <;> exact hi (by assumption)

/-! ### 1. Example 3.5: Extended Bow-Tie Graph -/

section ExampleExtendedBowTie

/-- The extended bow-tie graph of Example 3.5: two triangles `{0, 1, 2}` and `{4, 5, 6}` joined by
a path `2 - 3 - 4` of length `2`. -/
def extendedBowTieGraph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromEdgeSet
    ({s(0, 1), s(0, 2), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(4, 6), s(5, 6)} :
      Finset (Sym2 (Fin 7)))

/-- Definitional unfolding of `extendedBowTieGraph`. -/
theorem extendedBowTieGraph_def :
    extendedBowTieGraph = SimpleGraph.fromEdgeSet
      ({s(0, 1), s(0, 2), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(4, 6), s(5, 6)} :
        Finset (Sym2 (Fin 7))) := by
  unfold extendedBowTieGraph; rfl

@[simp]
theorem extendedBowTieGraph_adj (u v : Fin 7) :
    extendedBowTieGraph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(4, 6), s(5, 6)} :
        Finset (Sym2 (Fin 7))) ∧ u ≠ v := by
  rw [extendedBowTieGraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

/-- Computable decidability of adjacency for `extendedBowTieGraph`. -/
instance instDecidableRelExtendedBowTieGraphAdj : DecidableRel extendedBowTieGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (extendedBowTieGraph_adj u v).symm

private lemma extendedBowTieGraph_connected : extendedBowTieGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h01 : extendedBowTieGraph.Adj 0 1 := by simp
  have h02 : extendedBowTieGraph.Adj 0 2 := by simp
  have h23 : extendedBowTieGraph.Adj 2 3 := by simp
  have h34 : extendedBowTieGraph.Adj 3 4 := by simp
  have h45 : extendedBowTieGraph.Adj 4 5 := by simp
  have h46 : extendedBowTieGraph.Adj 4 6 := by simp
  have hreach0 : ∀ w : Fin 7, extendedBowTieGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h02.reachable.trans h23.reachable
    · exact (h02.reachable.trans h23.reachable).trans h34.reachable
    · exact ((h02.reachable.trans h23.reachable).trans h34.reachable).trans h45.reachable
    · exact ((h02.reachable.trans h23.reachable).trans h34.reachable).trans h46.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

/-- **Example (Extended bow-tie).** On the extended bow-tie graph `G = extendedBowTieGraph` over
any field `K`:
1. `G` is connected and `I_G = ⟨e₁e₄²e₆e₇ - e₂e₃e₅²e₈⟩` is principal.
2. Under a lexicographic order with `e₁` greatest, `in_<(I_G) = ⟨e₁e₄²e₆e₇⟩`, `{e₁}` is minimal
   with `in_<(I_G) ≤ ⟨e₁⟩`, and Theorem 3.2 / Corollary 3.3 yields `χ(G) ≤ 4`.
3. Its actual chromatic number is `χ(G) = 3` and `Δ_G + 1 = 4`. -/
theorem example_extendedBowTie (K : Type*) [Field K] :
    let G := extendedBowTieGraph
    let e₁ : G.edgeSet := ⟨s(0, 1), by simp [G]⟩
    let e₂ : G.edgeSet := ⟨s(0, 2), by simp [G]⟩
    let e₃ : G.edgeSet := ⟨s(1, 2), by simp [G]⟩
    let e₄ : G.edgeSet := ⟨s(2, 3), by simp [G]⟩
    let e₅ : G.edgeSet := ⟨s(3, 4), by simp [G]⟩
    let e₆ : G.edgeSet := ⟨s(4, 5), by simp [G]⟩
    let e₇ : G.edgeSet := ⟨s(4, 6), by simp [G]⟩
    let e₈ : G.edgeSet := ⟨s(5, 6), by simp [G]⟩
    ∃ m : MonomialOrder.{0, 0} G.edgeSet,
      G.Connected ∧
      G.edgeToricIdeal K =
        Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₄ ^ 2 *
            MvPolynomial.X e₆ * MvPolynomial.X e₇ -
          MvPolynomial.X e₂ * MvPolynomial.X e₃ * MvPolynomial.X e₅ ^ 2 *
            MvPolynomial.X e₈} ∧
      (G.edgeToricIdeal K).IsPrincipal ∧
      m.initialIdeal (G.edgeToricIdeal K) =
        Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₄ ^ 2 *
          MvPolynomial.X e₆ * MvPolynomial.X e₇} ∧
      Minimal (fun S : Finset G.edgeSet ↦
        m.initialIdeal (G.edgeToricIdeal K) ≤
          Ideal.span (MvPolynomial.X '' (S : Set G.edgeSet))) {e₁} ∧
      G.chromaticNumber ≤ 4 ∧
      G.chromaticNumber = 3 ∧
      G.maxDegree + 1 = 4 := by
  classical
  intro G e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  let f : Fin 8 → G.edgeSet := ![e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈]
  have hf_inj : Function.Injective f := injective_vecCons_subtype f (by decide)
  have hf_surj : Function.Surjective f := fun ⟨xs, hxs⟩ ↦ by
    induction xs using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, extendedBowTieGraph_adj] at hxs
      have hmem := hxs.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
      · exact ⟨2, Subtype.ext h.symm⟩
      · exact ⟨3, Subtype.ext h.symm⟩
      · exact ⟨4, Subtype.ext h.symm⟩
      · exact ⟨5, Subtype.ext h.symm⟩
      · exact ⟨6, Subtype.ext h.symm⟩
      · exact ⟨7, Subtype.ext h.symm⟩
  obtain ⟨eqv, heqv0, heqv1, heqv2, heqv3, heqv4, heqv5, heqv6, heqv7⟩ :
      ∃ eqv : Fin 8 ≃ G.edgeSet, eqv 0 = e₁ ∧ eqv 1 = e₂ ∧ eqv 2 = e₃ ∧ eqv 3 = e₄ ∧
        eqv 4 = e₅ ∧ eqv 5 = e₆ ∧ eqv 6 = e₇ ∧ eqv 7 = e₈ :=
    ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let m : MonomialOrder.{0, 0} G.edgeSet :=
    restrictMonomialOrder MonomialOrder.lex eqv.symm eqv.symm.injective
  have heval : ∀ u : G.edgeSet →₀ ℕ,
      Finsupp.linearCombination ℕ G.edgeExponent u 0 = u (eqv 0) + u (eqv 1) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 1 = u (eqv 0) + u (eqv 2) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 2 = u (eqv 1) + u (eqv 2) + u (eqv 3) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 3 = u (eqv 3) + u (eqv 4) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 4 = u (eqv 4) + u (eqv 5) + u (eqv 6) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 5 = u (eqv 5) + u (eqv 7) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 6 = u (eqv 6) + u (eqv 7) := by
    intro u
    rw [linearCombination_edgeExponent_eq_sum eqv u, Fin.sum_univ_eight,
      edgeExponent_eq_single_add_single heqv0 rfl,
      edgeExponent_eq_single_add_single heqv1 rfl,
      edgeExponent_eq_single_add_single heqv2 rfl,
      edgeExponent_eq_single_add_single heqv3 rfl,
      edgeExponent_eq_single_add_single heqv4 rfl,
      edgeExponent_eq_single_add_single heqv5 rfl,
      edgeExponent_eq_single_add_single heqv6 rfl,
      edgeExponent_eq_single_add_single heqv7 rfl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  let α : G.edgeSet →₀ ℕ :=
    Finsupp.single (eqv 0) 1 + Finsupp.single (eqv 3) 2 +
      Finsupp.single (eqv 5) 1 + Finsupp.single (eqv 6) 1
  let β : G.edgeSet →₀ ℕ :=
    Finsupp.single (eqv 1) 1 + Finsupp.single (eqv 2) 1 +
      Finsupp.single (eqv 4) 2 + Finsupp.single (eqv 7) 1
  have h4sq : MvPolynomial.X e₄ ^ 2 =
      MvPolynomial.monomial (Finsupp.single (eqv 3) 2) (1 : K) := by
    rw [sq, ← heqv3, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      ← Finsupp.single_add]
  have h5sq : MvPolynomial.X e₅ ^ 2 =
      MvPolynomial.monomial (Finsupp.single (eqv 4) 2) (1 : K) := by
    rw [sq, ← heqv4, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      ← Finsupp.single_add]
  have hα : MvPolynomial.monomial α (1 : K) =
      MvPolynomial.X e₁ * MvPolynomial.X e₄ ^ 2 * MvPolynomial.X e₆ * MvPolynomial.X e₇ := by
    rw [h4sq]; simp [α, heqv0, heqv5, heqv6, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hβ : MvPolynomial.monomial β (1 : K) =
      MvPolynomial.X e₂ * MvPolynomial.X e₃ * MvPolynomial.X e₅ ^ 2 * MvPolynomial.X e₈ := by
    rw [h5sq]; simp [β, heqv1, heqv2, heqv7, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hval : ∀ (i j : Fin 8) (c : ℕ),
      Finsupp.single (eqv i) c (eqv j) = if i = j then c else 0 := by
    intro i j c; simp [Finsupp.single_apply, eqv.injective.eq_iff]
  have hlin_αβ : Finsupp.linearCombination ℕ G.edgeExponent α =
      Finsupp.linearCombination ℕ G.edgeExponent β := by
    simp only [α, β, map_add, Finsupp.linearCombination_single, one_smul, heqv0, heqv1, heqv2,
      heqv3, heqv4, heqv5, heqv6, heqv7, SimpleGraph.edgeExponent_apply,
      e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, SimpleGraph.edgeSym2Exponent_mk, two_smul]
    abel
  have hIG : G.edgeToricIdeal K =
      Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₄ ^ 2 *
          MvPolynomial.X e₆ * MvPolynomial.X e₇ -
        MvPolynomial.X e₂ * MvPolynomial.X e₃ * MvPolynomial.X e₅ ^ 2 * MvPolynomial.X e₈} := by
    refine le_antisymm ?_ ?_
    · rw [(isUniversalGroebnerBasis_primitiveBinomialSet K G).ideal_eq_span, Ideal.span_le]
      intro g hg
      rw [primitiveBinomialSet_def] at hg
      rcases hg with ⟨u, v, hprim, rfl⟩
      have hprim' := (isPrimitiveBinomial_def G u v).mp hprim
      have h1 := heval u; have h2 := heval v
      have hne : ∃ i : Fin 8, u (eqv i) ≠ v (eqv i) := by
        by_contra hall; push Not at hall
        apply hprim'.1; ext x; obtain ⟨i, rfl⟩ := eqv.surjective x; exact hall i
      have hd : ∀ i : Fin 8, u (eqv i) = 0 ∨ v (eqv i) = 0 := fun i ↦ by
        by_cases hz : u (eqv i) = 0
        · exact Or.inl hz
        · exact Or.inr (hprim.eq_zero_of_pos (Nat.pos_of_ne_zero hz))
      have hcases := extendedBowTie_primitive_cases (fun i ↦ u (eqv i)) (fun i ↦ v (eqv i)) hne hd
        (by rw [← h1.1, ← h2.1, hprim'.2.1])
        (by rw [← h1.2.1, ← h2.2.1, hprim'.2.1])
        (by rw [← h1.2.2.1, ← h2.2.2.1, hprim'.2.1])
        (by rw [← h1.2.2.2.1, ← h2.2.2.2.1, hprim'.2.1])
        (by rw [← h1.2.2.2.2.1, ← h2.2.2.2.2.1, hprim'.2.1])
        (by rw [← h1.2.2.2.2.2.1, ← h2.2.2.2.2.2.1, hprim'.2.1])
        (by rw [← h1.2.2.2.2.2.2, ← h2.2.2.2.2.2.2, hprim'.2.1])
      have heqv_ne : ∀ i j : Fin 8, i ≠ j → eqv i ≠ eqv j := fun i j hij h ↦ hij (eqv.injective h)
      have hαβ : α ≠ β := fun h ↦ by
        have := congrArg (fun p : G.edgeSet →₀ ℕ ↦ p (eqv 0)) h; simp [α, β, hval] at this
      rcases hcases with ⟨h0, h3, h5, h6, h1', h2', h4', h7'⟩ |
        ⟨h0, h3, h5, h6, h1', h2', h4', h7'⟩
      · obtain ⟨rfl, rfl⟩ := hprim'.2.2 α β hαβ hlin_αβ
          (single4_le (heqv_ne 0 3 (by decide)) (heqv_ne 0 5 (by decide)) (heqv_ne 0 6 (by decide))
            (heqv_ne 3 5 (by decide)) (heqv_ne 3 6 (by decide)) (heqv_ne 5 6 (by decide))
            h0 h3 h5 h6)
          (single4_le (heqv_ne 1 2 (by decide)) (heqv_ne 1 4 (by decide)) (heqv_ne 1 7 (by decide))
            (heqv_ne 2 4 (by decide)) (heqv_ne 2 7 (by decide)) (heqv_ne 4 7 (by decide))
            h1' h2' h4' h7')
        rw [hα, hβ]; exact Ideal.subset_span rfl
      · obtain ⟨rfl, rfl⟩ := hprim'.2.2 β α hαβ.symm hlin_αβ.symm
          (single4_le (heqv_ne 1 2 (by decide)) (heqv_ne 1 4 (by decide)) (heqv_ne 1 7 (by decide))
            (heqv_ne 2 4 (by decide)) (heqv_ne 2 7 (by decide)) (heqv_ne 4 7 (by decide))
            h1' h2' h4' h7')
          (single4_le (heqv_ne 0 3 (by decide)) (heqv_ne 0 5 (by decide)) (heqv_ne 0 6 (by decide))
            (heqv_ne 3 5 (by decide)) (heqv_ne 3 6 (by decide)) (heqv_ne 5 6 (by decide))
            h0 h3 h5 h6)
        rw [hα, hβ]
        have hgen : MvPolynomial.X e₁ * MvPolynomial.X e₄ ^ 2 *
            MvPolynomial.X e₆ * MvPolynomial.X e₇ -
            MvPolynomial.X e₂ * MvPolynomial.X e₃ * MvPolynomial.X e₅ ^ 2 *
            MvPolynomial.X e₈ ∈ Ideal.span
            ({MvPolynomial.X e₁ * MvPolynomial.X e₄ ^ 2 *
              MvPolynomial.X e₆ * MvPolynomial.X e₇ -
              MvPolynomial.X e₂ * MvPolynomial.X e₃ * MvPolynomial.X e₅ ^ 2 *
              MvPolynomial.X e₈} : Set (MvPolynomial G.edgeSet K)) := Ideal.subset_span rfl
        simpa only [SetLike.mem_coe, neg_sub] using Submodule.neg_mem _ hgen
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hα, ← hβ,
        SimpleGraph.mem_edgeToricIdeal_iff, map_sub, SimpleGraph.edgeToricHom_monomial,
        SimpleGraph.edgeToricHom_monomial, hlin_αβ, sub_self]
  have hprin : (G.edgeToricIdeal K).IsPrincipal := ⟨⟨_, hIG⟩⟩
  have hsymm : ∀ i : Fin 8, eqv.symm (eqv i) = i := fun i ↦ eqv.symm_apply_apply i
  have hlt : β ≺[m] α := restrictLex_lt_of_first_diff eqv.symm eqv.symm.injective 0
    (fun j hj ↦ absurd hj (Fin.not_lt_zero j))
    (by
      simp only [α, β, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hsymm,
        Finsupp.add_apply, Finsupp.single_apply]
      decide)
  have hInit : m.initialIdeal (G.edgeToricIdeal K) =
      Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₄ ^ 2 *
        MvPolynomial.X e₆ * MvPolynomial.X e₇} := by
    rw [hIG, m.initialIdeal_span_singleton, ← hα, ← hβ,
      leadingTerm_monomial_sub_monomial m hlt, hα]
  have hInit_ne : m.initialIdeal (G.edgeToricIdeal K) ≠ ⊥ := by
    rw [hInit, ne_eq, Ideal.span_singleton_eq_bot, ← hα, MvPolynomial.monomial_eq_zero]
    exact one_ne_zero
  have hmin : Minimal (fun S : Finset G.edgeSet ↦
      m.initialIdeal (G.edgeToricIdeal K) ≤
        Ideal.span (MvPolynomial.X '' (S : Set G.edgeSet))) {e₁} := by
    refine minimal_singleton_initialIdeal_le hInit_ne ?_
    rw [hInit, Ideal.span_le, Set.singleton_subset_iff, mul_assoc, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨e₁, by simp, rfl⟩)
  have hcol3 : G.Colorable 3 := ⟨SimpleGraph.Coloring.mk ![0, 1, 2, 0, 2, 0, 1] fun {u v} h ↦ by
    fin_cases u <;> fin_cases v <;> simp [G] at h ⊢⟩
  have hχ3 : G.chromaticNumber = 3 :=
    chromaticNumber_eq_three_of_triangle_and_colorable (a := 0) (b := 1) (c := 2)
      (by simp [G]) (by simp [G]) (by simp [G]) hcol3
  have hmax : G.maxDegree + 1 = 4 := by
    have hdeg : G.maxDegree = 3 := by decide
    omega
  exact ⟨m, extendedBowTieGraph_connected, hIG, hprin, hInit, hmin,
    chromaticNumber_le_four_of_isPrincipal hprin, hχ3, hmax⟩

end ExampleExtendedBowTie

/-! ### 2. Example 3.7: The Complete Graph `K₄` -/

section ExampleCompleteFour

private lemma completeFour_isPrimitive_13 (eqv : Fin 6 ≃ (⊤ : SimpleGraph (Fin 4)).edgeSet)
    (heval : ∀ u : (⊤ : SimpleGraph (Fin 4)).edgeSet →₀ ℕ,
      Finsupp.linearCombination ℕ (⊤ : SimpleGraph (Fin 4)).edgeExponent u 0 =
        u (eqv 0) + u (eqv 1) + u (eqv 5) ∧
      Finsupp.linearCombination ℕ (⊤ : SimpleGraph (Fin 4)).edgeExponent u 1 =
        u (eqv 0) + u (eqv 2) + u (eqv 3) ∧
      Finsupp.linearCombination ℕ (⊤ : SimpleGraph (Fin 4)).edgeExponent u 2 =
        u (eqv 1) + u (eqv 2) + u (eqv 4) ∧
      Finsupp.linearCombination ℕ (⊤ : SimpleGraph (Fin 4)).edgeExponent u 3 =
        u (eqv 3) + u (eqv 4) + u (eqv 5))
    (hlin13 : Finsupp.linearCombination ℕ (⊤ : SimpleGraph (Fin 4)).edgeExponent
        (Finsupp.single (eqv 0) 1 + Finsupp.single (eqv 4) 1) =
      Finsupp.linearCombination ℕ (⊤ : SimpleGraph (Fin 4)).edgeExponent
        (Finsupp.single (eqv 2) 1 + Finsupp.single (eqv 5) 1)) :
    IsPrimitiveBinomial (⊤ : SimpleGraph (Fin 4))
      (Finsupp.single (eqv 0) 1 + Finsupp.single (eqv 4) 1)
      (Finsupp.single (eqv 2) 1 + Finsupp.single (eqv 5) 1) := by
  classical
  let μ₁ := Finsupp.single (eqv 0) 1 + Finsupp.single (eqv 4) 1
  let μ₃ := Finsupp.single (eqv 2) 1 + Finsupp.single (eqv 5) 1
  have hval : ∀ (i j : Fin 6), Finsupp.single (eqv i) 1 (eqv j) = if i = j then 1 else 0 := by
    intro i j; simp [Finsupp.single_apply, eqv.injective.eq_iff]
  rw [isPrimitiveBinomial_def]
  refine ⟨fun h ↦ by
    have := congrArg (fun p : (⊤ : SimpleGraph (Fin 4)).edgeSet →₀ ℕ ↦ p (eqv 0)) h
    simp [hval] at this,
    hlin13, ?_⟩
  intro a b hab hlab ha hb
  have h1 := heval a; have h2 := heval b
  have ha_le : ∀ i : Fin 6, a (eqv i) ≤ μ₁ (eqv i) := fun i ↦ ha (eqv i)
  have hb_le : ∀ i : Fin 6, b (eqv i) ≤ μ₃ (eqv i) := fun i ↦ hb (eqv i)
  have ha1 : a (eqv 1) = 0 := Nat.eq_zero_of_le_zero (by simpa [μ₁, hval] using ha_le 1)
  have ha2 : a (eqv 2) = 0 := Nat.eq_zero_of_le_zero (by simpa [μ₁, hval] using ha_le 2)
  have ha3 : a (eqv 3) = 0 := Nat.eq_zero_of_le_zero (by simpa [μ₁, hval] using ha_le 3)
  have ha5 : a (eqv 5) = 0 := Nat.eq_zero_of_le_zero (by simpa [μ₁, hval] using ha_le 5)
  have hb0 : b (eqv 0) = 0 := Nat.eq_zero_of_le_zero (by simpa [μ₃, hval] using hb_le 0)
  have hb1 : b (eqv 1) = 0 := Nat.eq_zero_of_le_zero (by simpa [μ₃, hval] using hb_le 1)
  have hb3 : b (eqv 3) = 0 := Nat.eq_zero_of_le_zero (by simpa [μ₃, hval] using hb_le 3)
  have hb4 : b (eqv 4) = 0 := Nat.eq_zero_of_le_zero (by simpa [μ₃, hval] using hb_le 4)
  have ha0_le : a (eqv 0) ≤ 1 := by simpa [μ₁, hval] using ha_le 0
  have ha4_le : a (eqv 4) ≤ 1 := by simpa [μ₁, hval] using ha_le 4
  have hb2_le : b (eqv 2) ≤ 1 := by simpa [μ₃, hval] using hb_le 2
  have hb5_le : b (eqv 5) ≤ 1 := by simpa [μ₃, hval] using hb_le 5
  have heq05 : a (eqv 0) = b (eqv 5) := by
    have hv0 : a (eqv 0) + a (eqv 1) + a (eqv 5) = b (eqv 0) + b (eqv 1) + b (eqv 5) := by
      rw [← h1.1, ← h2.1, hlab]
    omega
  have heq02 : a (eqv 0) = b (eqv 2) := by
    have hv1 : a (eqv 0) + a (eqv 2) + a (eqv 3) = b (eqv 0) + b (eqv 2) + b (eqv 3) := by
      rw [← h1.2.1, ← h2.2.1, hlab]
    omega
  have heq42 : a (eqv 4) = b (eqv 2) := by
    have hv2 : a (eqv 1) + a (eqv 2) + a (eqv 4) = b (eqv 1) + b (eqv 2) + b (eqv 4) := by
      rw [← h1.2.2.1, ← h2.2.2.1, hlab]
    omega
  have ha0_eq : a (eqv 0) = 1 := by
    by_contra h0
    have ha0 : a (eqv 0) = 0 := by omega
    have ha4 : a (eqv 4) = 0 := by omega
    have hb2 : b (eqv 2) = 0 := by omega
    have hb5 : b (eqv 5) = 0 := by omega
    apply hab; ext x; obtain ⟨i, rfl⟩ := eqv.surjective x
    match i with
    | 0 => rw [ha0, hb0]
    | 1 => rw [ha1, hb1]
    | 2 => rw [ha2, hb2]
    | 3 => rw [ha3, hb3]
    | 4 => rw [ha4, hb4]
    | 5 => rw [ha5, hb5]
  have ha4_eq : a (eqv 4) = 1 := by omega
  have hb2_eq : b (eqv 2) = 1 := by omega
  have hb5_eq : b (eqv 5) = 1 := by omega
  have heq_a : a = μ₁ := by
    ext x; obtain ⟨i, rfl⟩ := eqv.surjective x
    match i with
    | 0 => rw [ha0_eq]; simp only [μ₁, Finsupp.add_apply, hval]; decide
    | 1 => rw [ha1]; simp only [μ₁, Finsupp.add_apply, hval]; decide
    | 2 => rw [ha2]; simp only [μ₁, Finsupp.add_apply, hval]; decide
    | 3 => rw [ha3]; simp only [μ₁, Finsupp.add_apply, hval]; decide
    | 4 => rw [ha4_eq]; simp only [μ₁, Finsupp.add_apply, hval]; decide
    | 5 => rw [ha5]; simp only [μ₁, Finsupp.add_apply, hval]; decide
  have heq_b : b = μ₃ := by
    ext x; obtain ⟨i, rfl⟩ := eqv.surjective x
    match i with
    | 0 => rw [hb0]; simp only [μ₃, Finsupp.add_apply, hval]; decide
    | 1 => rw [hb1]; simp only [μ₃, Finsupp.add_apply, hval]; decide
    | 2 => rw [hb2_eq]; simp only [μ₃, Finsupp.add_apply, hval]; decide
    | 3 => rw [hb3]; simp only [μ₃, Finsupp.add_apply, hval]; decide
    | 4 => rw [hb4]; simp only [μ₃, Finsupp.add_apply, hval]; decide
    | 5 => rw [hb5_eq]; simp only [μ₃, Finsupp.add_apply, hval]; decide
  exact ⟨heq_a, heq_b⟩

/-- **Example 3.7.** On `K₄ = (⊤ : SimpleGraph (Fin 4))` over any field `K`:
1. `K₄` is connected and non-bipartite, with `I_{K₄} = ⟨e₁e₅ - e₃e₆, e₂e₄ - e₃e₆⟩` and
   `height(I_{K₄}) = 2 = 6 - 4`.
2. Under the lex order `e₁ > e₂ > e₃ > e₄ > e₅ > e₆`, `{e₁e₅ - e₃e₆, e₂e₄ - e₃e₆}` is a
   Gröbner basis of `I_{K₄}`, `in_<(I_{K₄}) = ⟨e₁e₅, e₂e₄⟩`, and `{e₁, e₂}` is minimal with
   `in_<(I_{K₄}) ≤ ⟨e₁, e₂⟩` (giving `χ(K₄) ≤ 5`).
3. `χ(K₄) = 4 = Δ_{K₄} + 1`.
4. `e₁` defines a nondegenerate KMY decomposition of `I_{K₄}` and `K₄ \ e₁` remains non-bipartite
   (joint intended-domain witness for Theorems 0.1, 0.2, 0.3, 2.3, 3.2, and Proposition 1.6). -/
theorem example_completeGraph_four (K : Type*) [Field K] :
    let G : SimpleGraph (Fin 4) := ⊤
    let e₁ : G.edgeSet := ⟨s(0, 1), by simp [G]⟩
    let e₂ : G.edgeSet := ⟨s(0, 2), by simp [G]⟩
    let e₃ : G.edgeSet := ⟨s(1, 2), by simp [G]⟩
    let e₄ : G.edgeSet := ⟨s(1, 3), by simp [G]⟩
    let e₅ : G.edgeSet := ⟨s(2, 3), by simp [G]⟩
    let e₆ : G.edgeSet := ⟨s(0, 3), by simp [G]⟩
    ∃ m : MonomialOrder.{0, 0} G.edgeSet,
      G.Connected ∧
      ¬ G.IsBipartite ∧
      G.edgeToricIdeal K =
        Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₅ - MvPolynomial.X e₃ * MvPolynomial.X e₆,
          MvPolynomial.X e₂ * MvPolynomial.X e₄ - MvPolynomial.X e₃ * MvPolynomial.X e₆} ∧
      m.IsGroebnerBasis
        {MvPolynomial.X e₁ * MvPolynomial.X e₅ - MvPolynomial.X e₃ * MvPolynomial.X e₆,
          MvPolynomial.X e₂ * MvPolynomial.X e₄ - MvPolynomial.X e₃ * MvPolynomial.X e₆}
        (G.edgeToricIdeal K) ∧
      m.initialIdeal (G.edgeToricIdeal K) =
        Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₅,
          MvPolynomial.X e₂ * MvPolynomial.X e₄} ∧
      Minimal (fun S : Finset G.edgeSet ↦
        m.initialIdeal (G.edgeToricIdeal K) ≤
          Ideal.span (MvPolynomial.X '' (S : Set G.edgeSet))) {e₁, e₂} ∧
      G.chromaticNumber ≤ 5 ∧
      G.chromaticNumber = 4 ∧
      G.maxDegree + 1 = 4 ∧
      (G.edgeToricIdeal K).height = 2 ∧
      IsNondegenerateKMY e₁ (G.edgeToricIdeal K) ∧
      ¬ (G.deleteEdges {e₁.1}).IsBipartite := by
  classical
  intro G e₁ e₂ e₃ e₄ e₅ e₆
  let f : Fin 6 → G.edgeSet := ![e₁, e₂, e₃, e₄, e₅, e₆]
  have hf_inj : Function.Injective f := injective_vecCons_subtype f (by decide)
  have hf_surj : Function.Surjective f := fun ⟨xs, hxs⟩ ↦ by
    induction xs using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at hxs
      fin_cases a <;> fin_cases b <;> simp [G] at hxs
      · exact ⟨0, Subtype.ext rfl⟩
      · exact ⟨1, Subtype.ext rfl⟩
      · exact ⟨5, Subtype.ext rfl⟩
      · exact ⟨0, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨2, Subtype.ext rfl⟩
      · exact ⟨3, Subtype.ext rfl⟩
      · exact ⟨1, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨2, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨4, Subtype.ext rfl⟩
      · exact ⟨5, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨3, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨4, Subtype.ext Sym2.eq_swap⟩
  obtain ⟨eqv, heqv0, heqv1, heqv2, heqv3, heqv4, heqv5⟩ :
      ∃ eqv : Fin 6 ≃ G.edgeSet, eqv 0 = e₁ ∧ eqv 1 = e₂ ∧ eqv 2 = e₃ ∧ eqv 3 = e₄ ∧
        eqv 4 = e₅ ∧ eqv 5 = e₆ :=
    ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let m : MonomialOrder.{0, 0} G.edgeSet :=
    restrictMonomialOrder MonomialOrder.lex eqv.symm eqv.symm.injective
  have heval : ∀ u : G.edgeSet →₀ ℕ,
      Finsupp.linearCombination ℕ G.edgeExponent u 0 = u (eqv 0) + u (eqv 1) + u (eqv 5) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 1 = u (eqv 0) + u (eqv 2) + u (eqv 3) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 2 = u (eqv 1) + u (eqv 2) + u (eqv 4) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 3 = u (eqv 3) + u (eqv 4) + u (eqv 5) := by
    intro u
    rw [linearCombination_edgeExponent_fin6 eqv heqv0 rfl heqv1 rfl heqv2 rfl heqv3 rfl
      heqv4 rfl heqv5 rfl]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  let μ₁ : G.edgeSet →₀ ℕ := Finsupp.single (eqv 0) 1 + Finsupp.single (eqv 4) 1
  let μ₂ : G.edgeSet →₀ ℕ := Finsupp.single (eqv 1) 1 + Finsupp.single (eqv 3) 1
  let μ₃ : G.edgeSet →₀ ℕ := Finsupp.single (eqv 2) 1 + Finsupp.single (eqv 5) 1
  have hμ₁ : MvPolynomial.monomial μ₁ (1 : K) = MvPolynomial.X e₁ * MvPolynomial.X e₅ := by
    simp [μ₁, heqv0, heqv4, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hμ₂ : MvPolynomial.monomial μ₂ (1 : K) = MvPolynomial.X e₂ * MvPolynomial.X e₄ := by
    simp [μ₂, heqv1, heqv3, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hμ₃ : MvPolynomial.monomial μ₃ (1 : K) = MvPolynomial.X e₃ * MvPolynomial.X e₆ := by
    simp [μ₃, heqv2, heqv5, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hval : ∀ (i j : Fin 6), Finsupp.single (eqv i) 1 (eqv j) = if i = j then 1 else 0 := by
    intro i j; simp [Finsupp.single_apply, eqv.injective.eq_iff]
  have hlin13 : Finsupp.linearCombination ℕ G.edgeExponent μ₁ =
      Finsupp.linearCombination ℕ G.edgeExponent μ₃ := by
    simp only [μ₁, μ₃, map_add, Finsupp.linearCombination_single, one_smul, heqv0, heqv2, heqv4,
      heqv5, e₁, e₃, e₅, e₆, SimpleGraph.edgeExponent_apply, SimpleGraph.edgeSym2Exponent_mk]
    abel
  have hlin23 : Finsupp.linearCombination ℕ G.edgeExponent μ₂ =
      Finsupp.linearCombination ℕ G.edgeExponent μ₃ := by
    simp only [μ₂, μ₃, map_add, Finsupp.linearCombination_single, one_smul, heqv1, heqv2, heqv3,
      heqv5, e₂, e₃, e₄, e₆, SimpleGraph.edgeExponent_apply, SimpleGraph.edgeSym2Exponent_mk]
    abel
  have hlin12 : Finsupp.linearCombination ℕ G.edgeExponent μ₁ =
      Finsupp.linearCombination ℕ G.edgeExponent μ₂ := hlin13.trans hlin23.symm
  have hprim_class : ∀ u v : G.edgeSet →₀ ℕ, IsPrimitiveBinomial G u v →
      (u = μ₁ ∧ v = μ₃) ∨ (u = μ₃ ∧ v = μ₁) ∨
      (u = μ₂ ∧ v = μ₃) ∨ (u = μ₃ ∧ v = μ₂) ∨
      (u = μ₁ ∧ v = μ₂) ∨ (u = μ₂ ∧ v = μ₁) := by
    intro u v hprim
    have hprim' := (isPrimitiveBinomial_def G u v).mp hprim
    have h1 := heval u; have h2 := heval v
    have hne : ∃ i : Fin 6, u (eqv i) ≠ v (eqv i) := by
      by_contra hall; push Not at hall
      apply hprim'.1; ext x; obtain ⟨i, rfl⟩ := eqv.surjective x; exact hall i
    have hd : ∀ i : Fin 6, u (eqv i) = 0 ∨ v (eqv i) = 0 := fun i ↦ by
      by_cases hz : u (eqv i) = 0
      · exact Or.inl hz
      · exact Or.inr (hprim.eq_zero_of_pos (Nat.pos_of_ne_zero hz))
    have hcases := completeFour_primitive_cases (fun i ↦ u (eqv i)) (fun i ↦ v (eqv i)) hne hd
      (by rw [← h1.1, ← h2.1, hprim'.2.1])
      (by rw [← h1.2.1, ← h2.2.1, hprim'.2.1])
      (by rw [← h1.2.2.1, ← h2.2.2.1, hprim'.2.1])
      (by rw [← h1.2.2.2, ← h2.2.2.2, hprim'.2.1])
    have heqv_ne : ∀ i j : Fin 6, i ≠ j → eqv i ≠ eqv j := fun i j hij h ↦ hij (eqv.injective h)
    have h13 : μ₁ ≠ μ₃ := fun h ↦ by
      have := congrArg (fun p : G.edgeSet →₀ ℕ ↦ p (eqv 0)) h; simp [μ₁, μ₃, hval] at this
    have h23 : μ₂ ≠ μ₃ := fun h ↦ by
      have := congrArg (fun p : G.edgeSet →₀ ℕ ↦ p (eqv 1)) h; simp [μ₂, μ₃, hval] at this
    have h12 : μ₁ ≠ μ₂ := fun h ↦ by
      have := congrArg (fun p : G.edgeSet →₀ ℕ ↦ p (eqv 0)) h; simp [μ₁, μ₂, hval] at this
    rcases hcases with ⟨h0, h4, h2', h5'⟩ | ⟨h0, h4, h2', h5'⟩ |
      ⟨h1', h3', h2', h5'⟩ | ⟨h1', h3', h2', h5'⟩ |
      ⟨h0, h4, h1', h3'⟩ | ⟨h0, h4, h1', h3'⟩
    · left; obtain ⟨rfl, rfl⟩ := hprim'.2.2 μ₁ μ₃ h13 hlin13
        (single2_le (heqv_ne 0 4 (by decide)) h0 h4)
        (single2_le (heqv_ne 2 5 (by decide)) h2' h5')
      exact ⟨rfl, rfl⟩
    · right; left; obtain ⟨rfl, rfl⟩ := hprim'.2.2 μ₃ μ₁ h13.symm hlin13.symm
        (single2_le (heqv_ne 2 5 (by decide)) h2' h5')
        (single2_le (heqv_ne 0 4 (by decide)) h0 h4)
      exact ⟨rfl, rfl⟩
    · right; right; left; obtain ⟨rfl, rfl⟩ := hprim'.2.2 μ₂ μ₃ h23 hlin23
        (single2_le (heqv_ne 1 3 (by decide)) h1' h3')
        (single2_le (heqv_ne 2 5 (by decide)) h2' h5')
      exact ⟨rfl, rfl⟩
    · right; right; right; left; obtain ⟨rfl, rfl⟩ := hprim'.2.2 μ₃ μ₂ h23.symm hlin23.symm
        (single2_le (heqv_ne 2 5 (by decide)) h2' h5')
        (single2_le (heqv_ne 1 3 (by decide)) h1' h3')
      exact ⟨rfl, rfl⟩
    · right; right; right; right; left; obtain ⟨rfl, rfl⟩ := hprim'.2.2 μ₁ μ₂ h12 hlin12
        (single2_le (heqv_ne 0 4 (by decide)) h0 h4)
        (single2_le (heqv_ne 1 3 (by decide)) h1' h3')
      exact ⟨rfl, rfl⟩
    · right; right; right; right; right; obtain ⟨rfl, rfl⟩ := hprim'.2.2 μ₂ μ₁ h12.symm hlin12.symm
        (single2_le (heqv_ne 1 3 (by decide)) h1' h3')
        (single2_le (heqv_ne 0 4 (by decide)) h0 h4)
      exact ⟨rfl, rfl⟩
  have hIG : G.edgeToricIdeal K =
      Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₅ - MvPolynomial.X e₃ * MvPolynomial.X e₆,
        MvPolynomial.X e₂ * MvPolynomial.X e₄ - MvPolynomial.X e₃ * MvPolynomial.X e₆} := by
    refine le_antisymm ?_ ?_
    · rw [(isUniversalGroebnerBasis_primitiveBinomialSet K G).ideal_eq_span, Ideal.span_le]
      intro g hg
      rw [primitiveBinomialSet_def] at hg
      rcases hg with ⟨u, v, hprim, rfl⟩
      have hg1 : MvPolynomial.X (R := K) e₁ * MvPolynomial.X e₅ -
          MvPolynomial.X e₃ * MvPolynomial.X e₆ ∈
          Ideal.span {MvPolynomial.X (R := K) e₁ * MvPolynomial.X e₅ -
            MvPolynomial.X e₃ * MvPolynomial.X e₆,
            MvPolynomial.X e₂ * MvPolynomial.X e₄ -
            MvPolynomial.X e₃ * MvPolynomial.X e₆} := Ideal.subset_span (Or.inl rfl)
      have hg2 : MvPolynomial.X (R := K) e₂ * MvPolynomial.X e₄ -
          MvPolynomial.X e₃ * MvPolynomial.X e₆ ∈
          Ideal.span {MvPolynomial.X (R := K) e₁ * MvPolynomial.X e₅ -
            MvPolynomial.X e₃ * MvPolynomial.X e₆,
            MvPolynomial.X e₂ * MvPolynomial.X e₄ -
            MvPolynomial.X e₃ * MvPolynomial.X e₆} := Ideal.subset_span (Or.inr rfl)
      rcases hprim_class u v hprim with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hμ₁, hμ₃]; exact hg1
      · rw [hμ₁, hμ₃]; simpa only [SetLike.mem_coe, neg_sub] using Submodule.neg_mem _ hg1
      · rw [hμ₂, hμ₃]; exact hg2
      · rw [hμ₂, hμ₃]; simpa only [SetLike.mem_coe, neg_sub] using Submodule.neg_mem _ hg2
      · rw [hμ₁, hμ₂, show MvPolynomial.X (R := K) e₁ * MvPolynomial.X e₅ -
          MvPolynomial.X e₂ * MvPolynomial.X e₄ =
          (MvPolynomial.X e₁ * MvPolynomial.X e₅ - MvPolynomial.X e₃ * MvPolynomial.X e₆) -
          (MvPolynomial.X e₂ * MvPolynomial.X e₄ - MvPolynomial.X e₃ * MvPolynomial.X e₆) by ring]
        exact Submodule.sub_mem _ hg1 hg2
      · rw [hμ₁, hμ₂, show MvPolynomial.X (R := K) e₂ * MvPolynomial.X e₄ -
          MvPolynomial.X e₁ * MvPolynomial.X e₅ =
          (MvPolynomial.X e₂ * MvPolynomial.X e₄ - MvPolynomial.X e₃ * MvPolynomial.X e₆) -
          (MvPolynomial.X e₁ * MvPolynomial.X e₅ - MvPolynomial.X e₃ * MvPolynomial.X e₆) by ring]
        exact Submodule.sub_mem _ hg2 hg1
    · rw [Ideal.span_le]
      rintro p (rfl | rfl)
      · rw [SetLike.mem_coe, ← hμ₁, ← hμ₃, SimpleGraph.mem_edgeToricIdeal_iff, map_sub,
          SimpleGraph.edgeToricHom_monomial, SimpleGraph.edgeToricHom_monomial, hlin13, sub_self]
      · rw [SetLike.mem_coe, ← hμ₂, ← hμ₃, SimpleGraph.mem_edgeToricIdeal_iff, map_sub,
          SimpleGraph.edgeToricHom_monomial, SimpleGraph.edgeToricHom_monomial, hlin23, sub_self]
  have hsymm : ∀ i : Fin 6, eqv.symm (eqv i) = i := fun i ↦ eqv.symm_apply_apply i
  have hlt13 : μ₃ ≺[m] μ₁ := restrictLex_lt_of_first_diff eqv.symm eqv.symm.injective 0
    (fun j hj ↦ absurd hj (Fin.not_lt_zero j))
    (by
      simp only [μ₁, μ₃, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hsymm,
        Finsupp.add_apply, Finsupp.single_apply]
      decide)
  have hlt23 : μ₃ ≺[m] μ₂ := restrictLex_lt_of_first_diff eqv.symm eqv.symm.injective 1
    (fun j hj ↦ by
      have hj0 : j = 0 := Fin.ext (by omega); subst hj0
      simp only [μ₂, μ₃, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hsymm,
        Finsupp.add_apply, Finsupp.single_apply]
      decide)
    (by
      simp only [μ₂, μ₃, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hsymm,
        Finsupp.add_apply, Finsupp.single_apply]
      decide)
  have hlt12 : μ₂ ≺[m] μ₁ := restrictLex_lt_of_first_diff eqv.symm eqv.symm.injective 0
    (fun j hj ↦ absurd hj (Fin.not_lt_zero j))
    (by
      simp only [μ₁, μ₂, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hsymm,
        Finsupp.add_apply, Finsupp.single_apply]
      decide)
  have hInit : m.initialIdeal (G.edgeToricIdeal K) =
      Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₅,
        MvPolynomial.X e₂ * MvPolynomial.X e₄} := by
    refine le_antisymm ?_ ?_
    · rw [initialIdeal_edgeToricIdeal_eq_span_primitive, Ideal.span_le]
      rintro _ ⟨_, hg, rfl⟩
      rw [primitiveBinomialSet_def] at hg
      rcases hg with ⟨u, v, hprim, rfl⟩
      rcases hprim_class u v hprim with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [leadingTerm_monomial_sub_monomial m hlt13, hμ₁]; exact Ideal.subset_span (Or.inl rfl)
      · rw [leadingTerm_monomial_sub_monomial_rev m hlt13, hμ₁]
        exact Submodule.neg_mem _ (Ideal.subset_span (Or.inl rfl))
      · rw [leadingTerm_monomial_sub_monomial m hlt23, hμ₂]; exact Ideal.subset_span (Or.inr rfl)
      · rw [leadingTerm_monomial_sub_monomial_rev m hlt23, hμ₂]
        exact Submodule.neg_mem _ (Ideal.subset_span (Or.inr rfl))
      · rw [leadingTerm_monomial_sub_monomial m hlt12, hμ₁]; exact Ideal.subset_span (Or.inl rfl)
      · rw [leadingTerm_monomial_sub_monomial_rev m hlt12, hμ₁]
        exact Submodule.neg_mem _ (Ideal.subset_span (Or.inl rfl))
    · rw [Ideal.span_le]
      rintro p (rfl | rfl)
      · rw [← hμ₁, ← leadingTerm_monomial_sub_monomial m hlt13]
        exact m.leadingTerm_mem_initialIdeal (by
          rw [SimpleGraph.mem_edgeToricIdeal_iff, map_sub, SimpleGraph.edgeToricHom_monomial,
            SimpleGraph.edgeToricHom_monomial, hlin13, sub_self])
      · rw [← hμ₂, ← leadingTerm_monomial_sub_monomial m hlt23]
        exact m.leadingTerm_mem_initialIdeal (by
          rw [SimpleGraph.mem_edgeToricIdeal_iff, map_sub, SimpleGraph.edgeToricHom_monomial,
            SimpleGraph.edgeToricHom_monomial, hlin23, sub_self])
  have hGB : m.IsGroebnerBasis
      {MvPolynomial.X e₁ * MvPolynomial.X e₅ - MvPolynomial.X e₃ * MvPolynomial.X e₆,
        MvPolynomial.X e₂ * MvPolynomial.X e₄ - MvPolynomial.X e₃ * MvPolynomial.X e₆}
      (G.edgeToricIdeal K) := by
    rw [MonomialOrder.isGroebnerBasis_iff]
    refine ⟨by rw [hIG]; exact Ideal.subset_span, ?_⟩
    rw [← MonomialOrder.initialIdeal_def, hInit]
    congr 1
    ext p
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, by rw [← hμ₁, ← hμ₃, leadingTerm_monomial_sub_monomial m hlt13]⟩
      · exact ⟨_, Or.inr rfl, by rw [← hμ₂, ← hμ₃, leadingTerm_monomial_sub_monomial m hlt23]⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact Or.inl (by rw [← hμ₁, ← hμ₃, leadingTerm_monomial_sub_monomial m hlt13])
      · exact Or.inr (by rw [← hμ₂, ← hμ₃, leadingTerm_monomial_sub_monomial m hlt23])
  have hle_E : m.initialIdeal (G.edgeToricIdeal K) ≤
      Ideal.span (MvPolynomial.X '' (({e₁, e₂} : Finset G.edgeSet) : Set G.edgeSet)) := by
    rw [hInit, Ideal.span_le]
    rintro p (rfl | rfl)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨e₁, by simp, rfl⟩)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨e₂, by simp, rfl⟩)
  have hmin : Minimal (fun S : Finset G.edgeSet ↦
      m.initialIdeal (G.edgeToricIdeal K) ≤
        Ideal.span (MvPolynomial.X '' (S : Set G.edgeSet))) {e₁, e₂} := by
    refine minimal_pair_initialIdeal_le hle_E ?_ ?_
    · intro hle1
      have hmem : MvPolynomial.monomial μ₂ (1 : K) ∈
          Ideal.span (MvPolynomial.X '' (({e₁} : Finset G.edgeSet) : Set G.edgeSet)) := by
        rw [hμ₂]; exact hle1 (by rw [hInit]; exact Ideal.subset_span (Or.inr rfl))
      obtain ⟨x, hx, hpos⟩ := (monomial_mem_span_X_image_iff (R := K) _ _).mp hmem
      rw [Finset.mem_singleton.mp hx, ← heqv0] at hpos
      simp only [μ₂, Finsupp.add_apply, hval] at hpos
      exact absurd hpos (by decide)
    · intro hle2
      have hmem : MvPolynomial.monomial μ₁ (1 : K) ∈
          Ideal.span (MvPolynomial.X '' (({e₂} : Finset G.edgeSet) : Set G.edgeSet)) := by
        rw [hμ₁]; exact hle2 (by rw [hInit]; exact Ideal.subset_span (Or.inl rfl))
      obtain ⟨x, hx, hpos⟩ := (monomial_mem_span_X_image_iff (R := K) _ _).mp hmem
      rw [Finset.mem_singleton.mp hx, ← heqv1] at hpos
      simp only [μ₁, Finsupp.add_apply, hval] at hpos
      exact absurd hpos (by decide)
  have hconn : G.Connected := SimpleGraph.connected_top
  have hnb : ¬ G.IsBipartite := fun h ↦
    triangle_not_colorable_two (G := G) (a := 0) (b := 1) (c := 2)
      (by simp [G]) (by simp [G]) (by simp [G]) h
  have hχ4 : G.chromaticNumber = 4 := by simp [G, SimpleGraph.chromaticNumber_top]
  have hχ5 : G.chromaticNumber ≤ 5 := by
    have h := chromaticNumber_le_card_add_three_of_minimal hmin
    have hcard : ({e₁, e₂} : Finset G.edgeSet).card = 2 :=
      Finset.card_pair (by intro heq; have := congrArg Subtype.val heq; simp [e₁, e₂] at this)
    rw [hcard] at h
    exact h.trans (by norm_num)
  have hmax : G.maxDegree + 1 = 4 := by simp [G, SimpleGraph.maxDegree_top]
  have hht2 : (G.edgeToricIdeal K).height = 2 := by
    have h := (height_edgeToricIdeal_of_not_isBipartite (K := K) hconn hnb).2
    have hq : G.edgeSet.ncard = 6 := by
      rw [← Nat.card_coe_set_eq]
      exact (Nat.card_congr eqv.symm).trans (Nat.card_fin 6)
    have hp : Nat.card (Fin 4) = 4 := Nat.card_fin 4
    rw [h, hq, hp]; norm_num
  have hprim13 : IsPrimitiveBinomial G μ₁ μ₃ :=
    completeFour_isPrimitive_13 eqv heval hlin13
  have hnd : IsNondegenerateKMY e₁ (G.edgeToricIdeal K) :=
    (isNondegenerateKMY_edgeToricIdeal_iff_exists_primitiveBinomial G e₁).mpr
      ⟨μ₁, μ₃, hprim13, Or.inl (by
        rw [← heqv0]; simp only [μ₁, Finsupp.add_apply, hval]; decide)⟩
  have hnb' : ¬ (G.deleteEdges {e₁.1}).IsBipartite :=
    not_isBipartite_deleteEdge_of_isNondegenerateKMY G hnb e₁ hnd
  exact ⟨m, hconn, hnb, hIG, hGB, hInit, hmin, hχ5, hχ4, hmax, hht2, hnd, hnb'⟩

end ExampleCompleteFour

/-! ### 3. Example 3.8: The Bow-Tie Graph -/

section ExampleBowTie

/-- The bow-tie graph of Example 3.8: two triangles `{0, 1, 2}` and `{2, 3, 4}` sharing the
central vertex `2`. -/
def bowTieGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet
    ({s(0, 1), s(0, 2), s(1, 2), s(2, 3), s(2, 4), s(3, 4)} : Finset (Sym2 (Fin 5)))

/-- Definitional unfolding of `bowTieGraph`. -/
theorem bowTieGraph_def :
    bowTieGraph = SimpleGraph.fromEdgeSet
      ({s(0, 1), s(0, 2), s(1, 2), s(2, 3), s(2, 4), s(3, 4)} : Finset (Sym2 (Fin 5))) := by
  unfold bowTieGraph; rfl

@[simp]
theorem bowTieGraph_adj (u v : Fin 5) :
    bowTieGraph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 2), s(1, 2), s(2, 3), s(2, 4), s(3, 4)} :
        Finset (Sym2 (Fin 5))) ∧ u ≠ v := by
  rw [bowTieGraph_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

/-- Computable decidability of adjacency for `bowTieGraph`. -/
instance instDecidableRelBowTieGraphAdj : DecidableRel bowTieGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (bowTieGraph_adj u v).symm

private lemma bowTieGraph_connected : bowTieGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h02 : bowTieGraph.Adj 0 2 := by simp
  have h12 : bowTieGraph.Adj 1 2 := by simp
  have h23 : bowTieGraph.Adj 2 3 := by simp
  have h24 : bowTieGraph.Adj 2 4 := by simp
  have hreach2 : ∀ w : Fin 5, bowTieGraph.Reachable 2 w := fun w ↦ by
    fin_cases w
    · exact h02.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl 2
    · exact h23.reachable
    · exact h24.reachable
  exact (hreach2 u).symm.trans (hreach2 v)

/-- **Example (Bow-tie).** On the bow-tie graph `G = bowTieGraph` over any field `K`:
1. `G` is connected and `I_G = ⟨e₁e₄e₅ - e₂e₃e₆⟩` is principal.
2. Corollary 3.3 yields `χ(G) ≤ 4`, its actual chromatic number is `χ(G) = 3`, and
   `Δ_G + 1 = 5`, so the toric chromatic bound strictly improves on `Δ_G + 1`. -/
theorem example_bowTie (K : Type*) [Field K] :
    let G := bowTieGraph
    let e₁ : G.edgeSet := ⟨s(0, 1), by simp [G]⟩
    let e₂ : G.edgeSet := ⟨s(0, 2), by simp [G]⟩
    let e₃ : G.edgeSet := ⟨s(1, 2), by simp [G]⟩
    let e₄ : G.edgeSet := ⟨s(2, 3), by simp [G]⟩
    let e₅ : G.edgeSet := ⟨s(2, 4), by simp [G]⟩
    let e₆ : G.edgeSet := ⟨s(3, 4), by simp [G]⟩
    G.Connected ∧
    G.edgeToricIdeal K =
      Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₄ * MvPolynomial.X e₅ -
        MvPolynomial.X e₂ * MvPolynomial.X e₃ * MvPolynomial.X e₆} ∧
    (G.edgeToricIdeal K).IsPrincipal ∧
    G.chromaticNumber ≤ 4 ∧
    G.chromaticNumber = 3 ∧
    G.maxDegree + 1 = 5 := by
  classical
  intro G e₁ e₂ e₃ e₄ e₅ e₆
  let f : Fin 6 → G.edgeSet := ![e₁, e₂, e₃, e₄, e₅, e₆]
  have hf_inj : Function.Injective f := injective_vecCons_subtype f (by decide)
  have hf_surj : Function.Surjective f := fun ⟨xs, hxs⟩ ↦ by
    induction xs using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, bowTieGraph_adj] at hxs
      have hmem := hxs.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
      · exact ⟨2, Subtype.ext h.symm⟩
      · exact ⟨3, Subtype.ext h.symm⟩
      · exact ⟨4, Subtype.ext h.symm⟩
      · exact ⟨5, Subtype.ext h.symm⟩
  obtain ⟨eqv, heqv0, heqv1, heqv2, heqv3, heqv4, heqv5⟩ :
      ∃ eqv : Fin 6 ≃ G.edgeSet, eqv 0 = e₁ ∧ eqv 1 = e₂ ∧ eqv 2 = e₃ ∧ eqv 3 = e₄ ∧
        eqv 4 = e₅ ∧ eqv 5 = e₆ :=
    ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have heval : ∀ u : G.edgeSet →₀ ℕ,
      Finsupp.linearCombination ℕ G.edgeExponent u 0 = u (eqv 0) + u (eqv 1) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 1 = u (eqv 0) + u (eqv 2) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 2 =
        u (eqv 1) + u (eqv 2) + u (eqv 3) + u (eqv 4) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 3 = u (eqv 3) + u (eqv 5) ∧
      Finsupp.linearCombination ℕ G.edgeExponent u 4 = u (eqv 4) + u (eqv 5) := by
    intro u
    rw [linearCombination_edgeExponent_fin6 eqv heqv0 rfl heqv1 rfl heqv2 rfl heqv3 rfl
      heqv4 rfl heqv5 rfl]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  let α : G.edgeSet →₀ ℕ :=
    Finsupp.single (eqv 0) 1 + Finsupp.single (eqv 3) 1 + Finsupp.single (eqv 4) 1
  let β : G.edgeSet →₀ ℕ :=
    Finsupp.single (eqv 1) 1 + Finsupp.single (eqv 2) 1 + Finsupp.single (eqv 5) 1
  have hα : MvPolynomial.monomial α (1 : K) =
      MvPolynomial.X e₁ * MvPolynomial.X e₄ * MvPolynomial.X e₅ := by
    simp [α, heqv0, heqv3, heqv4, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hβ : MvPolynomial.monomial β (1 : K) =
      MvPolynomial.X e₂ * MvPolynomial.X e₃ * MvPolynomial.X e₆ := by
    simp [β, heqv1, heqv2, heqv5, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hval : ∀ (i j : Fin 6), Finsupp.single (eqv i) 1 (eqv j) = if i = j then 1 else 0 := by
    intro i j; simp [Finsupp.single_apply, eqv.injective.eq_iff]
  have hlin_αβ : Finsupp.linearCombination ℕ G.edgeExponent α =
      Finsupp.linearCombination ℕ G.edgeExponent β := by
    simp only [α, β, map_add, Finsupp.linearCombination_single, one_smul, heqv0, heqv1, heqv2,
      heqv3, heqv4, heqv5, SimpleGraph.edgeExponent_apply, e₁, e₂, e₃, e₄, e₅, e₆,
      SimpleGraph.edgeSym2Exponent_mk]
    abel
  have hIG : G.edgeToricIdeal K =
      Ideal.span {MvPolynomial.X e₁ * MvPolynomial.X e₄ * MvPolynomial.X e₅ -
        MvPolynomial.X e₂ * MvPolynomial.X e₃ * MvPolynomial.X e₆} := by
    refine le_antisymm ?_ ?_
    · rw [(isUniversalGroebnerBasis_primitiveBinomialSet K G).ideal_eq_span, Ideal.span_le]
      intro g hg
      rw [primitiveBinomialSet_def] at hg
      rcases hg with ⟨u, v, hprim, rfl⟩
      have hprim' := (isPrimitiveBinomial_def G u v).mp hprim
      have h1 := heval u; have h2 := heval v
      have hne : ∃ i : Fin 6, u (eqv i) ≠ v (eqv i) := by
        by_contra hall; push Not at hall
        apply hprim'.1; ext x; obtain ⟨i, rfl⟩ := eqv.surjective x; exact hall i
      have hd : ∀ i : Fin 6, u (eqv i) = 0 ∨ v (eqv i) = 0 := fun i ↦ by
        by_cases hz : u (eqv i) = 0
        · exact Or.inl hz
        · exact Or.inr (hprim.eq_zero_of_pos (Nat.pos_of_ne_zero hz))
      have hcases := bowTie_primitive_cases (fun i ↦ u (eqv i)) (fun i ↦ v (eqv i)) hne hd
        (by rw [← h1.1, ← h2.1, hprim'.2.1])
        (by rw [← h1.2.1, ← h2.2.1, hprim'.2.1])
        (by rw [← h1.2.2.1, ← h2.2.2.1, hprim'.2.1])
        (by rw [← h1.2.2.2.1, ← h2.2.2.2.1, hprim'.2.1])
        (by rw [← h1.2.2.2.2, ← h2.2.2.2.2, hprim'.2.1])
      have heqv_ne : ∀ i j : Fin 6, i ≠ j → eqv i ≠ eqv j := fun i j hij h ↦ hij (eqv.injective h)
      have hαβ : α ≠ β := fun h ↦ by
        have := congrArg (fun p : G.edgeSet →₀ ℕ ↦ p (eqv 0)) h; simp [α, β, hval] at this
      rcases hcases with ⟨h0, h3, h4, h1', h2', h5'⟩ | ⟨h0, h3, h4, h1', h2', h5'⟩
      · obtain ⟨rfl, rfl⟩ := hprim'.2.2 α β hαβ hlin_αβ
          (single3_le (heqv_ne 0 3 (by decide)) (heqv_ne 0 4 (by decide))
            (heqv_ne 3 4 (by decide)) h0 h3 h4)
          (single3_le (heqv_ne 1 2 (by decide)) (heqv_ne 1 5 (by decide))
            (heqv_ne 2 5 (by decide)) h1' h2' h5')
        rw [hα, hβ]; exact Ideal.subset_span rfl
      · obtain ⟨rfl, rfl⟩ := hprim'.2.2 β α hαβ.symm hlin_αβ.symm
          (single3_le (heqv_ne 1 2 (by decide)) (heqv_ne 1 5 (by decide))
            (heqv_ne 2 5 (by decide)) h1' h2' h5')
          (single3_le (heqv_ne 0 3 (by decide)) (heqv_ne 0 4 (by decide))
            (heqv_ne 3 4 (by decide)) h0 h3 h4)
        rw [hα, hβ]
        have hgen : MvPolynomial.X e₁ * MvPolynomial.X e₄ * MvPolynomial.X e₅ -
            MvPolynomial.X e₂ * MvPolynomial.X e₃ * MvPolynomial.X e₆ ∈
            Ideal.span ({MvPolynomial.X e₁ * MvPolynomial.X e₄ * MvPolynomial.X e₅ -
            MvPolynomial.X e₂ * MvPolynomial.X e₃ * MvPolynomial.X e₆} :
            Set (MvPolynomial G.edgeSet K)) := Ideal.subset_span rfl
        simpa only [SetLike.mem_coe, neg_sub] using Submodule.neg_mem _ hgen
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← hα, ← hβ,
        SimpleGraph.mem_edgeToricIdeal_iff, map_sub, SimpleGraph.edgeToricHom_monomial,
        SimpleGraph.edgeToricHom_monomial, hlin_αβ, sub_self]
  have hprin : (G.edgeToricIdeal K).IsPrincipal := ⟨⟨_, hIG⟩⟩
  have hcol3 : G.Colorable 3 := ⟨SimpleGraph.Coloring.mk ![0, 1, 2, 0, 1] fun {u v} h ↦ by
    fin_cases u <;> fin_cases v <;> simp [G] at h ⊢⟩
  have hχ3 : G.chromaticNumber = 3 :=
    chromaticNumber_eq_three_of_triangle_and_colorable (a := 0) (b := 1) (c := 2)
      (by simp [G]) (by simp [G]) (by simp [G]) hcol3
  have hmax : G.maxDegree + 1 = 5 := by
    have hdeg : G.maxDegree = 4 := by decide
    omega
  exact ⟨bowTieGraph_connected, hIG, hprin, chromaticNumber_le_four_of_isPrincipal hprin,
    hχ3, hmax⟩

end ExampleBowTie

end Papers.arxiv_2502_08069
