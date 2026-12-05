module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Cyrusian, Nathan Kaplan,
   "Ordinarization numbers of numerical semigroups", arXiv:2506.10222 (v2),
   https://arxiv.org/abs/2506.10222, DOI: https://doi.org/10.1080/00927872.2026.2615092.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomialDegree
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.NumberTheory.NumericalSemigroup.Ordinarization
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2506_10222.Factorizations
public import Papers.arxiv_2506_10222.FixedOrdinarization

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Semigroups of Ordinarization Number 2

This module formalizes the exact quasi-polynomial formula of period `12` and degree `4` for the
count `n_{g, 2}` of numerical semigroups of genus `g` and ordinarization number `2`, the rational
polytope structure and lattice counts of the illustrative polytopes `P^*(g)` and `PolyEx(g)`, and
monotonicity `n_{g, 2} ≤ n_{g+1, 2}` from Section 3 of Sogol Cyrusian and Nathan Kaplan,
*Ordinarization numbers of numerical semigroups* (`arXiv:2506.10222v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.10222».ng2ScaledPoly`, `Papers.«arxiv-2506.10222».ng2Poly`,
  `Papers.«arxiv-2506.10222».degree_ng2Poly`, `Papers.«arxiv-2506.10222».leadingCoeff_ng2Poly`.
- `Papers.«arxiv-2506.10222».pStarPolytope`,
  `Papers.«arxiv-2506.10222».isRationalPolytope_pStarPolytope`,
  `Papers.«arxiv-2506.10222».pStarSet`, `Papers.«arxiv-2506.10222».ncard_pStarSet`,
  `Papers.«arxiv-2506.10222».ehrCount_pStarPolytope`,
  `Papers.«arxiv-2506.10222».polyExPolytope`,
  `Papers.«arxiv-2506.10222».isRationalPolytope_polyExPolytope`,
  `Papers.«arxiv-2506.10222».polyExSet`, `Papers.«arxiv-2506.10222».polyExPoly`,
  `Papers.«arxiv-2506.10222».ncard_polyExSet`,
  `Papers.«arxiv-2506.10222».ehrCount_polyExPolytope`.
- `Papers.«arxiv-2506.10222».ordinarizationCount_two_eq_ng2Poly`,
  `Papers.«arxiv-2506.10222».isQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_two`,
  `Papers.«arxiv-2506.10222».minEventualQuasiPeriod_ordinarizationCount_two`.
- `Papers.«arxiv-2506.10222».ordinarizationCount_two_mono`,
  `Papers.«arxiv-2506.10222».monotone_ordinarizationCount_two`.

## Source correspondence

Specification file: `arXiv:2506.10222`
`Cyrusian_Kaplan_Ordinarization_Numbers_of_Numerical_Semigroups_arXiv_v2.tex`.

- `\label{Thm:ng2}` (lines 331–348 and proof lines 481–556): `ng2ScaledPoly`, `ng2Poly`,
  `degree_ng2Poly`, `leadingCoeff_ng2Poly`, `pStarPolytope`, `isRationalPolytope_pStarPolytope`,
  `pStarSet`, `ncard_pStarSet`, `ehrCount_pStarPolytope`, `polyExPolytope`,
  `isRationalPolytope_polyExPolytope`, `polyExSet`, `polyExPoly`, `ncard_polyExSet`,
  `ehrCount_polyExPolytope`, `ordinarizationCount_two_eq_ng2Poly`,
  `isQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_two`,
  `minEventualQuasiPeriod_ordinarizationCount_two`.
- Corollary 3.6 (lines 352–354): `ordinarizationCount_two_mono`,
  `monotone_ordinarizationCount_two`.
-/

public section

namespace Papers.arxiv_2506_10222

open AddSubmonoid Finset Polynomial
open scoped Pointwise

/-! ### Constituent polynomials of `n_{g, 2}` -/

/-- The twelve monic degree-`4` constituent polynomials `f_0'(x), …, f_{11}'(x) ∈ ℚ[X]` whose
`(11 / 384)`-multiples evaluate to `n_{g, 2}` for `g ≡ i (mod 12)`. -/
noncomputable def ng2ScaledPoly (i : Fin 12) : Polynomial ℚ :=
  match i.1 with
  | 0 => X * (X ^ 3 - C (2548 / 297) * X ^ 2 + C (336 / 11) * X - C (1376 / 33))
  | 1 => (X - C 1) * (X ^ 3 - C (1927 / 297) * X ^ 2 + C (3611 / 297) * X - C (541 / 297))
  | 2 => (X - C 2) * (X ^ 3 - C (1954 / 297) * X ^ 2 + C (5548 / 297) * X - C (3352 / 297))
  | 3 => (X - C 3) * (X ^ 3 - C (1333 / 297) * X ^ 2 + C (449 / 99) * X + C (51 / 11))
  | 4 => X ^ 4 - C (2548 / 297) * X ^ 3 + C (3088 / 99) * X ^ 2 - C (4192 / 99) * X -
      C (512 / 297)
  | 5 => X ^ 4 - C (2224 / 297) * X ^ 3 + C (1910 / 99) * X ^ 2 - C (1576 / 99) * X -
      C (6499 / 297)
  | 6 => X ^ 4 - C (2548 / 297) * X ^ 3 + C (336 / 11) * X ^ 2 - C (1520 / 33) * X + C 48
  | 7 => X ^ 4 - C (2224 / 297) * X ^ 3 + C (1846 / 99) * X ^ 2 - C (952 / 99) * X -
      C (4643 / 297)
  | 8 => X ^ 4 - C (2548 / 297) * X ^ 3 + C (3152 / 99) * X ^ 2 - C (4384 / 99) * X -
      C (7552 / 297)
  | 9 => X ^ 4 - C (2224 / 297) * X ^ 3 + C 18 * X ^ 2 - C (40 / 3) * X + C (39 / 11)
  | 10 => X ^ 4 - C (2548 / 297) * X ^ 3 + C (3088 / 99) * X ^ 2 - C (4624 / 99) * X +
      C (13744 / 297)
  | _ => (X + C 1) * (X ^ 3 - C (2521 / 297) * X ^ 2 + C (8251 / 297) * X - C (11683 / 297))

/-- The twelve constituent polynomials `f_i(x) = (11 / 384) f_i'(x) ∈ ℚ[X]` of `n_{g, 2}`. -/
noncomputable def ng2Poly (i : Fin 12) : Polynomial ℚ := C (11 / 384 : ℚ) * ng2ScaledPoly i

/-- Definitional unfolding of `ng2Poly`. -/
theorem ng2Poly_def (i : Fin 12) : ng2Poly i = C (11 / 384 : ℚ) * ng2ScaledPoly i := by rw [ng2Poly]

/-- Every `ng2ScaledPoly i` has degree `4`. -/
theorem degree_ng2ScaledPoly (i : Fin 12) : (ng2ScaledPoly i).degree = 4 := by
  fin_cases i <;> simp only [ng2ScaledPoly] <;> compute_degree!

/-- Every `ng2ScaledPoly i` has leading coefficient `1`. -/
theorem leadingCoeff_ng2ScaledPoly (i : Fin 12) : (ng2ScaledPoly i).leadingCoeff = 1 := by
  rw [leadingCoeff, natDegree_eq_of_degree_eq_some (degree_ng2ScaledPoly i)]
  fin_cases i <;> (conv_lhs => arg 1; simp only [ng2ScaledPoly]; ring_nf) <;> simp [← map_mul]

/-- Every constituent polynomial `ng2Poly i` has exact degree `4`. -/
theorem degree_ng2Poly (i : Fin 12) : (ng2Poly i).degree = 4 := by
  rw [ng2Poly_def, degree_C_mul (by norm_num), degree_ng2ScaledPoly]

/-- Every constituent polynomial `ng2Poly i` has leading coefficient `11 / 384`. -/
theorem leadingCoeff_ng2Poly (i : Fin 12) : (ng2Poly i).leadingCoeff = 11 / 384 := by
  rw [ng2Poly_def, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_ng2ScaledPoly, mul_one]

/-! ### Finite cubic summation and combinatorial counting helpers -/

private def poly3Prefix (n c₀ c₁ c₂ c₃ : ℚ) : ℚ :=
  c₀ * n + c₁ * (n * (n - 1) / 2) + c₂ * (n * (n - 1) * (2 * n - 1) / 6) +
    c₃ * (n * (n - 1) / 2) ^ 2
private lemma sum_range_poly3 (n : ℕ) (c₀ c₁ c₂ c₃ : ℚ) :
    ∑ k ∈ Finset.range n, (c₀ + c₁ * (k : ℚ) + c₂ * (k : ℚ) ^ 2 + c₃ * (k : ℚ) ^ 3) =
      poly3Prefix (n : ℚ) c₀ c₁ c₂ c₃ := by
  induction n with
  | zero => simp [poly3Prefix]
  | succ n ih => rw [Finset.sum_range_succ, ih]; unfold poly3Prefix; push_cast; ring
private lemma sum_Ico_poly3 {a b : ℕ} (hab : a ≤ b) (c₀ c₁ c₂ c₃ : ℚ) :
    ∑ k ∈ Finset.Ico a b, (c₀ + c₁ * (k : ℚ) + c₂ * (k : ℚ) ^ 2 + c₃ * (k : ℚ) ^ 3) =
      poly3Prefix (b : ℚ) c₀ c₁ c₂ c₃ - poly3Prefix (a : ℚ) c₀ c₁ c₂ c₃ := by
  have h := Finset.sum_Ico_consecutive
    (fun k : ℕ ↦ c₀ + c₁ * (k : ℚ) + c₂ * (k : ℚ) ^ 2 + c₃ * (k : ℚ) ^ 3) (Nat.zero_le a) hab
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, sum_range_poly3, sum_range_poly3] at h; linarith
private lemma sum_Ico_ite_ge (a b c : ℕ) :
    ∑ x ∈ Finset.Ico a b, (if c ≤ x then (1 : ℚ) else 0) = ((b - max a c : ℕ) : ℚ) := by
  rcases lt_or_ge (max a c) b with h | h
  · rw [← Finset.sum_Ico_consecutive _ (le_max_left a c) h.le,
      Finset.sum_eq_zero fun x hx ↦ ite_eq_right (by rw [Finset.mem_Ico] at hx; omega), zero_add,
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left (by rw [Finset.mem_Ico] at hx; omega),
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  · rw [show b - max a c = 0 by omega, Nat.cast_zero]
    exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right (by rw [Finset.mem_Ico] at hx; omega)
private lemma cast_choose_two (m : ℕ) :
    ((m * (m - 1) / 2 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  rcases m with _ | m; · simp
  obtain ⟨u, hu⟩ := Nat.even_mul_pred_self (m + 1); rw [Nat.add_sub_cancel] at hu ⊢
  rw [hu, show (u + u) / 2 = u by omega]
  have hu' : (u : ℚ) + (u : ℚ) = ((m : ℚ) + 1) * (m : ℚ) := by exact_mod_cast hu.symm
  push_cast; linarith
private lemma card_filter_lt_product (S : Finset ℕ) :
    ((S ×ˢ S).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).card = S.card * (S.card - 1) / 2 := by
  set L := (S ×ˢ S).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  set G := (S ×ˢ S).filter fun p : ℕ × ℕ ↦ p.2 < p.1
  set D := (S ×ˢ S).filter fun p : ℕ × ℕ ↦ p.1 = p.2
  have hGL : G.card = L.card := Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by simp only [G, L, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ⟨p.swap, by
      simp only [G, L, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap]
        at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, p.swap_swap⟩)
  have hD : D.card = S.card := Finset.card_bij (fun p _ ↦ p.1)
    (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (fun _ h₁ _ h₂ h ↦ Prod.ext h ((Finset.mem_filter.mp h₁).2.symm.trans
      (h.trans (Finset.mem_filter.mp h₂).2)))
    (fun x hx ↦ ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
  have hd₁ : Disjoint L G := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega
  have hd₂ : Disjoint (L ∪ G) D := Finset.disjoint_left.mpr fun _ hLG hD ↦ by
    have := (Finset.mem_filter.mp hD).2; rcases Finset.mem_union.mp hLG with h | h <;>
      [have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp h).2] <;> omega
  have hu : L ∪ G ∪ D = S ×ˢ S := by
    ext p; simp only [L, G, D, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun hp ↦
      if h₁ : p.1 < p.2 then Or.inl (Or.inl ⟨hp, h₁⟩) else
      if h₂ : p.2 < p.1 then Or.inl (Or.inr ⟨hp, h₂⟩) else Or.inr ⟨hp, by omega⟩⟩
  have hc : (L ∪ G ∪ D).card = S.card * S.card := by rw [hu, Finset.card_product]
  rw [Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁, hGL, hD] at hc
  rcases hSc : S.card with _ | m <;> rw [hSc] at hc; · omega
  rw [Nat.add_sub_cancel, show (m + 1) * m = L.card + L.card by linarith]; omega

/-! ### Illustrative polytopes `P^*(g)` and `PolyEx(g)` -/

/-- The polytope `P^*(g) ⊆ ℝ^4` in coordinates `(x 0, x 1, x 2, x 3) = (a_1, a_2, b_1, b_2)` cut
out by `1 ≤ b_2`, `b_2 + 1 ≤ b_1 ≤ g`, `g + 1 ≤ a_1`, `a_1 + 1 ≤ a_2 ≤ 2g - 1`, `g + 1 ≤ 2 b_2`,
and `a_2 - b_2 ≤ g`. -/
def pStarPolytope (g : ℕ) : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | 1 ≤ x 3 ∧ x 3 + 1 ≤ x 2 ∧ x 2 ≤ (g : ℝ) ∧ (g : ℝ) + 1 ≤ x 0 ∧
    x 0 + 1 ≤ x 1 ∧ x 1 ≤ 2 * (g : ℝ) - 1 ∧ (g : ℝ) + 1 ≤ 2 * x 3 ∧ x 1 - x 3 ≤ (g : ℝ)}

private lemma isRationalPolyhedron_halfSpace4 (a₀ a₁ a₂ a₃ b : ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin 4))
      {x : Fin 4 → ℝ | (a₀ : ℝ) * x 0 + (a₁ : ℝ) * x 1 + (a₂ : ℝ) * x 2 + (a₃ : ℝ) * x 3 ≤
        (b : ℝ)} := by
  convert isRationalPolyhedron_rat_halfSpace
    (fun i : Fin 4 ↦ match i with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃) b using 1
  simp only [Fin.sum_univ_four]

private lemma isRationalPolyhedron_hyperplane4 (a₀ a₁ a₂ a₃ b : ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin 4))
      {x : Fin 4 → ℝ | (a₀ : ℝ) * x 0 + (a₁ : ℝ) * x 1 + (a₂ : ℝ) * x 2 + (a₃ : ℝ) * x 3 =
        (b : ℝ)} := by
  convert isRationalPolyhedron_rat_hyperplane
    (fun i : Fin 4 ↦ match i with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃) b using 1
  simp only [Fin.sum_univ_four]

/-- For every `g : ℕ`, `pStarPolytope g` is a rational polytope in `ℝ^4` with respect to `ℤ^4`. -/
theorem isRationalPolytope_pStarPolytope (g : ℕ) : IsRationalPolytope (pStarPolytope g) := by
  rw [isRationalPolytope_def]
  refine ⟨?_, ?_⟩
  · have h0 := isRationalPolyhedron_halfSpace4 0 0 0 (-1) (-1)
    have h1 := isRationalPolyhedron_halfSpace4 0 0 (-1) 1 (-1)
    have h2 := isRationalPolyhedron_halfSpace4 0 0 1 0 g
    have h3 := isRationalPolyhedron_halfSpace4 (-1) 0 0 0 (-(g : ℚ) - 1)
    have h4 := isRationalPolyhedron_halfSpace4 1 (-1) 0 0 (-1)
    have h5 := isRationalPolyhedron_halfSpace4 0 1 0 0 (2 * g - 1)
    have h6 := isRationalPolyhedron_halfSpace4 0 0 0 (-2) (-(g : ℚ) - 1)
    have h7 := isRationalPolyhedron_halfSpace4 0 1 0 (-1) g
    convert (((((((h0.inter h1).inter h2).inter h3).inter h4).inter h5).inter h6).inter h7)
      using 1
    ext x; simp only [pStarPolytope, Set.mem_inter_iff, Set.mem_ofPred_eq]; push_cast
    exact ⟨fun ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ ↦ ⟨⟨⟨⟨⟨⟨⟨by linarith, by linarith⟩, by linarith⟩,
        by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩,
      fun ⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ ↦ ⟨by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
  · refine ((isRationalPolytope_def _).mp
      (isRationalPolytope_iccBox 0 (fun _ : Fin 4 ↦ 2 * (g : ℚ)))).2.subset fun x hx i ↦ ?_
    obtain ⟨h0, h1, h2, h3, h4, h5, _, _⟩ := hx
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    fin_cases i <;> exact ⟨by simp; linarith, by simp; linarith⟩

/-- Integer lattice points `(a_1, a_2, b_1, b_2) ∈ ℤ^4` belonging to `pStarPolytope g`. -/
def pStarSet (g : ℕ) : Set (Fin 4 → ℤ) := LatticePolytope.latticeSet (pStarPolytope g) 1

/-- Definitional characterization of `pStarSet`. -/
theorem pStarSet_def (g : ℕ) :
    pStarSet g = LatticePolytope.latticeSet (pStarPolytope g) 1 := by rw [pStarSet]

/-- Integer inequality characterization of membership in `pStarSet g`. -/
@[simp] theorem mem_pStarSet_iff {g : ℕ} {z : Fin 4 → ℤ} :
    z ∈ pStarSet g ↔ 1 ≤ z 3 ∧ z 3 < z 2 ∧ z 2 ≤ (g : ℤ) ∧ (g : ℤ) + 1 ≤ z 0 ∧
      z 0 < z 1 ∧ z 1 ≤ 2 * (g : ℤ) - 1 ∧ (g : ℤ) + 1 ≤ 2 * z 3 ∧ z 1 - z 3 ≤ (g : ℤ) := by
  have hcast : ((1 : ℤ) ≤ z 3 ∧ z 3 + 1 ≤ z 2 ∧ z 2 ≤ (g : ℤ) ∧ (g : ℤ) + 1 ≤ z 0 ∧
      z 0 + 1 ≤ z 1 ∧ z 1 ≤ 2 * (g : ℤ) - 1 ∧ (g : ℤ) + 1 ≤ 2 * z 3 ∧ z 1 - z 3 ≤ (g : ℤ)) ↔
      (z ∈ pStarSet g) := by
    rw [pStarSet_def, LatticePolytope.mem_latticeSet, Nat.cast_one, one_smul, pStarPolytope,
      Set.mem_ofPred_eq]; dsimp only
    norm_cast
  rw [← hcast]; omega

/-- Exact period-`2` quasi-polynomial formula for `N^*(g) = |(pStarSet g)|` for all `g : ℕ`. -/
theorem ncard_pStarSet (g : ℕ) :
    ((pStarSet g).ncard : ℚ) =
      if g % 2 = 0 then
        (11 / 384 : ℚ) * ((g : ℚ) - 2) * (g : ℚ) * ((g : ℚ) ^ 2 - 6 / 11 * (g : ℚ) - 8 / 11)
      else (11 / 384 : ℚ) * ((g : ℚ) - 1) * ((g : ℚ) + 1) *
        ((g : ℚ) ^ 2 - 16 / 11 * (g : ℚ) - 3 / 11) := by
  let F : Finset (Σ b₂ : ℕ, ℕ × (ℕ × ℕ)) :=
    (Finset.Ico (g / 2 + 1) g).sigma fun b₂ ↦ Finset.Icc (b₂ + 1) g ×ˢ
      ((Finset.Icc (g + 1) (g + b₂) ×ˢ Finset.Icc (g + 1) (g + b₂)).filter fun p ↦ p.1 < p.2)
  have hncard : (pStarSet g).ncard = F.card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun z _ ↦ ⟨(z 3).toNat, ((z 2).toNat, ((z 0).toNat, (z 1).toNat))⟩)
      (fun z hz ↦ by rw [mem_pStarSet_iff] at hz; simp only [Finset.mem_coe, F, Finset.mem_sigma,
        Finset.mem_Ico, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]; omega)
      (fun z₁ z₂ hz₁ hz₂ hEq ↦ by
        rw [mem_pStarSet_iff] at hz₁ hz₂; have h3 := congrArg Sigma.fst hEq
        have h2 := eq_of_heq (Sigma.ext_iff.mp hEq).2; simp only [Prod.mk.injEq] at h2
        dsimp only at h3 h2; ext i; fin_cases i <;> simp <;> omega)
      (fun t ht ↦ ⟨![(t.2.2.1 : ℤ), (t.2.2.2 : ℤ), (t.2.1 : ℤ), (t.1 : ℤ)], by
          simp only [Finset.mem_coe, F, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product,
            Finset.mem_Icc, Finset.mem_filter] at ht; rw [mem_pStarSet_iff]; simp; omega,
        Sigma.ext (by simp) (heq_of_eq (by simp))⟩)
  rw [hncard, Finset.card_sigma, Finset.sum_congr rfl (fun b₂ hb₂ ↦ show
      (Finset.Icc (b₂ + 1) g ×ˢ ((Finset.Icc (g + 1) (g + b₂) ×ˢ
        Finset.Icc (g + 1) (g + b₂)).filter fun p ↦ p.1 < p.2)).card =
      (g - b₂) * (b₂ * (b₂ - 1) / 2) by
      rw [Finset.mem_Ico] at hb₂; rw [Finset.card_product, Nat.card_Icc, card_filter_lt_product,
        Nat.card_Icc, show g + 1 - (b₂ + 1) = g - b₂ by omega,
        show g + b₂ + 1 - (g + 1) = b₂ by omega])]
  rcases lt_or_ge g 2 with hg2 | hg2; · interval_cases g <;> norm_num
  rw [Nat.cast_sum, Finset.sum_congr rfl (fun b₂ hb₂ ↦ show
      (((g - b₂) * (b₂ * (b₂ - 1) / 2) : ℕ) : ℚ) = (0 : ℚ) + (-(g : ℚ) / 2) * (b₂ : ℚ) +
        ((g : ℚ) / 2 + 1 / 2) * (b₂ : ℚ) ^ 2 + (-1 / 2 : ℚ) * (b₂ : ℚ) ^ 3 by
      rw [Finset.mem_Ico] at hb₂
      rw [Nat.cast_mul, Nat.cast_sub (by omega : b₂ ≤ g), cast_choose_two]; ring),
    sum_Ico_poly3 (by omega : g / 2 + 1 ≤ g)]
  rcases Nat.even_or_odd g with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · simp only [show (q + q) % 2 = 0 by omega, ↓reduceIte, show (q + q) / 2 = q by omega]
    unfold poly3Prefix; push_cast; ring
  · simp only [show (2 * q + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
      show (2 * q + 1) / 2 = q by omega]; unfold poly3Prefix; push_cast; ring

/-- Exact period-`2` quasi-polynomial formula for `LatticePolytope.ehrCount (pStarPolytope g) 1`.
-/
theorem ehrCount_pStarPolytope (g : ℕ) :
    (LatticePolytope.ehrCount (pStarPolytope g) 1 : ℚ) =
      if g % 2 = 0 then
        (11 / 384 : ℚ) * ((g : ℚ) - 2) * (g : ℚ) * ((g : ℚ) ^ 2 - 6 / 11 * (g : ℚ) - 8 / 11)
      else (11 / 384 : ℚ) * ((g : ℚ) - 1) * ((g : ℚ) + 1) *
        ((g : ℚ) ^ 2 - 16 / 11 * (g : ℚ) - 3 / 11) := by
  rw [LatticePolytope.ehrCount_def, ← pStarSet_def, ncard_pStarSet]

/-- The polytope `PolyEx(g) ⊆ ℝ^4` in coordinates `(x 0, x 1, x 2, x 3) = (a_1, a_2, b_1, b_2)`
cut out by `1 ≤ b_2`, `b_2 + 1 ≤ b_1 ≤ g`, `g + 1 ≤ a_1`, `a_1 + 1 ≤ a_2 ≤ 2g - 1`,
`a_2 - b_2 ≤ g`, `2 b_2 = b_1`, and `a_1 = b_1 + b_2`. -/
def polyExPolytope (g : ℕ) : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | 1 ≤ x 3 ∧ x 3 + 1 ≤ x 2 ∧ x 2 ≤ (g : ℝ) ∧ (g : ℝ) + 1 ≤ x 0 ∧
    x 0 + 1 ≤ x 1 ∧ x 1 ≤ 2 * (g : ℝ) - 1 ∧ x 1 - x 3 ≤ (g : ℝ) ∧ 2 * x 3 = x 2 ∧
    x 0 = x 2 + x 3}

/-- For every `g : ℕ`, `polyExPolytope g` is a rational polytope in `ℝ^4` with respect to `ℤ^4`.
-/
theorem isRationalPolytope_polyExPolytope (g : ℕ) : IsRationalPolytope (polyExPolytope g) := by
  rw [isRationalPolytope_def]
  refine ⟨?_, ?_⟩
  · have h0 := isRationalPolyhedron_halfSpace4 0 0 0 (-1) (-1)
    have h1 := isRationalPolyhedron_halfSpace4 0 0 (-1) 1 (-1)
    have h2 := isRationalPolyhedron_halfSpace4 0 0 1 0 g
    have h3 := isRationalPolyhedron_halfSpace4 (-1) 0 0 0 (-(g : ℚ) - 1)
    have h4 := isRationalPolyhedron_halfSpace4 1 (-1) 0 0 (-1)
    have h5 := isRationalPolyhedron_halfSpace4 0 1 0 0 (2 * g - 1)
    have h6 := isRationalPolyhedron_halfSpace4 0 1 0 (-1) g
    have h7 := isRationalPolyhedron_hyperplane4 0 0 (-1) 2 0
    have h8 := isRationalPolyhedron_hyperplane4 1 0 (-1) (-1) 0
    convert ((((((((h0.inter h1).inter h2).inter h3).inter h4).inter h5).inter h6).inter h7).inter
      h8) using 1
    ext x; simp only [polyExPolytope, Set.mem_inter_iff, Set.mem_ofPred_eq]; push_cast
    exact ⟨fun ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ ↦ ⟨⟨⟨⟨⟨⟨⟨⟨by linarith, by linarith⟩,
        by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩, by linarith⟩,
        by linarith⟩,
      fun ⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ ↦ ⟨by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith⟩⟩
  · refine ((isRationalPolytope_def _).mp
      (isRationalPolytope_iccBox 0 (fun _ : Fin 4 ↦ 2 * (g : ℚ)))).2.subset fun x hx i ↦ ?_
    obtain ⟨h0, h1, h2, h3, h4, h5, _, _, _⟩ := hx
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    fin_cases i <;> exact ⟨by simp; linarith, by simp; linarith⟩

/-- Integer lattice points `(a_1, a_2, b_1, b_2) ∈ ℤ^4` belonging to `polyExPolytope g`. -/
def polyExSet (g : ℕ) : Set (Fin 4 → ℤ) := LatticePolytope.latticeSet (polyExPolytope g) 1

/-- Definitional characterization of `polyExSet`. -/
theorem polyExSet_def (g : ℕ) :
    polyExSet g = LatticePolytope.latticeSet (polyExPolytope g) 1 := by rw [polyExSet]

/-- Integer characterization of membership in `polyExSet g`. -/
@[simp] theorem mem_polyExSet_iff {g : ℕ} {z : Fin 4 → ℤ} :
    z ∈ polyExSet g ↔ 1 ≤ z 3 ∧ z 3 < z 2 ∧ z 2 ≤ (g : ℤ) ∧ (g : ℤ) + 1 ≤ z 0 ∧
      z 0 < z 1 ∧ z 1 ≤ 2 * (g : ℤ) - 1 ∧ z 1 - z 3 ≤ (g : ℤ) ∧ 2 * z 3 = z 2 ∧
      z 0 = z 2 + z 3 := by
  have hcast : ((1 : ℤ) ≤ z 3 ∧ z 3 + 1 ≤ z 2 ∧ z 2 ≤ (g : ℤ) ∧ (g : ℤ) + 1 ≤ z 0 ∧
      z 0 + 1 ≤ z 1 ∧ z 1 ≤ 2 * (g : ℤ) - 1 ∧ z 1 - z 3 ≤ (g : ℤ) ∧ 2 * z 3 = z 2 ∧
      z 0 = z 2 + z 3) ↔ (z ∈ polyExSet g) := by
    rw [polyExSet_def, LatticePolytope.mem_latticeSet, Nat.cast_one, one_smul, polyExPolytope,
      Set.mem_ofPred_eq]; dsimp only
    norm_cast
  rw [← hcast]; omega

/-- The six constituent quadratic polynomials of period `6` enumerating `polyExSet g`. -/
noncomputable def polyExPoly (i : Fin 6) : Polynomial ℚ :=
  match i.1 with
  | 0 => C (1 / 36) * (X - C 6) * X | 1 => C (1 / 36) * (X - C 1) ^ 2
  | 2 => C (1 / 36) * (X - C 2) * (X + C 4) | 3 => C (1 / 36) * (X - C 3) ^ 2
  | 4 => C (1 / 36) * (X - C 4) * (X + C 2) | _ => C (1 / 36) * (X + C 1) ^ 2

/-- Exact period-`6` quasi-polynomial formula for `|(polyExSet g)|` for all `g : ℕ`. -/
theorem ncard_polyExSet (g : ℕ) :
    ((polyExSet g).ncard : ℚ) = (polyExPoly ⟨g % 6, by omega⟩).eval (g : ℚ) := by
  rcases lt_or_ge g 2 with hg2 | hg2
  · rw [show polyExSet g = ∅ by ext z; simp [mem_polyExSet_iff]; omega, Set.ncard_empty]
    interval_cases g <;> norm_num [polyExPoly]
  · let F : Finset (Σ b₂ : ℕ, ℕ) :=
      (Finset.Ico ((g + 3) / 3) (g / 2 + 1)).sigma fun b₂ ↦ Finset.Icc (3 * b₂ + 1) (g + b₂)
    have hncard : (polyExSet g).ncard = F.card := by
      rw [← Set.ncard_coe_finset]; refine Set.ncard_congr (fun z _ ↦ ⟨(z 3).toNat, (z 1).toNat⟩)
        (fun z hz ↦ by rw [mem_polyExSet_iff] at hz; simp only [Finset.mem_coe, F,
          Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc]; omega)
        (fun z₁ z₂ hz₁ hz₂ hEq ↦ by
          rw [mem_polyExSet_iff] at hz₁ hz₂; have h3 := congrArg Sigma.fst hEq
          have h1 := eq_of_heq (Sigma.ext_iff.mp hEq).2; dsimp only at h3 h1
          ext i; fin_cases i <;> simp <;> omega)
        (fun t ht ↦ ⟨![(3 * t.1 : ℤ), (t.2 : ℤ), (2 * t.1 : ℤ), (t.1 : ℤ)], by
            simp only [Finset.mem_coe, F, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at ht
            rw [mem_polyExSet_iff]; simp; omega, Sigma.ext (by simp) (heq_of_eq (by simp))⟩)
    rw [hncard, Finset.card_sigma, Finset.sum_congr rfl (fun b₂ hb₂ ↦ show
        (Finset.Icc (3 * b₂ + 1) (g + b₂)).card = g - 2 * b₂ by
        rw [Finset.mem_Ico] at hb₂; rw [Nat.card_Icc]; omega),
      Nat.cast_sum, Finset.sum_congr rfl (fun b₂ hb₂ ↦ show ((g - 2 * b₂ : ℕ) : ℚ) =
        (g : ℚ) + (-2 : ℚ) * (b₂ : ℚ) + (0 : ℚ) * (b₂ : ℚ) ^ 2 + (0 : ℚ) * (b₂ : ℚ) ^ 3 by
        rw [Finset.mem_Ico] at hb₂; rw [Nat.cast_sub (by omega : 2 * b₂ ≤ g)]; push_cast; ring),
      sum_Ico_poly3 (by omega : (g + 3) / 3 ≤ g / 2 + 1)]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 6 ∧ g = 6 * q + r :=
      ⟨g / 6, g % 6, Nat.mod_lt _ (by omega), (Nat.div_add_mod g 6).symm⟩
    rw [show (⟨(6 * q + r) % 6, by omega⟩ : Fin 6) = ⟨r, hr⟩ from Fin.ext (by dsimp only; omega),
      show (6 * q + r + 3) / 3 = 2 * q + (r + 3) / 3 by omega,
      show (6 * q + r) / 2 + 1 = 3 * q + (r / 2 + 1) by omega]
    interval_cases r <;> (unfold poly3Prefix polyExPoly; norm_num; ring)

/-- Exact period-`6` quasi-polynomial formula for `LatticePolytope.ehrCount (polyExPolytope g) 1`.
-/
theorem ehrCount_polyExPolytope (g : ℕ) :
    (LatticePolytope.ehrCount (polyExPolytope g) 1 : ℚ) =
      (polyExPoly ⟨g % 6, by omega⟩).eval (g : ℚ) := by
  rw [LatticePolytope.ehrCount_def, ← polyExSet_def, ncard_polyExSet]

/-! ### Bijection between `{S ∈ 𝒮_g | r(S) = 2}` and valid `(b₂, b₁, a₁, a₂)` tuples -/

private def IsValidNg2Tuple (g b₂ b₁ a₁ a₂ : ℕ) : Prop :=
  1 ≤ b₂ ∧ b₂ < b₁ ∧ b₁ ≤ g ∧ g + 1 ≤ a₁ ∧ a₁ < a₂ ∧ a₂ ≤ 2 * g - 1 ∧
  ((2 * b₂ = b₁ ∧ g + 1 ≤ 3 * b₂) ∨ g + 1 ≤ 2 * b₂) ∧
  a₁ ≠ 2 * b₂ ∧ a₁ ≠ b₁ + b₂ ∧ a₁ ≠ 2 * b₁ ∧ a₂ ≠ 2 * b₂ ∧ a₂ ≠ b₁ + b₂ ∧ a₂ ≠ 2 * b₁ ∧
  (a₂ ≤ g + b₂ ∨ (a₂ = a₁ + b₂ ∧ a₁ + b₂ ≤ g + b₁))
private def mkNg2Semigroup {g b₂ b₁ a₁ a₂ : ℕ} (hv : IsValidNg2Tuple g b₂ b₁ a₁ a₂) :
    AddSubmonoid ℕ where
  carrier := {n : ℕ | n = 0 ∨ n = b₂ ∨ n = b₁ ∨ (g + 1 ≤ n ∧ n ≠ a₁ ∧ n ≠ a₂)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy; simp only [Set.mem_ofPred_eq] at hx hy ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hv
    rcases hx with rfl | rfl | rfl | ⟨_, _, _⟩ <;> rcases hy with rfl | rfl | rfl | ⟨_, _, _⟩ <;>
      omega
private lemma mkNg2Semigroup_spec {g b₂ b₁ a₁ a₂ : ℕ} (hv : IsValidNg2Tuple g b₂ b₁ a₁ a₂) :
    mkNg2Semigroup hv ∈ numericalSemigroupsOfGenus g ∧
      (mkNg2Semigroup hv).ordinarizationNumber = 2 ∧
      ((mkNg2Semigroup hv : Set ℕ) ∩ Set.Icc 1 g) = {b₂, b₁} ∧
      ((mkNg2Semigroup hv).numericalGaps ∩ Set.Ici (g + 1)) = {a₁, a₂} := by
  set S := mkNg2Semigroup hv; obtain ⟨hb₂, hb₁, hb₁g, ha₁, ha₂, ha₂g, _⟩ := hv
  have hmem (n : ℕ) : n ∈ S ↔ n = 0 ∨ n = b₂ ∨ n = b₁ ∨ (g + 1 ≤ n ∧ n ≠ a₁ ∧ n ≠ a₂) := Iff.rfl
  have hnum : S.IsNumericalSemigroup := (isNumericalSemigroup_iff_exists_bound S).mpr
    ⟨2 * g, fun n hn ↦ (hmem n).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))⟩
  have hB : (S : Set ℕ) ∩ Set.Icc 1 g = {b₂, b₁} := by
    ext n; simp only [Set.mem_inter_iff, SetLike.mem_coe, hmem, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff]; omega
  have hA : S.numericalGaps ∩ Set.Ici (g + 1) = {a₁, a₂} := by
    ext n; simp only [Set.mem_inter_iff, mem_numericalGaps, hmem, Set.mem_Ici, Set.mem_insert_iff,
      Set.mem_singleton_iff]; omega
  have hgaps : S.numericalGaps =
      ((Finset.Icc 1 g).erase b₁ |>.erase b₂ : Set ℕ) ∪ ({a₁, a₂} : Set ℕ) := by
    ext n; simp only [mem_numericalGaps, hmem, Finset.coe_erase, Finset.coe_Icc,
      Set.mem_union, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_insert_iff]; omega
  have hdisj : Disjoint (((Finset.Icc 1 g).erase b₁ |>.erase b₂ : Finset ℕ) : Set ℕ)
      ({a₁, a₂} : Set ℕ) := Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hn₁
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn₂; omega
  have hb₂_er : b₂ ∈ (Finset.Icc 1 g).erase b₁ :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨hb₂, by omega⟩⟩
  have hgen : S.numericalGenus = g := by
    rw [numericalGenus_def, hgaps, Set.ncard_union_eq hdisj (Finset.finite_toSet _)
      ((Set.finite_singleton a₂).insert a₁), Set.ncard_coe_finset, Finset.card_erase_of_mem hb₂_er,
      Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, hb₁g⟩), Nat.card_Icc,
      Set.ncard_pair (by omega)]; omega
  exact ⟨⟨hnum, hgen⟩, by rw [ordinarizationNumber_eq_ncard hnum, hgen, hB,
    Set.ncard_pair (by omega)], hB, hA⟩
private lemma exists_lt_pair_of_ncard_eq_two {A : Set ℕ} (hc : A.ncard = 2) :
    ∃ x y : ℕ, x < y ∧ A = {x, y} := by
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hc
  exact (lt_or_gt_of_ne hxy).elim (fun h ↦ ⟨x, y, h, rfl⟩) (fun h ↦ ⟨y, x, h, Set.pair_comm x y⟩)
private lemma exists_validNg2Tuple_of_mem {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (hr : S.ordinarizationNumber = 2) :
    ∃ (b₂ b₁ a₁ a₂ : ℕ) (hv : IsValidNg2Tuple g b₂ b₁ a₁ a₂), mkNg2Semigroup hv = S := by
  classical
  have hBcard : ((S : Set ℕ) ∩ Set.Icc 1 g).ncard = 2 := by
    have hc := ordinarizationNumber_eq_ncard hS.1; rw [hS.2, hr] at hc; exact hc.symm
  obtain ⟨b₂, b₁, hb₂₁, hB_eq⟩ := exists_lt_pair_of_ncard_eq_two hBcard
  have hb₂_mem : b₂ ∈ (S : Set ℕ) ∩ Set.Icc 1 g := hB_eq ▸ Set.mem_insert b₂ {b₁}
  have hb₁_mem : b₁ ∈ (S : Set ℕ) ∩ Set.Icc 1 g :=
    hB_eq ▸ Set.mem_insert_of_mem b₂ (Set.mem_singleton b₁)
  have hb₂I := hb₂_mem.2; have hb₁I := hb₁_mem.2; rw [Set.mem_Icc] at hb₂I hb₁I
  set E : Finset ℕ := ((Finset.Icc 1 g).erase b₁).erase b₂
  have hu : (E : Set ℕ) ∪ (S.numericalGaps ∩ Set.Ici (g + 1)) = S.numericalGaps := by
    ext n; simp only [E, Finset.coe_erase, Finset.coe_Icc, Set.mem_union, Set.mem_sdiff,
      Set.mem_Icc, Set.mem_singleton_iff, Set.mem_inter_iff, mem_numericalGaps, Set.mem_Ici]
    rcases eq_or_ne n 0 with rfl | hn0; · simp [S.zero_mem]
    by_cases hle : n ≤ g
    · have hBS : n ∈ S ↔ n = b₂ ∨ n = b₁ := by
        simpa [show 1 ≤ n by omega, hle] using Set.ext_iff.mp hB_eq n
      exact ⟨fun h hnS ↦ by rcases hBS.mp hnS with rfl | rfl <;> simp [hnS] at h,
        fun hnS ↦ Or.inl ⟨⟨⟨by omega, hle⟩, fun h ↦ hnS (hBS.mpr (Or.inr h))⟩,
          fun h ↦ hnS (hBS.mpr (Or.inl h))⟩⟩
    · exact ⟨fun h ↦ h.elim (fun h' ↦ absurd h'.1.1.2 hle) And.left, fun hn ↦ Or.inr ⟨hn, by omega⟩⟩
  have hAcard : (S.numericalGaps ∩ Set.Ici (g + 1)).ncard = 2 := by
    have hd : Disjoint (E : Set ℕ) (S.numericalGaps ∩ Set.Ici (g + 1)) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        simp only [E, Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at h₁
        have := h₂.2; rw [Set.mem_Ici] at this; omega
    have hc := Set.ncard_union_eq hd (Finset.finite_toSet E)
      (hS.1.finite_numericalGaps.subset Set.inter_subset_left)
    rw [hu, ← numericalGenus_def, hS.2, Set.ncard_coe_finset, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr hb₂I⟩),
      Finset.card_erase_of_mem (Finset.mem_Icc.mpr hb₁I), Nat.card_Icc] at hc; omega
  obtain ⟨a₁, a₂, ha₁₂, hA_eq⟩ := exists_lt_pair_of_ncard_eq_two hAcard
  have ha₁_mem : a₁ ∈ S.numericalGaps ∩ Set.Ici (g + 1) := hA_eq ▸ Set.mem_insert a₁ {a₂}
  have ha₂_mem : a₂ ∈ S.numericalGaps ∩ Set.Ici (g + 1) :=
    hA_eq ▸ Set.mem_insert_of_mem a₁ (Set.mem_singleton a₂)
  have ha₂_le : a₂ ≤ 2 * g - 1 := by
    have hF := numericalFrobenius_le_two_mul_genus_sub_one hS.1; rw [hS.2] at hF
    have : (a₂ : ℤ) ≤ S.numericalFrobenius := by
      by_contra hgt; exact ((mem_numericalGaps _).mp ha₂_mem.1)
        (mem_of_numericalFrobenius_lt hS.1 (by omega))
    omega
  have ha₁I : g + 1 ≤ a₁ := ha₁_mem.2
  have hS_iff (n : ℕ) : n ∈ S ↔ n = 0 ∨ n = b₂ ∨ n = b₁ ∨ (g + 1 ≤ n ∧ n ≠ a₁ ∧ n ≠ a₂) := by
    have hgaps := Set.ext_iff.mp (hu.symm.trans (by rw [hA_eq])) n
    simp only [E, mem_numericalGaps, Finset.coe_erase, Finset.coe_Icc, Set.mem_union,
      Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_insert_iff] at hgaps
    by_cases hnS : n ∈ S <;> simp only [hnS, not_true_eq_false, not_false_eq_true, false_iff,
      true_iff] at hgaps ⊢ <;> omega
  have h2b2 := (hS_iff (b₂ + b₂)).mp (S.add_mem hb₂_mem.1 hb₂_mem.1)
  have hb12 := (hS_iff (b₁ + b₂)).mp (S.add_mem hb₁_mem.1 hb₂_mem.1)
  have h2b1 := (hS_iff (b₁ + b₁)).mp (S.add_mem hb₁_mem.1 hb₁_mem.1)
  have htail : a₂ ≤ g + b₂ ∨ (a₂ = a₁ + b₂ ∧ a₁ + b₂ ≤ g + b₁) := by
    refine or_iff_not_imp_left.mpr fun ha₂_gt ↦ ?_
    have ha₂_eq : a₂ = a₁ + b₂ := by
      by_contra hne; have h := S.add_mem hb₂_mem.1 ((hS_iff (a₂ - b₂)).mpr
        (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
      rw [show b₂ + (a₂ - b₂) = a₂ by omega] at h; exact ((mem_numericalGaps _).mp ha₂_mem.1) h
    refine ⟨ha₂_eq, ?_⟩; by_contra hgt_b₁
    have h := S.add_mem hb₁_mem.1 ((hS_iff (a₂ - b₁)).mpr
      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
    rw [show b₁ + (a₂ - b₁) = a₂ by omega] at h; exact ((mem_numericalGaps _).mp ha₂_mem.1) h
  exact ⟨b₂, b₁, a₁, a₂, ⟨hb₂I.1, hb₂₁, hb₁I.2, ha₁I, ha₁₂, ha₂_le, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, htail⟩,
    AddSubmonoid.ext fun n ↦ (hS_iff n).symm⟩
private lemma pair_lt_eq {x₁ y₁ x₂ y₂ : ℕ} (h1 : x₁ < y₁) (h2 : x₂ < y₂)
    (hset : ({x₁, y₁} : Set ℕ) = {x₂, y₂}) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx := Set.ext_iff.mp hset x₁; have hy := Set.ext_iff.mp hset y₁
  have hx' := Set.ext_iff.mp hset x₂; have hy' := Set.ext_iff.mp hset y₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, true_iff,
    iff_true] at hx hy hx' hy'; omega
private def ng2InnerFinset (g b₂ b₁ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (g + 1) (2 * g - 1) ×ˢ Finset.Icc (g + 1) (2 * g - 1)).filter fun p ↦
    p.1 < p.2 ∧ p.1 ≠ 2 * b₂ ∧ p.1 ≠ b₁ + b₂ ∧ p.1 ≠ 2 * b₁ ∧ p.2 ≠ 2 * b₂ ∧ p.2 ≠ b₁ + b₂ ∧
    p.2 ≠ 2 * b₁ ∧ (p.2 ≤ g + b₂ ∨ (p.2 = p.1 + b₂ ∧ p.1 + b₂ ≤ g + b₁))
private lemma ordinarizationCount_two_eq_double_sum (g : ℕ) :
    ordinarizationCount g 2 =
      (∑ b₂ ∈ Finset.Ico ((g + 3) / 3) (g / 2 + 1), (ng2InnerFinset g b₂ (2 * b₂)).card) +
      (∑ b₂ ∈ Finset.Ico (g / 2 + 1) g, ∑ b₁ ∈ Finset.Icc (b₂ + 1) g,
        (ng2InnerFinset g b₂ b₁).card) := by
  let B : Finset (ℕ × ℕ) := (Finset.Icc 1 g ×ˢ Finset.Icc 1 g).filter fun b ↦
    b.1 < b.2 ∧ ((2 * b.1 = b.2 ∧ g + 1 ≤ 3 * b.1) ∨ g + 1 ≤ 2 * b.1)
  let F : Finset (Σ b : ℕ × ℕ, ℕ × ℕ) := B.sigma fun b ↦ ng2InnerFinset g b.1 b.2
  have hmem (t : Σ b : ℕ × ℕ, ℕ × ℕ) : t ∈ F ↔ IsValidNg2Tuple g t.1.1 t.1.2 t.2.1 t.2.2 := by
    rcases t with ⟨⟨b₂, b₁⟩, ⟨a₁, a₂⟩⟩
    simp only [F, B, ng2InnerFinset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, IsValidNg2Tuple]; exact
      ⟨fun ⟨⟨⟨hb₂, hb₁⟩, hlt, hc⟩, ⟨ha₁, ha₂⟩, ha, n1, n2, n3, n4, n5, n6, ht⟩ ↦
        ⟨hb₂.1, hlt, hb₁.2, ha₁.1, ha, ha₂.2, hc, n1, n2, n3, n4, n5, n6, ht⟩,
      fun ⟨hb₂, hlt, hb₁, ha₁, ha, ha₂, hc, n1, n2, n3, n4, n5, n6, ht⟩ ↦
        ⟨⟨⟨⟨hb₂, by omega⟩, ⟨by omega, hb₁⟩⟩, hlt, hc⟩, ⟨⟨ha₁, by omega⟩, ⟨by omega, ha₂⟩⟩,
          ha, n1, n2, n3, n4, n5, n6, ht⟩⟩
  have hncard : ordinarizationCount g 2 = F.card := by
    rw [ordinarizationCount_def, ← Set.ncard_coe_finset]; symm
    refine Set.ncard_congr (fun t ht ↦ mkNg2Semigroup ((hmem t).mp ht))
      (fun t ht ↦ ⟨(mkNg2Semigroup_spec ((hmem t).mp ht)).1,
        (mkNg2Semigroup_spec ((hmem t).mp ht)).2.1⟩) (fun t₁ t₂ ht₁ ht₂ hEq ↦ ?_)
      (fun S ⟨hS, hr⟩ ↦ ?_)
    · have hv₁ := (hmem t₁).mp ht₁; have hv₂ := (hmem t₂).mp ht₂
      have hm₁ := mkNg2Semigroup_spec hv₁; have hm₂ := mkNg2Semigroup_spec hv₂
      obtain ⟨_, hb₁₁, _, _, ha₁₂₁, _⟩ := hv₁; obtain ⟨_, hb₁₂, _, _, ha₁₂₂, _⟩ := hv₂
      obtain ⟨eb₂, eb₁⟩ := pair_lt_eq hb₁₁ hb₁₂ (by rw [← hm₁.2.2.1, hEq, hm₂.2.2.1])
      obtain ⟨ea₁, ea₂⟩ := pair_lt_eq ha₁₂₁ ha₁₂₂ (by rw [← hm₁.2.2.2, hEq, hm₂.2.2.2])
      exact Sigma.ext (Prod.ext eb₂ eb₁) (heq_of_eq (Prod.ext ea₁ ea₂))
    · obtain ⟨b₂, b₁, a₁, a₂, hv, rfl⟩ := exists_validNg2Tuple_of_mem hS hr
      exact ⟨⟨(b₂, b₁), (a₁, a₂)⟩, Finset.mem_coe.mpr ((hmem _).mpr hv), rfl⟩
  rw [hncard, Finset.card_sigma,
    ← Finset.sum_filter_add_sum_filter_not B (fun b ↦ ¬ g + 1 ≤ 2 * b.1)]; congr 1
  · symm; refine Finset.sum_bij (fun b₂ _ ↦ (b₂, 2 * b₂)) (fun b₂ hb₂ ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico]
          at hb₂ ⊢; exact ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega,
          Or.inl ⟨trivial, by omega⟩⟩, by omega⟩) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      (fun ⟨b₂, b₁⟩ hb ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hb
        obtain ⟨⟨⟨_, _⟩, _, hcase⟩, hnot⟩ := hb; obtain ⟨rfl, _⟩ := hcase.resolve_right hnot
        exact ⟨b₂, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩) (fun _ _ ↦ rfl)
  · rw [← Finset.sum_sigma (Finset.Ico (g / 2 + 1) g) (fun b₂ ↦ Finset.Icc (b₂ + 1) g)
      (fun x ↦ (ng2InnerFinset g x.1 x.2).card)]; symm
    refine Finset.sum_bij (fun x _ ↦ (x.1, x.2))
      (fun x hx ↦ by simp only [B, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc,
        Finset.mem_filter, Finset.mem_product, not_not] at hx ⊢; omega)
      (fun _ _ _ _ h ↦ Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
      (fun b hb ↦ ⟨⟨b.1, b.2⟩, by simp only [B, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc,
        Finset.mem_filter, Finset.mem_product, not_not] at hb ⊢; omega, rfl⟩) (fun _ _ ↦ rfl)

/-! ### Closed-form evaluation of `ng2InnerFinset` and 1D sum reduction -/

private lemma split_ng2InnerFinset {g b₂ b₁ : ℕ} (hb₂ : 1 ≤ b₂) (hb₁ : b₂ < b₁) (hb₁g : b₁ ≤ g) :
    (ng2InnerFinset g b₂ b₁).card =
      (let A := (Finset.Icc (g + 1) (g + b₂)).filter fun a ↦ a ≠ 2 * b₂ ∧ a ≠ b₁ + b₂ ∧ a ≠ 2 * b₁
       A.card * (A.card - 1) / 2) +
      ((Finset.Icc (g + 1) (min (g + b₁ - b₂) (2 * g - 1 - b₂))).filter
        (fun a₁ ↦ a₁ ≠ 2 * b₂ ∧ a₁ ≠ b₁ + b₂ ∧ a₁ ≠ 2 * b₁ ∧ a₁ + b₂ ≠ 2 * b₂ ∧
          a₁ + b₂ ≠ b₁ + b₂ ∧ a₁ + b₂ ≠ 2 * b₁)).card := by
  set F := ng2InnerFinset g b₂ b₁
  rw [show F.card = (F.filter fun p ↦ p.2 ≤ g + b₂).card + (F.filter fun p ↦ ¬ p.2 ≤ g + b₂).card
    from (Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ ↦ p.2 ≤ g + b₂)).symm]; congr 1
  · set A := (Finset.Icc (g + 1) (g + b₂)).filter (fun a ↦ a ≠ 2 * b₂ ∧ a ≠ b₁ + b₂ ∧ a ≠ 2 * b₁)
    rw [← card_filter_lt_product A]; congr 1; ext ⟨a₁, a₂⟩
    simp only [F, ng2InnerFinset, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hlt, n1, n2, n3, n4, n5, n6, _⟩, hle⟩ ↦
        ⟨⟨⟨⟨h1, by omega⟩, n1, n2, n3⟩, ⟨h2, hle⟩, n4, n5, n6⟩, hlt⟩,
      fun ⟨⟨⟨⟨h1, _⟩, n1, n2, n3⟩, ⟨h2, hle⟩, n4, n5, n6⟩, hlt⟩ ↦
        ⟨⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩, hlt, n1, n2, n3, n4, n5, n6, Or.inl hle⟩, hle⟩⟩
  · refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ by
        simp only [F, ng2InnerFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.le_min] at hp ⊢
        obtain ⟨⟨⟨⟨h1, _⟩, ⟨_, h2u⟩⟩, _, n1, n2, n3, n4, n5, n6, htail⟩, hgt⟩ := hp
        obtain ⟨hp2, hle⟩ := htail.resolve_left hgt; rw [hp2] at h2u n4 n5 n6
        exact ⟨⟨h1, ⟨by omega, by omega⟩⟩, n1, n2, n3, n4, n5, n6⟩)
      (fun _ hp₁ _ hp₂ hEq ↦ by
        simp only [F, ng2InnerFinset, Finset.mem_filter] at hp₁ hp₂
        obtain ⟨_, _, _, _, _, _, _, _, ht₁⟩ := hp₁.1; obtain ⟨_, _, _, _, _, _, _, _, ht₂⟩ := hp₂.1
        exact Prod.ext hEq ((ht₁.resolve_left hp₁.2).1.trans
          (by rw [hEq, (ht₂.resolve_left hp₂.2).1])))
      (fun a₁ ha₁ ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_min] at ha₁
        obtain ⟨⟨h1, hm1, hm2⟩, n1, n2, n3, n4, n5, n6⟩ := ha₁; refine ⟨(a₁, a₁ + b₂), ?_, rfl⟩
        simp only [F, ng2InnerFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, n1, n2, n3, n4, n5, n6,
          Or.inr ⟨trivial, by omega⟩⟩, by omega⟩)
private lemma card_ng2InnerFinset_case2 {g b₂ : ℕ}
    (hb₂ : b₂ ∈ Finset.Ico ((g + 3) / 3) (g / 2 + 1)) :
    (ng2InnerFinset g b₂ (2 * b₂)).card = b₂ * (b₂ - 1) / 2 := by
  rw [Finset.mem_Ico] at hb₂; rw [split_ng2InnerFinset (by omega) (by omega) (by omega)]
  set A := (Finset.Icc (g + 1) (g + b₂)).filter
    fun a ↦ a ≠ 2 * b₂ ∧ a ≠ 2 * b₂ + b₂ ∧ a ≠ 2 * (2 * b₂)
  set B := (Finset.Icc (g + 1) (min (g + 2 * b₂ - b₂) (2 * g - 1 - b₂))).filter
    (fun a₁ ↦ a₁ ≠ 2 * b₂ ∧ a₁ ≠ 2 * b₂ + b₂ ∧ a₁ ≠ 2 * (2 * b₂) ∧ a₁ + b₂ ≠ 2 * b₂ ∧
      a₁ + b₂ ≠ 2 * b₂ + b₂ ∧ a₁ + b₂ ≠ 2 * (2 * b₂))
  have hAcard : A.card = b₂ - 1 := by
    rw [show A = (Finset.Icc (g + 1) (g + b₂)).erase (3 * b₂) by
      ext a; simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]; omega,
      Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]; omega
  have hBcard : B.card = b₂ - 1 := by
    rcases eq_or_lt_of_le (by omega : 2 * b₂ ≤ g) with hEq | hlt
    · rw [show B = Finset.Icc (g + 1) (3 * b₂ - 1) by
        ext a₁; simp only [B, Finset.mem_filter, Finset.mem_Icc]; omega, Nat.card_Icc]; omega
    · rw [show B = A by ext a₁; simp only [B, A, Finset.mem_filter, Finset.mem_Icc]; omega, hAcard]
  dsimp only; rw [hAcard, hBcard]; exact Nat.cast_injective (R := ℚ) (by
    rw [Nat.cast_add, cast_choose_two, cast_choose_two, Nat.cast_sub (by omega)]; push_cast; ring)
private lemma cast_card_filter_ne_two (I : Finset ℕ) (x y : ℕ) :
    (((I.filter (fun a ↦ a ≠ x ∧ a ≠ y)).card : ℕ) : ℚ) =
      (I.card : ℚ) - (if x ∈ I then 1 else 0) - (if y ∈ I ∧ y ≠ x then 1 else 0) := by
  rw [show I.filter (fun a ↦ a ≠ x ∧ a ≠ y) = (I.erase x).erase y by
    ext a; simp only [Finset.mem_filter, Finset.mem_erase]; tauto]
  by_cases hy : y ∈ I.erase x
  · rw [Finset.card_erase_of_mem hy, Nat.cast_sub (Finset.card_pos.mpr ⟨y, hy⟩)]
    obtain ⟨hyx, hyI⟩ := Finset.mem_erase.mp hy; by_cases hx : x ∈ I
    · rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩)]
      simp [hx, hyI, hyx]
    · rw [Finset.erase_eq_of_notMem hx]; simp [hx, hyI, hyx]
  · have hny : ¬(y ∈ I ∧ y ≠ x) := fun ⟨hyI, hyx⟩ ↦ hy (Finset.mem_erase.mpr ⟨hyx, hyI⟩)
    rw [Finset.erase_eq_of_notMem hy]; by_cases hx : x ∈ I
    · rw [Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩)]; simp [hx, hny]
    · rw [Finset.erase_eq_of_notMem hx]; simp [hx, hny]
private lemma cast_card_ng2InnerFinset_case1 {g b₂ b₁ : ℕ} (hb₂ : b₂ ∈ Finset.Ico (g / 2 + 1) g)
    (hb₁ : b₁ ∈ Finset.Icc (b₂ + 1) g) :
    ((ng2InnerFinset g b₂ b₁).card : ℚ) =
      (if 2 * b₁ ≤ g + b₂ then (((b₂ - 3) * (b₂ - 4) / 2 : ℕ) : ℚ)
       else (((b₂ - 2) * (b₂ - 3) / 2 : ℕ) : ℚ)) +
      ((if b₁ < g then ((b₁ - b₂ : ℕ) : ℚ) else ((g - 1 - b₂ : ℕ) : ℚ)) -
        (if b₁ < g then (if 3 * b₂ ≤ g + b₁ then 1 else 0)
         else (if 3 * b₂ ≤ 2 * g - 1 then 1 else 0)) -
        (if b₁ < g ∧ g + 1 + b₂ ≤ 2 * b₁ ∧ 2 * b₁ ≠ 3 * b₂ then 1 else 0)) := by
  rw [Finset.mem_Ico] at hb₂; rw [Finset.mem_Icc] at hb₁
  rw [split_ng2InnerFinset (by omega) hb₁.1 hb₁.2, Nat.cast_add]; congr 1
  · set A := (Finset.Icc (g + 1) (g + b₂)).filter fun a ↦ a ≠ 2 * b₂ ∧ a ≠ b₁ + b₂ ∧ a ≠ 2 * b₁
    set A₀ := ((Finset.Icc (g + 1) (g + b₂)).erase (2 * b₂)).erase (b₁ + b₂)
    have hA₀ : A₀.card = b₂ - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega,
        by omega⟩⟩), Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Nat.card_Icc]; omega
    have hA : A.card = if 2 * b₁ ≤ g + b₂ then b₂ - 3 else b₂ - 2 := by
      split_ifs with h2
      · rw [show A = A₀.erase (2 * b₁) by
          ext a; simp only [A, A₀, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]; omega,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr
            ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, h2⟩⟩⟩), hA₀]; omega
      · rw [show A = A₀ by
          ext a; simp only [A, A₀, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]; omega, hA₀]
    dsimp only; rw [hA]; split_ifs <;> simp [show b₂ - 3 - 1 = b₂ - 4 by omega,
      show b₂ - 2 - 1 = b₂ - 3 by omega]
  · set hi := min (g + b₁ - b₂) (2 * g - 1 - b₂)
    rw [show (Finset.Icc (g + 1) hi).filter
        (fun a₁ ↦ a₁ ≠ 2 * b₂ ∧ a₁ ≠ b₁ + b₂ ∧ a₁ ≠ 2 * b₁ ∧ a₁ + b₂ ≠ 2 * b₂ ∧
          a₁ + b₂ ≠ b₁ + b₂ ∧ a₁ + b₂ ≠ 2 * b₁) =
        (Finset.Icc (g + 1) hi).filter (fun a₁ ↦ a₁ ≠ 2 * b₂ ∧ a₁ ≠ 2 * b₁ - b₂) by
      ext a₁; simp only [Finset.mem_filter, Finset.mem_Icc, hi]; omega,
      cast_card_filter_ne_two, Nat.card_Icc, show ((hi + 1 - (g + 1) : ℕ) : ℚ) =
        if b₁ < g then ((b₁ - b₂ : ℕ) : ℚ) else ((g - 1 - b₂ : ℕ) : ℚ) by
        simp only [hi]; split_ifs <;> congr 1 <;> omega,
      if_congr (show (2 * b₂ ∈ Finset.Icc (g + 1) hi) ↔
        (if b₁ < g then 3 * b₂ ≤ g + b₁ else 3 * b₂ ≤ 2 * g - 1) by
        simp only [Finset.mem_Icc, hi]; split_ifs <;> omega) rfl rfl,
      if_congr (show (2 * b₁ - b₂ ∈ Finset.Icc (g + 1) hi ∧ 2 * b₁ - b₂ ≠ 2 * b₂) ↔
        (b₁ < g ∧ g + 1 + b₂ ≤ 2 * b₁ ∧ 2 * b₁ ≠ 3 * b₂) by
        simp only [Finset.mem_Icc, hi]; omega) rfl rfl]; split_ifs <;> rfl
private lemma sum_case1_over_b₁ {g b₂ : ℕ} (hg : 12 ≤ g) (hb₂ : b₂ ∈ Finset.Ico (g / 2 + 1) g) :
    ((∑ b₁ ∈ Finset.Icc (b₂ + 1) g, (ng2InnerFinset g b₂ b₁).card : ℕ) : ℚ) =
      ((((g + b₂) / 2 - b₂ : ℕ) : ℚ) * (((b₂ : ℚ) - 3) * ((b₂ : ℚ) - 4) / 2) +
       ((g - (g + b₂) / 2 : ℕ) : ℚ) * (((b₂ : ℚ) - 2) * ((b₂ : ℚ) - 3) / 2) +
       ((g : ℚ) - 1 - (b₂ : ℚ)) * ((g : ℚ) - (b₂ : ℚ) + 2) / 2 -
       ((g - (g + 2 + b₂) / 2 : ℕ) : ℚ)) -
      (if 3 * b₂ ≤ 2 * g - 1 then (2 * (g : ℚ) - 3 * (b₂ : ℚ) + 1) else 0) +
      (if b₂ % 2 = 0 ∧ 3 * (b₂ / 2) < g then (1 : ℚ) else 0) := by
  have hb₂_mem := hb₂; rw [Finset.mem_Ico] at hb₂
  rw [Nat.cast_sum, Finset.sum_congr rfl (fun b₁ hb₁ ↦ cast_card_ng2InnerFinset_case1 hb₂_mem hb₁),
    Finset.sum_add_distrib, show Finset.Icc (b₂ + 1) g = Finset.Ico (b₂ + 1) (g + 1) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  have c34 : (((b₂ - 3) * (b₂ - 4) / 2 : ℕ) : ℚ) = ((b₂ : ℚ) - 3) * ((b₂ : ℚ) - 4) / 2 := by
    have h := cast_choose_two (b₂ - 3)
    rw [show b₂ - 3 - 1 = b₂ - 4 by omega, Nat.cast_sub (by omega)] at h; push_cast at h; linarith
  have c23 : (((b₂ - 2) * (b₂ - 3) / 2 : ℕ) : ℚ) = ((b₂ : ℚ) - 2) * ((b₂ : ℚ) - 3) / 2 := by
    have h := cast_choose_two (b₂ - 2)
    rw [show b₂ - 2 - 1 = b₂ - 3 by omega, Nat.cast_sub (by omega)] at h; push_cast at h; linarith
  rw [← Finset.sum_Ico_consecutive _ (by omega : b₂ + 1 ≤ (g + b₂) / 2 + 1)
      (by omega : (g + b₂) / 2 + 1 ≤ g + 1), Finset.sum_congr rfl (s₁ := Finset.Ico (b₂ + 1)
        ((g + b₂) / 2 + 1)) (fun x hx ↦ ite_eq_left (by rw [Finset.mem_Ico] at hx; omega)),
    Finset.sum_congr rfl (s₁ := Finset.Ico ((g + b₂) / 2 + 1) (g + 1))
      (fun x hx ↦ ite_eq_right (by rw [Finset.mem_Ico] at hx; omega)),
    Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul,
    show (g + b₂) / 2 + 1 - (b₂ + 1) = (g + b₂) / 2 - b₂ by omega,
    show g + 1 - ((g + b₂) / 2 + 1) = g - (g + b₂) / 2 by omega, c34, c23,
    Finset.sum_Ico_succ_top (by omega : b₂ + 1 ≤ g)]
  simp only [lt_irrefl g, ↓reduceIte, false_and]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_congr rfl (fun x hx ↦ show
      (if x < g then ((x - b₂ : ℕ) : ℚ) else _) =
      (-(b₂ : ℚ)) + (1 : ℚ) * (x : ℚ) + (0 : ℚ) * (x : ℚ) ^ 2 + (0 : ℚ) * (x : ℚ) ^ 3 by
      rw [Finset.mem_Ico] at hx; rw [ite_eq_left hx.2, Nat.cast_sub (by omega)]; ring),
    sum_Ico_poly3 (by omega : b₂ + 1 ≤ g),
    Finset.sum_congr rfl (fun x hx ↦ show (if x < g then (if 3 * b₂ ≤ g + x then (1 : ℚ) else 0)
        else (if 3 * b₂ ≤ 2 * g - 1 then (1 : ℚ) else 0)) = (if 3 * b₂ - g ≤ x then 1 else 0) by
      rw [Finset.mem_Ico] at hx; rw [ite_eq_left hx.2]; exact if_congr (by omega) rfl rfl),
    sum_Ico_ite_ge, Finset.sum_congr rfl (fun x hx ↦ show
      (if x < g ∧ g + 1 + b₂ ≤ 2 * x ∧ 2 * x ≠ 3 * b₂ then (1 : ℚ) else 0) =
      (if (g + 2 + b₂) / 2 ≤ x then 1 else 0) - (if 2 * x = 3 * b₂ then 1 else 0) by
      rw [Finset.mem_Ico] at hx; by_cases heq : 2 * x = 3 * b₂
      · simp [hx.2, heq, show g + 1 + b₂ ≤ 3 * b₂ by omega, show (g + 2 + b₂) / 2 ≤ x by omega]
      · by_cases hge : g + 1 + b₂ ≤ 2 * x <;>
          simp [hx.2, heq, hge, show ((g + 2 + b₂) / 2 ≤ x) ↔ g + 1 + b₂ ≤ 2 * x by omega]),
    Finset.sum_sub_distrib, sum_Ico_ite_ge,
    show g - max (b₂ + 1) ((g + 2 + b₂) / 2) = g - (g + 2 + b₂) / 2 by omega]
  have hc1 : ((g - max (b₂ + 1) (3 * b₂ - g) : ℕ) : ℚ) =
      if 3 * b₂ ≤ 2 * g - 1 then (2 * (g : ℚ) - 3 * (b₂ : ℚ)) else 0 := by
    split_ifs with h3
    · rw [show g - max (b₂ + 1) (3 * b₂ - g) = 2 * g - 3 * b₂ by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    · rw [show g - max (b₂ + 1) (3 * b₂ - g) = 0 by omega, Nat.cast_zero]
  have hc2 : ∑ x ∈ Finset.Ico (b₂ + 1) g, (if 2 * x = 3 * b₂ then (1 : ℚ) else 0) =
      if b₂ % 2 = 0 ∧ 3 * (b₂ / 2) < g then 1 else 0 := by
    split_ifs with hboth
    · rw [Finset.sum_eq_single (3 * (b₂ / 2)) (fun _ _ _ ↦ ite_eq_right (by omega))
        (fun hnot ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot)]
      exact ite_eq_left (by omega)
    · exact Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_Ico] at hx; exact ite_eq_right (by omega)
  rw [hc1, hc2, Nat.cast_sub (by omega : b₂ ≤ g - 1), Nat.cast_sub (by omega : 1 ≤ g)]
  unfold poly3Prefix; push_cast; split_ifs <;> ring

/-! ### Theorem 3.5 and Corollary 3.6 -/

private lemma sum_Ico_parity_split (L R : ℕ) (f : ℕ → ℚ) :
    ∑ b ∈ Finset.Ico L R, f b = (∑ k ∈ Finset.Ico ((L + 1) / 2) ((R + 1) / 2), f (2 * k)) +
      (∑ k ∈ Finset.Ico (L / 2) (R / 2), f (2 * k + 1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico L R) (fun b ↦ b % 2 = 0) f]; congr 1
  · symm; refine Finset.sum_bij (fun k _ ↦ 2 * k)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun b hb ↦ ⟨b / 2, by simp only [Finset.mem_filter, Finset.mem_Ico] at hb ⊢; omega,
        by simp only [Finset.mem_filter] at hb; omega⟩) (fun _ _ ↦ rfl)
  · symm; refine Finset.sum_bij (fun k _ ↦ 2 * k + 1)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun b hb ↦ ⟨b / 2, by simp only [Finset.mem_filter, Finset.mem_Ico] at hb ⊢; omega,
        by simp only [Finset.mem_filter] at hb; omega⟩) (fun _ _ ↦ rfl)
private def ng2MasterClosedForm (g : ℕ) : ℚ :=
  let gq : ℚ := (g : ℚ); let h₀ : ℚ := ((g / 2 : ℕ) : ℚ); let h₁ : ℚ := (((g + 1) / 2 : ℕ) : ℚ)
  let e₀ : ℚ := 4 * h₀ + 2 * gq + 1 + (gq - 1) * (gq + 2) / 2; let e₁ : ℚ := -2 * h₀ - 7 * gq - 9
  let o₀ : ℚ := 3 * h₁ - 2 + (gq - 2) * (gq + 1) / 2; let o₁ : ℚ := -2 * h₁ - 5 * gq + 3
  (poly3Prefix (((g / 2 + 1 : ℕ) : ℚ)) 0 (-1 / 2) (1 / 2) 0 -
    poly3Prefix ((((g + 3) / 3 : ℕ) : ℚ)) 0 (-1 / 2) (1 / 2) 0) +
  (((poly3Prefix ((((g + 1) / 2 : ℕ) : ℚ)) e₀ e₁ (2 * gq + 14) (-4) -
      poly3Prefix ((((g / 2 + 2) / 2 : ℕ) : ℚ)) e₀ e₁ (2 * gq + 14) (-4)) +
    (poly3Prefix (((g / 2 : ℕ) : ℚ)) o₀ o₁ (2 * gq + 8) (-4) -
      poly3Prefix ((((g / 2 + 1) / 2 : ℕ) : ℚ)) o₀ o₁ (2 * gq + 8) (-4))) -
  (poly3Prefix ((((2 * g - 1) / 3 + 1 : ℕ) : ℚ)) (2 * gq + 1) (-3) 0 0 -
    poly3Prefix (((g / 2 + 1 : ℕ) : ℚ)) (2 * gq + 1) (-3) 0 0) +
  ((((g + 2) / 3 - (g / 2 + 2) / 2 : ℕ) : ℚ)))
private lemma ordinarizationCount_two_eq_masterClosedForm {g : ℕ} (hg12 : 12 ≤ g) :
    (ordinarizationCount g 2 : ℚ) = ng2MasterClosedForm g := by
  rw [ordinarizationCount_two_eq_double_sum, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  unfold ng2MasterClosedForm; dsimp only; congr 1
  · rw [← sum_Ico_poly3 (by omega : (g + 3) / 3 ≤ g / 2 + 1)]
    exact Finset.sum_congr rfl fun b₂ hb₂ ↦ by
      rw [card_ng2InnerFinset_case2 hb₂, cast_choose_two]; ring
  · rw [Finset.sum_congr rfl (fun b₂ hb₂ ↦ sum_case1_over_b₁ hg12 hb₂),
      Finset.sum_add_distrib, Finset.sum_sub_distrib]; congr 1
    · congr 1
      · rw [sum_Ico_parity_split (g / 2 + 1) g]; congr 1
        · rw [← sum_Ico_poly3 (by omega : (g / 2 + 1 + 1) / 2 ≤ (g + 1) / 2)]
          refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
          rw [show (g + 2 * k) / 2 - 2 * k = g / 2 - k by omega,
            show g - (g + 2 * k) / 2 = g - g / 2 - k by omega,
            show g - (g + 2 + 2 * k) / 2 = g - g / 2 - 1 - k by omega]
          repeat rw [Nat.cast_sub (by omega)]
          push_cast; ring
        · rw [← sum_Ico_poly3 (by omega : (g / 2 + 1) / 2 ≤ g / 2)]
          refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
          rw [show (g + (2 * k + 1)) / 2 - (2 * k + 1) = (g + 1) / 2 - 1 - k by omega,
            show g - (g + (2 * k + 1)) / 2 = g - (g + 1) / 2 - k by omega,
            show g - (g + 2 + (2 * k + 1)) / 2 = g - (g + 1) / 2 - 1 - k by omega]
          repeat rw [Nat.cast_sub (by omega)]
          push_cast; ring
      · rw [← Finset.sum_Ico_consecutive _ (by omega : g / 2 + 1 ≤ (2 * g - 1) / 3 + 1)
          (by omega : (2 * g - 1) / 3 + 1 ≤ g),
          Finset.sum_eq_zero (s := Finset.Ico ((2 * g - 1) / 3 + 1) g)
            (fun x hx ↦ ite_eq_right (by rw [Finset.mem_Ico] at hx; omega)),
          add_zero, ← sum_Ico_poly3 (by omega : g / 2 + 1 ≤ (2 * g - 1) / 3 + 1)]
        exact Finset.sum_congr rfl fun x hx ↦ by
          rw [Finset.mem_Ico] at hx; rw [ite_eq_left (by omega)]; ring
    · rw [sum_Ico_parity_split (g / 2 + 1) g,
        Finset.sum_eq_zero (s := Finset.Ico ((g / 2 + 1) / 2) (g / 2)) (fun _ _ ↦ by simp),
        add_zero, ← Finset.sum_Ico_consecutive _
          (by omega : (g / 2 + 1 + 1) / 2 ≤ (g + 2) / 3) (by omega : (g + 2) / 3 ≤ (g + 1) / 2),
        Finset.sum_congr rfl (s₁ := Finset.Ico ((g / 2 + 1 + 1) / 2) ((g + 2) / 3))
          (fun k hk ↦ ite_eq_left (by rw [Finset.mem_Ico] at hk; omega)),
        Finset.sum_eq_zero (s := Finset.Ico ((g + 2) / 3) ((g + 1) / 2))
          (fun k hk ↦ ite_eq_right (by rw [Finset.mem_Ico] at hk; omega)),
        add_zero, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
private def ng2SmallVal : ℕ → ℕ
  | 0 | 1 | 2 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 9 | 7 => 19
  | 8 => 39 | 9 => 70 | 10 => 118 | _ => 196
private lemma ordinarizationCount_two_small {g : ℕ} (hg12 : g < 12) :
    ordinarizationCount g 2 = ng2SmallVal g := by
  rw [ordinarizationCount_two_eq_double_sum]; interval_cases g <;> decide

/-- For every `g : ℕ`, `(ordinarizationCount g 2 : ℚ)` equals `(ng2Poly ⟨g % 12, _⟩).eval (g : ℚ)`.
-/
theorem ordinarizationCount_two_eq_ng2Poly (g : ℕ) :
    (ordinarizationCount g 2 : ℚ) = (ng2Poly ⟨g % 12, by omega⟩).eval (g : ℚ) := by
  rcases lt_or_ge g 12 with hg12 | hg12
  · rw [ordinarizationCount_two_small hg12]; interval_cases g <;>
      (simp only [ng2SmallVal, ng2Poly, ng2ScaledPoly, eval_mul, eval_add, eval_sub, eval_pow,
        eval_C, eval_X]; norm_num)
  · rw [ordinarizationCount_two_eq_masterClosedForm hg12]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 12 ∧ g = 12 * (q + 1) + r :=
      ⟨(g - 12) / 12, (g - 12) % 12, Nat.mod_lt _ (by omega), by omega⟩
    rw [show (⟨(12 * (q + 1) + r) % 12, by omega⟩ : Fin 12) = ⟨r, hr⟩ from
      Fin.ext (by dsimp only; omega)]; unfold ng2MasterClosedForm; dsimp only
    rw [show (12 * (q + 1) + r) / 2 = 6 * (q + 1) + r / 2 by omega,
      show (12 * (q + 1) + r + 1) / 2 = 6 * (q + 1) + (r + 1) / 2 by omega,
      show (12 * (q + 1) + r + 3) / 3 = 4 * (q + 1) + (r + 3) / 3 by omega,
      show (6 * (q + 1) + r / 2 + 2) / 2 = 3 * (q + 1) + (r / 2 + 2) / 2 by omega,
      show (6 * (q + 1) + r / 2 + 1) / 2 = 3 * (q + 1) + (r / 2 + 1) / 2 by omega,
      show (2 * (12 * (q + 1) + r) - 1) / 3 = 8 * q + (2 * r + 23) / 3 by omega,
      show (12 * (q + 1) + r + 2) / 3 = 4 * (q + 1) + (r + 2) / 3 by omega, Nat.cast_sub (by omega)]
    interval_cases r <;> simp only [ng2Poly, ng2ScaledPoly, eval_mul, eval_add, eval_sub, eval_pow,
        eval_C, eval_X] <;> norm_num <;> unfold poly3Prefix <;> ring

/-- The sequence `g ↦ (ordinarizationCount g 2 : ℚ)` is a quasi-polynomial of period `12` and
exact degree `4` on `ℕ`. -/
theorem isQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_two :
    Combinatorics.IsQuasiPolynomialOfPeriodAndDegree ℚ 12 4
      (fun g : ℕ ↦ (ordinarizationCount g 2 : ℚ)) :=
  ⟨by omega, ng2Poly, fun r ↦ (degree_ng2Poly r).le, ⟨0, degree_ng2Poly 0⟩,
    ordinarizationCount_two_eq_ng2Poly⟩

/-- The sequence `g ↦ (ordinarizationCount g 2 : ℚ)` has minimal eventual quasi-period `12`. -/
theorem minEventualQuasiPeriod_ordinarizationCount_two :
    minEventualQuasiPeriod ℚ (fun g : ℕ ↦ (ordinarizationCount g 2 : ℚ)) = 12 := by
  set f : ℕ → ℚ := fun g ↦ (ordinarizationCount g 2 : ℚ); set T₀ := minEventualQuasiPeriod ℚ f
  have hper12 : EventuallyIsQuasiPolynomialOfPeriod ℚ 12 f :=
    isQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_two.toIsQuasiPolynomialOfPeriod
      |>.eventually
  have hdvd : T₀ ∣ 12 := minEventualQuasiPeriod_dvd_of_period hper12
  have hT₀ : 0 < T₀ := minEventualQuasiPeriod_pos ⟨12, hper12⟩
  have hle : T₀ ≤ 12 := Nat.le_of_dvd (by omega) hdvd
  by_contra hne; have h64 : T₀ ∣ 6 ∨ T₀ ∣ 4 := by interval_cases T₀ <;> omega
  obtain ⟨_, N, P, hP⟩ := minEventualQuasiPeriod_spec (R := ℚ) ⟨12, hper12⟩
  have heq := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (N₁ := N) (N₂ := 0)
    (by omega : 0 < 12) (fun r : Fin 12 ↦ P ⟨r.1 % T₀, Nat.mod_lt _ hT₀⟩) ng2Poly
    (fun n hn ↦ by simpa [Nat.mod_mod_of_dvd n hdvd] using hP n hn)
    (fun n _ ↦ ordinarizationCount_two_eq_ng2Poly n)
  have h0 : P ⟨0 % T₀, Nat.mod_lt _ hT₀⟩ = ng2Poly 0 := congrFun heq 0
  have hk (k : ℕ) (hd : T₀ ∣ k) (hk12 : k < 12) :
      (ng2Poly 0).eval 0 = (ng2Poly ⟨k, hk12⟩).eval 0 := by
    have hk' : P ⟨k % T₀, Nat.mod_lt _ hT₀⟩ = ng2Poly ⟨k, hk12⟩ := congrFun heq ⟨k, hk12⟩
    rw [show (⟨k % T₀, Nat.mod_lt _ hT₀⟩ : Fin T₀) = ⟨0 % T₀, Nat.mod_lt _ hT₀⟩ from
      Fin.ext (by simp [Nat.mod_eq_zero_of_dvd hd]), h0] at hk'; exact congrArg (eval 0) hk'
  rcases h64 with h6 | h4 <;> [have h := hk 6 h6 (by omega); have h := hk 4 h4 (by omega)] <;>
    simp only [ng2Poly, ng2ScaledPoly, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
      at h <;> norm_num at h

/-- For every `g : ℕ`, `ordinarizationCount g 2 ≤ ordinarizationCount (g + 1) 2`. -/
theorem ordinarizationCount_two_mono (g : ℕ) :
    ordinarizationCount g 2 ≤ ordinarizationCount (g + 1) 2 := by
  suffices h : (ordinarizationCount g 2 : ℚ) ≤ (ordinarizationCount (g + 1) 2 : ℚ) by
    exact_mod_cast h
  rw [ordinarizationCount_two_eq_ng2Poly, ordinarizationCount_two_eq_ng2Poly]
  rcases lt_or_ge g 12 with hg12 | hg12
  · interval_cases g <;> (simp only [ng2Poly, ng2ScaledPoly, eval_mul, eval_add, eval_sub,
      eval_pow, eval_C, eval_X]; norm_num)
  · obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 12 ∧ g = 12 * (q + 1) + r :=
      ⟨(g - 12) / 12, (g - 12) % 12, Nat.mod_lt _ (by omega), by omega⟩
    rw [show (⟨(12 * (q + 1) + r + 1) % 12, by omega⟩ : Fin 12) = ⟨(r + 1) % 12, by omega⟩ from
        Fin.ext (by dsimp only; omega), show (⟨(12 * (q + 1) + r) % 12, by omega⟩ : Fin 12) =
          ⟨r, hr⟩ from Fin.ext (by dsimp only; omega)]
    suffices hdiff : 0 ≤ (ng2Poly ⟨(r + 1) % 12, by omega⟩).eval ((12 * (q + 1) + r + 1 : ℕ) : ℚ) -
        (ng2Poly ⟨r, hr⟩).eval ((12 * (q + 1) + r : ℕ) : ℚ) by linarith
    interval_cases r <;> ((conv_rhs => simp only [ng2Poly, ng2ScaledPoly, eval_mul, eval_add,
      eval_sub, eval_pow, eval_C, eval_X]; norm_num; ring_nf); positivity)

/-- The sequence `g ↦ ordinarizationCount g 2` is monotone on `ℕ`. -/
theorem monotone_ordinarizationCount_two : Monotone (fun g : ℕ ↦ ordinarizationCount g 2) :=
  monotone_nat_of_le_succ ordinarizationCount_two_mono

end Papers.arxiv_2506_10222
