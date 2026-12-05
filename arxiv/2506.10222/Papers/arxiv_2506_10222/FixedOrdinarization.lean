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

public import PaperLib.Combinatorics.Enumerative.ParametricPresburger
public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.NumberTheory.NumericalSemigroup.Ordinarization
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2506_10222.Factorizations

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval

/-!
# Numerical Semigroups with Fixed Ordinarization Number

This module formalizes rational polyhedra (on canonical `TauCeti.IsRationalPolyhedron` with
`Pi.isIntegralLatticeInt`) and rational polytopes, the eventual quasi-polynomiality of degree
`2 * r` for `g ↦ ordinarizationCount g r` (`r ≥ 1`), and the inhomogeneous polytope enumeration of
`n_{g, 1}` (parity formulas, monotonicity, and minimal quasi-period `2`) from Sections 2 and 3 of
Sogol Cyrusian and Nathan Kaplan, *Ordinarization numbers of numerical semigroups*
(`arXiv:2506.10222v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.10222».IsRationalPolytope`,
  `Papers.«arxiv-2506.10222».isRationalPolyhedron_iff_ge`,
  `Papers.«arxiv-2506.10222».isRationalPolyhedron_sliceLast`,
  `Papers.«arxiv-2506.10222».isRationalPolytope_iccBox`,
  `Papers.«arxiv-2506.10222».isRationalPolytope_rightAngledSimplex`,
  `Papers.«arxiv-2506.10222».IsRationalPolytope.ehrhartSeries_eq_one_add`,
  `Papers.«arxiv-2506.10222».constantCoeff_one_add_mk_ehrCount_ne_ehrhartSeries`.
- `Papers.«arxiv-2506.10222».ordPresburgerFamily`,
  `Papers.«arxiv-2506.10222».isParametricPresburgerFamily_ordPresburgerFamily`,
  `Papers.«arxiv-2506.10222».ncard_ordPresburgerFamily_eq_ordinarizationCount`,
  `Papers.«arxiv-2506.10222».eventuallyIsQuasiPolynomialOfDegree_ordinarizationCount`,
  `Papers.«arxiv-2506.10222».not_eventuallyIsQuasiPolynomialOfDegreeLE_ordinarizationCount`.
- `Papers.«arxiv-2506.10222».ordOnePolyhedron`, `Papers.«arxiv-2506.10222».ordOnePolytope1`,
  `Papers.«arxiv-2506.10222».ordOnePolytope2`, `Papers.«arxiv-2506.10222».ordOneCount1`,
  `Papers.«arxiv-2506.10222».ordOneCount2`,
  `Papers.«arxiv-2506.10222».ordOneCount1_zero_and_ordOneCount2_zero`,
  `Papers.«arxiv-2506.10222».ordOneCount2_eq`, `Papers.«arxiv-2506.10222».ordOneCount2_int_floor`,
  `Papers.«arxiv-2506.10222».ordOneCount1_even_rat`,
  `Papers.«arxiv-2506.10222».ordOneCount1_odd_rat`,
  `Papers.«arxiv-2506.10222».ordinarizationCount_one_eq_sub`,
  `Papers.«arxiv-2506.10222».ordinarizationCount_one_rat`,
  `Papers.«arxiv-2506.10222».ordinarizationCount_one_mono`,
  `Papers.«arxiv-2506.10222».isQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_one`,
  `Papers.«arxiv-2506.10222».minEventualQuasiPeriod_ordinarizationCount_one`.

## Source correspondence

Specification file: `arXiv:2506.10222`
`Cyrusian_Kaplan_Ordinarization_Numbers_of_Numerical_Semigroups_arXiv_v2.tex`.

- `\label{Ord1}` (lines 180–190 and proof lines 423–479):
  `ordinarizationNumber_eq_one_iff_isOrdinarizationChild`, `ordOnePolyhedron`,
  `isRationalPolyhedron_ordOnePolyhedron`, `ordOnePolytope1`, `ordOnePolytope2`,
  `isRationalPolytope_ordOnePolytope1`, `isRationalPolytope_ordOnePolytope2`, `ordOneCount1`,
  `ordOneCount2`, `ordOneCount1_zero_and_ordOneCount2_zero`, `ordOneCount2_eq`,
  `ordOneCount2_int_floor`, `ordOneCount1_even_rat`, `ordOneCount1_odd_rat`,
  `ordinarizationCount_one_eq_sub`, `ordinarizationCount_one_rat`, `ordinarizationCount_one_even`,
  `ordinarizationCount_one_odd`, `ordinarizationCount_one_mono`, `monotone_ordinarizationCount_one`.
- Example 3.3 (lines 321–323): `isQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_one`,
  `eventuallyIsQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_one`,
  `minEventualQuasiPeriod_ordinarizationCount_one`.
- `\label{thm:quasi_ord}` (lines 326–328 and proof lines 385–420): `ordPresburgerFamily`,
  `isParametricPresburgerFamily_ordPresburgerFamily`,
  `ncard_ordPresburgerFamily_eq_ordinarizationCount`,
  `eventuallyIsQuasiPolynomialOfDegree_ordinarizationCount`,
  `eventuallyIsQuasiPolynomial_ordinarizationCount`,
  `not_eventuallyIsQuasiPolynomialOfDegreeLE_ordinarizationCount`.
- Definition 3.9 (lines 366–382): canonical `TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt
  (Fin d))`, `isRationalPolyhedron_iff_ge`, `IsRationalPolytope`, `isRationalPolytope_iccBox`,
  `isRationalPolytope_rightAngledSimplex`, `IsRationalPolytope.ehrhartSeries_eq_one_add`,
  `constantCoeff_one_add_mk_ehrCount_ne_ehrhartSeries`.
-/

public section
namespace Papers.arxiv_2506_10222
open AddSubmonoid Combinatorics Finset Polynomial
open scoped Pointwise

/-! ### Rational polyhedra, rational polytopes, and Ehrhart series -/

/-- Characterization of `TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin d))` via
systems of rational inequalities `b ≤ A x`. -/
theorem isRationalPolyhedron_iff_ge {d : ℕ} {P : Set (Fin d → ℝ)} :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin d)) P ↔
      ∃ (m : ℕ) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
        P = {x : Fin d → ℝ | ∀ j : Fin m, (b j : ℝ) ≤ ∑ i : Fin d, (A j i : ℝ) * x i} := by
  rw [isRationalPolyhedron_iff_exists_rat_matrix]
  constructor
  · rintro ⟨m, A, b, rfl⟩; refine ⟨m, -A, -b, ?_⟩
    ext x; simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.neg_apply, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Matrix.neg_apply, Rat.cast_neg, neg_mul, sum_neg_distrib,
      Set.mem_ofPred_eq]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rintro ⟨m, A, b, rfl⟩; refine ⟨m, -A, -b, ?_⟩
    ext x; simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.neg_apply, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Matrix.neg_apply, Rat.cast_neg, neg_mul, sum_neg_distrib,
      Set.mem_ofPred_eq]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- A rational closed half-space `{x | ∑ i, a_i x_i ≤ b}` is a rational polyhedron. -/
theorem isRationalPolyhedron_rat_halfSpace {d : ℕ} (a : Fin d → ℚ) (b : ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin d))
      {x : Fin d → ℝ | ∑ i : Fin d, (a i : ℝ) * x i ≤ (b : ℝ)} := by
  convert isRationalPolyhedron_rat_halfspacePolyhedron
    (Matrix.of fun (_ : Fin 1) i ↦ a i) (fun _ ↦ b) using 1
  ext x; simp [Matrix.halfspacePolyhedron_def, Matrix.mulVec, dotProduct, Pi.le_def]
/-- A rational hyperplane `{x | ∑ i, a_i x_i = b}` is a rational polyhedron. -/
theorem isRationalPolyhedron_rat_hyperplane {d : ℕ} (a : Fin d → ℚ) (b : ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin d))
      {x : Fin d → ℝ | ∑ i : Fin d, (a i : ℝ) * x i = (b : ℝ)} := by
  convert (isRationalPolyhedron_rat_halfSpace a b).inter
    (isRationalPolyhedron_rat_halfSpace (-a) (-b)) using 1
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Pi.neg_apply, Rat.cast_neg, neg_mul,
    sum_neg_distrib]; exact ⟨fun h ↦ ⟨h.le, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ by linarith⟩
/-- Slicing a rational polyhedron in `ℝ^(d + 1)` at `x_d = c` yields a rational polyhedron. -/
theorem isRationalPolyhedron_sliceLast {d : ℕ} {P : Set (Fin (d + 1) → ℝ)}
    (hP : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin (d + 1))) P) (c : ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin d))
      {x : Fin d → ℝ | Fin.snoc x (c : ℝ) ∈ P} := by
  obtain ⟨m, A, b, rfl⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp hP
  refine isRationalPolyhedron_iff_exists_rat_matrix.mpr
    ⟨m, Matrix.of fun j i ↦ A j i.castSucc, fun j ↦ b j - A j (Fin.last d) * c, ?_⟩
  ext x; simp only [Set.mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec,
    dotProduct, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Rat.cast_sub, Rat.cast_mul]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- A bounded rational polyhedron `P ⊆ ℝ^d` with respect to the integer lattice `ℤ^d`. -/
def IsRationalPolytope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin d)) P ∧ Bornology.IsBounded P
/-- Definitional unfolding of `IsRationalPolytope`. -/
theorem isRationalPolytope_def {d : ℕ} (P : Set (Fin d → ℝ)) :
    IsRationalPolytope P ↔
      TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin d)) P ∧
        Bornology.IsBounded P := by
  rw [IsRationalPolytope]
/-- Every integer dilate `n P ∩ ℤ^d` of a rational polytope `P ⊆ ℝ^d` is finite. -/
theorem IsRationalPolytope.finite_latticeSet {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : IsRationalPolytope P) (n : ℕ) : (LatticePolytope.latticeSet P n).Finite :=
  LatticePolytope.finite_latticeSet_of_isBounded hP.2 n
/-- For a nonempty rational polytope `P`, every dilate `n P ∩ ℤ^d` is finite and
`LatticePolytope.ehrhartSeries P = 1 + X * ∑_{n ≥ 0} i(P, n + 1) X^n`. -/
theorem IsRationalPolytope.ehrhartSeries_eq_one_add {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : IsRationalPolytope P) (hP_ne : P.Nonempty) :
    (∀ n, (LatticePolytope.latticeSet P n).Finite) ∧
      LatticePolytope.ehrhartSeries P =
        1 + PowerSeries.X * PowerSeries.mk (fun n ↦ (LatticePolytope.ehrCount P (n + 1) : ℝ)) := by
  refine ⟨hP.finite_latticeSet, ?_⟩
  ext n; cases n with
  | zero => simp [LatticePolytope.ehrCount_zero hP_ne]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      ← pow_one (PowerSeries.X : PowerSeries ℝ), PowerSeries.coeff_X_pow_mul,
      LatticePolytope.coeff_ehrhartSeries, PowerSeries.coeff_mk]
/-- On the nonempty unit interval polytope `[0, 1] ⊆ ℝ¹`, adding `1` to `∑_{n ≥ 0} i(P, n) z^n`
gives constant coefficient `2 ≠ 1`, differing from `LatticePolytope.ehrhartSeries P`. -/
theorem constantCoeff_one_add_mk_ehrCount_ne_ehrhartSeries :
    ∃ P : Set (Fin 1 → ℝ), IsRationalPolytope P ∧ P.Nonempty ∧
      PowerSeries.constantCoeff
          (1 + PowerSeries.mk (fun n ↦ (LatticePolytope.ehrCount P n : ℝ))) = 2 ∧
      PowerSeries.constantCoeff (LatticePolytope.ehrhartSeries P) = 1 ∧
      (1 + PowerSeries.mk (fun n ↦ (LatticePolytope.ehrCount P n : ℝ))) ≠
        LatticePolytope.ehrhartSeries P := by
  let P : Set (Fin 1 → ℝ) := {x | ∀ i : Fin 1, ((0 : ℚ) : ℝ) ≤ x i ∧ x i ≤ ((1 : ℚ) : ℝ)}
  have hP_ne : P.Nonempty := ⟨0, fun _ ↦ by simp⟩
  have hP : IsRationalPolytope P := by
    refine ⟨?_, (Metric.isBounded_iff_subset_closedBall (0 : Fin 1 → ℝ)).mpr ⟨1, fun x hx ↦ ?_⟩⟩
    · convert isRationalPolyhedron_pi_Icc_rat (fun _ : Fin 1 ↦ (0 : ℚ)) (fun _ ↦ 1) using 1
      ext x; simp [P, Set.mem_Icc, Pi.le_def]
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; rw [Real.norm_eq_abs, abs_le]; obtain ⟨h0, h1⟩ := hx i
      norm_num at h0 h1; exact ⟨by linarith, h1⟩
  have hc1 : PowerSeries.constantCoeff
      (1 + PowerSeries.mk (fun n ↦ (LatticePolytope.ehrCount P n : ℝ))) = 2 := by
    simp [LatticePolytope.ehrCount_zero hP_ne]; norm_num
  have hc2 : PowerSeries.constantCoeff (LatticePolytope.ehrhartSeries P) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, LatticePolytope.coeff_ehrhartSeries,
      LatticePolytope.ehrCount_zero hP_ne, Nat.cast_one]
  exact ⟨P, hP, hP_ne, hc1, hc2, fun hEq ↦ by linarith [congrArg PowerSeries.constantCoeff hEq]⟩
/-- Every rational coordinate box `{x ∈ ℝ^d | ∀ i, l_i ≤ x_i ≤ u_i}` is a rational polytope. -/
theorem isRationalPolytope_iccBox {d : ℕ} (l u : Fin d → ℚ) :
    IsRationalPolytope {x : Fin d → ℝ | ∀ i : Fin d, (l i : ℝ) ≤ x i ∧ x i ≤ (u i : ℝ)} := by
  refine ⟨?_, (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mpr
    ⟨∑ i : Fin d, (|(l i : ℝ)| + |(u i : ℝ)|), fun x hx ↦ ?_⟩⟩
  · convert isRationalPolyhedron_pi_Icc_rat l u using 1
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def]; exact forall_and
  · rw [Metric.mem_closedBall, dist_zero_right x,
      pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]; intro i
    rw [Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [(hx i).1, neg_abs_le (l i : ℝ), abs_nonneg (u i : ℝ)],
      by linarith [(hx i).2, le_abs_self (u i : ℝ), abs_nonneg (l i : ℝ)]⟩).trans
      (Finset.single_le_sum (fun _ _ ↦ by positivity) (mem_univ i))
/-- Every right-angled simplex `rightAngledSimplex g (N : ℝ)` (`g i > 0`, `0 ≤ N : ℚ`) is a
rational polytope. -/
theorem isRationalPolytope_rightAngledSimplex {e : ℕ} {g : Fin e → ℕ} (hg : ∀ i, 0 < g i)
    (N : ℚ) (hN : 0 ≤ N) : IsRationalPolytope (rightAngledSimplex g (N : ℝ)) := by
  have hNr : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨?_, (isRationalPolytope_iccBox 0 (fun _ ↦ N)).2.subset fun x hx i ↦ ?_⟩
  · convert (isRationalPolyhedron_rat_halfspacePolyhedron
      (Matrix.of fun j i : Fin e ↦ if j = i then (-1 : ℚ) else 0) (fun _ ↦ 0)).inter
      (isRationalPolyhedron_rat_halfSpace (fun i ↦ (g i : ℚ)) N) using 1
    ext x; rw [mem_rightAngledSimplex_iff hg hNr]
    simp only [Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Matrix.of_apply, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_neg,
      Rat.cast_one, Rat.cast_zero, Rat.cast_natCast, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_nonpos, Set.mem_ofPred_eq]
  · obtain ⟨hnn, hsum⟩ := (mem_rightAngledSimplex_iff hg hNr).mp hx
    have h1 : (1 : ℝ) ≤ (g i : ℝ) := by exact_mod_cast hg i
    have hle := Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg (g j)) (hnn j))
      (mem_univ i)
    exact ⟨by simpa using hnn i, by nlinarith [hnn i, hle.trans hsum]⟩

/-! ### Theorem 3.4 (`\label{thm:quasi_ord}`): fixed ordinarization number `r` -/

/-- Left coordinate index `i ↦ i` embedding `Fin r` into `Fin (2 * r)`. -/
def ordLeftIdx {r : ℕ} (i : Fin r) : Fin (2 * r) := (Fin.castAdd r i).cast (two_mul r).symm
/-- Right coordinate index `k ↦ r + k` embedding `Fin r` into `Fin (2 * r)`. -/
def ordRightIdx {r : ℕ} (k : Fin r) : Fin (2 * r) := (Fin.natAdd r k).cast (two_mul r).symm
/-- Parametric Presburger family in `ℤ^(2r)` parameterizing `{S ∈ 𝒮_g | r(S) = r}`. -/
def ordPresburgerFamily (r g : ℕ) : Set (Fin (2 * r) → ℤ) :=
  {x | (∀ i, 1 ≤ x (ordLeftIdx i) ∧ x (ordLeftIdx i) ≤ (g : ℤ)) ∧
    StrictMono (fun i ↦ x (ordLeftIdx i)) ∧
    (∀ k, (g : ℤ) + 1 ≤ x (ordRightIdx k) ∧ x (ordRightIdx k) ≤ 2 * (g : ℤ) - 1) ∧
    StrictMono (fun k ↦ x (ordRightIdx k)) ∧
    (∀ i j, (∃ m, x (ordLeftIdx i) + x (ordLeftIdx j) = x (ordLeftIdx m)) ∨
      ((g : ℤ) + 1 ≤ x (ordLeftIdx i) + x (ordLeftIdx j) ∧
        ∀ k, x (ordLeftIdx i) + x (ordLeftIdx j) ≠ x (ordRightIdx k))) ∧
    (∀ i k, x (ordRightIdx k) - x (ordLeftIdx i) ≤ (g : ℤ) ∨
      ∃ m, x (ordRightIdx k) - x (ordLeftIdx i) = x (ordRightIdx m))}
/-- Every tuple in `ordPresburgerFamily r g` lies in `presburgerBox (2 * r) 2 0 g`. -/
theorem ordPresburgerFamily_subset_presburgerBox (r g : ℕ) :
    ordPresburgerFamily r g ⊆ presburgerBox (2 * r) 2 0 g := by
  intro x ⟨hb, _, ha, _, _, _⟩ idx; by_cases hlt : idx.val < r
  · have := hb ⟨idx.val, hlt⟩
    rw [show idx = ordLeftIdx ⟨idx.val, hlt⟩ from Fin.ext rfl]; exact ⟨by omega, by omega⟩
  · have := ha ⟨idx.val - r, by omega⟩
    rw [show idx = ordRightIdx ⟨idx.val - r, by omega⟩ from Fin.ext (by
      simp only [ordRightIdx, Fin.val_cast, Fin.val_natAdd]; omega)]; exact ⟨by omega, by omega⟩
/-- For every `r : ℕ`, `ordPresburgerFamily r` is a parametric Presburger family. -/
theorem isParametricPresburgerFamily_ordPresburgerFamily (r : ℕ) :
    IsParametricPresburgerFamily (ordPresburgerFamily r) := by
  classical
  open IsParametricPresburgerFamily in
  let U : Finset (Fin r) := univ
  let bH : Fin r → ParametricIntAffineHom (2 * r) := fun i ↦ .coord (ordLeftIdx i)
  let aH : Fin r → ParametricIntAffineHom (2 * r) := fun k ↦ .coord (ordRightIdx k)
  refine ((((((biInter U fun i _ ↦ (IsParametricPresburgerFamily.le (.const 1) (bH i)).inter
          (IsParametricPresburgerFamily.le (bH i) .param)).inter
      (biInter U fun i _ ↦ biInter (U.filter (i < ·)) fun j _ ↦
        IsParametricPresburgerFamily.lt (bH i) (bH j))).inter
      (biInter U fun k _ ↦ (IsParametricPresburgerFamily.le (.param + .const 1) (aH k)).inter
        (IsParametricPresburgerFamily.le (aH k) ((2 : ℤ) • .param - .const 1)))).inter
      (biInter U fun k _ ↦ biInter (U.filter (k < ·)) fun l _ ↦
        IsParametricPresburgerFamily.lt (aH k) (aH l))).inter
      (biInter U fun i _ ↦ biInter U fun j _ ↦
        (biUnion U fun m _ ↦ IsParametricPresburgerFamily.eq (bH i + bH j) (bH m)).union
          ((IsParametricPresburgerFamily.le (.param + .const 1) (bH i + bH j)).inter
            (biInter U fun k _ ↦ IsParametricPresburgerFamily.ne (bH i + bH j) (aH k))))).inter
      (biInter U fun i _ ↦ biInter U fun k _ ↦
        (IsParametricPresburgerFamily.le (aH k - bH i) .param).union
          (biUnion U fun m _ ↦ IsParametricPresburgerFamily.eq (aH k - bH i) (aH m)))).congr
    fun g ↦ ?_
  ext x; simp only [ordPresburgerFamily, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
    Set.mem_union, U, mem_univ, mem_filter, true_and, forall_const, exists_prop, Set.mem_ofPred_eq,
    bH, aH, ParametricIntAffineHom.eval_coord, ParametricIntAffineHom.eval_const,
    ParametricIntAffineHom.eval_param, ParametricIntAffineHom.eval_add,
    ParametricIntAffineHom.eval_sub, ParametricIntAffineHom.eval_zsmul, StrictMono]; tauto
private def ordPairs (r g : ℕ) : Set ((Fin r → ℕ) × (Fin r → ℕ)) :=
  {p | (∀ i, 1 ≤ p.1 i ∧ p.1 i ≤ g) ∧ StrictMono p.1 ∧
    (∀ k, g + 1 ≤ p.2 k ∧ p.2 k ≤ 2 * g - 1) ∧ StrictMono p.2 ∧
    (∀ i j, (∃ m, p.1 i + p.1 j = p.1 m) ∨ (g + 1 ≤ p.1 i + p.1 j ∧ ∀ k, p.1 i + p.1 j ≠ p.2 k)) ∧
    (∀ i k, p.2 k - p.1 i ≤ g ∨ ∃ m, p.2 k - p.1 i = p.2 m)}
private def pairVec {r : ℕ} (p : (Fin r → ℕ) × (Fin r → ℕ)) (idx : Fin (2 * r)) : ℤ :=
  if h : idx.val < r then (p.1 ⟨idx.val, h⟩ : ℤ) else (p.2 ⟨idx.val - r, by omega⟩ : ℤ)
@[simp] private lemma pairVec_left {r : ℕ} (p : (Fin r → ℕ) × (Fin r → ℕ)) (i : Fin r) :
    pairVec p (ordLeftIdx i) = (p.1 i : ℤ) := by simp [pairVec, ordLeftIdx]
@[simp] private lemma pairVec_right {r : ℕ} (p : (Fin r → ℕ) × (Fin r → ℕ)) (k : Fin r) :
    pairVec p (ordRightIdx k) = (p.2 k : ℤ) := by
  unfold pairVec; split_ifs with h
  · simp [ordRightIdx] at h
  · exact congrArg (fun j : Fin r ↦ (p.2 j : ℤ)) (Fin.ext (by simp [ordRightIdx]))
private lemma ncard_ordPresburgerFamily_eq_ordPairs (r g : ℕ) :
    (ordPresburgerFamily r g).ncard = (ordPairs r g).ncard := by
  symm; refine Set.ncard_congr (fun p _ ↦ pairVec p) (fun p ⟨hb, hbM, ha, haM, hs, hd⟩ ↦ ?_)
    (fun _ _ _ _ hEq ↦ Prod.ext (funext fun i ↦ by simpa using congr_fun hEq (ordLeftIdx i))
      (funext fun k ↦ by simpa using congr_fun hEq (ordRightIdx k)))
    (fun x ⟨hb, hbM, ha, haM, hs, hd⟩ ↦ ?_)
  · refine ⟨fun i ↦ by simp only [pairVec_left]; have := hb i; omega,
      fun _ _ hij ↦ by simp [hbM hij],
      fun k ↦ by simp only [pairVec_right]; have := ha k; omega, fun _ _ hkl ↦ by simp [haM hkl],
      fun i j ↦ ?_, fun i k ↦ ?_⟩
    · simp only [pairVec_left, pairVec_right]
      exact (hs i j).imp (fun ⟨m, hm⟩ ↦ ⟨m, by exact_mod_cast hm⟩)
        fun ⟨_, hne⟩ ↦ ⟨by omega, fun k hk ↦ hne k (by omega)⟩
    · simp only [pairVec_left, pairVec_right]; have := (hb i).2; have := (ha k).1
      exact (hd i k).imp (fun _ ↦ by omega) fun ⟨m, _⟩ ↦ ⟨m, by omega⟩
  · let b : Fin r → ℕ := fun i ↦ (x (ordLeftIdx i)).toNat
    let a : Fin r → ℕ := fun k ↦ (x (ordRightIdx k)).toNat
    have hbc i : (b i : ℤ) = x (ordLeftIdx i) := Int.toNat_of_nonneg (by have := (hb i).1; omega)
    have hac k : (a k : ℤ) = x (ordRightIdx k) := Int.toNat_of_nonneg (by have := (ha k).1; omega)
    refine ⟨(b, a), ?_, funext fun idx ↦ ?_⟩
    · dsimp only [ordPairs, Set.mem_ofPred_eq]
      refine ⟨fun i ↦ by have := hb i; have := hbc i; omega,
        fun _ _ h ↦ Int.ofNat_lt.mp (by rw [hbc, hbc]; exact hbM h),
        fun k ↦ by have := ha k; have := hac k; omega,
        fun _ _ h ↦ Int.ofNat_lt.mp (by rw [hac, hac]; exact haM h), fun i j ↦ ?_, fun i k ↦ ?_⟩
      · exact (hs i j).imp (fun ⟨m, _⟩ ↦ ⟨m, by have := hbc i; have := hbc j; have := hbc m; omega⟩)
          fun ⟨_, hne⟩ ↦ ⟨by have := hbc i; have := hbc j; omega,
            fun k hk ↦ hne k (by rw [← hbc, ← hbc, ← hac]; exact_mod_cast hk)⟩
      · have := hb i; have := ha k; have := hbc i; have := hac k
        exact (hd i k).imp (fun _ ↦ by omega) fun ⟨m, _⟩ ↦ ⟨m, by have := hac m; omega⟩
    · by_cases hlt : idx.val < r
      · rw [show idx = ordLeftIdx ⟨idx.val, hlt⟩ from Fin.ext rfl, pairVec_left, hbc]
      · rw [show idx = ordRightIdx ⟨idx.val - r, by omega⟩ from Fin.ext (by
          simp only [ordRightIdx, Fin.val_cast, Fin.val_natAdd]; omega), pairVec_right, hac]
private lemma ncard_gaps_above_genus {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) :
    (S.numericalGaps ∩ Set.Ici (g + 1)).ncard = S.ordinarizationNumber := by
  have hle : S.ordinarizationNumber ≤ g := by
    have hc := Set.ncard_le_ncard (Set.inter_subset_right (s := (S : Set ℕ))) (Set.finite_Icc 1 g)
    rw [← hS.2, ← ordinarizationNumber_eq_ncard hS.1, hS.2, ← Finset.coe_Icc,
      Set.ncard_coe_finset, Nat.card_Icc] at hc; omega
  have h1 : (S.numericalGaps ∩ Set.Icc 1 g).ncard = g - S.ordinarizationNumber := by
    rw [show S.numericalGaps ∩ Set.Icc 1 g = Set.Icc 1 g \ ((S : Set ℕ) ∩ Set.Icc 1 g) from by
      ext n; simp [mem_numericalGaps]; tauto,
      Set.ncard_sdiff Set.inter_subset_right ((Set.finite_Icc 1 g).subset Set.inter_subset_right),
      ← hS.2, ← ordinarizationNumber_eq_ncard hS.1, hS.2, ← Finset.coe_Icc,
      Set.ncard_coe_finset, Nat.card_Icc]; omega
  rw [show S.numericalGaps ∩ Set.Ici (g + 1) = S.numericalGaps \ (S.numericalGaps ∩ Set.Icc 1 g)
    from by
      ext n; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_sdiff, Set.mem_Icc]
      refine ⟨fun ⟨hn, _⟩ ↦ ⟨hn, fun ⟨_, _, _⟩ ↦ by omega⟩, fun ⟨hn, hnot⟩ ↦ ⟨hn, ?_⟩⟩
      have : n ≠ 0 := fun h0 ↦ ((mem_numericalGaps _).mp hn) (h0 ▸ S.zero_mem)
      by_contra; exact hnot ⟨hn, by omega, by omega⟩,
    Set.ncard_sdiff Set.inter_subset_left ((Set.finite_Icc 1 g).subset Set.inter_subset_right),
    ← numericalGenus_def, hS.2, h1]; omega
private def mkSemigroup {r g : ℕ} (p : (Fin r → ℕ) × (Fin r → ℕ)) (hp : p ∈ ordPairs r g) :
    AddSubmonoid ℕ where
  carrier := {0} ∪ Set.range p.1 ∪ (Set.Ici (g + 1) \ Set.range p.2)
  zero_mem' := Or.inl (Or.inl rfl)
  add_mem' := by
    have ⟨hb, _, ha, _, hs, hd⟩ := hp
    have hbt : ∀ (i : Fin r) {w : ℕ}, w ∈ Set.Ici (g + 1) \ Set.range p.2 →
        p.1 i + w ∈ Set.Ici (g + 1) \ Set.range p.2 := by
      rintro i w ⟨hw_ge, hw_not⟩; rw [Set.mem_Ici] at hw_ge; have := (hb i).1
      exact ⟨Set.mem_Ici.mpr (by omega), fun ⟨k, hk⟩ ↦
        (hd i k).elim (fun _ ↦ by omega) fun ⟨m, _⟩ ↦ hw_not ⟨m, by omega⟩⟩
    intro u v hu hv; rcases hu with (rfl | ⟨i, rfl⟩) | hu_t
    · simpa using hv
    · rcases hv with (rfl | ⟨j, rfl⟩) | hv_t
      · exact (add_zero (p.1 i)).symm ▸ Or.inl (Or.inr ⟨i, rfl⟩)
      · exact (hs i j).elim (fun ⟨m, hm⟩ ↦ Or.inl (Or.inr ⟨m, hm.symm⟩))
          fun ⟨hge, hne⟩ ↦ Or.inr ⟨hge, fun ⟨k, hk⟩ ↦ hne k hk.symm⟩
      · exact Or.inr (hbt i hv_t)
    · rcases hv with (rfl | ⟨j, rfl⟩) | ⟨hv_ge, _⟩
      · exact (add_zero u).symm ▸ Or.inr hu_t
      · exact add_comm u (p.1 j) ▸ Or.inr (hbt j hu_t)
      · have := Set.mem_Ici.mp hu_t.1; rw [Set.mem_Ici] at hv_ge
        exact Or.inr ⟨Set.mem_Ici.mpr (by omega), fun ⟨k, hk⟩ ↦ by have := (ha k).2; omega⟩
/-- For every `r ≥ 1` and `g : ℕ`, `(ordPresburgerFamily r g).ncard = ordinarizationCount g r`. -/
theorem ncard_ordPresburgerFamily_eq_ordinarizationCount {r : ℕ} (hr : 1 ≤ r) (g : ℕ) :
    (ordPresburgerFamily r g).ncard = ordinarizationCount g r := by
  classical
  rw [ncard_ordPresburgerFamily_eq_ordPairs, ordinarizationCount_def]
  have hsets : ∀ {p : (Fin r → ℕ) × (Fin r → ℕ)} (hp : p ∈ ordPairs r g),
      ((mkSemigroup p hp : Set ℕ) ∩ Set.Icc 1 g = Set.range p.1) ∧
      ((mkSemigroup p hp).numericalGaps = (Set.Icc 1 g \ Set.range p.1) ∪ Set.range p.2) := by
    intro p hp; have ⟨hb, _, ha, _, _, _⟩ := hp; constructor
    · ext n; change (n ∈ {0} ∪ _ ∪ (Set.Ici (g + 1) \ _) ∧ n ∈ Set.Icc 1 g) ↔ _
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici, Set.mem_Icc]
      exact ⟨by rintro ⟨(rfl | hbr) | ⟨_, _⟩, _, _⟩ <;> [omega; exact hbr; omega],
        by rintro ⟨i, rfl⟩; exact ⟨Or.inl (Or.inr ⟨i, rfl⟩), hb i⟩⟩
    · ext n; rw [mem_numericalGaps]; change (n ∉ {0} ∪ _ ∪ (Set.Ici (g + 1) \ _)) ↔ _
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici, Set.mem_Icc]
      refine ⟨fun hn ↦ if hle : n ≤ g then ?_ else Or.inr (by_contra fun hm ↦ hn (Or.inr
        ⟨by omega, hm⟩)), ?_⟩
      · have : n ≠ 0 := fun h0 ↦ hn (Or.inl (Or.inl h0))
        exact Or.inl ⟨⟨by omega, hle⟩, fun hm ↦ hn (Or.inl (Or.inr hm))⟩
      · rintro (⟨⟨_, _⟩, hbn⟩ | ⟨k, rfl⟩)
        · rintro ((rfl | hbm) | ⟨_, _⟩) <;> [omega; exact hbn hbm; omega]
        · have := ha k
          rintro ((_ | ⟨i, _⟩) | ⟨_, han⟩) <;> [omega; (have := hb i; omega); exact han ⟨k, rfl⟩]
  symm
  let B (S : AddSubmonoid ℕ) : Finset ℕ :=
    ((Set.finite_Icc 1 g).subset (Set.inter_subset_right (s := (S : Set ℕ)))).toFinset
  let A (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) : Finset ℕ :=
    (hS.finite_numericalGaps.subset (Set.inter_subset_left (t := Set.Ici (g + 1)))).toFinset
  have hBc : ∀ {S} (hS : S ∈ numericalSemigroupsOfGenus g), S.ordinarizationNumber = r →
      (B S).card = r := fun {S} hS hrS ↦ by
    rw [← Set.ncard_eq_toFinset_card _, ← hS.2, ← ordinarizationNumber_eq_ncard hS.1, hrS]
  have hAc : ∀ {S} (hS : S ∈ numericalSemigroupsOfGenus g), S.ordinarizationNumber = r →
      (A S hS.1).card = r := fun {S} hS hrS ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hS.1.finite_numericalGaps.subset Set.inter_subset_left),
      ncard_gaps_above_genus hS, hrS]
  refine Set.ncard_congr (fun S hS ↦ ((B S).orderEmbOfFin (hBc hS.1 hS.2),
      (A S hS.1.1).orderEmbOfFin (hAc hS.1 hS.2)))
    (fun S ⟨hS, hrS⟩ ↦ ?_) (fun S₁ S₂ ⟨hS₁, hr₁⟩ ⟨hS₂, hr₂⟩ hEq ↦ ?_) (fun p hp ↦ ?_)
  · set bE := (B S).orderEmbOfFin (hBc hS hrS); set aE := (A S hS.1).orderEmbOfFin (hAc hS hrS)
    have hbE : ∀ i, bE i ∈ (S : Set ℕ) ∩ Set.Icc 1 g := fun i ↦
      Set.Finite.mem_toFinset _ |>.mp (orderEmbOfFin_mem _ _ i)
    have haE : ∀ k, aE k ∈ S.numericalGaps ∩ Set.Ici (g + 1) := fun k ↦
      Set.Finite.mem_toFinset _ |>.mp (orderEmbOfFin_mem _ _ k)
    have hbR : Set.range bE = (S : Set ℕ) ∩ Set.Icc 1 g :=
      (range_orderEmbOfFin _ _).trans (Set.Finite.coe_toFinset _)
    have haR : Set.range aE = S.numericalGaps ∩ Set.Ici (g + 1) :=
      (range_orderEmbOfFin _ _).trans (Set.Finite.coe_toFinset _)
    refine ⟨fun i ↦ (hbE i).2, bE.strictMono, fun k ↦ ?_, aE.strictMono, fun i j ↦ ?_, fun i k ↦ ?_⟩
    · dsimp only; have hk := haE k
      have hFle : ((aE k : ℕ) : ℤ) ≤ S.numericalFrobenius := by
        by_contra hgt; exact ((mem_numericalGaps _).mp hk.1)
          (mem_of_numericalFrobenius_lt hS.1 (lt_of_not_ge hgt))
      have := hS.2 ▸ numericalFrobenius_le_two_mul_genus_sub_one hS.1
      exact ⟨Set.mem_Ici.mp hk.2, by omega⟩
    · dsimp only; have hs : bE i + bE j ∈ S := S.add_mem (hbE i).1 (hbE j).1
      have := (Set.mem_Icc.mp (hbE i).2).1; by_cases hle : bE i + bE j ≤ g
      · obtain ⟨m, hm⟩ : bE i + bE j ∈ Set.range bE := hbR.symm ▸ ⟨hs, by omega, hle⟩
        exact Or.inl ⟨m, hm.symm⟩
      · exact Or.inr ⟨by omega, fun k hEq ↦ ((mem_numericalGaps _).mp (haE k).1) (hEq ▸ hs)⟩
    · dsimp only; by_cases hle : aE k - bE i ≤ g
      · exact Or.inl hle
      · have := (Set.mem_Icc.mp (hbE i).2).2; have := Set.mem_Ici.mp (haE k).2
        have hd : aE k - bE i ∉ S := fun hdS ↦ ((mem_numericalGaps _).mp (haE k).1)
          ((show (aE k - bE i) + bE i = aE k by omega) ▸ S.add_mem hdS (hbE i).1)
        obtain ⟨m, hm⟩ : aE k - bE i ∈ Set.range aE :=
          haR.symm ▸ ⟨(mem_numericalGaps _).mpr hd, Set.mem_Ici.mpr (by omega)⟩
        exact Or.inr ⟨m, hm.symm⟩
  · have hB_eq : (S₁ : Set ℕ) ∩ Set.Icc 1 g = (S₂ : Set ℕ) ∩ Set.Icc 1 g := by
      simpa only [range_orderEmbOfFin, B, Set.Finite.coe_toFinset] using
        congrArg Set.range (Prod.mk.inj hEq).1
    have hA_eq : S₁.numericalGaps ∩ Set.Ici (g + 1) = S₂.numericalGaps ∩ Set.Ici (g + 1) := by
      simpa only [range_orderEmbOfFin, A, Set.Finite.coe_toFinset] using
        congrArg Set.range (Prod.mk.inj hEq).2
    ext n; rcases eq_or_ne n 0 with rfl | hn0
    · simp [S₁.zero_mem, S₂.zero_mem]
    · by_cases hle : n ≤ g
      · simpa [Set.mem_Icc, show 1 ≤ n ∧ n ≤ g by omega] using Set.ext_iff.mp hB_eq n
      · simpa [mem_numericalGaps, Set.mem_Ici, show g + 1 ≤ n by omega, not_iff_not] using
          Set.ext_iff.mp hA_eq n
  · have ⟨hb, hbM, ha, haM, _, _⟩ := hp; obtain ⟨hIcc, hgaps⟩ := hsets hp; set T := mkSemigroup p hp
    have hT_num : T.IsNumericalSemigroup :=
      (isNumericalSemigroup_iff_exists_bound _).mpr ⟨2 * g, fun n hn ↦ by
        have := hb ⟨0, hr⟩; change n ∈ {0} ∪ Set.range p.1 ∪ (Set.Ici (g + 1) \ Set.range p.2)
        exact Or.inr ⟨Set.mem_Ici.mpr (by omega), fun ⟨k, hk⟩ ↦ by have := ha k; omega⟩⟩
    have hB_sub : Set.range p.1 ⊆ Set.Icc 1 g := hIcc ▸ Set.inter_subset_right
    have hB_c : (Set.range p.1).ncard = r :=
      (Set.ncard_range_of_injective hbM.injective).trans (Nat.card_fin r)
    have hA_c : (Set.range p.2).ncard = r :=
      (Set.ncard_range_of_injective haM.injective).trans (Nat.card_fin r)
    have hr_le : r ≤ g := by
      have hc := Set.ncard_le_ncard hB_sub (Set.finite_Icc 1 g)
      rw [hB_c, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hc; omega
    have hdisj : Disjoint (Set.Icc 1 g \ Set.range p.1) (Set.range p.2) :=
      Set.disjoint_left.mpr fun _ hn₁ ⟨k, hk⟩ ↦ by
        have := (ha k).1; have := hn₁.1; rw [Set.mem_Icc] at *; omega
    have hT_gen : T.numericalGenus = g := by
      rw [numericalGenus_def, hgaps, Set.ncard_union_eq hdisj
          ((Set.finite_Icc 1 g).subset Set.sdiff_subset) (Set.finite_range _),
        Set.ncard_sdiff hB_sub (Set.finite_range _), hB_c, hA_c,
        ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    have hT_ord : T.ordinarizationNumber = r :=
      (ordinarizationNumber_eq_ncard hT_num).trans (by rw [hT_gen, hIcc, hB_c])
    have hA_inter : T.numericalGaps ∩ Set.Ici (g + 1) = Set.range p.2 := by
      rw [hgaps]; ext n
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ici]
      exact ⟨by rintro ⟨⟨⟨_, _⟩, _⟩ | ham, _⟩ <;> [omega; exact ham],
        fun ⟨k, hk⟩ ↦ ⟨Or.inr ⟨k, hk⟩, by subst hk; exact (ha k).1⟩⟩
    exact ⟨T, ⟨⟨hT_num, hT_gen⟩, hT_ord⟩, Prod.ext
      (Finset.orderEmbOfFin_unique (hBc ⟨hT_num, hT_gen⟩ hT_ord)
        (fun i ↦ (Set.Finite.mem_toFinset _).mpr (hIcc ▸ Set.mem_range_self i)) hbM).symm
      (Finset.orderEmbOfFin_unique (hAc ⟨hT_num, hT_gen⟩ hT_ord)
        (fun k ↦ (Set.Finite.mem_toFinset _).mpr (hA_inter ▸ Set.mem_range_self k)) haM).symm⟩
private lemma pow_le_choose_mul (r g m : ℕ) (h2r : 2 * r ≤ m) (hg6 : g ≤ 6 * m) :
    g ^ r ≤ (12 ^ r * r.factorial) * m.choose r := by
  have hm_pow : ∀ k : ℕ, 2 * k ≤ m → m ^ k ≤ 2 ^ k * m.descFactorial k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro h; rw [pow_succ, pow_succ, Nat.descFactorial_succ]
      exact (Nat.mul_le_mul (ih (by omega)) (by omega : m ≤ 2 * (m - k))).trans (by ring_nf; rfl)
  calc g ^ r ≤ (6 * m) ^ r := Nat.pow_le_pow_left hg6 r
    _ = 6 ^ r * m ^ r := Nat.mul_pow 6 m r
    _ ≤ 6 ^ r * (2 ^ r * m.descFactorial r) := Nat.mul_le_mul_left _ (hm_pow r h2r)
    _ = (12 ^ r * r.factorial) * m.choose r := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, show (12 : ℕ) = 6 * 2 by rfl,
          Nat.mul_pow 6 2 r]; ring
private lemma ordinarizationCount_lower_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ c : ℚ, 0 < c ∧ ∀ g ≥ 12 * r, c * (g : ℚ) ^ (2 * r) ≤ (ordinarizationCount g r : ℚ) := by
  classical
  set K : ℕ := (12 ^ r * r.factorial) ^ 2
  have hK_pos : 0 < K := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.factorial_pos r))
  refine ⟨(K : ℚ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hK_pos), fun g hg ↦ ?_⟩
  have hg12 : 12 ≤ g := by omega
  let Ib := Finset.Icc (2 * g / 3 + 1) g; let Ia := Finset.Icc (g + 1) (4 * g / 3 - 1)
  have hIb : Ib.card = g - 2 * g / 3 := by rw [Nat.card_Icc]; omega
  have hIa : Ia.card = 4 * g / 3 - g - 1 := by rw [Nat.card_Icc]; omega
  let emb : {p // p ∈ Ib.powersetCard r ×ˢ Ia.powersetCard r} → (Fin r → ℕ) × (Fin r → ℕ) :=
    fun p ↦ (p.1.1.orderEmbOfFin (mem_powersetCard.mp (mem_product.mp p.2).1).2,
      p.1.2.orderEmbOfFin (mem_powersetCard.mp (mem_product.mp p.2).2).2)
  have hinj : Function.Injective emb := by
    rintro ⟨⟨s₁, s₂⟩, hp⟩ ⟨⟨t₁, t₂⟩, hq⟩ hEq
    exact Subtype.ext (Prod.ext
      (Finset.coe_inj.mp (by rw [← range_orderEmbOfFin s₁
        (mem_powersetCard.mp (mem_product.mp hp).1).2, ← range_orderEmbOfFin t₁
        (mem_powersetCard.mp (mem_product.mp hq).1).2, (Prod.mk.inj hEq).1]))
      (Finset.coe_inj.mp (by rw [← range_orderEmbOfFin s₂
        (mem_powersetCard.mp (mem_product.mp hp).2).2, ← range_orderEmbOfFin t₂
        (mem_powersetCard.mp (mem_product.mp hq).2).2, (Prod.mk.inj hEq).2])))
  have hsub : Set.range emb ⊆ ordPairs r g := by
    rintro _ ⟨⟨⟨s₁, s₂⟩, hp⟩, rfl⟩; obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    obtain ⟨hsub₁, hs₁⟩ := mem_powersetCard.mp hp₁; obtain ⟨hsub₂, hs₂⟩ := mem_powersetCard.mp hp₂
    dsimp only [emb, ordPairs, Set.mem_ofPred_eq]
    have hb := fun i ↦ Finset.mem_Icc.mp (hsub₁ (orderEmbOfFin_mem s₁ hs₁ i))
    have ha := fun k ↦ Finset.mem_Icc.mp (hsub₂ (orderEmbOfFin_mem s₂ hs₂ k))
    exact ⟨fun i ↦ ⟨by have := hb i; omega, (hb i).2⟩, (s₁.orderEmbOfFin hs₁).strictMono,
      fun k ↦ ⟨(ha k).1, by have := ha k; omega⟩, (s₂.orderEmbOfFin hs₂).strictMono,
      fun i j ↦ Or.inr ⟨by have := hb i; have := hb j; omega,
        fun k ↦ by have := hb i; have := hb j; have := ha k; omega⟩,
      fun i k ↦ Or.inl (by have := hb i; have := ha k; omega)⟩
  have hfin_nat : (ordPairs r g).Finite :=
    ((Set.Finite.pi fun _ : Fin r ↦ Set.finite_Icc 0 (2 * g)).prod
      (Set.Finite.pi fun _ : Fin r ↦ Set.finite_Icc 0 (2 * g))).subset fun p hp ↦
      ⟨fun i _ ↦ ⟨Nat.zero_le _, by have := (hp.1 i).2; omega⟩,
       fun k _ ↦ ⟨Nat.zero_le _, by have := (hp.2.2.1 k).2; omega⟩⟩
  have hcard : Ib.card.choose r * Ia.card.choose r ≤ ordinarizationCount g r := by
    rw [← ncard_ordPresburgerFamily_eq_ordinarizationCount hr g,
      ncard_ordPresburgerFamily_eq_ordPairs]
    have hle := Set.ncard_le_ncard hsub hfin_nat
    rwa [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe,
      card_product, card_powersetCard, card_powersetCard] at hle
  have hprod : g ^ (2 * r) ≤ K * ordinarizationCount g r := calc
    g ^ (2 * r) = g ^ r * g ^ r := by rw [two_mul, pow_add]
    _ ≤ ((12 ^ r * r.factorial) * Ib.card.choose r) * ((12 ^ r * r.factorial) * Ia.card.choose r) :=
        Nat.mul_le_mul (pow_le_choose_mul r g Ib.card (by omega) (by omega))
          (pow_le_choose_mul r g Ia.card (by omega) (by omega))
    _ = K * (Ib.card.choose r * Ia.card.choose r) := by dsimp [K]; ring
    _ ≤ K * ordinarizationCount g r := Nat.mul_le_mul_left K hcard
  exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hK_pos)).mpr (by exact_mod_cast hprod)
/-- For fixed `r ≥ 1`, `g ↦ (ordinarizationCount g r : ℚ)` is eventually a quasi-polynomial of
exact degree `2 * r`. -/
theorem eventuallyIsQuasiPolynomialOfDegree_ordinarizationCount {r : ℕ} (hr : 1 ≤ r) :
    EventuallyIsQuasiPolynomialOfDegree ℚ (2 * r) (fun g ↦ (ordinarizationCount g r : ℚ)) := by
  have hle : EventuallyIsQuasiPolynomialOfDegreeLE ℚ (2 * r)
      (fun g ↦ (ordinarizationCount g r : ℚ)) := by
    refine (eventuallyIsQuasiPolynomialOfDegreeLE_ncard_presburgerBox 2 0
      (isParametricPresburgerFamily_ordPresburgerFamily r)).congr_eventually (M := 0) fun g _ ↦ ?_
    rw [Set.inter_eq_self_of_subset_left (ordPresburgerFamily_subset_presburgerBox r g),
      ncard_ordPresburgerFamily_eq_ordinarizationCount hr g]
  obtain ⟨c, hc, hlow⟩ := ordinarizationCount_lower_bound hr; exact hle.exact_of_lower_bound hc hlow
/-- For fixed `r ≥ 1`, `g ↦ (ordinarizationCount g r : ℚ)` is eventually quasi-polynomial over
`ℚ`. -/
theorem eventuallyIsQuasiPolynomial_ordinarizationCount {r : ℕ} (hr : 1 ≤ r) :
    EventuallyIsQuasiPolynomial ℚ (fun g : ℕ ↦ (ordinarizationCount g r : ℚ)) :=
  (eventuallyIsQuasiPolynomialOfDegree_ordinarizationCount hr).toEventuallyIsQuasiPolynomial
/-- For `r ≥ 1` and `d < 2 * r`, `g ↦ (ordinarizationCount g r : ℚ)` is not eventually
quasi-polynomial of degree at most `d`. -/
theorem not_eventuallyIsQuasiPolynomialOfDegreeLE_ordinarizationCount {r d : ℕ} (hr : 1 ≤ r)
    (hd : d < 2 * r) :
    ¬ EventuallyIsQuasiPolynomialOfDegreeLE ℚ d (fun g ↦ (ordinarizationCount g r : ℚ)) :=
  fun hle ↦ hd.not_ge
    ((eventuallyIsQuasiPolynomialOfDegree_ordinarizationCount hr).le_of_degreeLE hle)

/-! ### Enumeration of `n_{g, 1}` via rational polytopes -/

/-- For `S ∈ 𝒮_g`, `S.ordinarizationNumber = 1` if and only if `S` is a child of `S_g` in `𝒯_g`. -/
theorem ordinarizationNumber_eq_one_iff_isOrdinarizationChild {g : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) :
    S.ordinarizationNumber = 1 ↔ IsOrdinarizationChild (ordinaryNumericalSemigroup g) S := by
  rw [isOrdinarizationChild_def]
  simp only [isNumericalSemigroup_ordinaryNumericalSemigroup g, hS.1, hS.2,
    numericalGenus_ordinaryNumericalSemigroup, true_and]
  refine ⟨fun hr1 ↦ ⟨fun hEq ↦ ?_, ?_⟩, fun ⟨hne, hstep⟩ ↦ ?_⟩
  · rw [hEq, ordinarizationNumber_ordinaryNumericalSemigroup] at hr1; omega
  · have h := ordinarizationStep_iterate_ordinarizationNumber hS.1
    rwa [hr1, Function.iterate_one, hS.2] at h
  · have hle1 := (ordinarizationNumber_le_iff hS.1 (k := 1)).mpr (by simpa [hS.2] using hstep)
    have hne0 : S.ordinarizationNumber ≠ 0 :=
      fun h0 ↦ hne (hS.2 ▸ (ordinarizationNumber_eq_zero_iff hS.1).mp h0)
    omega
/-- The inhomogeneous rational polyhedron `P' ⊆ ℝ³` in coordinates `(a, b, g) = (x 0, x 1, x 2)`
cut out by `x ≥ 0`, `g + 1 ≤ a ≤ 2g - 1`, `b ≤ g`, `a - b ≤ g`, and `g + 1 ≤ 2b`. -/
def ordOnePolyhedron : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 + 1 ≤ x 0 ∧ x 0 ≤ 2 * x 2 - 1 ∧
    x 1 ≤ x 2 ∧ x 0 - x 1 ≤ x 2 ∧ x 2 + 1 ≤ 2 * x 1}
/-- `ordOnePolyhedron` is a rational polyhedron cut out by `8` linear inequalities. -/
theorem isRationalPolyhedron_ordOnePolyhedron :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin 3)) ordOnePolyhedron := by
  rw [isRationalPolyhedron_iff_ge]
  refine ⟨8, ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, -1], ![-1, 0, 2], ![0, -1, 1],
    ![-1, 1, 1], ![0, 2, -1]], ![0, 0, 0, 1, 1, 0, 0, 1], ?_⟩
  ext x; simp only [ordOnePolyhedron, Set.mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff,
    and_true, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_one]; norm_num
  intro _ _ _; constructor <;> rintro ⟨_, _, _, _, _⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
/-- The rational polytope `P₁(g) ⊆ ℝ²` in coordinates `(a, b) = (x 0, x 1)` cut out by `a, b ≥ 0`,
`g + 1 ≤ a ≤ 2g - 1`, `b ≤ g`, `a - b ≤ g`, and `(g + 1) / 2 ≤ b`. -/
def ordOnePolytope1 (g : ℕ) : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ (g : ℝ) + 1 ≤ x 0 ∧ x 0 ≤ 2 * (g : ℝ) - 1 ∧
    x 1 ≤ (g : ℝ) ∧ x 0 - x 1 ≤ (g : ℝ) ∧ ((g : ℝ) + 1) / 2 ≤ x 1}
/-- The `x 2 = g` slice of `ordOnePolyhedron` equals `ordOnePolytope1 g`. -/
theorem mem_ordOnePolytope1_iff_snoc {g : ℕ} {x : Fin 2 → ℝ} :
    x ∈ ordOnePolytope1 g ↔ Fin.snoc x (g : ℝ) ∈ ordOnePolyhedron := by
  simp only [ordOnePolytope1, ordOnePolyhedron, Set.mem_ofPred_eq,
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, show (2 : Fin 3) = Fin.last 2 from rfl,
    Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_nonneg, true_and]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- The rational polytope `P₂(g) ⊆ ℝ²` cut out by `P₁(g)` together with `2 b = a`. -/
def ordOnePolytope2 (g : ℕ) : Set (Fin 2 → ℝ) := ordOnePolytope1 g ∩ {x | 2 * x 1 = x 0}
/-- For every `g : ℕ`, `ordOnePolytope1 g` is a rational polytope in `ℝ²`. -/
theorem isRationalPolytope_ordOnePolytope1 (g : ℕ) : IsRationalPolytope (ordOnePolytope1 g) := by
  refine ⟨?_, (isRationalPolytope_iccBox 0 (fun _ ↦ 2 * (g : ℚ))).2.subset fun x hx i ↦ ?_⟩
  · convert isRationalPolyhedron_sliceLast isRationalPolyhedron_ordOnePolyhedron (g : ℚ) using 1
    ext x; exact mem_ordOnePolytope1_iff_snoc
  · obtain ⟨hx0, hx1, _, h2g, hbg, _, _⟩ := hx; have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    fin_cases i <;> exact ⟨by simpa using (by assumption), by simp; linarith⟩
/-- For every `g : ℕ`, `ordOnePolytope2 g` is a rational polytope in `ℝ²`. -/
theorem isRationalPolytope_ordOnePolytope2 (g : ℕ) : IsRationalPolytope (ordOnePolytope2 g) := by
  have hhyp : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin 2))
      {x : Fin 2 → ℝ | 2 * x 1 = x 0} := by
    convert isRationalPolyhedron_rat_hyperplane ![-1, 2] 0 using 1
    ext x; suffices (2 * x 1 = x 0) ↔ -x 0 + 2 * x 1 = 0 by simpa [Fin.sum_univ_two]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨(isRationalPolytope_ordOnePolytope1 g).1.inter hhyp,
    (isRationalPolytope_ordOnePolytope1 g).2.subset Set.inter_subset_left⟩
/-- Integer lattice points `P₁(g) ∩ ℤ²`. -/
def ordOneSet1 (g : ℕ) : Set (Fin 2 → ℤ) := LatticePolytope.latticeSet (ordOnePolytope1 g) 1
/-- Integer lattice points `P₂(g) ∩ ℤ²`. -/
def ordOneSet2 (g : ℕ) : Set (Fin 2 → ℤ) := LatticePolytope.latticeSet (ordOnePolytope2 g) 1
/-- Lattice-point count `N₁(g) = |P₁(g) ∩ ℤ²|`. -/
noncomputable def ordOneCount1 (g : ℕ) : ℕ := LatticePolytope.ehrCount (ordOnePolytope1 g) 1
/-- Lattice-point count `N₂(g) = |P₂(g) ∩ ℤ²|`. -/
noncomputable def ordOneCount2 (g : ℕ) : ℕ := LatticePolytope.ehrCount (ordOnePolytope2 g) 1
private lemma mem_ordOneSet1_iff {g : ℕ} {z : Fin 2 → ℤ} :
    z ∈ ordOneSet1 g ↔ (g : ℤ) + 1 ≤ z 0 ∧ z 0 ≤ 2 * (g : ℤ) - 1 ∧ z 1 ≤ (g : ℤ) ∧
      z 0 - z 1 ≤ (g : ℤ) ∧ (g : ℤ) + 1 ≤ 2 * z 1 := by
  have hdiv : ((g : ℝ) + 1) / 2 ≤ (z 1 : ℝ) ↔ (g : ℤ) + 1 ≤ 2 * z 1 :=
    (⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ :
      ((g : ℝ) + 1) / 2 ≤ (z 1 : ℝ) ↔ (g : ℝ) + 1 ≤ 2 * (z 1 : ℝ)).trans (by exact_mod_cast Iff.rfl)
  rw [ordOneSet1, LatticePolytope.mem_latticeSet, Nat.cast_one, one_smul, ordOnePolytope1,
    Set.mem_ofPred_eq]; dsimp only
  rw [show (0 ≤ (z 0 : ℝ) ↔ 0 ≤ z 0) by exact_mod_cast Iff.rfl,
    show (0 ≤ (z 1 : ℝ) ↔ 0 ≤ z 1) by exact_mod_cast Iff.rfl,
    show ((g : ℝ) + 1 ≤ (z 0 : ℝ) ↔ (g : ℤ) + 1 ≤ z 0) by exact_mod_cast Iff.rfl,
    show ((z 0 : ℝ) ≤ 2 * (g : ℝ) - 1 ↔ z 0 ≤ 2 * (g : ℤ) - 1) by exact_mod_cast Iff.rfl,
    show ((z 1 : ℝ) ≤ (g : ℝ) ↔ z 1 ≤ (g : ℤ)) by exact_mod_cast Iff.rfl,
    show ((z 0 : ℝ) - (z 1 : ℝ) ≤ (g : ℝ) ↔ z 0 - z 1 ≤ (g : ℤ)) by exact_mod_cast Iff.rfl, hdiv]
  exact ⟨fun ⟨_, _, h2, h3, h4, h5, h6⟩ ↦ ⟨h2, h3, h4, h5, h6⟩,
    fun ⟨h2, h3, h4, h5, h6⟩ ↦ ⟨by omega, by omega, h2, h3, h4, h5, h6⟩⟩
private lemma mem_ordOneSet2_iff {g : ℕ} {z : Fin 2 → ℤ} :
    z ∈ ordOneSet2 g ↔ z ∈ ordOneSet1 g ∧ 2 * z 1 = z 0 := by
  rw [ordOneSet2, LatticePolytope.mem_latticeSet, Nat.cast_one, one_smul, ordOnePolytope2,
    Set.mem_inter_iff, ordOneSet1, LatticePolytope.mem_latticeSet, Nat.cast_one, one_smul]
  exact and_congr_right' (by simp only [Set.mem_ofPred_eq]; exact_mod_cast Iff.rfl)
/-- At `g = 0`, both `P₁(0)` and `P₂(0)` are empty (`N₁(0) = N₂(0) = 0`), whereas the unguarded
expressions `(3 / 8) * (g + 2) * (g - 4 / 3)` and `⌊(g - 1) / 2⌋` both evaluate to `-1`. -/
theorem ordOneCount1_zero_and_ordOneCount2_zero :
    Even (0 : ℕ) ∧ ordOneCount1 0 = 0 ∧ ordOneCount2 0 = 0 ∧
      (ordOneCount1 0 : ℚ) ≠ (3 / 8 : ℚ) * ((0 : ℚ) + 2) * ((0 : ℚ) - 4 / 3) ∧
      (ordOneCount2 0 : ℤ) ≠ ⌊((0 : ℚ) - 1) / 2⌋ := by
  have h1 : ordOneCount1 0 = 0 := by
    rw [ordOneCount1, LatticePolytope.ehrCount_def]; change (ordOneSet1 0).ncard = 0
    rw [show ordOneSet1 0 = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      rw [mem_ordOneSet1_iff] at hz; omega, Set.ncard_empty]
  have h2 : ordOneCount2 0 = 0 := by
    rw [ordOneCount2, LatticePolytope.ehrCount_def]; change (ordOneSet2 0).ncard = 0
    rw [show ordOneSet2 0 = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      rw [mem_ordOneSet2_iff, mem_ordOneSet1_iff] at hz; omega, Set.ncard_empty]
  exact ⟨⟨0, rfl⟩, h1, h2, by rw [h1]; norm_num, by rw [h2]; norm_num⟩
/-- For every `g ≥ 1`, `N₂(g) = (g - 1) / 2`. -/
theorem ordOneCount2_eq {g : ℕ} (hg : 1 ≤ g) : ordOneCount2 g = (g - 1) / 2 := by
  rw [ordOneCount2, LatticePolytope.ehrCount_def]; change (ordOneSet2 g).ncard = (g - 1) / 2
  rw [show ordOneSet2 g = (fun b : ℕ ↦ ![(2 * b : ℤ), (b : ℤ)]) ''
      (Finset.Icc (g / 2 + 1) (g - 1) : Set ℕ) from by
    ext z; simp only [mem_ordOneSet2_iff, mem_ordOneSet1_iff, Set.mem_image, Finset.mem_coe,
      Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, _, _, _, _⟩, _⟩ ↦ ⟨(z 1).toNat, ⟨by omega, by omega⟩,
        funext fun i ↦ by fin_cases i <;> simp <;> omega⟩,
      fun ⟨b, ⟨_, _⟩, h⟩ ↦ h ▸ ⟨⟨by simp; omega, by simp; omega, by simp; omega,
        by simp; omega, by simp; omega⟩, by simp⟩⟩,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ Nat.cast_injective (R := ℤ) (congr_fun h 1)),
    Set.ncard_coe_finset, Nat.card_Icc]; omega
/-- For every `g ≥ 1`, `(ordOneCount2 g : ℤ) = ⌊((g : ℚ) - 1) / 2⌋`. -/
theorem ordOneCount2_int_floor {g : ℕ} (hg : 1 ≤ g) :
    (ordOneCount2 g : ℤ) = ⌊((g : ℚ) - 1) / 2⌋ := by
  rw [ordOneCount2_eq hg]; symm; rw [Int.floor_eq_iff, Int.cast_natCast]
  have hdiv := Nat.div_add_mod (g - 1) 2; have hmod := Nat.mod_lt (g - 1) (by omega : 0 < 2)
  have hsub : ((g - 1 : ℕ) : ℚ) = (g : ℚ) - 1 := by rw [Nat.cast_sub hg, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · have h1 : (((g - 1) / 2 * 2 : ℕ) : ℚ) ≤ ((g - 1 : ℕ) : ℚ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, hsub] at h1; linarith
  · have h2 : ((g - 1 : ℕ) : ℚ) < ((((g - 1) / 2 + 1) * 2 : ℕ) : ℚ) := Nat.cast_lt.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hsub] at h2; linarith
private lemma two_mul_sum_Icc (a b : ℕ) (hab : a ≤ b + 1) :
    2 * (∑ k ∈ Finset.Icc a b, k) = (b + 1 - a) * (a + b) := by
  induction b with
  | zero => rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Finset.Icc_eq_empty (by omega)]; simp
    · rw [show Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), mul_add, ih (by omega)]
      zify [show a ≤ b + 1 by omega, show a ≤ b + 1 + 1 by omega]; ring
private lemma ordOneCount1_eq_sum {g : ℕ} (hg : 2 ≤ g) :
    ordOneCount1 g = (g - 1) + ∑ b ∈ Finset.Icc (g / 2 + 1) (g - 1), b := by
  classical
  rw [ordOneCount1, LatticePolytope.ehrCount_def]; change (ordOneSet1 g).ncard = _
  let fib : ℕ → Finset ℕ := fun b ↦ Finset.Icc (g + 1) (min (2 * g - 1) (b + g))
  let toVec : (Σ _ : ℕ, ℕ) → (Fin 2 → ℤ) := fun p ↦ ![(p.2 : ℤ), (p.1 : ℤ)]
  have hinj : Function.Injective toVec := fun _ _ h ↦
    Sigma.ext (Nat.cast_injective (R := ℤ) (congr_fun h 1))
      (heq_of_eq (Nat.cast_injective (R := ℤ) (congr_fun h 0)))
  have hset : ordOneSet1 g = (((Finset.Icc (g / 2 + 1) g).sigma fib).image toVec : Set _) := by
    ext z; simp only [mem_ordOneSet1_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_Icc, fib, toVec]
    refine ⟨fun ⟨_, _, _, _, _⟩ ↦ ?_, ?_⟩
    · set b := (z 1).toNat; set a := (z 0).toNat
      have hc0 : (a : ℤ) = z 0 := Int.toNat_of_nonneg (by omega)
      have hc1 : (b : ℤ) = z 1 := Int.toNat_of_nonneg (by omega)
      refine ⟨⟨b, a⟩, ⟨⟨by dsimp only; omega, by dsimp only; omega⟩,
        ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, ?_⟩
      ext i; fin_cases i <;> [exact hc0; exact hc1]
    · rintro ⟨⟨b, a⟩, hmem, rfl⟩; dsimp only at hmem; obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hmem
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_sigma,
    show Finset.Icc (g / 2 + 1) g = insert g (Finset.Icc (g / 2 + 1) (g - 1)) from by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp; omega), show (fib g).card = g - 1 from by simp [fib]; omega]
  exact congrArg ((g - 1) + ·) (Finset.sum_congr rfl fun b hb ↦ by
    rw [Finset.mem_Icc] at hb; simp [fib]; omega)
/-- Closed-form `ℚ`-formula `(3 / 8) * (g + 2) * (g - 4 / 3)` for `N₁(g)` when `g ≥ 2` is even. -/
theorem ordOneCount1_even_rat {g : ℕ} (hg : 2 ≤ g) (heven : Even g) :
    (ordOneCount1 g : ℚ) = (3 / 8 : ℚ) * ((g : ℚ) + 2) * ((g : ℚ) - 4 / 3) := by
  obtain ⟨k, rfl⟩ := heven; have hk : 1 ≤ k := by omega
  have h1 : ordOneCount1 (k + k) = (k + k - 1) + ∑ b ∈ Finset.Icc (k + 1) (k + k - 1), b := by
    simpa [show (k + k) / 2 = k by omega] using ordOneCount1_eq_sum hg
  have hmul : 2 * ordOneCount1 (k + k) = 2 * (k + k - 1) + (k - 1) * (3 * k) := by
    rw [h1, mul_add, two_mul_sum_Icc (k + 1) (k + k - 1) (by omega),
      show k + k - 1 + 1 - (k + 1) = k - 1 by omega, show k + 1 + (k + k - 1) = 3 * k by omega]
  have h2Z : (2 * ordOneCount1 (k + k) : ℤ) = 3 * (k : ℤ) ^ 2 + (k : ℤ) - 2 := by
    have := congrArg (Nat.cast (R := ℤ)) hmul
    zify [hk, show 1 ≤ k + k by omega] at this ⊢; linarith
  have hrat : (2 : ℚ) * (ordOneCount1 (k + k) : ℚ) = 3 * (k : ℚ) ^ 2 + (k : ℚ) - 2 := by
    exact_mod_cast h2Z
  push_cast; linarith
/-- Closed-form `ℚ`-formula `(3 / 8) * (g - 1) * (g + 7 / 3)` for `N₁(g)` when `g` is odd. -/
theorem ordOneCount1_odd_rat {g : ℕ} (hodd : Odd g) :
    (ordOneCount1 g : ℚ) = (3 / 8 : ℚ) * ((g : ℚ) - 1) * ((g : ℚ) + 7 / 3) := by
  obtain ⟨k, rfl⟩ := hodd; rcases eq_or_ne k 0 with rfl | hk0
  · rw [ordOneCount1, LatticePolytope.ehrCount_def]; change ((ordOneSet1 1).ncard : ℚ) = _
    rw [show ordOneSet1 1 = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      rw [mem_ordOneSet1_iff] at hz; omega, Set.ncard_empty]; simp
  · have h2N : 2 * ordOneCount1 (2 * k + 1) = 3 * k ^ 2 + 5 * k := by
      rw [ordOneCount1_eq_sum (by omega), show (2 * k + 1) / 2 = k by omega,
        show 2 * k + 1 - 1 = 2 * k by omega, mul_add,
        two_mul_sum_Icc (k + 1) (2 * k) (by omega), show 2 * k + 1 - (k + 1) = k by omega]; ring
    have hrat : (2 : ℚ) * (ordOneCount1 (2 * k + 1) : ℚ) = 3 * (k : ℚ) ^ 2 + 5 * (k : ℚ) := by
      exact_mod_cast h2N
    push_cast; linarith
/-- Inclusion-exclusion decomposition `n_{g, 1} = N₁(g) - N₂(g)` for all `g : ℕ`. -/
theorem ordinarizationCount_one_eq_sub (g : ℕ) :
    ordinarizationCount g 1 = ordOneCount1 g - ordOneCount2 g := by
  rw [← ncard_ordPresburgerFamily_eq_ordinarizationCount le_rfl g,
    ordOneCount1, ordOneCount2, LatticePolytope.ehrCount_def, LatticePolytope.ehrCount_def]
  change (ordPresburgerFamily 1 g).ncard = (ordOneSet1 g).ncard - (ordOneSet2 g).ncard
  rw [← Set.ncard_sdiff (fun _ hz ↦ (mem_ordOneSet2_iff.mp hz).1)
    ((isRationalPolytope_ordOnePolytope2 g).finite_latticeSet 1)]
  refine Set.ncard_congr (fun x _ ↦ ![x 1, x 0]) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i <;> [exact congr_fun h 1; exact congr_fun h 0])
    (fun z hz ↦ ⟨![z 1, z 0], ?_, funext fun i ↦ by fin_cases i <;> rfl⟩)
  · obtain ⟨hb, _, ha, _, hs, hd⟩ := hx; have hb0 : 1 ≤ x 0 ∧ x 0 ≤ (g : ℤ) := hb 0
    have ha0 : (g : ℤ) + 1 ≤ x 1 ∧ x 1 ≤ 2 * (g : ℤ) - 1 := ha 0
    have hs0 : (g : ℤ) + 1 ≤ x 0 + x 0 ∧ x 0 + x 0 ≠ x 1 := (hs 0 0).elim (fun ⟨m, hm⟩ ↦ by
        rw [Subsingleton.elim m 0] at hm; change x 0 + x 0 = x 0 at hm; omega)
      fun ⟨g1, n1⟩ ↦ ⟨g1, n1 0⟩
    have hd0 : x 1 - x 0 ≤ (g : ℤ) := (hd 0 0).elim id fun ⟨m, hm⟩ ↦ by
      rw [Subsingleton.elim m 0] at hm; change x 1 - x 0 = x 1 at hm; omega
    change ![x 1, x 0] ∈ ordOneSet1 g \ ordOneSet2 g
    rw [Set.mem_sdiff, mem_ordOneSet2_iff, mem_ordOneSet1_iff, not_and]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨ha0.1, ha0.2, hb0.2, hd0, by omega⟩, fun _ ↦ by omega⟩
  · rw [Set.mem_sdiff, mem_ordOneSet2_iff, mem_ordOneSet1_iff, not_and] at hz
    obtain ⟨⟨ha1, ha2, hb2, hd, hs⟩, hne⟩ := hz; have := hne ⟨ha1, ha2, hb2, hd, hs⟩
    refine ⟨fun i ↦ ?_, Subsingleton.strictMono _, fun k ↦ ?_, Subsingleton.strictMono _,
      fun i j ↦ ?_, fun i k ↦ ?_⟩
    · rw [Subsingleton.elim i 0]; change 1 ≤ z 1 ∧ z 1 ≤ (g : ℤ); exact ⟨by omega, hb2⟩
    · rw [Subsingleton.elim k 0]; exact ⟨ha1, ha2⟩
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact Or.inr ⟨by change (g : ℤ) + 1 ≤ z 1 + z 1; omega, fun k ↦ by
        rw [Subsingleton.elim k 0]; change z 1 + z 1 ≠ z 0; omega⟩
    · rw [Subsingleton.elim i 0, Subsingleton.elim k 0]; exact Or.inl hd
/-- For every `g : ℕ`, `(ordinarizationCount g 1 : ℚ)` equals `(3/8) g² - (1/4) g` when `g` is
even and `(3/8) g² - 3/8` when `g` is odd. -/
theorem ordinarizationCount_one_rat (g : ℕ) : (ordinarizationCount g 1 : ℚ) =
    if Even g then (3 / 8 : ℚ) * (g : ℚ) ^ 2 - (1 / 4 : ℚ) * (g : ℚ)
    else (3 / 8 : ℚ) * (g : ℚ) ^ 2 - 3 / 8 := by
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [ordinarizationCount_eq_zero_of_gt]
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
    have hle : ordOneCount2 g ≤ ordOneCount1 g :=
      Set.ncard_le_ncard (fun _ hz ↦ (mem_ordOneSet2_iff.mp hz).1)
        ((isRationalPolytope_ordOnePolytope1 g).finite_latticeSet 1)
    have hrat : (ordinarizationCount g 1 : ℚ) = (ordOneCount1 g : ℚ) - (ordOneCount2 g : ℚ) := by
      rw [ordinarizationCount_one_eq_sub, Nat.cast_sub hle]
    rcases Nat.even_or_odd g with heven | hodd
    · rw [ite_eq_left heven, hrat, ordOneCount1_even_rat (by obtain ⟨k, rfl⟩ := heven; omega) heven,
        ordOneCount2_eq hg1]; obtain ⟨k, rfl⟩ := heven; have hk1 : 1 ≤ k := by omega
      rw [show (k + k - 1) / 2 = k - 1 by omega, Nat.cast_sub hk1]; push_cast; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hrat, ordOneCount1_odd_rat hodd,
        ordOneCount2_eq hg1]; obtain ⟨k, rfl⟩ := hodd
      rw [show (2 * k + 1 - 1) / 2 = k by omega]; push_cast; ring
/-- For even `g : ℕ`, `ordinarizationCount g 1 = (3 * g^2 - 2 * g) / 8`. -/
theorem ordinarizationCount_one_even {g : ℕ} (heven : Even g) :
    ordinarizationCount g 1 = (3 * g ^ 2 - 2 * g) / 8 := by
  have hrat := ordinarizationCount_one_rat g; rw [ite_eq_left heven] at hrat
  have h8 : ((8 * ordinarizationCount g 1 : ℕ) : ℚ) = ((3 * g ^ 2 - 2 * g : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by nlinarith)]; push_cast; linarith
  have := Nat.cast_injective h8; omega
/-- For odd `g : ℕ`, `ordinarizationCount g 1 = (3 * g^2 - 3) / 8`. -/
theorem ordinarizationCount_one_odd {g : ℕ} (hodd : Odd g) :
    ordinarizationCount g 1 = (3 * g ^ 2 - 3) / 8 := by
  have hrat := ordinarizationCount_one_rat g
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)] at hrat
  have hg1 : 1 ≤ g := by obtain ⟨k, rfl⟩ := hodd; omega
  have h8 : ((8 * ordinarizationCount g 1 : ℕ) : ℚ) = ((3 * g ^ 2 - 3 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by nlinarith)]; push_cast; linarith
  have := Nat.cast_injective h8; omega
/-- For every `g : ℕ`, `ordinarizationCount g 1 ≤ ordinarizationCount (g + 1) 1`. -/
theorem ordinarizationCount_one_mono (g : ℕ) :
    ordinarizationCount g 1 ≤ ordinarizationCount (g + 1) 1 := by
  refine Nat.cast_le (α := ℚ).mp ?_
  rw [ordinarizationCount_one_rat g, ordinarizationCount_one_rat (g + 1)]
  rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_eq_left ⟨k, rfl⟩, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, by omega⟩)]
    push_cast; linarith [Nat.cast_nonneg (α := ℚ) k]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩), ite_eq_left ⟨k + 1, by omega⟩]
    push_cast; linarith [Nat.cast_nonneg (α := ℚ) k]
/-- `g ↦ ordinarizationCount g 1` is monotone on `ℕ`. -/
theorem monotone_ordinarizationCount_one : Monotone (fun g : ℕ ↦ ordinarizationCount g 1) :=
  monotone_nat_of_le_succ ordinarizationCount_one_mono
private noncomputable def ordOnePoly : Fin 2 → ℚ[X] :=
  ![C (3 / 8 : ℚ) * X ^ 2 - C (1 / 4 : ℚ) * X, C (3 / 8 : ℚ) * X ^ 2 - C (3 / 8 : ℚ)]
private lemma eval_ordOnePoly (g : ℕ) : (ordinarizationCount g 1 : ℚ) =
    (ordOnePoly ⟨g % 2, Nat.mod_lt g (by norm_num)⟩).eval (g : ℚ) := by
  rw [ordinarizationCount_one_rat g]; rcases Nat.mod_two_eq_zero_or_one g with h0 | h1
  · rw [ite_eq_left (Nat.even_iff.mpr h0),
      show (⟨g % 2, Nat.mod_lt g (by norm_num)⟩ : Fin 2) = 0 from Fin.ext h0]; simp [ordOnePoly]
  · rw [ite_eq_right (by rw [Nat.even_iff]; omega),
      show (⟨g % 2, Nat.mod_lt g (by norm_num)⟩ : Fin 2) = 1 from Fin.ext h1]; simp [ordOnePoly]
/-- The sequence `g ↦ (ordinarizationCount g 1 : ℚ)` is a quasi-polynomial of period `2` and exact
degree `2` on all of `ℕ`. -/
theorem isQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_one :
    IsQuasiPolynomialOfPeriodAndDegree ℚ 2 2 (fun g : ℕ ↦ (ordinarizationCount g 1 : ℚ)) := by
  have hdeg_le : ∀ r : Fin 2, (ordOnePoly r).degree ≤ (2 : WithBot ℕ) := fun r ↦ by
    refine (Polynomial.degree_le_iff_coeff_zero _ _).mpr fun m hm ↦ ?_
    have hm2 : 2 < m := WithBot.coe_lt_coe.mp hm; fin_cases r
    · simp [ordOnePoly, coeff_X_pow, coeff_X, show m ≠ 2 by omega, show 1 ≠ m by omega]
    · simp [ordOnePoly, coeff_X_pow, coeff_C, show m ≠ 2 by omega, show m ≠ 0 by omega]
  refine ⟨by norm_num, ordOnePoly, hdeg_le, ⟨0, le_antisymm (hdeg_le 0)
    (Polynomial.le_degree_of_ne_zero (by simp [ordOnePoly, coeff_X_pow]))⟩, eval_ordOnePoly⟩
/-- Eventual period-`2` degree-`2` corollary for `g ↦ (ordinarizationCount g 1 : ℚ)`. -/
theorem eventuallyIsQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_one :
    EventuallyIsQuasiPolynomialOfPeriodAndDegree ℚ 2 2 (fun g ↦ (ordinarizationCount g 1 : ℚ)) :=
  isQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_one.eventually
/-- The sequence `g ↦ (ordinarizationCount g 1 : ℚ)` has minimal eventual quasi-period `2`. -/
theorem minEventualQuasiPeriod_ordinarizationCount_one :
    minEventualQuasiPeriod ℚ (fun g : ℕ ↦ (ordinarizationCount g 1 : ℚ)) = 2 := by
  set f : ℕ → ℚ := fun g ↦ (ordinarizationCount g 1 : ℚ)
  have hqp := isQuasiPolynomialOfPeriodAndDegree_ordinarizationCount_one.toIsQuasiPolynomialOfPeriod
  have hper2 : EventuallyIsQuasiPolynomialOfPeriod ℚ 2 f := hqp.eventually
  have hle : minEventualQuasiPeriod ℚ f ≤ 2 :=
    Nat.le_of_dvd (by norm_num) (minEventualQuasiPeriod_dvd_of_period hper2)
  have hpos : 0 < minEventualQuasiPeriod ℚ f := minEventualQuasiPeriod_pos ⟨2, hper2⟩
  by_contra hne; have hspec := minEventualQuasiPeriod_spec (R := ℚ) ⟨2, hper2⟩
  rw [show minEventualQuasiPeriod ℚ f = 1 by omega] at hspec
  obtain ⟨_, N, Q, hQ⟩ := (eventuallyIsQuasiPolynomialOfPeriod_def ℚ).mp hspec
  have heq := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (T := 2) (by norm_num)
    (fun _ : Fin 2 ↦ Q ⟨0, zero_lt_one⟩) ordOnePoly
    (fun n hn ↦ by simpa [Nat.mod_one] using hQ n hn) (fun g (_ : 0 ≤ g) ↦ eval_ordOnePoly g)
  have hval := congrArg (Polynomial.eval (0 : ℚ)) ((congr_fun heq 0).symm.trans (congr_fun heq 1))
  norm_num [ordOnePoly] at hval

end Papers.arxiv_2506_10222
