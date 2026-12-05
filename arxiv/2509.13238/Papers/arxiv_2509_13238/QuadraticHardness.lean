module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2509_13238.ROABP
public import Papers.arxiv_2509_13238.WallHardness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Hardness of Order-Finding for Quadratic Forms (Section 5)

This module formalizes Section 5 (`quadratic.tex:1-31`) and the corresponding introduction
theorem (`intro.tex:86-88`) of `arXiv:2509.13238`, proving unconditionally under standard Lean
axioms that **`DenseROWidth-2`** is `NP`-hard over every field `F`.

Given a simple graph `G` on `Fin n`, the quadratic form
`f_G(x) = ∑_{i < j, G.Adj i j} x_i x_j + ∑_i x_i^2` satisfies Claim 5.2
(`nisanRank (quadraticGraphPoly F G) S = G.cutRankOver F S + 2` for every proper nonempty cut
`1 ≤ |S| ≤ n - 1`), hence `roWidth (quadraticGraphPoly F G) = linearRankWidth F G + 2` for
`2 ≤ n`. Combining this with the unconditional NP-hardness of `LinearRankWidth F`
(`LinearRankWidth_npHard` in `WallHardness.lean`) yields NP-hardness of `DenseROWidth2` over
every encodable field `(F : Type) [Field F]` (`DenseROWidth2_npHard`) as well as over arbitrary
(possibly uncountable) fields `(F : Type*) [Field F]` via integer-coefficient dense forms
(`DenseROWidth2Int_npHard`).

## Main definitions

* `Papers.arxiv_2509_13238.quadraticGraphPoly`: the quadratic form `f_G` associated to a simple
  graph `G` on `Fin n` (`quadratic.tex:11`).
* `Papers.arxiv_2509_13238.DensePoly2`, `DensePoly2.toMvPoly`, `DensePoly2.toMvPolyOver`:
  dense representation of degree-`≤ 2` polynomials (`intro.tex:8, 29`).
* `Papers.arxiv_2509_13238.DenseROWidth2Instance`, `encDenseROWidth2`, `DenseROWidth2`,
  `DenseROWidth2Int`: the `DenseROWidth-2` decision problem.

## Main results

* `Papers.arxiv_2509_13238.nisanRank_quadraticGraphPoly`: Claim 5.2 (`quadratic.tex:15-29`),
  `nisanRank (quadraticGraphPoly F G) S = G.cutRankOver F S + 2`.
* `Papers.arxiv_2509_13238.roWidth_quadraticGraphPoly`:
  `roWidth (quadraticGraphPoly F G) = linearRankWidth F G + 2` for `2 ≤ n`.
* `Papers.arxiv_2509_13238.DenseROWidth2_npHard`,
  `Papers.arxiv_2509_13238.DenseROWidth2Int_npHard`: Theorem 5.1
  (`\label{thm:quadratic_hardness}`, `quadratic.tex:5-8`, `intro.tex:86-88`).
-/

public section

namespace Papers.arxiv_2509_13238

open MvPolynomial Finset Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Quadratic Form of a Graph and Claim 5.2 -/

section QuadraticForm

variable (F : Type*) [Field F] {n : ℕ}

/-- The quadratic form `f_G = ∑_{\{i,j\} ∈ E} x_i x_j + ∑_{i=1}^n x_i^2` attached to a simple
graph `G` on `Fin n` (`quadratic.tex:11`). -/
noncomputable def quadraticGraphPoly (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    MvPolynomial (Fin n) F :=
  (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then (X i : MvPolynomial (Fin n) F) * X j
    else 0) +
  ∑ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ 2

theorem quadraticGraphPoly_isHomogeneous (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (quadraticGraphPoly F G).IsHomogeneous 2 := by
  unfold quadraticGraphPoly
  refine IsHomogeneous.add ?_ ?_
  · refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
    split_ifs
    · simpa using (isHomogeneous_X F i).mul (isHomogeneous_X F j)
    · exact isHomogeneous_zero (Fin n) F 2
  · refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa [sq] using (isHomogeneous_X F i).mul (isHomogeneous_X F i)

private theorem coeff_X_mul_X {i j : Fin n} (m : Fin n →₀ ℕ) :
    ((X i : MvPolynomial (Fin n) F) * X j).coeff m =
      if Finsupp.single i 1 + Finsupp.single j 1 = m then 1 else 0 := by
  have h : (X i : MvPolynomial (Fin n) F) * X j =
      monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : F) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [h, MvPolynomial.coeff_monomial]

private theorem coeff_X_sq {i : Fin n} (m : Fin n →₀ ℕ) :
    ((X i : MvPolynomial (Fin n) F) ^ 2).coeff m =
      if Finsupp.single i 2 = m then 1 else 0 := by
  have h : (X i : MvPolynomial (Fin n) F) ^ 2 = monomial (Finsupp.single i 2) (1 : F) := by
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
  rw [h, MvPolynomial.coeff_monomial]

private theorem single_two_ne_single_add_single {i a b : Fin n} (hab : a < b) :
    Finsupp.single a 1 + Finsupp.single b 1 ≠ Finsupp.single i 2 := by
  intro h
  have ha := congrFun (congrArg DFunLike.coe h) a
  have hb := congrFun (congrArg DFunLike.coe h) b
  simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, ne_of_lt hab,
    ne_of_gt hab, ite_false] at ha hb
  by_cases hia : i = a
  · subst hia; simp at ha
  · simp [hia] at ha

private theorem single_add_single_eq_iff {a b c d : Fin n} (hab : a < b) (hcd : c < d) :
    Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single c 1 + Finsupp.single d 1 ↔
      a = c ∧ b = d := by
  constructor
  · intro h
    have ha := congrFun (congrArg DFunLike.coe h) a
    have hb := congrFun (congrArg DFunLike.coe h) b
    simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, ne_of_lt hab,
      ne_of_gt hab, ite_false] at ha hb
    have hac : a = c ∨ a = d := by
      by_contra hnot; push Not at hnot; simp [hnot.1.symm, hnot.2.symm] at ha
    have hbc : b = c ∨ b = d := by
      by_contra hnot; push Not at hnot; simp [hnot.1.symm, hnot.2.symm] at hb
    rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl
    · exact absurd rfl (ne_of_lt hab)
    · exact ⟨rfl, rfl⟩
    · exact absurd (lt_trans hab hcd) (lt_irrefl _)
    · exact absurd rfl (ne_of_lt hab)
  · rintro ⟨rfl, rfl⟩; rfl

theorem coeff_quadraticGraphPoly_sq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    (quadraticGraphPoly F G).coeff (Finsupp.single i 2) = 1 := by
  unfold quadraticGraphPoly
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_sum]
  have h1 : (∑ a : Fin n, (∑ b : Fin n,
      if a < b ∧ G.Adj a b then (X a : MvPolynomial (Fin n) F) * X b else 0).coeff
        (Finsupp.single i 2)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h
    · rw [coeff_X_mul_X, ite_eq_right (single_two_ne_single_add_single h.1)]
    · simp
  have h2 : (∑ a : Fin n, ((X a : MvPolynomial (Fin n) F) ^ 2).coeff (Finsupp.single i 2)) = 1 := by
    rw [Finset.sum_eq_single i]
    · rw [coeff_X_sq, ite_eq_left rfl]
    · intro a _ hai
      rw [coeff_X_sq, ite_eq_right fun h => hai (by
        have := congrFun (congrArg DFunLike.coe h) a
        simp [hai.symm] at this)]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [h1, h2, zero_add]

theorem quadraticGraphPoly_ne_zero (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    quadraticGraphPoly F G ≠ 0 := by
  intro h0
  have := coeff_quadraticGraphPoly_sq F G ⟨0, hn⟩
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact zero_ne_one this

/-- Degree of a monomial `m : Fin n →₀ ℕ` as the sum of its exponents. -/
private def monDeg (m : Fin n →₀ ℕ) : ℕ := m.sum fun _ e => e

private theorem monDeg_zero : monDeg (0 : Fin n →₀ ℕ) = 0 := by
  simp [monDeg]

private theorem monDeg_single (i : Fin n) (k : ℕ) : monDeg (Finsupp.single i k) = k := by
  simp [monDeg]

private theorem monDeg_add (u v : Fin n →₀ ℕ) : monDeg (u + v) = monDeg u + monDeg v := by
  simp [monDeg, Finsupp.sum_add_index']

private theorem monDeg_eq_weight (m : Fin n →₀ ℕ) : monDeg m = Finsupp.weight 1 m := by
  simp [monDeg, Finsupp.weight_apply, Finsupp.sum]

/-- **Claim 5.2** (`quadratic.tex:15-29`): for every proper nonempty subset `S ⊆ Fin n`
(`1 ≤ S.card` and `S.card ≤ n - 1`), the Nisan rank of `f_G` across `(S, Sᶜ)` equals
`G.cutRankOver F S + 2`. -/
theorem nisanRank_quadraticGraphPoly (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hScne : Sᶜ.Nonempty) :
    nisanRank (quadraticGraphPoly F G) S = G.cutRankOver F (S : Set (Fin n)) + 2 := by
  classical
  -- Decompose `f_G = g_SS + g_cross + g_ScSc` corresponding to `(2,0)`, `(1,1)`, `(0,2)` blocks
  let gSS : MvPolynomial (Fin n) F :=
    (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ G.Adj i j then (X i : MvPolynomial (Fin n) F) * X j else 0) +
    ∑ i ∈ S, (X i : MvPolynomial (Fin n) F) ^ 2
  let gCross : MvPolynomial (Fin n) F :=
    ∑ i ∈ S, ∑ j ∈ Sᶜ, if G.Adj i j then (X i : MvPolynomial (Fin n) F) * X j else 0
  let gScSc : MvPolynomial (Fin n) F :=
    (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, if i < j ∧ G.Adj i j then (X i : MvPolynomial (Fin n) F) * X j else 0) +
    ∑ i ∈ Sᶜ, (X i : MvPolynomial (Fin n) F) ^ 2
  have hdecomp : quadraticGraphPoly F G = gSS + gCross + gScSc := by
    unfold quadraticGraphPoly
    have hsq : (∑ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ 2) =
        (∑ i ∈ S, (X i : MvPolynomial (Fin n) F) ^ 2) +
        (∑ i ∈ Sᶜ, (X i : MvPolynomial (Fin n) F) ^ 2) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hedges : (∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ G.Adj i j then (X i : MvPolynomial (Fin n) F) * X j else 0) =
        (∑ i ∈ S, ∑ j ∈ S, if i < j ∧ G.Adj i j then (X i : MvPolynomial (Fin n) F) * X j else 0) +
        gCross +
        (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, if i < j ∧
          G.Adj i j then (X i : MvPolynomial (Fin n) F) * X j else 0) := by
      have hsplit (f : Fin n → Fin n → MvPolynomial (Fin n) F) :
          (∑ i : Fin n, ∑ j : Fin n, f i j) =
            (∑ i ∈ S, ∑ j ∈ S, f i j) +
            ((∑ i ∈ S, ∑ j ∈ Sᶜ, f i j) + (∑ i ∈ Sᶜ, ∑ j ∈ S, f i j)) +
            (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, f i j) := by
        have h1 : ∀ i, (∑ j : Fin n, f i j) = (∑ j ∈ S, f i j) + (∑ j ∈ Sᶜ, f i j) := fun i => by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        simp_rw [h1]
        rw [Finset.sum_add_distrib]
        have h2 : (∑ i : Fin n, ∑ j ∈ S, f i j) =
            (∑ i ∈ S, ∑ j ∈ S, f i j) + (∑ i ∈ Sᶜ, ∑ j ∈ S, f i j) := by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        have h3 : (∑ i : Fin n, ∑ j ∈ Sᶜ, f i j) =
            (∑ i ∈ S, ∑ j ∈ Sᶜ, f i j) + (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, f i j) := by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        rw [h2, h3]
        abel
      rw [hsplit]
      congr 1; congr 1
      -- Show `(∑ i ∈ S, ∑ j ∈ Sᶜ, if i < j ∧ G.Adj i j ...) + (∑ i ∈ Sᶜ, ∑ j ∈ S, ...) = gCross`
      rw [Finset.sum_comm (s := Sᶜ) (t := S)]
      dsimp only [gCross]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := fun h => Finset.mem_compl.mp hj (h ▸ hi)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hngt : ¬ j < i := not_lt_of_gt hlt
        by_cases hadj : G.Adj i j <;> simp [hlt, hngt, hadj]
      · have hnlt : ¬ i < j := not_lt_of_gt hgt
        by_cases hadj : G.Adj i j
        · simp [hnlt, hgt, hadj, hadj.symm, mul_comm]
        · have hnadj : ¬ G.Adj j i := fun h => hadj h.symm
          simp [hnlt, hgt, hadj, hnadj]
    rw [hsq, hedges]
    dsimp only [gSS, gScSc]
    abel
  -- Support membership lemmas for `gSS`, `gCross`, `gScSc`
  have hgSS_supp : gSS ∈ supported F (S : Set (Fin n)) := by
    refine Subalgebra.add_mem _
      (Subalgebra.sum_mem _ fun i hi => Subalgebra.sum_mem _ fun j hj => ?_)
      (Subalgebra.sum_mem _ fun i hi =>
        Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hi) 2)
    split_ifs
    · exact Subalgebra.mul_mem _ (MvPolynomial.X_mem_supported.mpr hi)
        (MvPolynomial.X_mem_supported.mpr hj)
    · exact Subalgebra.zero_mem _
  have hgScSc_supp : gScSc ∈ supported F ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by
    refine Subalgebra.add_mem _
      (Subalgebra.sum_mem _ fun i hi => Subalgebra.sum_mem _ fun j hj => ?_)
      (Subalgebra.sum_mem _ fun i hi =>
        Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hi) 2)
    split_ifs
    · exact Subalgebra.mul_mem _ (MvPolynomial.X_mem_supported.mpr hi)
        (MvPolynomial.X_mem_supported.mpr hj)
    · exact Subalgebra.zero_mem _
  have hgSS_deg : ∀ m ∈ gSS.support, monDeg (splitLeft S m) = 2 ∧ splitRight S m = 0 := by
    intro m hm
    have hR : splitRight S m = 0 := by
      ext k
      by_cases hk : k ∈ S
      · exact splitRight_eq_zero_of_mem S m hk
      · rw [Finsupp.zero_apply]
        by_contra hne
        have hmk : m k ≠ 0 := by
          have hsum := congrArg (fun f => f k) (splitLeft_add_splitRight S m)
          rw [Finsupp.add_apply, splitLeft_eq_zero_of_notMem S m hk, zero_add] at hsum
          rwa [← hsum]
        have hmem : k ∈ gSS.vars :=
          (mem_vars_iff_mem_support k).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmk⟩
        exact hk (Finset.mem_coe.mp (mem_supported.mp hgSS_supp (Finset.mem_coe.mpr hmem)))
    have hL : splitLeft S m = m := by
      have := splitLeft_add_splitRight S m; rw [hR, add_zero] at this; exact this
    refine ⟨?_, hR⟩
    rw [hL, monDeg_eq_weight]
    have hhom : gSS.IsHomogeneous 2 := by
      refine IsHomogeneous.add
        (IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
          split_ifs
          · simpa using (isHomogeneous_X F i).mul (isHomogeneous_X F j)
          · exact isHomogeneous_zero (Fin n) F 2)
        (IsHomogeneous.sum _ _ _ fun i _ => by
          simpa [sq] using (isHomogeneous_X F i).mul (isHomogeneous_X F i))
    exact hhom (MvPolynomial.mem_support_iff.mp hm)
  have hgScSc_deg : ∀ m ∈ gScSc.support, splitLeft S m = 0 ∧ monDeg (splitRight S m) = 2 := by
    intro m hm
    have hL : splitLeft S m = 0 := by
      ext k
      by_cases hk : k ∈ S
      · rw [Finsupp.zero_apply]
        by_contra hne
        have hmk : m k ≠ 0 := by
          have hsum := congrArg (fun f => f k) (splitLeft_add_splitRight S m)
          rw [Finsupp.add_apply, splitRight_eq_zero_of_mem S m hk, add_zero] at hsum
          rwa [← hsum]
        have hmem : k ∈ gScSc.vars :=
          (mem_vars_iff_mem_support k).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmk⟩
        exact Finset.mem_compl.mp
          (Finset.mem_coe.mp (mem_supported.mp hgScSc_supp (Finset.mem_coe.mpr hmem))) hk
      · exact splitLeft_eq_zero_of_notMem S m hk
    have hR : splitRight S m = m := by
      have := splitLeft_add_splitRight S m; rw [hL, zero_add] at this; exact this
    refine ⟨hL, ?_⟩
    rw [hR, monDeg_eq_weight]
    have hhom : gScSc.IsHomogeneous 2 := by
      refine IsHomogeneous.add
        (IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
          split_ifs
          · simpa using (isHomogeneous_X F i).mul (isHomogeneous_X F j)
          · exact isHomogeneous_zero (Fin n) F 2)
        (IsHomogeneous.sum _ _ _ fun i _ => by
          simpa [sq] using (isHomogeneous_X F i).mul (isHomogeneous_X F i))
    exact hhom (MvPolynomial.mem_support_iff.mp hm)
  have hgCross_supp : ∀ m ∈ gCross.support,
      ∃ i ∈ S, ∃ j ∈ Sᶜ, G.Adj i j ∧ m = Finsupp.single i 1 + Finsupp.single j 1 := by
    intro m hm
    have hne : gCross.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    dsimp only [gCross] at hne
    rw [coeff_sum] at hne
    obtain ⟨i, hi, hne_i⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [coeff_sum] at hne_i
    obtain ⟨j, hj, hne_j⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_i
    split_ifs at hne_j with hadj
    · rw [coeff_X_mul_X] at hne_j
      split_ifs at hne_j with heq
      · exact ⟨i, hi, j, hj, hadj, heq.symm⟩
      · exact (hne_j rfl).elim
    · simp at hne_j
  have hgCross_deg : ∀ m ∈ gCross.support, monDeg (splitLeft S m) = 1 ∧
    monDeg (splitRight S m) = 1 := by
    intro m hm
    obtain ⟨i, hi, j, hj, _, rfl⟩ := hgCross_supp m hm
    have hu : ∀ k, k ∉ S → Finsupp.single i 1 k = 0 := fun k hk =>
      Finsupp.single_eq_of_ne (fun h => hk (h ▸ hi))
    have hv : ∀ k, k ∈ S → Finsupp.single j 1 k = 0 := fun k hk =>
      Finsupp.single_eq_of_ne (fun h => Finset.mem_compl.mp hj (h ▸ hk))
    rw [splitLeft_add_of_support hu hv, splitRight_add_of_support hu hv, monDeg_single,
      monDeg_single]
    exact ⟨rfl, rfl⟩
  -- Apply `nisanRank_sum_eq_of_disjoint_blocks` on `Fin 3`
  let g3 : Fin 3 → MvPolynomial (Fin n) F := ![gSS, gCross, gScSc]
  let rowSet : Fin 3 → Set (Fin n →₀ ℕ) :=
    ![{u | monDeg u = 2}, {u | monDeg u = 1}, {u | monDeg u = 0}]
  let colSet : Fin 3 → Set (Fin n →₀ ℕ) :=
    ![{v | monDeg v = 0}, {v | monDeg v = 1}, {v | monDeg v = 2}]
  have hsum3 : quadraticGraphPoly F G = ∑ a : Fin 3, g3 a := by
    rw [Fin.sum_univ_three]; exact hdecomp
  have hblocks : nisanRank (quadraticGraphPoly F G) S =
      nisanRank gSS S + nisanRank gCross S + nisanRank gScSc S := by
    rw [hsum3]
    have heq :=
      nisanRank_sum_eq_of_disjoint_blocks (Finset.univ : Finset (Fin 3)) g3 S rowSet colSet
      (fun a _ m hm => by
        fin_cases a
        · exact (hgSS_deg m hm).1
        · exact (hgCross_deg m hm).1
        · rw [(hgScSc_deg m hm).1]; exact monDeg_zero)
      (fun a _ m hm => by
        fin_cases a
        · rw [(hgSS_deg m hm).2]; exact monDeg_zero
        · exact (hgCross_deg m hm).2
        · exact (hgScSc_deg m hm).2)
      (fun a _ b _ hab => Set.disjoint_left.mpr fun u hu1 hu2 => by
        fin_cases a <;> fin_cases b <;> simp_all [rowSet, Set.mem_ofPred_eq])
      (fun a _ b _ hab => Set.disjoint_left.mpr fun v hv1 hv2 => by
        fin_cases a <;> fin_cases b <;> simp_all [colSet, Set.mem_ofPred_eq])
    rw [heq, Fin.sum_univ_three]; rfl
  -- Rank of `gSS` is `1`
  have hrSS : nisanRank gSS S = 1 := by
    refine le_antisymm ?_ (one_le_nisanRank_of_ne_zero ?_ S)
    · have := nisanRank_mul_disjoint_le_one (S := S) (g := gSS) (h := 1) hgSS_supp
        (Subalgebra.one_mem _)
      simpa using this
    · obtain ⟨i0, hi0⟩ := hSne
      intro h0
      have hc : gSS.coeff (Finsupp.single i0 2) = 1 := by
        dsimp only [gSS]
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_sum]
        have ha : (∑ a ∈ S, (∑ b ∈ S, if a < b ∧ G.Adj a b then
            (X a : MvPolynomial (Fin n) F) * X b else 0).coeff (Finsupp.single i0 2)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [coeff_sum]; refine Finset.sum_eq_zero fun b _ => ?_
          split_ifs with h
          · rw [coeff_X_mul_X, ite_eq_right (single_two_ne_single_add_single h.1)]
          · simp
        have hb : (∑ a ∈ S, ((X a : MvPolynomial (Fin n) F) ^ 2).coeff (Finsupp.single i0 2)) =
          1 := by
          rw [Finset.sum_eq_single i0]
          · rw [coeff_X_sq, ite_eq_left rfl]
          · intro a _ hai
            rw [coeff_X_sq, ite_eq_right fun h => hai (by
              have := congrFun (congrArg DFunLike.coe h) a; simp [hai.symm] at this)]
          · intro h; exact absurd hi0 h
        rw [ha, hb, zero_add]
      rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact zero_ne_one hc
  -- Rank of `gScSc` is `1`
  have hrScSc : nisanRank gScSc S = 1 := by
    refine le_antisymm ?_ (one_le_nisanRank_of_ne_zero ?_ S)
    · have := nisanRank_mul_disjoint_le_one (S := S) (g := 1) (h := gScSc)
        (Subalgebra.one_mem _) hgScSc_supp
      simpa using this
    · obtain ⟨j0, hj0⟩ := hScne
      intro h0
      have hc : gScSc.coeff (Finsupp.single j0 2) = 1 := by
        dsimp only [gScSc]
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_sum]
        have ha : (∑ a ∈ Sᶜ, (∑ b ∈ Sᶜ, if a < b ∧ G.Adj a b then
            (X a : MvPolynomial (Fin n) F) * X b else 0).coeff (Finsupp.single j0 2)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [coeff_sum]; refine Finset.sum_eq_zero fun b _ => ?_
          split_ifs with h
          · rw [coeff_X_mul_X, ite_eq_right (single_two_ne_single_add_single h.1)]
          · simp
        have hb : (∑ a ∈ Sᶜ, ((X a : MvPolynomial (Fin n) F) ^ 2).coeff (Finsupp.single j0 2)) =
          1 := by
          rw [Finset.sum_eq_single j0]
          · rw [coeff_X_sq, ite_eq_left rfl]
          · intro a _ haj
            rw [coeff_X_sq, ite_eq_right fun h => haj (by
              have := congrFun (congrArg DFunLike.coe h) a; simp [haj.symm] at this)]
          · intro h; exact absurd hj0 h
        rw [ha, hb, zero_add]
      rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact zero_ne_one hc
  -- Rank of `gCross` is `G.cutRankOver F (S : Set (Fin n))`
  have hrCross : nisanRank gCross S = G.cutRankOver F (S : Set (Fin n)) := by
    rw [nisanRank_eq_finrank, SimpleGraph.cutRankOver_eq_matrix_rank,
      Matrix.rank_eq_finrank_span_row]
    let ψ : ((Fin n →₀ ℕ) → F) →ₗ[F] (((S : Set (Fin n))ᶜ : Set (Fin n)) → F) :=
      LinearMap.funLeft F F fun j => Finsupp.single j.1 1
    let ψ_res := ψ.domRestrict (nisanRowSpace gCross S)
    have hcoeff_cross : ∀ (i : (S : Set (Fin n))) (j : ((S : Set (Fin n))ᶜ : Set (Fin n))),
        gCross.coeff (Finsupp.single i.1 1 + Finsupp.single j.1 1) =
          if G.Adj i.1 j.1 then 1 else 0 := by
      intro i j
      have hiS : i.1 ∈ S := i.2
      have hjSc : j.1 ∈ Sᶜ := Finset.mem_compl.mpr j.2
      dsimp only [gCross]
      rw [coeff_sum, Finset.sum_eq_single i.1]
      · rw [coeff_sum, Finset.sum_eq_single j.1]
        · split_ifs with hadj
          · rw [coeff_X_mul_X, ite_eq_left rfl]
          · simp
        · intro b hb hbj
          split_ifs with hadj
          · rw [coeff_X_mul_X, ite_eq_right fun h => hbj (by
              have := congrFun (congrArg DFunLike.coe h) b
              have hbi : b ≠ i.1 := fun heq => Finset.mem_compl.mp hb (heq ▸ hiS)
              simp [hbi, hbj] at this)]
          · simp
        · intro h; exact absurd hjSc h
      · intro a ha hai
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        split_ifs with hadj
        · rw [coeff_X_mul_X, ite_eq_right fun h => hai (by
            have := congrFun (congrArg DFunLike.coe h) a
            have haj : a ≠ j.1 := fun heq => Finset.mem_compl.mp hjSc (heq ▸ ha)
            have hab : a ≠ b := fun heq => Finset.mem_compl.mp hb (heq ▸ ha)
            simp [hai, haj, hab] at this)]
        · simp
      · intro h; exact absurd hiS h
    have hrow_eq : ∀ i : (S : Set (Fin n)),
        ψ (nisanRow gCross S (Finsupp.single i.1 1)) = (G.cutMatrix F (S : Set (Fin n))).row i := by
      intro i
      funext j
      simp only [ψ, LinearMap.funLeft_apply, nisanRow_apply, Matrix.row_apply,
        SimpleGraph.cutMatrix_apply]
      have hu : ∀ k, k ∉ S → Finsupp.single i.1 1 k = 0 := fun k hk =>
        Finsupp.single_eq_of_ne fun h => hk (h ▸ i.2)
      have hv : ∀ k, k ∈ S → Finsupp.single j.1 1 k = 0 := fun k hk =>
        Finsupp.single_eq_of_ne fun h => j.2 (h ▸ hk)
      rw [ite_eq_left ⟨hu, hv⟩, hcoeff_cross i j]
    have hrange : LinearMap.range ψ_res =
        Submodule.span F (Set.range (G.cutMatrix F (S : Set (Fin n))).row) := by
      apply le_antisymm
      · rintro _ ⟨⟨φ, hφ⟩, rfl⟩
        change ψ φ ∈ Submodule.span F (Set.range (G.cutMatrix F (S : Set (Fin n))).row)
        rw [nisanRowSpace_eq_span] at hφ
        induction hφ using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨u, rfl⟩ := h
          by_cases hu : ∃ i : (S : Set (Fin n)), u = Finsupp.single i.1 1
          · obtain ⟨i, rfl⟩ := hu
            rw [hrow_eq i]
            exact Submodule.subset_span ⟨i, rfl⟩
          · have hzero : nisanRow gCross S u = 0 := by
              funext v
              rw [Pi.zero_apply, nisanRow_apply]
              split_ifs with hsupp
              · by_contra hne
                obtain ⟨i, hiS, j, hjSc, _, hmeq⟩ :=
                  hgCross_supp (u + v) (MvPolynomial.mem_support_iff.mpr hne)
                have hu1 : ∀ k, k ∉ S → Finsupp.single i 1 k = 0 := fun k hk =>
                  Finsupp.single_eq_of_ne fun h => hk (h ▸ hiS)
                have hv1 : ∀ k, k ∈ S → Finsupp.single j 1 k = 0 := fun k hk =>
                  Finsupp.single_eq_of_ne fun h => Finset.mem_compl.mp hjSc (h ▸ hk)
                have hLu : u = Finsupp.single i 1 := by
                  have h1 := splitLeft_add_of_support hsupp.1 hsupp.2
                  rw [hmeq, splitLeft_add_of_support hu1 hv1] at h1
                  exact h1.symm
                exact hu ⟨⟨i, hiS⟩, hLu⟩
              · rfl
            rw [hzero, map_zero]
            exact Submodule.zero_mem _
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
        | smul _ _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨nisanRow gCross S (Finsupp.single i.1 1), by
          rw [nisanRowSpace_eq_span]
          exact Submodule.subset_span ⟨Finsupp.single i.1 1, rfl⟩⟩, hrow_eq i⟩
    have hinj : Function.Injective ψ_res := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨φ, hφ⟩ hker
      apply Subtype.ext
      funext v
      by_cases hv : ∃ j : ((S : Set (Fin n))ᶜ : Set (Fin n)), v = Finsupp.single j.1 1
      · obtain ⟨j, rfl⟩ := hv
        exact congrFun (LinearMap.mem_ker.mp hker) j
      · -- Every `φ ∈ nisanRowSpace gCross S` vanishes on `v` not of form `single j 1` (`j ∈ Sᶜ`)
        change φ v = 0
        clear hker
        rw [nisanRowSpace_eq_span] at hφ
        induction hφ using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨u, rfl⟩ := h
          rw [nisanRow_apply]
          split_ifs with hsupp
          · by_contra hne
            obtain ⟨i, hiS, j, hjSc, _, hmeq⟩ :=
              hgCross_supp (u + v) (MvPolynomial.mem_support_iff.mpr hne)
            have hu1 : ∀ k, k ∉ S → Finsupp.single i 1 k = 0 := fun k hk =>
              Finsupp.single_eq_of_ne fun h => hk (h ▸ hiS)
            have hv1 : ∀ k, k ∈ S → Finsupp.single j 1 k = 0 := fun k hk =>
              Finsupp.single_eq_of_ne fun h => Finset.mem_compl.mp hjSc (h ▸ hk)
            have hRv : v = Finsupp.single j 1 := by
              have h1 := splitRight_add_of_support hsupp.1 hsupp.2
              rw [hmeq, splitRight_add_of_support hu1 hv1] at h1
              exact h1.symm
            exact hv ⟨⟨j, Finset.mem_compl.mp hjSc⟩, hRv⟩
          · rfl
        | zero => rfl
        | add _ _ _ _ h1 h2 => simp [h1, h2]
        | smul _ _ _ h1 => simp [h1]
    rw [← hrange]
    exact (LinearEquiv.ofInjective ψ_res hinj).finrank_eq
  rw [hblocks, hrSS, hrCross, hrScSc]
  omega

/-- Exact width identity (`quadratic.tex:30`): for `2 ≤ n`, the ROABP width of
`quadraticGraphPoly F G` equals `linearRankWidth F G + 2`. -/
theorem roWidth_quadraticGraphPoly (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    roWidth (quadraticGraphPoly F G) = linearRankWidth F G + 2 := by
  have hf : quadraticGraphPoly F G ≠ 0 := quadraticGraphPoly_ne_zero F (by omega) G
  have hord : ∀ σ : Equiv.Perm (Fin n),
      roWidthInOrder σ (quadraticGraphPoly F G) =
        linearRankWidthOfOrder F G ((finCongr (Fintype.card_fin n)).trans σ) + 2 := by
    intro σ
    let π : Fin (Fintype.card (Fin n)) ≃ Fin n := (finCongr (Fintype.card_fin n)).trans σ
    have hpref : ∀ k : ℕ, layoutPrefix π k = prefixSet σ k := fun k => by
      ext v
      simp only [mem_layoutPrefix, mem_prefixSet, π, Equiv.symm_trans_apply, finCongr_symm,
        finCongr_apply, Fin.val_cast]
    rw [roWidthInOrder_eq_sup_proper hn hf σ]
    apply le_antisymm
    · refine Finset.sup_le fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
      have hcard : (prefixSet σ k).card = k := card_prefixSet σ k (by omega)
      have hne : (prefixSet σ k).Nonempty := Finset.card_pos.mp (by omega)
      have hcne : (prefixSet σ k)ᶜ.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_compl, Fintype.card_fin, hcard]; omega)
      rw [nisanRank_quadraticGraphPoly F G (prefixSet σ k) hne hcne, ← hpref k]
      exact Nat.add_le_add_right (cutRankOver_layoutPrefix_le F G π (by simp; omega)) 2
    · have hlrw_le : linearRankWidthOfOrder F G π ≤
          (Finset.Icc 1 (n - 1)).sup (fun k => nisanRank (quadraticGraphPoly F G) (prefixSet σ k)) -
            2 := by
        rw [linearRankWidthOfOrder_le_iff]
        intro k hk
        rw [Fintype.card_fin] at hk
        by_cases hk0 : k = 0
        · subst hk0; simp [SimpleGraph.cutRankOver_empty]
        · by_cases hkn : k = n
          · have hpref' : layoutPrefix π k = Finset.univ := by
              rw [hkn]; simpa [Fintype.card_fin] using layoutPrefix_card π
            rw [hpref']; simp [SimpleGraph.cutRankOver_univ]
          · have hmem : k ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hcard : (prefixSet σ k).card = k := card_prefixSet σ k (by omega)
            have hne : (prefixSet σ k).Nonempty := Finset.card_pos.mp (by omega)
            have hcne : (prefixSet σ k)ᶜ.Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_compl, Fintype.card_fin, hcard]; omega)
            have hle := Finset.le_sup (f :=
              fun j => nisanRank (quadraticGraphPoly F G) (prefixSet σ j))
              hmem
            rw [nisanRank_quadraticGraphPoly F G (prefixSet σ k) hne hcne, ← hpref k] at hle
            omega
      have hge2 : 2 ≤ (Finset.Icc 1 (n - 1)).sup
          (fun k => nisanRank (quadraticGraphPoly F G) (prefixSet σ k)) := by
        have hmem : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hcard : (prefixSet σ 1).card = 1 := card_prefixSet σ 1 (by omega)
        have hne : (prefixSet σ 1).Nonempty := Finset.card_pos.mp (by omega)
        have hcne : (prefixSet σ 1)ᶜ.Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_compl, Fintype.card_fin, hcard]; omega)
        have hle := Finset.le_sup (f := fun j => nisanRank (quadraticGraphPoly F G) (prefixSet σ j))
          hmem
        rw [nisanRank_quadraticGraphPoly F G (prefixSet σ 1) hne hcne] at hle
        omega
      dsimp only [π] at hlrw_le
      omega
  apply le_antisymm
  · obtain ⟨π, hπ⟩ := (linearRankWidth_le_iff F G).mp le_rfl
    let σ : Equiv.Perm (Fin n) := (finCongr (Fintype.card_fin n).symm).trans π
    have hπ_eq : (finCongr (Fintype.card_fin n)).trans σ = π := by
      ext i; simp [σ]
    calc roWidth (quadraticGraphPoly F G)
        ≤ roWidthInOrder σ (quadraticGraphPoly F G) :=
          roWidth_le_roWidthInOrder (by omega) hf σ
      _ = linearRankWidthOfOrder F G π + 2 := by rw [hord σ, hπ_eq]
      _ ≤ linearRankWidth F G + 2 := Nat.add_le_add_right hπ 2
  · obtain ⟨σ, hσ⟩ := exists_roWidthInOrder_eq_roWidth (by omega) hf
    have hlrw : linearRankWidth F G ≤
        linearRankWidthOfOrder F G ((finCongr (Fintype.card_fin n)).trans σ) :=
      (linearRankWidth_le_iff F G).mpr ⟨_, le_rfl⟩
    rw [← hσ, hord σ]
    exact Nat.add_le_add_right hlrw 2

end QuadraticForm

/-! ### Dense Degree-2 Representation and `DenseROWidth-2` NP-Hardness (Theorem 5.1) -/

/-- Dense representation of an `n`-variate degree-`≤ 2` polynomial over `R` (`intro.tex:8, 29`):
constant term, `n` linear coefficients (for `x_i`), and `n` upper-triangular rows of quadratic
coefficients where row `i` entry `d` gives the coefficient of `x_i x_{i + d}` (total size
`1 + n + n (n + 1) / 2 = (n + 2).choose 2`). -/
structure DensePoly2 (R : Type*) where
  /-- Number of variables `n`. -/
  numVars : ℕ
  /-- Constant coefficient (degree `0`). -/
  constCoeff : R
  /-- Linear coefficients (`i ↦ coeff of x_i`). -/
  linCoeffs : List R
  /-- Upper-triangular quadratic coefficients (`(i, d) ↦ coeff of x_i x_{i + d}`). -/
  quadCoeffs : List (List R)
  deriving DecidableEq, Repr

/-- Interpret a dense degree-`≤ 2` polynomial over `R` as a multivariate polynomial over `F`
along a map `cast : R → F`. -/
noncomputable def DensePoly2.toMvPolyWith {R F : Type*} [CommSemiring F] [Zero R]
    (cast : R → F) (p : DensePoly2 R) : MvPolynomial (Fin p.numVars) F :=
  C (cast p.constCoeff) +
  (∑ i : Fin p.numVars, C (cast (p.linCoeffs.getD i.val 0)) * X i) +
  ∑ i : Fin p.numVars, ∑ j : Fin p.numVars,
    if i.val ≤ j.val then
      C (cast ((p.quadCoeffs.getD i.val []).getD (j.val - i.val) 0)) * (X i * X j)
    else 0

/-- Interpret a dense degree-`≤ 2` polynomial directly over its coefficient field `F`. -/
noncomputable def DensePoly2.toMvPoly {F : Type*} [CommSemiring F] (p : DensePoly2 F) :
    MvPolynomial (Fin p.numVars) F :=
  p.toMvPolyWith id

/-- Every `DensePoly2` evaluates to a polynomial of total degree at most `2`. -/
theorem DensePoly2.totalDegree_toMvPolyWith_le_two {R F : Type*} [CommSemiring F] [Zero R]
    (cast : R → F) (p : DensePoly2 R) :
    (p.toMvPolyWith cast).totalDegree ≤ 2 := by
  have hX_deg : ∀ i : Fin p.numVars, (X i : MvPolynomial (Fin p.numVars) F).totalDegree ≤ 1 := by
    intro i; rw [MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ (1 : F)).trans (by simp)
  unfold DensePoly2.toMvPolyWith
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    calc (C (cast (p.linCoeffs.getD i.val 0)) * (X i : MvPolynomial (Fin p.numVars) F)).totalDegree
        ≤ (C (cast (p.linCoeffs.getD i.val 0)) : MvPolynomial (Fin p.numVars) F).totalDegree +
            (X i : MvPolynomial (Fin p.numVars) F).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := Nat.add_le_add (by simp) (hX_deg i)
      _ ≤ 2 := by omega
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    split_ifs
    · calc (C (cast ((p.quadCoeffs.getD i.val []).getD (j.val - i.val) 0)) *
              ((X i : MvPolynomial (Fin p.numVars) F) * X j)).totalDegree
          ≤ (C _ : MvPolynomial (Fin p.numVars) F).totalDegree +
              ((X i : MvPolynomial (Fin p.numVars) F) * X j).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + ((X i : MvPolynomial (Fin p.numVars) F).totalDegree +
              (X j : MvPolynomial (Fin p.numVars) F).totalDegree) :=
            Nat.add_le_add (by simp) (MvPolynomial.totalDegree_mul _ _)
        _ ≤ 0 + (1 + 1) := Nat.add_le_add_left (Nat.add_le_add (hX_deg i) (hX_deg j)) 0
        _ = 2 := by omega
    · simp

/-- An instance of **`DenseROWidth-2`** (`intro.tex:29, 86-88`, `quadratic.tex:5-8`): a degree-`≤ 2`
polynomial in dense representation together with a binary ROABP width threshold `bound`. -/
structure DenseROWidth2Instance (R : Type*) where
  /-- The input degree-`≤ 2` polynomial in dense representation. -/
  poly : DensePoly2 R
  /-- The binary ROABP width upper bound `w`. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `DensePoly2 R` parameterized by an encoding `encR : R ↪ List Bool`. -/
def encDensePoly2 {R : Type} (encR : R ↪ List Bool) : DensePoly2 R ↪ List Bool :=
  let equiv : DensePoly2 R ≃ ((ℕ × R) × (List R × List (List R))) :=
    { toFun := fun p => ((p.numVars, p.constCoeff), (p.linCoeffs, p.quadCoeffs))
      invFun := fun t => ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  equiv.toEmbedding.trans
    (encPair (encPair encUnary encR) (encPair (encList encR) (encList (encList encR))))

/-- Binary encoding of `DenseROWidth2Instance R`: dense degree-`≤ 2` polynomial followed by a
binary width bound. -/
def encDenseROWidth2 {R : Type} (encR : R ↪ List Bool) : DenseROWidth2Instance R ↪ List Bool :=
  let equiv : DenseROWidth2Instance R ≃ DensePoly2 R × ℕ :=
    { toFun := fun x => (x.poly, x.bound)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  equiv.toEmbedding.trans (encPair (encDensePoly2 encR) encNat)

/-- Decision problem **`DenseROWidth-2`** over a field `F` (`intro.tex:29, 86-88`,
`quadratic.tex:5-8`): decide whether `roWidth x.poly.toMvPoly ≤ x.bound`. -/
def DenseROWidth2 (F : Type*) [Field F] : Set (DenseROWidth2Instance F) :=
  { x | roWidth x.poly.toMvPoly ≤ x.bound }

/-- **`DenseROWidth-2`** with integer-coefficient dense inputs interpreted in any field `F`
(including uncountable fields such as `ℝ` and `ℂ`). -/
def DenseROWidth2Int (F : Type*) [Field F] : Set (DenseROWidth2Instance ℤ) :=
  { x | roWidth (x.poly.toMvPolyWith (Int.cast : ℤ → F)) ≤ x.bound }

theorem mem_DenseROWidth2Int {F : Type*} [Field F] {x : DenseROWidth2Instance ℤ} :
    x ∈ DenseROWidth2Int F ↔ roWidth (x.poly.toMvPolyWith (Int.cast : ℤ → F)) ≤ x.bound := by
  rfl

namespace QuadraticReduction

/-- Construct the dense degree-`2` encoding of `quadraticGraphPoly` using only `zero` and `one`
in `R`. -/
def denseQuadGraph {R : Type*} (zero one : R) (G : Cslib.Complexity.Graph) : DensePoly2 R :=
  let vs := G.distinctVertices
  let n := vs.length
  let quadRows : List (List R) :=
    (List.range n).map fun i =>
      (List.range (n - i)).map fun d =>
        if d = 0 then one
        else if G.adjBool (vs.getD i 0) (vs.getD (i + d) 0) then one
        else zero
  ⟨n, zero, List.replicate n zero, quadRows⟩

/-- Polynomial-time reduction from `LinearRankWidth` to `DenseROWidth2`. -/
def toDenseROWidth2 {R : Type*} (zero one : R) (x : LinearRankWidthInstance) :
    DenseROWidth2Instance R :=
  let n := x.graph.distinctVertices.length
  if n < 2 then
    ⟨⟨1, one, [zero], [[zero]]⟩, 1⟩
  else
    ⟨denseQuadGraph zero one x.graph, x.bound + 2⟩

private theorem computableInPolyTime_denseQuadGraph {R : Type} (encR : R ↪ List Bool)
    (zero one : R) :
    ComputableInPolyTime (denseQuadGraph zero one) encGraph (encDensePoly2 encR) := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    by fun_prop
  have hlin : ComputableInPolyTime (fun G : Graph => List.replicate G.distinctVertices.length zero)
      encGraph (encList encR) :=
    replicate hn (const zero)
  have hinner : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        if q.2 = 0 then one
        else if q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD (q.1.2 + q.2) 0) then one
        else zero)
      (encPair (encPair encGraph encUnary) encUnary) encR := by
    have hq1 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    have hq2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    have hqsum : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2 + q.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := unary_add' hq1 hq2
    have hd0 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => decide (q.2 = 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      (unary_beq hq2 (const 0)).of_enc_eq fun q =>
        congrArg encBool (by by_cases h : q.2 = 0 <;> simp [h])
    have hget1 : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      (listGetD (encA := encNat) 0).comp ((by fun_prop : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices) _ _).prod hq1)
    have hget2 : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD (q.1.2 + q.2) 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      (listGetD (encA := encNat) 0).comp ((by fun_prop : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices) _ _).prod hqsum)
    have hadj : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ =>
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD (q.1.2 + q.2) 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
    have hite := hd0.ite (const (encOut := encR) one)
      (hadj.ite (const (encOut := encR) one) (const (encOut := encR) zero))
    exact hite.of_enc_eq fun q => congrArg encR (by by_cases h : q.2 = 0 <;> simp [h])
  have hquad : ComputableInPolyTime (fun G : Graph => (denseQuadGraph zero one G).quadCoeffs)
      encGraph (encList (encList encR)) := by
    refine mapWithInput (encA := encUnary) (range.comp hn) ?_
    have hdiff : ComputableInPolyTime
        (fun p : Graph × ℕ => p.1.distinctVertices.length - p.2)
        (encPair encGraph encUnary) encUnary :=
      unary_sub.comp ((hn.comp (fst encGraph encUnary)).prod (snd encGraph encUnary))
    exact mapWithInput (encA := encUnary) (range.comp hdiff) hinner
  have hpair := (hn.prod (const (encOut := encR) zero)).prod (hlin.prod hquad)
  exact hpair.of_enc_eq fun _ => rfl

/-- `toDenseROWidth2` is computable in polynomial time for any type `R` and any encoding `encR`. -/
theorem computableInPolyTime_toDenseROWidth2 {R : Type} (encR : R ↪ List Bool) (zero one : R) :
    ComputableInPolyTime (toDenseROWidth2 zero one) encLinearRankWidth (encDenseROWidth2 encR) := by
  have hG : ComputableInPolyTime (fun x : LinearRankWidthInstance => x.graph)
      encLinearRankWidth encGraph := encLinearRankWidth_graph_polyTime id'
  have hb0 : ComputableInPolyTime (fun x : LinearRankWidthInstance => x.bound)
      encLinearRankWidth encNat := encLinearRankWidth_bound_polyTime id'
  have hn :
      ComputableInPolyTime (fun x : LinearRankWidthInstance => x.graph.distinctVertices.length)
      encLinearRankWidth encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun x : LinearRankWidthInstance => decide (x.graph.distinctVertices.length < 2))
      encLinearRankWidth encBool := unary_lt' hn (const 2)
  have hpoly : ComputableInPolyTime
      (fun x : LinearRankWidthInstance => denseQuadGraph zero one x.graph)
      encLinearRankWidth (encDensePoly2 encR) :=
    (computableInPolyTime_denseQuadGraph encR zero one).comp hG
  have hb : ComputableInPolyTime (fun x : LinearRankWidthInstance => x.bound + 2)
      encLinearRankWidth encNat := binary_add' hb0 (const 2)
  have hmain : ComputableInPolyTime
      (fun x : LinearRankWidthInstance =>
        (⟨denseQuadGraph zero one x.graph, x.bound + 2⟩ : DenseROWidth2Instance R))
      encLinearRankWidth (encDenseROWidth2 encR) :=
    (hpoly.prod hb).of_enc_eq fun _ => rfl
  exact (hcond.ite (const ⟨⟨1, one, [zero], [[zero]]⟩, 1⟩) hmain).of_enc_eq fun x =>
    congrArg (encDenseROWidth2 encR) (by
      unfold toDenseROWidth2; dsimp only; by_cases h : x.graph.distinctVertices.length < 2 <;>
        simp [h])

/-- Semantic agreement: `denseQuadGraph` evaluates to `quadraticGraphPoly F (idxGraph G)`. -/
private theorem denseQuadGraph_toMvPolyWith {R F : Type*} [Field F] [Zero R]
    (cast : R → F) (zero one : R) (h0 : cast zero = 0) (h1 : cast one = 1)
    (G : Cslib.Complexity.Graph) :
    (denseQuadGraph zero one G).toMvPolyWith cast =
      quadraticGraphPoly F (WallReduction.idxGraph G) := by
  set n := G.distinctVertices.length
  unfold DensePoly2.toMvPolyWith denseQuadGraph quadraticGraphPoly
  dsimp only
  rw [h0, map_zero, zero_add]
  have hlin0 : (∑ i : Fin n, C (cast ((List.replicate n zero).getD i.val 0)) *
      (X i : MvPolynomial (Fin n) F)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate, h0, map_zero, zero_mul]
  rw [hlin0, zero_add]
  -- Split `i ≤ j` into diagonal (`i = j`) and strict upper triangle (`i < j`)
  let rowFn (a d : ℕ) : R :=
    if d = 0 then one
    else if G.adjBool (G.distinctVertices.getD a 0)
        (G.distinctVertices.getD (a + d) 0) then one
    else zero
  have hquad_entry : ∀ (i j : Fin n), i.val ≤ j.val →
      cast ((((List.range n).map fun a =>
        (List.range (n - a)).map (rowFn a)).getD i.val []).getD (j.val - i.val) 0) =
      if i = j then (1 : F) else if (WallReduction.idxGraph G).Adj i j then 1 else 0 := by
    intro i j hij
    have hi : i.val < ((List.range n).map fun a => (List.range (n - a)).map (rowFn a)).length := by
      simp [i.isLt]
    rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_range]
    have hd : j.val - i.val < ((List.range (n - i.val)).map (rowFn i.val)).length := by
      simp; omega
    rw [List.getD_eq_getElem _ _ hd, List.getElem_map, List.getElem_range]
    dsimp only [rowFn]
    by_cases heq : i = j
    · subst heq; simp [h1]
    · have hne : j.val - i.val ≠ 0 := by have := Fin.val_ne_of_ne heq; omega
      have hadd : i.val + (j.val - i.val) = j.val := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
        ite_eq_right_of_eq_false _ _ (eq_false heq), hadd]
      have hadj_iff : G.adjBool (G.distinctVertices.getD i.val 0)
          (G.distinctVertices.getD j.val 0) = true ↔ (WallReduction.idxGraph G).Adj i j := by
        rw [Graph.adjBool_eq_true_iff]
        change G.toSimpleGraph.Adj _ _ ↔ G.toSimpleGraph.Adj (G.vertexEquiv i).1 (G.vertexEquiv j).1
        rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
      by_cases hadj : (WallReduction.idxGraph G).Adj i j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hadj_iff.mpr hadj)),
          ite_eq_left_of_eq_true _ _ (eq_true hadj), h1]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hadj (hadj_iff.mp h))),
          ite_eq_right_of_eq_false _ _ (eq_false hadj), h0]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n,
      if i.val ≤ j.val then
        C (cast ((((List.range n).map fun a =>
          (List.range (n - a)).map fun d =>
            if d = 0 then one
            else if G.adjBool (G.distinctVertices.getD a 0)
                (G.distinctVertices.getD (a + d) 0) then one
            else zero).getD i.val []).getD (j.val - i.val) 0)) *
          ((X i : MvPolynomial (Fin n) F) * X j)
      else 0) =
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ (WallReduction.idxGraph G).Adj i j then
        (X i : MvPolynomial (Fin n) F) * X j else 0) +
    ∑ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiag : (X i : MvPolynomial (Fin n) F) ^ 2 =
        ∑ j : Fin n, if i = j then (X i : MvPolynomial (Fin n) F) * X j else 0 := by
      rw [Finset.sum_eq_single i
        (fun j _ hji => ite_eq_right_of_eq_false _ _ (eq_false hji.symm))
        (fun h => absurd (Finset.mem_univ i) h), ite_eq_left_of_eq_true _ _ (eq_true rfl), sq]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i.val ≤ j.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hij), hquad_entry i j hij]
      by_cases heq : i = j
      · subst heq; simp
      · have hlt : i < j := Fin.lt_def.mpr (lt_of_le_of_ne hij (Fin.val_ne_of_ne heq))
        by_cases hadj : (WallReduction.idxGraph G).Adj i j <;> simp [heq, hlt, hadj]
    · have hne : i ≠ j := fun h => hij (by rw [h])
      have hnlt : ¬ i < j := fun h => hij (le_of_lt h)
      simp [hij, hne, hnlt]
  exact hsplit

/-- Correctness of `toDenseROWidth2` over any field `F` via a `{0,1}`-preserving map `cast`. -/
theorem toDenseROWidth2_mem_iff {R F : Type*} [Field F] [Zero R]
    (cast : R → F) (zero one : R) (h0 : cast zero = 0) (h1 : cast one = 1)
    (x : LinearRankWidthInstance) :
    roWidth ((toDenseROWidth2 zero one x).poly.toMvPolyWith cast) ≤
      (toDenseROWidth2 zero one x).bound ↔ x ∈ LinearRankWidth F := by
  by_cases hn2 : x.graph.distinctVertices.length < 2
  · have hdef : toDenseROWidth2 zero one x = ⟨⟨1, one, [zero], [[zero]]⟩, 1⟩ := by
      unfold toDenseROWidth2; exact ite_eq_left hn2
    rw [hdef]
    dsimp only
    let p0 : DensePoly2 R := ⟨1, one, [zero], [[zero]]⟩
    have htriv_L : roWidth (p0.toMvPolyWith cast) ≤ 1 := by
      have hpoly : p0.toMvPolyWith cast = (1 : MvPolynomial (Fin 1) F) := by
        unfold DensePoly2.toMvPolyWith
        simp [p0, h0, h1]
      change roWidth (p0.toMvPolyWith cast) ≤ 1
      rw [hpoly, roWidth_le_iff (n := 1) (by omega) one_ne_zero]
      refine ⟨Equiv.refl _, fun k => ?_⟩
      have hk : k.val = 0 ∨ k.val = 1 := by omega
      rcases hk with h | h
      · rw [h, prefixSet_zero, nisanRank_empty one_ne_zero]
      · rw [h, prefixSet_self, nisanRank_univ one_ne_zero]
    have htriv_R : x ∈ LinearRankWidth F := by
      rw [mem_LinearRankWidth, linearRankWidth_le_iff]
      classical
      obtain ⟨π⟩ := Fintype.truncEquivFin { v // v ∈ x.graph.vertices }
      refine ⟨π.symm, (linearRankWidthOfOrder_le_iff F x.graph.induced π.symm).mpr fun k hk => ?_⟩
      have hcard : Fintype.card { v // v ∈ x.graph.vertices } = x.graph.distinctVertices.length :=
        by rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
      have hk01 : k = 0 ∨ k = Fintype.card { v // v ∈ x.graph.vertices } := by omega
      rcases hk01 with rfl | rfl
      · simp [SimpleGraph.cutRankOver_empty]
      · rw [layoutPrefix_card π.symm]; simp [SimpleGraph.cutRankOver_univ]
    exact ⟨fun _ => htriv_R, fun _ => htriv_L⟩
  · have hdef : toDenseROWidth2 zero one x = ⟨denseQuadGraph zero one x.graph, x.bound + 2⟩ := by
      unfold toDenseROWidth2; exact ite_eq_right hn2
    rw [hdef]
    dsimp only
    push Not at hn2
    rw [denseQuadGraph_toMvPolyWith cast zero one h0 h1 x.graph]
    change roWidth (quadraticGraphPoly F (WallReduction.idxGraph x.graph)) ≤ x.bound + 2 ↔ _
    rw [roWidth_quadraticGraphPoly F hn2 (WallReduction.idxGraph x.graph),
      mem_LinearRankWidth, Iso.linearRankWidth_eq F (WallReduction.idxGraph_iso x.graph)]
    omega

end QuadraticReduction

/-- `LinearRankWidth F` reduces in polynomial time to `DenseROWidth2 F` for every encodable
field `F`. -/
theorem polyTimeReducible_LinearRankWidth_DenseROWidth2 (F : Type) [Field F]
    (encF : F ↪ List Bool) :
    PolyTimeReducible encLinearRankWidth (encDenseROWidth2 encF)
      (LinearRankWidth F) (DenseROWidth2 F) :=
  ⟨QuadraticReduction.toDenseROWidth2 (0 : F) (1 : F),
    QuadraticReduction.computableInPolyTime_toDenseROWidth2 encF 0 1,
    fun x => (QuadraticReduction.toDenseROWidth2_mem_iff id (0 : F) (1 : F) rfl rfl x).symm⟩

/-- **Theorem 5.1 (`\label{thm:quadratic_hardness}`, `quadratic.tex:5-8`, `intro.tex:86-88`)**:
`DenseROWidth-2` is `NP`-hard over every encodable field `F`, unconditionally under standard Lean
axioms. -/
theorem DenseROWidth2_npHard (F : Type) [Field F] (encF : F ↪ List Bool) :
    NPHard (encDenseROWidth2 encF) (DenseROWidth2 F) :=
  (LinearRankWidth_npHard F).trans (polyTimeReducible_LinearRankWidth_DenseROWidth2 F encF)

/-- **Theorem 5.1 over arbitrary fields** (`quadratic.tex:5-8`, `intro.tex:86-88`):
for EVERY field `F : Type*` (including uncountable fields such as `ℝ` and `ℂ`), `DenseROWidth-2`
with integer-coefficient dense inputs interpreted in `F` is `NP`-hard unconditionally under
standard Lean axioms. -/
theorem DenseROWidth2Int_npHard (F : Type*) [Field F] :
    NPHard (encDenseROWidth2 encIntBin) (DenseROWidth2Int F) :=
  (LinearRankWidth_npHard F).trans
    ⟨QuadraticReduction.toDenseROWidth2 (0 : ℤ) (1 : ℤ),
      QuadraticReduction.computableInPolyTime_toDenseROWidth2 encIntBin 0 1,
      fun x => (QuadraticReduction.toDenseROWidth2_mem_iff
        (Int.cast : ℤ → F) (0 : ℤ) (1 : ℤ) Int.cast_zero Int.cast_one x).symm⟩

end Papers.arxiv_2509_13238
