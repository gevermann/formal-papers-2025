module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqiao Ouyang, "Morse-based Modular
   Homology for Evolving Simplicial Complexes", arXiv:2508.14429,
   https://arxiv.org/abs/2508.14429. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14429.DiscreteMorse

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Critical Complex Betti Numbers, Boundary Matrices, and Morse Inequalities

This module develops the field-coefficient linear-algebraic consequences of Forman's discrete
Morse homology isomorphism (`morseHomologyIso`), corresponding to Sections 2.2 and 2.5 of
Anqiao Ouyang, *Morse-based Modular Homology for Evolving Simplicial Complexes*
(`arXiv:2508.14429`, `main.tex:491`, `main.tex:521-525`, `main.tex:620-638`).

## Main definitions

* `Papers.arxiv_2508_14429.criticalBetti`: Betti numbers `β_k(K^C; F) = dim_F H_k(K^C; F)`.
* `Papers.arxiv_2508_14429.criticalBoundaryMatrix`: critical boundary matrix `B_{k+1}^C`.
* `Papers.arxiv_2508_14429.criticalBoundaryRank`: critical boundary rank `r_k^C = rank(B_k^C)`.

## Main results

* `simplicialBetti_eq_criticalBetti`: `β_k(K; F) = β_k(K^C; F)` for every degree `k` and field `F`.
* `simplicialBetti_zero_critical`, `simplicialBetti_eq_sub_criticalBoundaryRanks`,
  `simplicialBetti_top_critical`: critical rank--nullity Betti formulas (`main.tex:491`,
  `main.tex:634-636`).
* `weak_morse_inequality`: `β_k(K; F) ≤ n_k^C`.
* `simplicialBetti_eq_criticalSimplexCount_of_neighbors_zero`: lacunary Morse principle
  (`n_{k-1}^C = n_{k+1}^C = 0 → β_k = n_k^C`).
* `eulerCharacteristic_eq_critical_alternating`: critical Euler--Poincaré formula.
-/

public section

noncomputable section

open CategoryTheory
open scoped BigOperators

namespace Papers.arxiv_2508_14429

section FieldResults

universe u v

variable {ι : Type u} [LinearOrder ι] [Finite ι]
  (K : AbstractSimplicialComplex ι) (V : DiscreteMorseMatching K)
  (F : Type v) [Field F]

/-- The `k`-th Betti number `β_k(K^C; F) = dim_F H_k(K^C; F)` of the critical complex `K^C`
(`main.tex:491`, `main.tex:630`). -/
def criticalBetti (k : ℕ) : ℕ :=
  chainComplexBetti (criticalChainComplex K V F) k

/-- Simplicial and critical Betti numbers coincide in every degree: `β_k(K; F) = β_k(K^C; F)`
(`main.tex:491`, `main.tex:521`). -/
theorem simplicialBetti_eq_criticalBetti (k : ℕ) :
    simplicialBetti K F k = criticalBetti K V F k :=
  simplicialBetti_eq_chainComplexBetti_of_iso K F (morseHomologyIso K V F k)

/-- The critical boundary matrix `B_{k+1}^C` representing `∂_{k+1}^C : C_{k+1}^C → C_k^C` in the
canonical critical-simplex basis (`main.tex:523`, `main.tex:620-622`). -/
def criticalBoundaryMatrix (k : ℕ) :
    Matrix (CriticalCell K V k) (CriticalCell K V (k + 1)) F :=
  fun τ σ => (criticalBoundary K V F k (Finsupp.single σ 1)) τ

private theorem finite_criticalChainComplex_X (k : ℕ) :
    Module.Finite F ((criticalChainComplex K V F).X k) := by
  have : Fintype (CriticalCell K V k) := Fintype.ofFinite _
  rw [criticalChainComplex_X]
  exact Module.Finite.of_basis Finsupp.basisSingleOne

/-- `criticalBoundaryMatrix K V F k` is the exact matrix of `criticalBoundary K V F k` in the
`Finsupp.basisSingleOne` basis. -/
theorem toMatrix_criticalBoundary (k : ℕ)
    [Fintype (CriticalCell K V (k + 1))]
    [DecidableEq (CriticalCell K V (k + 1))] :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
      (criticalBoundary K V F k) = criticalBoundaryMatrix K V F k := by
  ext τ σ
  rw [LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne]
  rfl

/-- Successive critical boundary matrices multiply to zero: `B_{k+1}^C * B_{k+2}^C = 0`. -/
theorem criticalBoundaryMatrix_mul_criticalBoundaryMatrix (k : ℕ)
    [Fintype (CriticalCell K V (k + 1))] :
    criticalBoundaryMatrix K V F k * criticalBoundaryMatrix K V F (k + 1) = 0 := by
  classical
  have : Fintype (CriticalCell K V (k + 2)) := Fintype.ofFinite _
  rw [← toMatrix_criticalBoundary K V F k, ← toMatrix_criticalBoundary K V F (k + 1),
    ← LinearMap.toMatrix_comp, criticalBoundary_comp_criticalBoundary, map_zero]

/-- The rank `r_k^C = rank(B_k^C)` of the `k`-th critical boundary matrix, with `r_0^C = 0`
(`main.tex:634-638`). -/
def criticalBoundaryRank : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let : Fintype (CriticalCell K V (k + 1)) := Fintype.ofFinite _
    (criticalBoundaryMatrix K V F k).rank

@[simp]
theorem criticalBoundaryRank_zero : criticalBoundaryRank K V F 0 = 0 := by
  rfl

private theorem chainComplexDiffRank_criticalChainComplex_succ (m : ℕ) :
    chainComplexDiffRank (criticalChainComplex K V F) (m + 1) =
      Module.finrank F (LinearMap.range (criticalBoundary K V F m)) := by
  rw [chainComplexDiffRank_succ, criticalChainComplex_d]
  let e₁ : (criticalChainComplex K V F).X (m + 1) ≅
      ModuleCat.of F (CriticalChain K V F (m + 1)) :=
    eqToIso (criticalChainComplex_X K V F (m + 1))
  let e₀ : (criticalChainComplex K V F).X m ≅
      ModuleCat.of F (CriticalChain K V F m) :=
    eqToIso (criticalChainComplex_X K V F m)
  have hcomp :
      (eqToHom (criticalChainComplex_X K V F (m + 1)) ≫
        ModuleCat.ofHom (criticalBoundary K V F m) ≫
          eqToHom (criticalChainComplex_X K V F m).symm).hom =
      e₀.inv.hom.comp ((criticalBoundary K V F m).comp e₁.hom.hom) := rfl
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp]
  have hsurj : LinearMap.range e₁.hom.hom = ⊤ :=
    LinearMap.range_eq_top.mpr e₁.toLinearEquiv.surjective
  rw [hsurj, Submodule.map_top]
  exact (Submodule.equivMapOfInjective e₀.inv.hom e₀.symm.toLinearEquiv.injective _).finrank_eq.symm

/-- `criticalBoundaryRank` agrees with `chainComplexDiffRank` of `criticalChainComplex K V F`. -/
theorem criticalBoundaryRank_eq_chainComplexDiffRank (k : ℕ) :
    criticalBoundaryRank K V F k = chainComplexDiffRank (criticalChainComplex K V F) k := by
  classical
  cases k with
  | zero => rw [criticalBoundaryRank_zero, chainComplexDiffRank_zero]
  | succ m =>
    rw [criticalBoundaryRank, chainComplexDiffRank_criticalChainComplex_succ]
    let : Fintype (CriticalCell K V (m + 1)) := Fintype.ofFinite _
    have hmat := toMatrix_criticalBoundary K V F m
    have hrk := Matrix.rank_eq_finrank_range_toLin (criticalBoundaryMatrix K V F m)
      Finsupp.basisSingleOne Finsupp.basisSingleOne
    rw [hrk, ← hmat, Matrix.toLin_toMatrix]

/-- Critical-complex Betti formula in degree `0`: `β_0(K; F) = n_0^C - r_1^C`
(`main.tex:491`, `main.tex:634`). -/
theorem simplicialBetti_zero_critical :
    simplicialBetti K F 0 = criticalSimplexCount K V 0 - criticalBoundaryRank K V F 1 := by
  have : Module.Finite F ((criticalChainComplex K V F).X 0) :=
    finite_criticalChainComplex_X K V F 0
  rw [simplicialBetti_eq_criticalBetti K V F 0, criticalBetti, chainComplexBetti_zero,
    ← criticalBoundaryRank_eq_chainComplexDiffRank, criticalChainComplex_X, finrank_criticalChain]

/-- Critical-complex Betti formula in degree `k`: `β_k(K; F) = n_k^C - r_k^C - r_{k+1}^C`
(`main.tex:491`, `main.tex:635`). -/
theorem simplicialBetti_eq_sub_criticalBoundaryRanks (k : ℕ) :
    simplicialBetti K F k =
      criticalSimplexCount K V k - criticalBoundaryRank K V F k -
        criticalBoundaryRank K V F (k + 1) := by
  have : Module.Finite F ((criticalChainComplex K V F).X k) :=
    finite_criticalChainComplex_X K V F k
  rw [simplicialBetti_eq_criticalBetti K V F k, criticalBetti, chainComplexBetti_eq_sub_diffRanks,
    ← criticalBoundaryRank_eq_chainComplexDiffRank,
    ← criticalBoundaryRank_eq_chainComplexDiffRank, criticalChainComplex_X, finrank_criticalChain]

/-- Critical-complex Betti formula in top degree `d`: if `n_{d+1}^C = 0`, then
`β_d(K; F) = n_d^C - r_d^C` (`main.tex:491`, `main.tex:636`). -/
theorem simplicialBetti_top_critical (d : ℕ) (htop : criticalSimplexCount K V (d + 1) = 0) :
    simplicialBetti K F d = criticalSimplexCount K V d - criticalBoundaryRank K V F d := by
  have : Module.Finite F ((criticalChainComplex K V F).X d) :=
    finite_criticalChainComplex_X K V F d
  have : Module.Finite F ((criticalChainComplex K V F).X (d + 1)) :=
    finite_criticalChainComplex_X K V F (d + 1)
  have hfin_top : Module.finrank F ((criticalChainComplex K V F).X (d + 1)) = 0 := by
    rw [criticalChainComplex_X, finrank_criticalChain, htop]
  rw [simplicialBetti_eq_criticalBetti K V F d, criticalBetti, chainComplexBetti_top _ d hfin_top,
    ← criticalBoundaryRank_eq_chainComplexDiffRank, criticalChainComplex_X, finrank_criticalChain]

/-- **Weak Morse inequality**: `β_k(K; F) ≤ n_k^C`. -/
theorem weak_morse_inequality (k : ℕ) :
    simplicialBetti K F k ≤ criticalSimplexCount K V k := by
  rw [simplicialBetti_eq_sub_criticalBoundaryRanks K V F k]
  omega

/-- If no critical simplices exist in neighboring degrees `k - 1` (for `k ≥ 1`) and `k + 1`,
then `β_k(K; F) = n_k^C` directly without computing any boundary rank. -/
theorem simplicialBetti_eq_criticalSimplexCount_of_neighbors_zero (k : ℕ)
    (hprev : k = 0 ∨ criticalSimplexCount K V (k - 1) = 0)
    (hnext : criticalSimplexCount K V (k + 1) = 0) :
    simplicialBetti K F k = criticalSimplexCount K V k := by
  have : Module.Finite F ((criticalChainComplex K V F).X (k + 1)) :=
    finite_criticalChainComplex_X K V F (k + 1)
  have hrnext : criticalBoundaryRank K V F (k + 1) = 0 := by
    rw [criticalBoundaryRank_eq_chainComplexDiffRank]
    apply chainComplexDiffRank_succ_eq_zero_of_finrank_eq_zero
    rw [criticalChainComplex_X, finrank_criticalChain, hnext]
  have hrk : criticalBoundaryRank K V F k = 0 := by
    rcases hprev with rfl | hp
    · exact criticalBoundaryRank_zero K V F
    · cases k with
      | zero => exact criticalBoundaryRank_zero K V F
      | succ m =>
        simp only [Nat.add_sub_cancel] at hp
        have : Module.Finite F ((criticalChainComplex K V F).X m) :=
          finite_criticalChainComplex_X K V F m
        have hfinm : Module.finrank F ((criticalChainComplex K V F).X m) = 0 := by
          rw [criticalChainComplex_X, finrank_criticalChain, hp]
        rw [criticalBoundaryRank_eq_chainComplexDiffRank, chainComplexDiffRank_succ]
        have hle := Submodule.finrank_le
          (LinearMap.range ((criticalChainComplex K V F).d (m + 1) m).hom)
        omega
  rw [simplicialBetti_eq_sub_criticalBoundaryRanks K V F k, hrk, hrnext]
  omega

end FieldResults

/-- **Critical Euler--Poincaré formula**: when `K` has no `(d + 1)`-simplices, the alternating
sum of critical simplex counts equals the Euler characteristic `χ(K)`. -/
theorem eulerCharacteristic_eq_critical_alternating {ι : Type*} [LinearOrder ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) (V : DiscreteMorseMatching K)
    (d : ℕ) (htop : simplexCount K (d + 1) = 0) :
    eulerCharacteristic K d =
      ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (criticalSimplexCount K V k : ℤ) := by
  have hcrit_top : criticalSimplexCount K V (d + 1) = 0 := by
    have : Fintype (AbstractSimplicialComplex.RealizationCell K (d + 1)) := Fintype.ofFinite _
    have : Fintype (CriticalCell K V (d + 1)) := Fintype.ofFinite _
    rw [simplexCount_eq_card] at htop
    have hfin := finrank_criticalChain K V (ZMod 2) (d + 1)
    rw [← hfin, Module.finrank_eq_card_basis Finsupp.basisSingleOne]
    exact Nat.eq_zero_of_le_zero (htop ▸ Fintype.card_subtype_le _)
  have hfin_top : Module.finrank (ZMod 2) ((criticalChainComplex K V (ZMod 2)).X (d + 1)) = 0 := by
    rw [criticalChainComplex_X, finrank_criticalChain, hcrit_top]
  have hep := chainComplex_eulerPoincare (criticalChainComplex K V (ZMod 2)) d
    (fun k _ => finite_criticalChainComplex_X K V (ZMod 2) k) hfin_top
  rw [eulerCharacteristic_eq_alternating_betti K (ZMod 2) d htop]
  have hbetti :
      ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (simplicialBetti K (ZMod 2) k : ℤ) =
        ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (criticalBetti K V (ZMod 2) k : ℤ) :=
    Finset.sum_congr rfl fun k _ => by rw [simplicialBetti_eq_criticalBetti K V (ZMod 2) k]
  rw [hbetti]
  have hcb :
      ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (criticalBetti K V (ZMod 2) k : ℤ) =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ k * (chainComplexBetti (criticalChainComplex K V (ZMod 2)) k : ℤ) := rfl
  rw [hcb, ← hep]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [criticalChainComplex_X, finrank_criticalChain]

end Papers.arxiv_2508_14429
