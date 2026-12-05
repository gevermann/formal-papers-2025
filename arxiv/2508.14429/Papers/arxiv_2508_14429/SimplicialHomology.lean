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

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Simplicial Homology, Boundary Matrices, and Betti Numbers

This module formalizes the chain-complex, boundary-matrix, rank-nullity Betti number,
Euler--Poincaré, and 1-skeleton connectedness results from Sections 1.1--1.2, 2.1--2.2, 2.4, and
2.5 of Anqiao Ouyang, *Morse-based Modular Homology for Evolving Simplicial Complexes*
(`arXiv:2508.14429`, `main.tex:383-492`, `main.tex:614`, `main.tex:618-653`).

We build directly on Mathlib's `AbstractSimplicialComplex` and `ChainComplex`, and TauCeti's
`TauCeti.OrderedSimplicialChain` and `TauCeti.orderedSimplicialChainComplex`.

## Main definitions

* `Papers.arxiv_2508_14429.chainComplexBetti`: the `k`-th Betti number of a chain complex of
  vector spaces over a field `F`.
* `Papers.arxiv_2508_14429.simplicialHomology`: the `k`-th simplicial homology module
  `H_k(K; R)` via `TauCeti.orderedSimplicialChainComplex`.
* `Papers.arxiv_2508_14429.simplicialBetti`: the `k`-th Betti number `β_k(K; F)`.
* `Papers.arxiv_2508_14429.boundaryMatrix`: the matrix `B_{k+1}` of `∂_{k+1} : C_{k+1} → C_k`
  in the canonical ordered simplex basis.
* `Papers.arxiv_2508_14429.boundaryRank`: the rank `r_k = rank(B_k)` with `r_0 = 0`.
* `Papers.arxiv_2508_14429.oneSkeleton`: the 1-skeleton simple graph of an
  `AbstractSimplicialComplex`.

## Main results

* `chainComplexBetti_zero`, `chainComplexBetti_eq_sub_diffRanks`, `chainComplexBetti_top`:
  general rank--nullity Betti formulas `β_0 = n_0 - r_1`, `β_k = n_k - r_k - r_{k+1}`,
  `β_d = n_d - r_d`.
* `chainComplex_eulerPoincare`: Euler--Poincaré identity `∑ (-1)^k n_k = ∑ (-1)^k β_k`.
* `boundaryMatrix_apply_zmod2`: over `ZMod 2`, `B_{k+1}` is the `0`/`1` face-incidence matrix.
* `boundaryMatrix_mul_boundaryMatrix`: `B_{k+1} * B_{k+2} = 0`.
* `simplicialBetti_zero`, `simplicialBetti_eq_sub_boundaryRanks`, `simplicialBetti_top`: Betti
  formulas via boundary matrix ranks (`main.tex:485-491`, `main.tex:620-638`).
* `simplicialBetti_zero_eq_card_connectedComponent` and
  `simplicialBetti_zero_eq_one_of_connected`: `β_0 = 1` for nonempty connected complexes
  (`main.tex:614`, `main.tex:653`).
-/

public section

noncomputable section

open CategoryTheory Module Finsupp
open scoped BigOperators

namespace Papers.arxiv_2508_14429

section GeneralChainComplex

universe u v

variable {F : Type v} [Field F]

/-- The `k`-th Betti number `β_k(C) = dim_F H_k(C)` of a chain complex `C` of `F`-vector spaces
(`main.tex:389`, `main.tex:456`). -/
def chainComplexBetti (C : ChainComplex (ModuleCat.{max u v} F) ℕ) (k : ℕ) : ℕ :=
  Module.finrank F (C.homology k)

/-- Isomorphic `k`-th homology modules yield equal `k`-th Betti numbers. -/
theorem chainComplexBetti_eq_of_homologyIso {C D : ChainComplex (ModuleCat.{max u v} F) ℕ} {k : ℕ}
    (e : C.homology k ≅ D.homology k) :
    chainComplexBetti C k = chainComplexBetti D k :=
  e.toLinearEquiv.finrank_eq

/-- The rank `r_k = dim_F (im d_k)` of the `k`-th differential of a chain complex `C`, with
`r_0 = 0` (`main.tex:465`, `main.tex:485`, `main.tex:638`). -/
def chainComplexDiffRank (C : ChainComplex (ModuleCat.{max u v} F) ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Module.finrank F (LinearMap.range (C.d (k + 1) k).hom)

@[simp]
theorem chainComplexDiffRank_zero (C : ChainComplex (ModuleCat.{max u v} F) ℕ) :
    chainComplexDiffRank C 0 = 0 := by
  rfl

/-- In positive degree `k + 1`, `chainComplexDiffRank C (k + 1)` equals the rank of
`C.d (k + 1) k`. -/
theorem chainComplexDiffRank_succ (C : ChainComplex (ModuleCat.{max u v} F) ℕ) (k : ℕ) :
    chainComplexDiffRank C (k + 1) = Module.finrank F (LinearMap.range (C.d (k + 1) k).hom) := by
  rfl

/-- For a short complex `X₁ →f X₂ →g X₃` of finite-dimensional `F`-vector spaces, the homology
dimension satisfies `dim H + rank f = dim (ker g)`. -/
theorem finrank_shortComplex_homology_add_rank
    (S : ShortComplex (ModuleCat.{max u v} F)) [Module.Finite F S.X₂] :
    Module.finrank F S.homology + Module.finrank F (LinearMap.range S.f.hom) =
      Module.finrank F (LinearMap.ker S.g.hom) := by
  have hH : Module.finrank F S.homology =
      Module.finrank F (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  have hQ : Module.finrank F (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) +
      Module.finrank F (LinearMap.range S.moduleCatToCycles) =
        Module.finrank F (LinearMap.ker S.g.hom) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have hR : Module.finrank F (LinearMap.range S.moduleCatToCycles) =
      Module.finrank F (LinearMap.range S.f.hom) := by
    let incl : LinearMap.ker S.g.hom →ₗ[F] S.X₂ := (LinearMap.ker S.g.hom).subtype
    have hcomp : incl.comp S.moduleCatToCycles = S.f.hom := by
      ext x
      rfl
    rw [← hcomp, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective incl Subtype.val_injective _).finrank_eq
  omega

/-- For a short complex `X₁ →f X₂ →g X₃` of finite-dimensional `F`-vector spaces,
`dim H + rank g + rank f = dim X₂`. -/
theorem finrank_shortComplex_homology_add_ranks
    (S : ShortComplex (ModuleCat.{max u v} F)) [Module.Finite F S.X₂] :
    Module.finrank F S.homology + Module.finrank F (LinearMap.range S.g.hom) +
      Module.finrank F (LinearMap.range S.f.hom) = Module.finrank F S.X₂ := by
  have h1 := finrank_shortComplex_homology_add_rank S
  have h2 := LinearMap.finrank_range_add_finrank_ker S.g.hom
  omega

/-- Rank--nullity in degree `0`: `β_0 + r_1 = dim C_0` (`main.tex:487`, `main.tex:634`). -/
theorem chainComplexBetti_zero_add_diffRank
    (C : ChainComplex (ModuleCat.{max u v} F) ℕ) [Module.Finite F (C.X 0)] :
    chainComplexBetti C 0 + chainComplexDiffRank C 1 = Module.finrank F (C.X 0) := by
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 by simp)
  have hnext : (ComplexShape.down ℕ).next 0 = 0 :=
    (ComplexShape.down ℕ).next_eq_self 0 (by simp)
  have : Module.Finite F (C.sc' 1 0 0).X₂ := ‹Module.Finite F (C.X 0)›
  have hsc := finrank_shortComplex_homology_add_ranks (C.sc' 1 0 0)
  have hiso : Module.finrank F (C.homology 0) = Module.finrank F (C.sc' 1 0 0).homology :=
    (C.homologyIsoSc' 1 0 0 hprev hnext).toLinearEquiv.finrank_eq
  have hg : (C.sc' 1 0 0).g = 0 := C.shape 0 0 (by simp)
  have hrng_g : Module.finrank F (LinearMap.range (C.sc' 1 0 0).g.hom) = 0 := by
    rw [hg, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
  rw [hrng_g] at hsc
  rw [chainComplexBetti, hiso]
  simpa [chainComplexDiffRank] using hsc

/-- Betti number in degree `0`: `β_0 = dim C_0 - r_1` (`main.tex:487`, `main.tex:634`). -/
theorem chainComplexBetti_zero
    (C : ChainComplex (ModuleCat.{max u v} F) ℕ) [Module.Finite F (C.X 0)] :
    chainComplexBetti C 0 = Module.finrank F (C.X 0) - chainComplexDiffRank C 1 := by
  have h := chainComplexBetti_zero_add_diffRank C
  omega

/-- Rank--nullity in degree `k + 1`: `β_{k+1} + r_{k+1} + r_{k+2} = dim C_{k+1}`
(`main.tex:488`, `main.tex:626-635`). -/
theorem chainComplexBetti_succ_add_diffRanks
    (C : ChainComplex (ModuleCat.{max u v} F) ℕ) (k : ℕ) [Module.Finite F (C.X (k + 1))] :
    chainComplexBetti C (k + 1) + chainComplexDiffRank C (k + 1) +
      chainComplexDiffRank C (k + 2) = Module.finrank F (C.X (k + 1)) := by
  have hprev : (ComplexShape.down ℕ).prev (k + 1) = k + 2 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) by simp)
  have hnext : (ComplexShape.down ℕ).next (k + 1) = k :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (k + 1) k by simp)
  have : Module.Finite F (C.sc' (k + 2) (k + 1) k).X₂ := ‹Module.Finite F (C.X (k + 1))›
  have hsc := finrank_shortComplex_homology_add_ranks (C.sc' (k + 2) (k + 1) k)
  have hiso : Module.finrank F (C.homology (k + 1)) =
      Module.finrank F (C.sc' (k + 2) (k + 1) k).homology :=
    (C.homologyIsoSc' (k + 2) (k + 1) k hprev hnext).toLinearEquiv.finrank_eq
  rw [chainComplexBetti, hiso]
  simpa [chainComplexDiffRank] using hsc

/-- Unified rank--nullity identity for all `k : ℕ`:
`β_k + r_k + r_{k+1} = dim C_k` (`main.tex:487-490`, `main.tex:634-637`). -/
theorem chainComplexBetti_add_diffRanks
    (C : ChainComplex (ModuleCat.{max u v} F) ℕ) (k : ℕ) [Module.Finite F (C.X k)] :
    chainComplexBetti C k + chainComplexDiffRank C k + chainComplexDiffRank C (k + 1) =
      Module.finrank F (C.X k) := by
  cases k with
  | zero =>
    simpa [chainComplexDiffRank_zero] using chainComplexBetti_zero_add_diffRank C
  | succ m =>
    exact chainComplexBetti_succ_add_diffRanks C m

/-- General Betti number formula: `β_k = dim C_k - r_k - r_{k+1}`
(`main.tex:488`, `main.tex:635`). -/
theorem chainComplexBetti_eq_sub_diffRanks
    (C : ChainComplex (ModuleCat.{max u v} F) ℕ) (k : ℕ) [Module.Finite F (C.X k)] :
    chainComplexBetti C k =
      Module.finrank F (C.X k) - chainComplexDiffRank C k - chainComplexDiffRank C (k + 1) := by
  have h := chainComplexBetti_add_diffRanks C k
  omega

/-- If `C_{k+1}` is finite-dimensional with `dim C_{k+1} = 0`, then `r_{k+1} = 0`. -/
theorem chainComplexDiffRank_succ_eq_zero_of_finrank_eq_zero
    (C : ChainComplex (ModuleCat.{max u v} F) ℕ) {k : ℕ}
    [Module.Finite F (C.X (k + 1))]
    (h : Module.finrank F (C.X (k + 1)) = 0) :
    chainComplexDiffRank C (k + 1) = 0 := by
  have hle := LinearMap.finrank_range_le (C.d (k + 1) k).hom
  rw [chainComplexDiffRank]
  omega

/-- Top-degree Betti number formula: if `dim C_{d+1} = 0` (with `C_{d+1}` finite-dimensional),
then `β_d = dim C_d - r_d` (`main.tex:489`, `main.tex:636`). -/
theorem chainComplexBetti_top
    (C : ChainComplex (ModuleCat.{max u v} F) ℕ) (d : ℕ)
    [Module.Finite F (C.X d)] [Module.Finite F (C.X (d + 1))]
    (htop : Module.finrank F (C.X (d + 1)) = 0) :
    chainComplexBetti C d = Module.finrank F (C.X d) - chainComplexDiffRank C d := by
  have h := chainComplexBetti_add_diffRanks C d
  have hr := chainComplexDiffRank_succ_eq_zero_of_finrank_eq_zero C htop
  omega

/-- **Euler--Poincaré formula** for a bounded finite-dimensional chain complex of `F`-vector spaces:
if `dim C_{d+1} = 0`, then `∑_{k=0}^d (-1)^k dim C_k = ∑_{k=0}^d (-1)^k β_k`. -/
theorem chainComplex_eulerPoincare
    (C : ChainComplex (ModuleCat.{max u v} F) ℕ) (d : ℕ)
    (hfin : ∀ k ≤ d + 1, Module.Finite F (C.X k))
    (htop : Module.finrank F (C.X (d + 1)) = 0) :
    ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (Module.finrank F (C.X k) : ℤ) =
      ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (chainComplexBetti C k : ℤ) := by
  have hsum :
      ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (Module.finrank F (C.X k) : ℤ) -
        ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (chainComplexBetti C k : ℤ) =
      ∑ k ∈ Finset.range (d + 1),
        ((-1 : ℤ) ^ k * (chainComplexDiffRank C k : ℤ) -
          (-1 : ℤ) ^ (k + 1) * (chainComplexDiffRank C (k + 1) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have : Module.Finite F (C.X k) := hfin k hk'
    have h := chainComplexBetti_add_diffRanks C k
    have hz : (chainComplexBetti C k : ℤ) + (chainComplexDiffRank C k : ℤ) +
        (chainComplexDiffRank C (k + 1) : ℤ) = (Module.finrank F (C.X k) : ℤ) := by
      exact_mod_cast h
    rw [pow_succ, ← hz]
    ring
  have htele :
      ∑ k ∈ Finset.range (d + 1),
        ((-1 : ℤ) ^ k * (chainComplexDiffRank C k : ℤ) -
          (-1 : ℤ) ^ (k + 1) * (chainComplexDiffRank C (k + 1) : ℤ)) =
      (-1 : ℤ) ^ 0 * (chainComplexDiffRank C 0 : ℤ) -
        (-1 : ℤ) ^ (d + 1) * (chainComplexDiffRank C (d + 1) : ℤ) :=
    Finset.sum_range_sub' (fun k => (-1 : ℤ) ^ k * (chainComplexDiffRank C k : ℤ)) (d + 1)
  have : Module.Finite F (C.X (d + 1)) := hfin (d + 1) le_rfl
  have hr : chainComplexDiffRank C (d + 1) = 0 :=
    chainComplexDiffRank_succ_eq_zero_of_finrank_eq_zero C htop
  rw [htele, chainComplexDiffRank_zero, hr] at hsum
  simp only [Nat.cast_zero, mul_zero, sub_self] at hsum
  linarith

end GeneralChainComplex

section SimplicialComplex

universe u v

variable {ι : Type u} [LinearOrder ι]

/-- The `k`-th simplicial homology module `H_k(K; R)` of an abstract simplicial complex `K` with
linearly ordered vertices (`main.tex:387`, `main.tex:452`), defined directly via TauCeti's
`TauCeti.orderedSimplicialChainComplex`. -/
abbrev simplicialHomology (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (k : ℕ) :
    ModuleCat.{max u v} R :=
  (TauCeti.orderedSimplicialChainComplex K R).homology k

/-- The `k`-th Betti number `β_k(K; F) = dim_F H_k(K; F)` of `K` over a field `F`
(`main.tex:389`, `main.tex:456`). -/
def simplicialBetti (K : AbstractSimplicialComplex ι) (F : Type v) [Field F] (k : ℕ) : ℕ :=
  chainComplexBetti (TauCeti.orderedSimplicialChainComplex K F) k

/-- Any homology isomorphism `H_k(K; F) ≅ H_k(C)` equates `β_k(K; F)` with `β_k(C)`. -/
theorem simplicialBetti_eq_chainComplexBetti_of_iso (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] {C : ChainComplex (ModuleCat.{max u v} F) ℕ} {k : ℕ}
    (e : simplicialHomology K F k ≅ C.homology k) :
    simplicialBetti K F k = chainComplexBetti C k :=
  chainComplexBetti_eq_of_homologyIso e

omit [LinearOrder ι] in
/-- Number of `k`-simplices `n_k = |K_k|` of a finite simplicial complex `K`
(`main.tex:438`, `main.tex:491`). -/
def simplexCount (K : AbstractSimplicialComplex ι) (k : ℕ) : ℕ :=
  Nat.card (AbstractSimplicialComplex.RealizationCell K k)

omit [LinearOrder ι] in
/-- For any `Fintype` instance on `RealizationCell K k`, `simplexCount K k` equals its
`Fintype.card`. -/
theorem simplexCount_eq_card (K : AbstractSimplicialComplex ι) (k : ℕ)
    [Fintype (AbstractSimplicialComplex.RealizationCell K k)] :
    simplexCount K k = Fintype.card (AbstractSimplicialComplex.RealizationCell K k) := by
  rw [simplexCount, Nat.card_eq_fintype_card]

omit [LinearOrder ι] in
/-- The `k`-th chain group `C_k(K; F)` has dimension equal to the number of `k`-simplices `n_k`
(`main.tex:442`, `main.tex:471`). -/
theorem finrank_orderedSimplicialChain [Finite ι] (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] (k : ℕ) :
    Module.finrank F (TauCeti.OrderedSimplicialChain K F k) = simplexCount K k := by
  have : Fintype (AbstractSimplicialComplex.RealizationCell K k) := Fintype.ofFinite _
  rw [simplexCount, Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis Finsupp.basisSingleOne

/-- Finite-dimensionality of `X k` in `TauCeti.orderedSimplicialChainComplex K F`. -/
private theorem finite_orderedSimplicialChainComplex_X [Finite ι]
    (K : AbstractSimplicialComplex ι) (F : Type v) [Field F] (k : ℕ) :
    Module.Finite F ((TauCeti.orderedSimplicialChainComplex K F).X k) := by
  have : Fintype (AbstractSimplicialComplex.RealizationCell K k) := Fintype.ofFinite _
  rw [TauCeti.orderedSimplicialChainComplex_X]
  exact Module.Finite.of_basis Finsupp.basisSingleOne

/-- The `(k + 1)`-st boundary matrix `B_{k+1}` of `K` over a ring `R`, whose `(τ, σ)` entry is
the coefficient of the `k`-simplex `τ` in `∂_{k+1} σ` (`main.tex:477-482`). -/
def boundaryMatrix (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (k : ℕ) :
    Matrix (AbstractSimplicialComplex.RealizationCell K k)
      (AbstractSimplicialComplex.RealizationCell K (k + 1)) R :=
  fun τ σ => TauCeti.OrderedSimplicialChain.boundaryCell R σ τ

/-- Entry `(τ, σ)` of `boundaryMatrix K R k` is `(-1)^j` when `τ` is the `j`-th face of `σ`
(`main.tex:479-481`). -/
@[simp]
theorem boundaryMatrix_apply_face (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    {k : ℕ} (σ : AbstractSimplicialComplex.RealizationCell K (k + 1)) (j : Fin (k + 2)) :
    boundaryMatrix K R k (σ.face j) σ = (-1 : R) ^ (j : ℕ) :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_face R σ j

/-- Entry `(τ, σ)` of `boundaryMatrix K R k` vanishes whenever `τ` is not a face of `σ`. -/
theorem boundaryMatrix_apply_eq_zero_of_not_subset (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] {k : ℕ}
    (τ : AbstractSimplicialComplex.RealizationCell K k)
    (σ : AbstractSimplicialComplex.RealizationCell K (k + 1))
    (h : ¬ τ.1.1 ⊆ σ.1.1) :
    boundaryMatrix K R k τ σ = 0 :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R σ τ h

/-- Over `ZMod 2`, signs disappear and `boundaryMatrix K (ZMod 2) k` is the exact `0`/`1`
face-incidence matrix (`main.tex:481`). -/
theorem boundaryMatrix_apply_zmod2 (K : AbstractSimplicialComplex ι) {k : ℕ}
    (τ : AbstractSimplicialComplex.RealizationCell K k)
    (σ : AbstractSimplicialComplex.RealizationCell K (k + 1)) [Decidable (τ.1.1 ⊆ σ.1.1)] :
    boundaryMatrix K (ZMod 2) k τ σ = if τ.1.1 ⊆ σ.1.1 then 1 else 0 := by
  by_cases h : τ.1.1 ⊆ σ.1.1
  · simp only [h, ↓reduceIte]
    obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset τ).mpr h
    rw [boundaryMatrix_apply_face]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    simp [hneg]
  · simp only [h, ↓reduceIte]
    exact boundaryMatrix_apply_eq_zero_of_not_subset K (ZMod 2) τ σ h

/-- `boundaryMatrix K R k` is the exact matrix representation of `∂_{k+1}` in the canonical
`Finsupp.basisSingleOne` simplex bases (`main.tex:480-482`). -/
theorem toMatrix_boundary [Finite ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [CommRing R] (k : ℕ)
    [Fintype (AbstractSimplicialComplex.RealizationCell K (k + 1))]
    [DecidableEq (AbstractSimplicialComplex.RealizationCell K (k + 1))] :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
      (TauCeti.OrderedSimplicialChain.boundary (K := K) R k) = boundaryMatrix K R k := by
  ext τ σ
  rw [LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne,
    TauCeti.OrderedSimplicialChain.boundary_single_one]
  rfl

/-- Successive boundary matrices multiply to zero: `B_{k+1} * B_{k+2} = 0` (`main.tex:448`). -/
theorem boundaryMatrix_mul_boundaryMatrix [Finite ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [CommRing R] (k : ℕ)
    [Fintype (AbstractSimplicialComplex.RealizationCell K (k + 1))] :
    boundaryMatrix K R k * boundaryMatrix K R (k + 1) = 0 := by
  classical
  have : Fintype (AbstractSimplicialComplex.RealizationCell K (k + 2)) := Fintype.ofFinite _
  rw [← toMatrix_boundary K R k, ← toMatrix_boundary K R (k + 1), ← LinearMap.toMatrix_comp,
    TauCeti.OrderedSimplicialChain.boundary_boundary, map_zero]

/-- The rank `r_k = rank(B_k)` of the `k`-th boundary matrix of `K` over a field `F`, with
`r_0 = 0` (`main.tex:465`, `main.tex:485`). -/
def boundaryRank [Finite ι] (K : AbstractSimplicialComplex ι) (F : Type v) [Field F] : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let : Fintype (AbstractSimplicialComplex.RealizationCell K (k + 1)) := Fintype.ofFinite _
    (boundaryMatrix K F k).rank

@[simp]
theorem boundaryRank_zero [Finite ι] (K : AbstractSimplicialComplex ι) (F : Type v) [Field F] :
    boundaryRank K F 0 = 0 := by
  rfl

/-- `chainComplexDiffRank` of `orderedSimplicialChainComplex K F` in degree `m + 1` equals
`finrank F (range (boundary F m))`. -/
theorem chainComplexDiffRank_orderedSimplicialChainComplex_succ
    (K : AbstractSimplicialComplex ι) (F : Type v) [Field F] (m : ℕ) :
    chainComplexDiffRank (TauCeti.orderedSimplicialChainComplex K F) (m + 1) =
      Module.finrank F
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F m)) := by
  rw [chainComplexDiffRank, TauCeti.orderedSimplicialChainComplex_d]
  let e₁ : (TauCeti.orderedSimplicialChainComplex K F).X (m + 1) ≅
      ModuleCat.of F (TauCeti.OrderedSimplicialChain K F (m + 1)) :=
    eqToIso (TauCeti.orderedSimplicialChainComplex_X F (m + 1))
  let e₀ : (TauCeti.orderedSimplicialChainComplex K F).X m ≅
      ModuleCat.of F (TauCeti.OrderedSimplicialChain K F m) :=
    eqToIso (TauCeti.orderedSimplicialChainComplex_X F m)
  have hcomp :
      (eqToHom (TauCeti.orderedSimplicialChainComplex_X F (m + 1)) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) F m) ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X F m).symm).hom =
      e₀.inv.hom.comp ((TauCeti.OrderedSimplicialChain.boundary (K := K) F m).comp e₁.hom.hom) := by
    rfl
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp]
  have hsurj : LinearMap.range e₁.hom.hom = ⊤ :=
    LinearMap.range_eq_top.mpr e₁.toLinearEquiv.surjective
  rw [hsurj, Submodule.map_top]
  exact (Submodule.equivMapOfInjective e₀.inv.hom e₀.symm.toLinearEquiv.injective _).finrank_eq.symm

/-- `boundaryRank K F k` equals `chainComplexDiffRank` of the ordered simplicial chain complex. -/
theorem boundaryRank_eq_chainComplexDiffRank [Finite ι] (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] (k : ℕ) :
    boundaryRank K F k = chainComplexDiffRank (TauCeti.orderedSimplicialChainComplex K F) k := by
  classical
  cases k with
  | zero => rfl
  | succ m =>
    rw [boundaryRank, chainComplexDiffRank_orderedSimplicialChainComplex_succ]
    let : Fintype (AbstractSimplicialComplex.RealizationCell K (m + 1)) := Fintype.ofFinite _
    have hmat := toMatrix_boundary K F m
    have hrk := Matrix.rank_eq_finrank_range_toLin (boundaryMatrix K F m)
      (Finsupp.basisSingleOne) (Finsupp.basisSingleOne)
    rw [hrk, ← hmat, Matrix.toLin_toMatrix]

/-- Simplicial Betti number in degree `0`: `β_0 = n_0 - r_1` (`main.tex:487`). -/
theorem simplicialBetti_zero [Finite ι] (K : AbstractSimplicialComplex ι) (F : Type v) [Field F] :
    simplicialBetti K F 0 = simplexCount K 0 - boundaryRank K F 1 := by
  have : Module.Finite F ((TauCeti.orderedSimplicialChainComplex K F).X 0) :=
    finite_orderedSimplicialChainComplex_X K F 0
  rw [simplicialBetti, chainComplexBetti_zero, ← boundaryRank_eq_chainComplexDiffRank,
    TauCeti.orderedSimplicialChainComplex_X, finrank_orderedSimplicialChain]

/-- Simplicial Betti number in degree `k`: `β_k = n_k - r_k - r_{k+1}` (`main.tex:488`). -/
theorem simplicialBetti_eq_sub_boundaryRanks [Finite ι] (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] (k : ℕ) :
    simplicialBetti K F k =
      simplexCount K k - boundaryRank K F k - boundaryRank K F (k + 1) := by
  have : Module.Finite F ((TauCeti.orderedSimplicialChainComplex K F).X k) :=
    finite_orderedSimplicialChainComplex_X K F k
  rw [simplicialBetti, chainComplexBetti_eq_sub_diffRanks,
    ← boundaryRank_eq_chainComplexDiffRank, ← boundaryRank_eq_chainComplexDiffRank,
    TauCeti.orderedSimplicialChainComplex_X, finrank_orderedSimplicialChain]

/-- Exact additive form of simplicial rank--nullity: `β_k + r_k + r_{k+1} = n_k`. -/
theorem simplicialBetti_add_boundaryRanks [Finite ι] (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] (k : ℕ) :
    simplicialBetti K F k + boundaryRank K F k + boundaryRank K F (k + 1) = simplexCount K k := by
  have : Module.Finite F ((TauCeti.orderedSimplicialChainComplex K F).X k) :=
    finite_orderedSimplicialChainComplex_X K F k
  rw [simplicialBetti, boundaryRank_eq_chainComplexDiffRank, boundaryRank_eq_chainComplexDiffRank,
    chainComplexBetti_add_diffRanks, TauCeti.orderedSimplicialChainComplex_X,
    finrank_orderedSimplicialChain]

/-- Simplicial Betti number in top dimension `d`: if `n_{d+1} = 0`, then `β_d = n_d - r_d`
(`main.tex:489`). -/
theorem simplicialBetti_top [Finite ι] (K : AbstractSimplicialComplex ι) (F : Type v) [Field F]
    (d : ℕ) (htop : simplexCount K (d + 1) = 0) :
    simplicialBetti K F d = simplexCount K d - boundaryRank K F d := by
  have : Module.Finite F ((TauCeti.orderedSimplicialChainComplex K F).X d) :=
    finite_orderedSimplicialChainComplex_X K F d
  have : Module.Finite F ((TauCeti.orderedSimplicialChainComplex K F).X (d + 1)) :=
    finite_orderedSimplicialChainComplex_X K F (d + 1)
  have hfin_top : Module.finrank F ((TauCeti.orderedSimplicialChainComplex K F).X (d + 1)) = 0 := by
    rw [TauCeti.orderedSimplicialChainComplex_X, finrank_orderedSimplicialChain, htop]
  rw [simplicialBetti, chainComplexBetti_top _ d hfin_top, ← boundaryRank_eq_chainComplexDiffRank,
    TauCeti.orderedSimplicialChainComplex_X, finrank_orderedSimplicialChain]

omit [LinearOrder ι] in
/-- Simplicial Euler characteristic `χ(K) = ∑_{k=0}^d (-1)^k n_k` up to dimension `d`. -/
def eulerCharacteristic (K : AbstractSimplicialComplex ι) (d : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (simplexCount K k : ℤ)

omit [LinearOrder ι] in
/-- In dimension `0`, the Euler characteristic equals the vertex count `n_0`. -/
@[simp]
theorem eulerCharacteristic_zero (K : AbstractSimplicialComplex ι) :
    eulerCharacteristic K 0 = (simplexCount K 0 : ℤ) := by
  simp [eulerCharacteristic]

omit [LinearOrder ι] in
/-- Dimension recursion for the simplicial Euler characteristic. -/
theorem eulerCharacteristic_succ (K : AbstractSimplicialComplex ι) (d : ℕ) :
    eulerCharacteristic K (d + 1) =
      eulerCharacteristic K d + (-1 : ℤ) ^ (d + 1) * (simplexCount K (d + 1) : ℤ) := by
  simp only [eulerCharacteristic, Finset.sum_range_succ]

/-- **Simplicial Euler--Poincaré formula**: if `K` has no `(d + 1)`-simplices, then
`χ(K) = ∑_{k=0}^d (-1)^k β_k(K; F)`. -/
theorem eulerCharacteristic_eq_alternating_betti [Finite ι] (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] (d : ℕ) (htop : simplexCount K (d + 1) = 0) :
    eulerCharacteristic K d =
      ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (simplicialBetti K F k : ℤ) := by
  have hfin_top : Module.finrank F ((TauCeti.orderedSimplicialChainComplex K F).X (d + 1)) = 0 := by
    rw [TauCeti.orderedSimplicialChainComplex_X, finrank_orderedSimplicialChain, htop]
  have hep := chainComplex_eulerPoincare (TauCeti.orderedSimplicialChainComplex K F) d
    (fun k _ => finite_orderedSimplicialChainComplex_X K F k) hfin_top
  rw [eulerCharacteristic]
  have hterm :
      ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (simplexCount K k : ℤ) =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ k *
            (Module.finrank F ((TauCeti.orderedSimplicialChainComplex K F).X k) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TauCeti.orderedSimplicialChainComplex_X]
    congr 2
    exact (finrank_orderedSimplicialChain K F k).symm
  rw [hterm, hep]
  rfl

/-- Number of nonzero entries in `boundaryMatrix K R k` equals `(k + 2) * n_{k+1}` (`main.tex:663`).
Every `(k+1)`-simplex has exactly `k + 2` codimension-1 faces. -/
theorem boundaryMatrix_nnz (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    [Nontrivial R] (k : ℕ)
    [Fintype (AbstractSimplicialComplex.RealizationCell K (k + 1))] :
    ∑ σ : AbstractSimplicialComplex.RealizationCell K (k + 1),
      (TauCeti.OrderedSimplicialChain.boundaryCell R σ).support.card =
        simplexCount K (k + 1) * (k + 2) := by
  have hcard : ∀ σ : AbstractSimplicialComplex.RealizationCell K (k + 1),
      (TauCeti.OrderedSimplicialChain.boundaryCell R σ).support.card = k + 2 := fun σ => by
    rw [TauCeti.OrderedSimplicialChain.support_boundaryCell,
      Finset.card_image_of_injective _ σ.face_injective, Finset.card_univ, Fintype.card_fin]
  simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul, simplexCount,
    Nat.card_eq_fintype_card]

/-! ### 1-Skeleton and Zeroth Betti Number (`main.tex:614`, `main.tex:653`) -/

/-- The 1-skeleton simple graph of an `AbstractSimplicialComplex`: distinct vertices `u, v` are
adjacent iff `{u, v}` is a 1-simplex of `K`. -/
def oneSkeleton (K : AbstractSimplicialComplex ι) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ ({u, v} : Finset ι) ∈ K
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization of `oneSkeleton K`: distinct vertices forming a `1`-simplex. -/
theorem oneSkeleton_adj_iff (K : AbstractSimplicialComplex ι) (u v : ι) :
    (oneSkeleton K).Adj u v ↔ u ≠ v ∧ ({u, v} : Finset ι) ∈ K :=
  Iff.rfl

/-- Every 1-simplex `e` of `K` joins its two endpoints in `oneSkeleton K`. -/
private theorem edge_adj_oneSkeleton {K : AbstractSimplicialComplex ι}
    (e : AbstractSimplicialComplex.RealizationCell K 1) :
    (oneSkeleton K).Adj (e.vertexEmbedding 0) (e.vertexEmbedding 1) := by
  refine ⟨fun h => by simpa using e.vertexEmbedding.injective h, ?_⟩
  have hpair : ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Finset ι) = e.1.1 := by
    rw [← e.image_vertexEmbedding]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [hpair]
  exact e.1.2

/-- The connected-component augmentation linear map
`C_0(K; F) → (ConnectedComponent (oneSkeleton K) → F)` summing coefficients per component. -/
private def componentSumMap (K : AbstractSimplicialComplex ι) (F : Type v) [Field F] :
    TauCeti.OrderedSimplicialChain K F 0 →ₗ[F] ((oneSkeleton K).ConnectedComponent → F) :=
  let _ := Classical.decEq (oneSkeleton K).ConnectedComponent
  Finsupp.linearCombination F fun c =>
    Pi.single ((oneSkeleton K).connectedComponentMk (c.vertexEmbedding 0)) (1 : F)

private theorem connectedComponentMk_surj (K : AbstractSimplicialComplex ι) :
    Function.Surjective (oneSkeleton K).connectedComponentMk :=
  Quot.exists_rep

private theorem componentSumMap_surjective (K : AbstractSimplicialComplex ι) (F : Type v)
    [Field F] [Finite ι] :
    Function.Surjective (componentSumMap K F) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype (oneSkeleton K).ConnectedComponent := Fintype.ofFinite _
  intro g
  choose rep hrep using connectedComponentMk_surj K
  refine ⟨∑ C : (oneSkeleton K).ConnectedComponent,
    Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K (rep C)) (g C), ?_⟩
  ext C
  simp only [map_sum, componentSumMap, Finsupp.linearCombination_single,
    AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single C]
  · simp [hrep C]
  · intro D _ hDC
    rw [hrep D]
    simp [Pi.single_eq_of_ne (Ne.symm hDC)]
  · intro h
    exact (h (Finset.mem_univ C)).elim

private theorem boundary_zero_single_eq (K : AbstractSimplicialComplex ι) (F : Type v) [Field F]
    (e : AbstractSimplicialComplex.RealizationCell K 1) :
    TauCeti.OrderedSimplicialChain.boundary (K := K) F 0 (Finsupp.single e 1) =
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K (e.vertexEmbedding 1)) 1 -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K (e.vertexEmbedding 0))
          1 := by
  rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two]
  have hf0 : e.face 0 =
      AbstractSimplicialComplex.RealizationCell.vertex K (e.vertexEmbedding 1) := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    rw [AbstractSimplicialComplex.RealizationCell.face_val,
      AbstractSimplicialComplex.RealizationCell.vertex_val, ← e.image_vertexEmbedding]
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, i, rfl⟩
      fin_cases i
      · exact (hne rfl).elim
      · rfl
    · rintro rfl
      exact ⟨fun h => by simpa using e.vertexEmbedding.injective h.symm, 1, rfl⟩
  have hf1 : e.face 1 =
      AbstractSimplicialComplex.RealizationCell.vertex K (e.vertexEmbedding 0) := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    rw [AbstractSimplicialComplex.RealizationCell.face_val,
      AbstractSimplicialComplex.RealizationCell.vertex_val, ← e.image_vertexEmbedding]
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, i, rfl⟩
      fin_cases i
      · rfl
      · exact (hne rfl).elim
    · rintro rfl
      exact ⟨fun h => by simpa using e.vertexEmbedding.injective h, 0, rfl⟩
  rw [hf0, hf1]
  simp [sub_eq_add_neg]

private theorem single_sub_single_mem_range_of_adj (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] {u v : ι} (hadj : (oneSkeleton K).Adj u v) :
    Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K u) (1 : F) -
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v) 1 ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F 0) := by
  have hcard : ({u, v} : Finset ι).card = 2 := Finset.card_pair hadj.1
  let e : AbstractSimplicialComplex.RealizationCell K 1 := ⟨⟨{u, v}, hadj.2⟩, hcard⟩
  have hmem0 : e.vertexEmbedding 0 ∈ ({u, v} : Finset ι) := e.vertexEmbedding_mem 0
  have hmem1 : e.vertexEmbedding 1 ∈ ({u, v} : Finset ι) := e.vertexEmbedding_mem 1
  have hlt : e.vertexEmbedding 0 < e.vertexEmbedding 1 := e.strictMono_vertexEmbedding (by decide)
  rcases Finset.mem_insert.mp hmem0 with h0 | h0
  · rcases Finset.mem_insert.mp hmem1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hlt.ne
    · have h1' : e.vertexEmbedding 1 = v := Finset.mem_singleton.mp h1
      refine ⟨-Finsupp.single e 1, ?_⟩
      rw [map_neg, boundary_zero_single_eq, h0, h1']
      abel
  · have h0' : e.vertexEmbedding 0 = v := Finset.mem_singleton.mp h0
    rcases Finset.mem_insert.mp hmem1 with h1 | h1
    · refine ⟨Finsupp.single e 1, ?_⟩
      rw [boundary_zero_single_eq, h0', h1]
    · exact absurd (h0'.trans (Finset.mem_singleton.mp h1).symm) hlt.ne

private theorem single_sub_single_mem_range_of_reachable (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] {u v : ι} (hreach : (oneSkeleton K).Reachable u v) :
    Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K u) (1 : F) -
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v) 1 ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F 0) := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | @cons a b c hab _ ih =>
    have hstep := single_sub_single_mem_range_of_adj K F hab
    have hadd := Submodule.add_mem _ hstep ih
    simpa [sub_add_sub_cancel] using hadd

private theorem ker_componentSumMap_eq_range_boundary (K : AbstractSimplicialComplex ι)
    (F : Type v) [Field F] :
    LinearMap.ker (componentSumMap K F) =
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F 0) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    choose rep hrep using connectedComponentMk_surj K
    have hdecomp : x = ∑ c ∈ x.support, x c • Finsupp.single c (1 : F) := by
      conv_lhs => rw [← Finsupp.sum_single x]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hzero : ∑ c ∈ x.support,
        x c • Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K
          (rep ((oneSkeleton K).connectedComponentMk (c.vertexEmbedding 0)))) (1 : F) = 0 := by
      ext d
      rw [Finsupp.finsetSum_apply, Finsupp.zero_apply]
      by_cases hd : ∃ C : (oneSkeleton K).ConnectedComponent,
          d = AbstractSimplicialComplex.RealizationCell.vertex K (rep C)
      · obtain ⟨C, rfl⟩ := hd
        have hC := congrFun hx C
        simp only [componentSumMap, Pi.zero_apply] at hC
        rw [hdecomp, map_sum] at hC
        simp only [map_smul, Finsupp.linearCombination_single, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hC
        rw [← hC]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases heq : (oneSkeleton K).connectedComponentMk (c.vertexEmbedding 0) = C
        · simp [heq]
        · have hne : AbstractSimplicialComplex.RealizationCell.vertex K
              (rep ((oneSkeleton K).connectedComponentMk (c.vertexEmbedding 0))) ≠
              AbstractSimplicialComplex.RealizationCell.vertex K (rep C) := by
            intro h
            have hval := congrArg (fun a => a.1.1) h
            simp only [AbstractSimplicialComplex.RealizationCell.vertex_val,
              Finset.singleton_inj] at hval
            have := congrArg (oneSkeleton K).connectedComponentMk hval
            rw [hrep, hrep] at this
            exact heq this
          simp [Pi.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne hne.symm]
      · refine Finset.sum_eq_zero fun c _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        have hne : AbstractSimplicialComplex.RealizationCell.vertex K
            (rep ((oneSkeleton K).connectedComponentMk (c.vertexEmbedding 0))) ≠ d := by
          intro h
          exact hd ⟨_, h.symm⟩
        rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    have hdiff : x = ∑ c ∈ x.support, x c • (Finsupp.single c (1 : F) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K
          (rep ((oneSkeleton K).connectedComponentMk (c.vertexEmbedding 0)))) 1) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
      exact hdecomp
    rw [hdiff]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    have hc : c = AbstractSimplicialComplex.RealizationCell.vertex K (c.vertexEmbedding 0) :=
      c.eq_vertex
    have hreach : (oneSkeleton K).Reachable (c.vertexEmbedding 0)
        (rep ((oneSkeleton K).connectedComponentMk (c.vertexEmbedding 0))) := by
      rw [← SimpleGraph.ConnectedComponent.eq, hrep]
    have hmem := single_sub_single_mem_range_of_reachable K F hreach
    rwa [← hc] at hmem
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    refine Finsupp.induction_linear y (by simp) (fun a b ha hb => by simp [ha, hb]) fun e r => ?_
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
      boundary_zero_single_eq, map_sub, componentSumMap, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    have heq : (oneSkeleton K).connectedComponentMk (e.vertexEmbedding 1) =
        (oneSkeleton K).connectedComponentMk (e.vertexEmbedding 0) :=
      (SimpleGraph.ConnectedComponent.eq.mpr (edge_adj_oneSkeleton e).reachable).symm
    simp only [AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex, heq, one_smul,
      sub_self, smul_zero]

/-- The `0`-th Betti number `β_0(K; F)` equals the number of connected components of the
1-skeleton `oneSkeleton K` (`main.tex:396`). -/
theorem simplicialBetti_zero_eq_card_connectedComponent [Finite ι]
    (K : AbstractSimplicialComplex ι) (F : Type v) [Field F] :
    simplicialBetti K F 0 = Nat.card (oneSkeleton K).ConnectedComponent := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype (oneSkeleton K).ConnectedComponent := Fintype.ofFinite _
  have : Fintype (AbstractSimplicialComplex.RealizationCell K 0) := Fintype.ofFinite _
  have : Module.Finite F (TauCeti.OrderedSimplicialChain K F 0) :=
    Module.Finite.of_basis Finsupp.basisSingleOne
  have h1 := LinearMap.finrank_range_add_finrank_ker (componentSumMap K F)
  have hsurj : LinearMap.range (componentSumMap K F) = ⊤ :=
    LinearMap.range_eq_top.mpr (componentSumMap_surjective K F)
  rw [hsurj, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Module.finrank_self, mul_one, ker_componentSumMap_eq_range_boundary,
    finrank_orderedSimplicialChain] at h1
  have h2 := simplicialBetti_add_boundaryRanks K F 0
  rw [boundaryRank_zero, add_zero] at h2
  have hr1 : boundaryRank K F 1 =
      Module.finrank F
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F 0)) := by
    rw [boundaryRank_eq_chainComplexDiffRank,
      chainComplexDiffRank_orderedSimplicialChainComplex_succ]
  rw [hr1] at h2
  rw [Nat.card_eq_fintype_card]
  omega

/-- If `K` is connected (`(oneSkeleton K).Connected`), then `β_0(K; F) = 1`
(`main.tex:614`, `main.tex:653`). -/
theorem simplicialBetti_zero_eq_one_of_connected [Finite ι]
    (K : AbstractSimplicialComplex ι) (F : Type v) [Field F]
    (hconn : (oneSkeleton K).Connected) :
    simplicialBetti K F 0 = 1 := by
  rw [simplicialBetti_zero_eq_card_connectedComponent]
  have : Nonempty (oneSkeleton K).ConnectedComponent :=
    ⟨(oneSkeleton K).connectedComponentMk hconn.nonempty.some⟩
  have : Subsingleton (oneSkeleton K).ConnectedComponent :=
    ⟨fun C D => by
      obtain ⟨u, rfl⟩ := connectedComponentMk_surj K C
      obtain ⟨v, rfl⟩ := connectedComponentMk_surj K D
      exact SimpleGraph.ConnectedComponent.eq.mpr (hconn u v)⟩
  exact Nat.card_unique

end SimplicialComplex

end Papers.arxiv_2508_14429
