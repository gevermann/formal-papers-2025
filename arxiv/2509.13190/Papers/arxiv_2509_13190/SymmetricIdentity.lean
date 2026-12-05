module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Roichman, "A note on polynomials for
   character degrees", arXiv:2509.13190 (v1), https://arxiv.org/abs/2509.13190. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
public import PaperLib.RepresentationTheory.Symmetric.SkewCharacter
public import Papers.arxiv_2509_13190.Defs

import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Symmetric Function Identity and the Cohen--Zemel Character Degree Formula

This module formalizes Yuval Roichman's algebraic proof of the symmetric function expansion for
row-prepended Schur functions $s_{(n, \lambda)}$ and deduces the Cohen--Zemel alternating binomial
formula for the character degrees $f^{(n, \lambda)} = \chi^{(n, \lambda)}(1)$ of the symmetric
group $S_{n + k}$.

Given a partition $\lambda = (\lambda_1, \dots, \lambda_t) \vdash k$ and an integer
$n \ge \lambda_1$, Laplace expansion along the initial row of the $(t + 1) \times (t + 1)$
Jacobi--Trudi matrix of $(n, \lambda)$ expresses $s_{(n, \lambda)}$ as an alternating sum of
products $s_{(n + j)}\, s_{\lambda / (1^j)}$, because deleting row $0$ and column $j$ produces the
$t \times t$ skew Jacobi--Trudi matrix of $\lambda / (1^j)$. Applying the inverse of the stable
Frobenius characteristic map yields the induced character decomposition of $\chi^{(n, \lambda)}$
(in both outer-induction factor orders), and evaluating at the identity permutation yields the
Cohen--Zemel formula in both character-theoretic and standard Young tableau forms.

## Main declarations

* `Papers.«arxiv-2509.13190».jacobiTrudi_submatrix_prependPart_eq`: entrywise identification of the
  `(0, j)` submatrix of the Jacobi--Trudi matrix of `(n, λ)` with the skew Jacobi--Trudi matrix of
  `λ / (1^j)`.
* `Papers.«arxiv-2509.13190».det_jacobiTrudi_submatrix_prependPart_eq_skewSchurPoly`: equality of
  the `(0, j)` Jacobi--Trudi minor of `(n, λ)` with the skew Schur polynomial `s_{λ / (1^j)}`.
* `Papers.«arxiv-2509.13190».schurPoly_prependPart_eq_sum`: finite-alphabet Schur polynomial
  expansion $s_{(n, \lambda)} = \sum_{j = 0}^t (-1)^j s_{(n + j)}\, s_{\lambda / (1^j)}$.
* `Papers.«arxiv-2509.13190».of_stableSchur_prependPart_eq_sum`: graded symmetric-function
  expansion in `TauCeti.SymmetricFunction R`.
* `Papers.«arxiv-2509.13190».spechtChar_prependPart_eq_sum`,
  `Papers.«arxiv-2509.13190».spechtChar_prependPart_eq_sum_swap`: symmetric-group character
  decompositions of $\chi^{(n, \lambda)}$ on $S_{n + k}$ in both outer-induction factor orders.
* `Papers.«arxiv-2509.13190».outerIndProd_apply_one`,
  `Papers.«arxiv-2509.13190».outerIndProd_skewSpechtClassFunction_apply_one`: evaluation of outer
  induction products at the identity permutation.
* `Papers.«arxiv-2509.13190».cohen_zemel_spechtChar_one`,
  `Papers.«arxiv-2509.13190».cohen_zemel_standardCount`: the Cohen--Zemel formula for
  $\chi^{(n, \lambda)}(1)$ and $|\mathrm{SYT}(n, \lambda)|$.
* `Papers.«arxiv-2509.13190».cohen_zemel_singletonSecondRow_one_two`: concrete degree-`5`
  verification for $\lambda = (2, 1) \vdash 3$ and $n = 2$, where
  $(n, \lambda) = (2, 2, 1) \vdash 5$.

## Source correspondence

* Cohen--Zemel character degree formula (`\label{thm:CZ}`):
  `Note_on_Rasala_polynomials_250915.tex`, lines 171--178 and
  231--243 (`arXiv:2509.13190v1`).
* Symmetric function identity (`\label{thm:main}`, `\label{eq:main}`) and Jacobi--Trudi minor
  identification:
  `Note_on_Rasala_polynomials_250915.tex`, lines 189--224
  (`arXiv:2509.13190v1`).
* Induced character identity (`\label{eq:ch}`; note line 236 writes superscript $S_n$ as shorthand
  for $S_{n + k}$, matching the explicit $S_{n + k}$ superscript on line 424):
  `Note_on_Rasala_polynomials_250915.tex`, lines 231--237
  (`arXiv:2509.13190v1`).
* Identity evaluation of outer-induced skew characters:
  `Note_on_Rasala_polynomials_250915.tex`, lines 238--241
  (`arXiv:2509.13190v1`).
-/

public section

namespace Papers.arxiv_2509_13190

open Finset MvPolynomial

/-! ### Jacobi--Trudi minor identification for row-prepended partitions -/

/-- Deleting row `0` and column `j` from the `(ℓ(λ) + 1) × (ℓ(λ) + 1)` Jacobi--Trudi matrix of the
row-prepended partition `(n, λ)` yields entry-for-entry the `ℓ(λ) × ℓ(λ)` skew Jacobi--Trudi matrix
of `λ / (1^j)` (in the 0-indexed matrix convention corresponding to the first-row minor of the
Jacobi--Trudi matrix of `(n, λ)`). -/
theorem jacobiTrudi_submatrix_prependPart_eq (N : ℕ) (R : Type*) [CommRing R] {k : ℕ}
    (lam : k.Partition) (n : ℕ) (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n)
    (j : Fin (lam.parts.card + 1)) :
    (Matrix.of fun i c : Fin (lam.parts.card + 1) ↦
        TauCeti.hsymmInt (Fin N) R
          (((YoungDiagram.ofPartition (prependPart n lam hn)).rowLen i : ℤ) -
            (i : ℕ) + (c : ℕ))).submatrix
      Fin.succ j.succAbove =
      Matrix.of fun r c : Fin lam.parts.card ↦
        TauCeti.hsymmInt (Fin N) R
          (((YoungDiagram.ofPartition lam).rowLen r : ℤ) - (r : ℕ) -
            (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)).rowLen c : ℤ) -
              (c : ℕ))) := by
  ext r c : 1
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, ofPartition_prependPart,
    rowLen_prependRowDiagram_succ, rowLen_ofPartition_ones]
  apply congrArg (TauCeti.hsymmInt (Fin N) R)
  by_cases hcj : (c : ℕ) < (j : ℕ)
  · rw [Fin.succAbove_of_castSucc_lt j c (Fin.lt_def.mpr hcj), ite_eq_left hcj, Fin.val_castSucc]
    push_cast
    ring
  · rw [Fin.succAbove_of_le_castSucc j c (Fin.le_def.mpr (Nat.not_lt.mp hcj)),
      ite_eq_right hcj, Fin.val_succ]
    push_cast
    ring

/-- The `(0, j)` minor of the `(ℓ(λ) + 1) × (ℓ(λ) + 1)` Jacobi--Trudi matrix of `(n, λ)` equals
the finite-alphabet skew Schur polynomial `s_{λ / (1^j)}` over any commutative ring `R`. -/
theorem det_jacobiTrudi_submatrix_prependPart_eq_skewSchurPoly (N : ℕ) (R : Type*) [CommRing R]
    {k : ℕ} (lam : k.Partition) (n : ℕ) (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n)
    (j : Fin (lam.parts.card + 1)) :
    ((Matrix.of fun i c : Fin (lam.parts.card + 1) ↦
        TauCeti.hsymmInt (Fin N) R
          (((YoungDiagram.ofPartition (prependPart n lam hn)).rowLen i : ℤ) -
            (i : ℕ) + (c : ℕ))).submatrix
      Fin.succ j.succAbove).det =
      TauCeti.skewSchurPoly N R
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
        (YoungDiagram.ofPartition lam) := by
  have hinner : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (j : ℕ))).colLen 0 ≤
      lam.parts.card := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
    exact Nat.lt_succ_iff.mp j.isLt
  have houter : (YoungDiagram.ofPartition lam).colLen 0 ≤ lam.parts.card := by
    rw [YoungDiagram.colLen_zero_ofPartition]
  rw [jacobiTrudi_submatrix_prependPart_eq,
    ← TauCeti.skewSchurPoly_eq_det_hsymmInt N R _ _ hinner houter]

/-! ### Finite-alphabet and stable Schur function identities -/

/-- For every partition `λ ⊢ k` and `n ≥ λ₁`, the Schur polynomial of `(n, λ)` in `N` variables
over any commutative ring `R` expands as
`∑_{j = 0}^{ℓ(λ)} (-1)^j • (s_{(n + j)} * s_{λ / (1^j)})`. -/
theorem schurPoly_prependPart_eq_sum (N : ℕ) (R : Type*) [CommRing R] {k : ℕ}
    (lam : k.Partition) (n : ℕ) (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) :
    TauCeti.schurPoly (Fin N) R (prependPart n lam hn) =
      ∑ j ∈ Finset.range (lam.parts.card + 1),
        (-1 : ℤ) ^ j •
          (TauCeti.schurPoly (Fin N) R (Nat.Partition.indiscrete (n + j)) *
            TauCeti.skewSchurPoly N R
              (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
              (YoungDiagram.ofPartition lam)) := by
  have hcol : (YoungDiagram.ofPartition (prependPart n lam hn)).colLen 0 ≤
      lam.parts.card + 1 := by
    rw [ofPartition_prependPart]
    exact (colLen_zero_prependRowDiagram_le n (YoungDiagram.ofPartition lam) hn).trans
      (by rw [YoungDiagram.colLen_zero_ofPartition])
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
    TauCeti.diagramSchurPoly_eq_det_hsymmInt N _ hcol, Matrix.det_succ_row_zero,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [det_jacobiTrudi_submatrix_prependPart_eq_skewSchurPoly, Matrix.of_apply, Fin.val_zero,
    ofPartition_prependPart, rowLen_prependRowDiagram_zero]
  have hidx : (n : ℤ) - (0 : ℕ) + (j : ℕ) = ((n + (j : ℕ) : ℕ) : ℤ) := by omega
  rw [hidx, TauCeti.hsymmInt_natCast, ← TauCeti.schurPoly_indiscrete (σ := Fin N) (R := R),
    zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]

/-- Graded symmetric-function identity in `TauCeti.SymmetricFunction R`: over any commutative
ring `R`, the Schur function of `(n, λ)` equals
`∑_{j = 0}^{ℓ(λ)} (-1)^j • (s_{(n + j)} * s_{λ / (1^j)})`. -/
theorem of_stableSchur_prependPart_eq_sum (R : Type*) [CommRing R] {k : ℕ}
    (lam : k.Partition) (n : ℕ) (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) :
    DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m) (n + k)
        (TauCeti.stableSchur R (prependPart n lam hn)) =
      ∑ j ∈ Finset.range (lam.parts.card + 1),
        (-1 : ℤ) ^ j •
          (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m) (n + j)
              (TauCeti.stableSchur R (Nat.Partition.indiscrete (n + j))) *
            DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m)
              ((YoungDiagram.ofPartition lam).card -
                (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)).card)
              (TauCeti.stableSkewSchur R
                (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
                (YoungDiagram.ofPartition lam))) := by
  apply TauCeti.SymmetricFunction.ext_specialization
  intro N
  rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
    schurPoly_prependPart_eq_sum N R lam n hn, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_mul, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableSchur,
    TauCeti.SymmetricFunction.specialization_of_stableSkewSchur]

/-! ### Frobenius characteristic and induced symmetric-group character identities -/

private lemma stableFrobeniusCharacteristic_injective (N : ℕ) :
    Function.Injective (TauCeti.stableFrobeniusCharacteristic N) := by
  intro f₁ f₂ h
  rw [TauCeti.stableFrobeniusCharacteristic_apply,
    TauCeti.stableFrobeniusCharacteristic_apply] at h
  have hN := DFunLike.congr_fun h N
  rw [DirectSum.of_eq_same, DirectSum.of_eq_same] at hN
  exact (TauCeti.stableFrobeniusCharacteristicHomogeneous N).injective hN

private def reindexClassFunction {N m : ℕ} (h : N = m)
    (g : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin m))) :
    TauCeti.ClassFunction ℂ (Equiv.Perm (Fin N)) where
  val π := g.1 ((finCongr h).permCongr π)
  property := by
    subst h
    have heq : (fun π : Equiv.Perm (Fin N) ↦ g.1 ((finCongr rfl).permCongr π)) = g.1 :=
      funext fun π ↦ congrArg g.1 (Equiv.ext fun _ ↦ rfl)
    rw [heq]
    exact g.2

private lemma reindexClassFunction_apply {N m : ℕ} (h : N = m)
    (g : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin m))) (π : Equiv.Perm (Fin N)) :
    (reindexClassFunction h g).1 π = g.1 ((finCongr h).permCongr π) :=
  (rfl)

private lemma stableFrobeniusCharacteristic_reindexClassFunction {N m : ℕ} (h : N = m)
    (g : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin m))) :
    TauCeti.stableFrobeniusCharacteristic N (reindexClassFunction h g) =
      TauCeti.stableFrobeniusCharacteristic m g := by
  subst h
  congr 1

private lemma map_complex_map_int_spechtModule {m : ℕ} (ν : m.Partition) :
    TauCeti.ClassFunction.map (Int.castRingHom ℂ)
        (TauCeti.ClassFunction.map (Int.castRingHom ℤ)
          (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) ν))) =
      TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ ν).ρ := by
  ext σ
  rw [TauCeti.ClassFunction.map_apply, TauCeti.ClassFunction.map_apply,
    FDRep.intClassFunction_apply, eq_intCast, eq_intCast, Int.cast_id, ← TauCeti.spechtChar_def,
    ← TauCeti.character_spechtModuleℂ_intCast, TauCeti.ClassFunction.ofCharacter_apply,
    FDRep.character_ρ]

private lemma outerIndProd_int_comm_apply {N a b : ℕ} (hab : N = a + b) (hba : N = b + a)
    (f : TauCeti.ClassFunction ℤ (Equiv.Perm (Fin a)))
    (g : TauCeti.ClassFunction ℤ (Equiv.Perm (Fin b))) (π : Equiv.Perm (Fin N)) :
    (TauCeti.ClassFunction.outerIndProd f g).1 ((finCongr hab).permCongr π) =
      (TauCeti.ClassFunction.outerIndProd g f).1 ((finCongr hba).permCongr π) := by
  refine Int.cast_injective (α := ℂ) ?_
  let fℂ := TauCeti.ClassFunction.map (Int.castRingHom ℂ) f
  let gℂ := TauCeti.ClassFunction.map (Int.castRingHom ℂ) g
  have hcf : reindexClassFunction hab (TauCeti.ClassFunction.outerIndProd fℂ gℂ) =
      reindexClassFunction hba (TauCeti.ClassFunction.outerIndProd gℂ fℂ) := by
    apply stableFrobeniusCharacteristic_injective N
    rw [stableFrobeniusCharacteristic_reindexClassFunction,
      stableFrobeniusCharacteristic_reindexClassFunction,
      TauCeti.stableFrobeniusCharacteristic_outerIndProd,
      TauCeti.stableFrobeniusCharacteristic_outerIndProd, mul_comm]
  have hev := congrArg (fun u : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin N)) ↦ u.1 π) hcf
  simpa [reindexClassFunction_apply, fℂ, gℂ, ← TauCeti.ClassFunction.map_outerIndProd,
    TauCeti.ClassFunction.map_apply] using hev

/-- Pointwise symmetric-group character identity for the row-prepended partition `(n, λ) ⊢ n + k`:
for every permutation `π ∈ S_{n + k}`, `χ^{(n, λ)}(π)` equals the alternating sum over
`0 ≤ j ≤ ℓ(λ)` of the outer induction product `(χ^{(n + j)} ⊠ χ^{λ / (1^j)})↑` from
`S_{n + j} × S_{k - j}` to `S_{n + k}` (the induction target group is `S_{n + k}`, written in
shorthand with superscript `S_n` in the source display equation). -/
theorem spechtChar_prependPart_eq_sum {k : ℕ} (lam : k.Partition) (n : ℕ)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n)
    (π : Equiv.Perm (Fin (n + k))) :
    TauCeti.spechtChar (prependPart n lam hn) π =
      ∑ j ∈ (Finset.range (lam.parts.card + 1)).attach,
        (-1 : ℤ) ^ j.1 *
          (TauCeti.ClassFunction.outerIndProd
            (TauCeti.ClassFunction.map (Int.castRingHom ℤ)
              (FDRep.intClassFunction
                (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete (n + j.1)))))
            (YoungDiagram.skewSpechtClassFunction ℤ
              (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j.1))
              (YoungDiagram.ofPartition lam))).1
            ((finCongr (by
              have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
              have hjk := le_of_le_parts_card lam hj
              simp; omega)).permCongr π) := by
  refine Int.cast_injective (α := ℂ) ?_
  have hdeg (j : {x // x ∈ Finset.range (lam.parts.card + 1)}) :
      n + k = (n + j.1) +
        ((YoungDiagram.ofPartition lam).card -
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j.1)).card) := by
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
    have hjk := le_of_le_parts_card lam hj
    simp
    omega
  let term (j : {x // x ∈ Finset.range (lam.parts.card + 1)}) :
      TauCeti.ClassFunction ℂ (Equiv.Perm (Fin (n + k))) :=
    reindexClassFunction (hdeg j)
      (TauCeti.ClassFunction.outerIndProd
        (TauCeti.ClassFunction.ofCharacter
          (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete (n + j.1))).ρ)
        (YoungDiagram.skewSpechtClassFunction ℂ
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j.1))
          (YoungDiagram.ofPartition lam)))
  have hcf :
      TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ (prependPart n lam hn)).ρ =
        ∑ j ∈ (Finset.range (lam.parts.card + 1)).attach, (-1 : ℤ) ^ j.1 • term j := by
    apply stableFrobeniusCharacteristic_injective (n + k)
    rw [TauCeti.stableFrobeniusCharacteristic_spechtCharacter,
      of_stableSchur_prependPart_eq_sum ℂ lam n hn, map_sum,
      ← Finset.sum_attach (Finset.range (lam.parts.card + 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul_of_tower, stableFrobeniusCharacteristic_reindexClassFunction,
      TauCeti.stableFrobeniusCharacteristic_outerIndProd,
      TauCeti.stableFrobeniusCharacteristic_spechtCharacter,
      YoungDiagram.stableFrobeniusCharacteristic_skewSpechtClassFunction]
  have hev := congrArg (fun u : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin (n + k))) ↦ u.1 π) hcf
  rw [TauCeti.ClassFunction.ofCharacter_apply, FDRep.character_ρ,
    TauCeti.character_spechtModuleℂ_intCast, Submodule.coe_sum, Finset.sum_apply] at hev
  rw [hev, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmap :
      TauCeti.ClassFunction.map (Int.castRingHom ℂ)
        (TauCeti.ClassFunction.outerIndProd
          (TauCeti.ClassFunction.map (Int.castRingHom ℤ)
            (FDRep.intClassFunction
              (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete (n + j.1)))))
          (YoungDiagram.skewSpechtClassFunction ℤ
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j.1))
            (YoungDiagram.ofPartition lam))) =
        TauCeti.ClassFunction.outerIndProd
          (TauCeti.ClassFunction.ofCharacter
            (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete (n + j.1))).ρ)
          (YoungDiagram.skewSpechtClassFunction ℂ
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j.1))
            (YoungDiagram.ofPartition lam)) := by
    rw [TauCeti.ClassFunction.map_outerIndProd, map_complex_map_int_spechtModule,
      YoungDiagram.map_skewSpechtClassFunction]
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, zsmul_eq_mul]
  dsimp only [term]
  rw [reindexClassFunction_apply, ← hmap, TauCeti.ClassFunction.map_apply, eq_intCast,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Commuted outer-induction form of the symmetric-group character identity for `(n, λ) ⊢ n + k`,
ordering the outer-induction factors as `χ^{λ / (1^j)} ⊠ χ^{(n + j)}` on `S_{k - j} × S_{n + j}`. -/
theorem spechtChar_prependPart_eq_sum_swap {k : ℕ} (lam : k.Partition) (n : ℕ)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n)
    (π : Equiv.Perm (Fin (n + k))) :
    TauCeti.spechtChar (prependPart n lam hn) π =
      ∑ j ∈ (Finset.range (lam.parts.card + 1)).attach,
        (-1 : ℤ) ^ j.1 *
          (TauCeti.ClassFunction.outerIndProd
            (YoungDiagram.skewSpechtClassFunction ℤ
              (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j.1))
              (YoungDiagram.ofPartition lam))
            (TauCeti.ClassFunction.map (Int.castRingHom ℤ)
              (FDRep.intClassFunction
                (TauCeti.spechtModule (R := ℚ) (Nat.Partition.indiscrete (n + j.1)))))).1
            ((finCongr (by
              have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
              have hjk := le_of_le_parts_card lam hj
              simp; omega)).permCongr π) := by
  rw [spechtChar_prependPart_eq_sum lam n hn π]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℤ) ^ j.1 * ·) ?_
  exact outerIndProd_int_comm_apply _ _ _ _ π

/-! ### Identity evaluation of outer induction and the Cohen--Zemel formula -/

private lemma natCard_quotient_finBlockSubgroup (m d : ℕ) :
    Nat.card (Equiv.Perm (Fin (m + d)) ⧸ Equiv.Perm.finBlockSubgroup m d) =
      (m + d).choose m := by
  let S := Equiv.Perm.finBlockSubgroup m d
  have hlag : Nat.card (Equiv.Perm (Fin (m + d)) ⧸ S) * Nat.card S =
      Nat.card (Equiv.Perm (Fin (m + d))) := by
    rw [mul_comm, ← Subgroup.card_mul_index S]
    rfl
  rw [Equiv.Perm.natCard_finBlockSubgroup, Nat.card_perm, Nat.card_fin] at hlag
  have hchoose : (m + d).choose m * (m.factorial * d.factorial) = (m + d).factorial := by
    have hdm := Nat.add_choose_mul_factorial_mul_factorial d m
    rw [add_comm d m] at hdm
    linarith
  exact Nat.mul_right_cancel
    (Nat.pos_of_ne_zero (mul_ne_zero m.factorial_ne_zero d.factorial_ne_zero))
    (hlag.trans hchoose.symm)

/-- Evaluating the outer induction product of `ψ ∈ CF_R(S_m)` and `φ ∈ CF_R(S_d)` at the identity
permutation `1 ∈ S_{m + d}` multiplies `ψ(1) * φ(1)` by the binomial coefficient
`Nat.choose (m + d) m`. -/
theorem outerIndProd_apply_one {R : Type*} [CommRing R] {m d : ℕ}
    (ψ : TauCeti.ClassFunction R (Equiv.Perm (Fin m)))
    (φ : TauCeti.ClassFunction R (Equiv.Perm (Fin d))) :
    (TauCeti.ClassFunction.outerIndProd ψ φ).1 1 =
      ((m + d).choose m : R) * ψ.1 1 * φ.1 1 := by
  classical
  let S := Equiv.Perm.finBlockSubgroup m d
  let f := TauCeti.ClassFunction.comap (Equiv.Perm.finSumPermRangeEquiv m d).symm.toMonoidHom
    (TauCeti.ClassFunction.externalProd ψ φ)
  rw [TauCeti.ClassFunction.outerIndProd_apply, Subgroup.indClassFun_apply]
  let _ : Fintype (Equiv.Perm (Fin (m + d)) ⧸ S) :=
    Fintype.ofFinite (Equiv.Perm (Fin (m + d)) ⧸ S)
  have hterm (t : Equiv.Perm (Fin (m + d)) ⧸ S) :
      (if h : (Quotient.out t)⁻¹ * 1 * Quotient.out t ∈ S then
        f.1 ⟨(Quotient.out t)⁻¹ * 1 * Quotient.out t, h⟩
      else 0) = ψ.1 1 * φ.1 1 := by
    have h1 : (Quotient.out t)⁻¹ * (1 : Equiv.Perm (Fin (m + d))) * Quotient.out t = 1 := by
      group
    simp only [h1, S.one_mem, dite_true]
    have hone : (⟨1, S.one_mem⟩ : S) = 1 := rfl
    rw [hone]
    simp [f]
  change (∑ t : Equiv.Perm (Fin (m + d)) ⧸ S,
      if h : (Quotient.out t)⁻¹ * 1 * Quotient.out t ∈ S then
        f.1 ⟨(Quotient.out t)⁻¹ * 1 * Quotient.out t, h⟩
      else 0) = _
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    natCard_quotient_finBlockSubgroup, nsmul_eq_mul, mul_assoc]

/-- Evaluating the outer induction product of two skew Specht class functions `χ^{ν / μ₁}` and
`χ^{τ / μ₂}` at the identity permutation gives `binom(|ν / μ₁| + |τ / μ₂|, |ν / μ₁|) *
χ^{ν / μ₁}(1) * χ^{τ / μ₂}(1)`. -/
theorem outerIndProd_skewSpechtClassFunction_apply_one (R : Type*) [CommRing R]
    (μ₁ ν μ₂ τ : YoungDiagram) :
    (TauCeti.ClassFunction.outerIndProd
        (YoungDiagram.skewSpechtClassFunction R μ₁ ν)
        (YoungDiagram.skewSpechtClassFunction R μ₂ τ)).1 1 =
      (((ν.card - μ₁.card + (τ.card - μ₂.card)).choose (ν.card - μ₁.card) : ℕ) : R) *
        (YoungDiagram.skewSpechtChar μ₁ ν 1 : R) *
        (YoungDiagram.skewSpechtChar μ₂ τ 1 : R) := by
  rw [outerIndProd_apply_one, YoungDiagram.skewSpechtClassFunction_apply,
    YoungDiagram.skewSpechtClassFunction_apply]

/-- The Cohen--Zemel character degree expansion: for every partition `λ ⊢ k` and `n ≥ λ₁`,
`χ^{(n, λ)}(1) = ∑_{j = 0}^{ℓ(λ)} (-1)^j * binom(n + k, k - j) * χ^{λ / (1^j)}(1)`. -/
theorem cohen_zemel_spechtChar_one {k : ℕ} (lam : k.Partition) (n : ℕ)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) :
    TauCeti.spechtChar (prependPart n lam hn) 1 =
      ∑ j ∈ Finset.range (lam.parts.card + 1),
        (-1 : ℤ) ^ j * ((n + k).choose (k - j) : ℤ) *
          YoungDiagram.skewSpechtChar
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
            (YoungDiagram.ofPartition lam) 1 := by
  rw [spechtChar_prependPart_eq_sum lam n hn 1,
    ← Finset.sum_attach (Finset.range (lam.parts.card + 1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 ≤ lam.parts.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
  have hjk : j.1 ≤ k := le_of_le_parts_card lam hj
  have hdeg : n + k = (n + j.1) +
      ((YoungDiagram.ofPartition lam).card -
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j.1)).card) := by
    simp
    omega
  have hchoose : (n + j.1 +
      ((YoungDiagram.ofPartition lam).card -
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j.1)).card)).choose (n + j.1) =
      (n + k).choose (k - j.1) := by
    rw [← hdeg]
    have hsub : n + k - (k - j.1) = n + j.1 := by omega
    rw [← hsub, Nat.choose_symm (by omega)]
  have hone : (finCongr hdeg).permCongr (1 : Equiv.Perm (Fin (n + k))) = 1 := by
    ext x
    simp
  rw [hone, outerIndProd_apply_one, hchoose, TauCeti.ClassFunction.map_apply,
    FDRep.intClassFunction_apply, eq_intCast, Int.cast_id, ← TauCeti.spechtChar_def,
    TauCeti.spechtChar_indiscrete, YoungDiagram.skewSpechtClassFunction_apply, Int.cast_id]
  ring

/-- Combinatorial standard Young tableau form of the Cohen--Zemel formula: for every partition
`λ ⊢ k` and `n ≥ λ₁`, the number of standard Young tableaux of shape `(n, λ)` equals
`∑_{j = 0}^{ℓ(λ)} (-1)^j * binom(n + k, k - j) * |SYT(λ / (1^j))|`. -/
theorem cohen_zemel_standardCount {k : ℕ} (lam : k.Partition) (n : ℕ)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) :
    (TauCeti.standardCount (YoungDiagram.ofPartition (prependPart n lam hn)) : ℤ) =
      ∑ j ∈ Finset.range (lam.parts.card + 1),
        (-1 : ℤ) ^ j * ((n + k).choose (k - j) : ℤ) *
          (Fintype.card
            (TauCeti.SkewStandardYoungTableau
              (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
              (YoungDiagram.ofPartition lam)) : ℤ) := by
  rw [← TauCeti.finrank_spechtModule, ← TauCeti.spechtChar_one, cohen_zemel_spechtChar_one]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [YoungDiagram.skewSpechtChar_one]

/-! ### Non-vacuity witness on `λ = (2, 1) ⊢ 3` and `n = 2` -/

private lemma ofPartition_ones_zero :
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 0) = ⊥ := by
  apply eq_bot_iff.mpr (YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_)
  rw [rowLen_ofPartition_ones]
  simp

private lemma standardCount_singletonSecondRow_one :
    TauCeti.standardCount
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) = 2 := by
  set μ := YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  have hcol : μ.colLen 0 ≤ 2 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]
    decide
  have hrow0 : μ.rowLen 0 = 2 := by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
    rfl
  have hrow1 : μ.rowLen 1 = 1 := by
    rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
    rfl
  have hcard : μ.card = 3 := YoungDiagram.card_ofPartition _
  have hbeta := TauCeti.standardCount_mul_prod_factorial_betaNumber μ hcol
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, YoungDiagram.betaNumber_def,
    hrow0, hrow1, hcard] at hbeta
  have hvan : (∏ l ∈ Finset.Ico (0 + 1) 2, (2 + (2 - 1 - 0) - (μ.rowLen l + (2 - 1 - l)))) *
      ∏ l ∈ Finset.Ico (1 + 1) 2, (1 + (2 - 1 - 1) - (μ.rowLen l + (2 - 1 - l))) = 2 := by
    have hIco1 : Finset.Ico (0 + 1) 2 = {1} := by decide
    have hIco2 : Finset.Ico (1 + 1) 2 = ∅ := by decide
    rw [hIco1, hIco2, Finset.prod_singleton, Finset.prod_empty, hrow1]
    rfl
  have hfac_lhs : (2 + (2 - 1 - 0)).factorial * (1 + (2 - 1 - 1)).factorial = 6 := rfl
  have hfac_rhs : (3 : ℕ).factorial = 6 := rfl
  rw [hvan, hfac_lhs, hfac_rhs] at hbeta
  omega

private lemma skewSpechtChar_one_of_card_sub_eq_one {inner outer : YoungDiagram}
    (hle : inner ≤ outer) (hcard : outer.card - inner.card = 1) :
    YoungDiagram.skewSpechtChar inner outer 1 = 1 := by
  rw [YoungDiagram.skewSpechtChar_one]
  have hsdiff : Fintype.card ↥(outer.cells \ inner.cells) = 1 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle),
      hcard]
  have hfin : Fintype.card (Fin (outer.card - inner.card)) = 1 := by
    rw [Fintype.card_fin, hcard]
  let e : ↥(outer.cells \ inner.cells) ≃ Fin (outer.card - inner.card) :=
    Fintype.equivOfCardEq (hsdiff.trans hfin.symm)
  have hsub_dom : Subsingleton ↥(outer.cells \ inner.cells) :=
    Fintype.card_le_one_iff_subsingleton.mp hsdiff.le
  have hsub_cod : Subsingleton (Fin (outer.card - inner.card)) :=
    Fintype.card_le_one_iff_subsingleton.mp hfin.le
  let T₀ : TauCeti.SkewStandardYoungTableau inner outer :=
    { le := hle
      labeling := e
      row_strict' := fun a b _ hj ↦
        False.elim (hj.ne (congrArg (fun c : ↥(outer.cells \ inner.cells) ↦ c.1.2)
          (hsub_dom.elim a b)))
      col_strict' := fun a b _ hi ↦
        False.elim (hi.ne (congrArg (fun c : ↥(outer.cells \ inner.cells) ↦ c.1.1)
          (hsub_dom.elim a b))) }
  have hcard1 : Fintype.card (TauCeti.SkewStandardYoungTableau inner outer) = 1 :=
    Fintype.card_eq_one_iff.mpr
      ⟨T₀, fun T ↦ TauCeti.SkewStandardYoungTableau.ext fun _ ↦ hsub_cod.elim _ _⟩
  rw [hcard1, Nat.cast_one]

/-- Concrete verification of the Cohen--Zemel formula for `λ = (2, 1) ⊢ 3` and `n = 2`: the
row-prepended partition `(n, λ) = (2, 2, 1) ⊢ 5` has character degree and standard Young tableau
count `10 * 2 - 10 * 2 + 5 * 1 = 5`. -/
theorem cohen_zemel_singletonSecondRow_one_two :
    let lam := TauCeti.Nat.Partition.singletonSecondRow 1
    have hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ 2 := by
      rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
      decide
    TauCeti.spechtChar (prependPart 2 lam hn) 1 = 5 ∧
      TauCeti.standardCount (YoungDiagram.ofPartition (prependPart 2 lam hn)) = 5 := by
  intro lam hn
  have hparts : lam.parts.card = 2 := by
    dsimp [lam]
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts]
    decide
  have h0 : YoungDiagram.skewSpechtChar
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 0))
      (YoungDiagram.ofPartition lam) 1 = 2 := by
    rw [ofPartition_ones_zero, YoungDiagram.skewSpechtChar_bot_one,
      standardCount_singletonSecondRow_one]
    rfl
  have h1 : YoungDiagram.skewSpechtChar
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1))
      (YoungDiagram.ofPartition lam) 1 = 2 :=
    YoungDiagram.skewSpechtChar_ones_one_singletonSecondRow_one_one
  have h2 : YoungDiagram.skewSpechtChar
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))
      (YoungDiagram.ofPartition lam) 1 = 1 :=
    skewSpechtChar_one_of_card_sub_eq_one
      (ofPartition_ones_le_ofPartition lam (by omega))
      (by simp [lam])
  have hdeg : TauCeti.spechtChar (prependPart 2 lam hn) 1 = 5 := by
    rw [cohen_zemel_spechtChar_one lam 2 hn, hparts]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2]
    decide
  refine ⟨hdeg, ?_⟩
  have hstd : (TauCeti.standardCount (YoungDiagram.ofPartition (prependPart 2 lam hn)) : ℤ) =
      TauCeti.spechtChar (prependPart 2 lam hn) 1 := by
    rw [TauCeti.spechtChar_one, TauCeti.finrank_spechtModule]
  exact Nat.cast_injective (R := ℤ) (hstd.trans hdeg)

end Papers.arxiv_2509_13190
