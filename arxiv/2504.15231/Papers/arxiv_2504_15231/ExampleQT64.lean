module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, San Ling,
   Gyanendra K. Verma, "Linear Complementary Pairs of Quasi-Cyclic and Quasi-Twisted Codes",
   arXiv:2504.15231 (v2), https://arxiv.org/abs/2504.15231v2, DOI:
   https://doi.org/10.3934/amc.2026036. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15231.DistCert

import Papers.arxiv_2504_15231.FiniteFields
import Mathlib.Tactic.ComputeDegree

/-!
# Quinary Quasi-Twisted LCP Example (`arXiv:2504.15231v2`, Section 6, Example 6.4)

Formalization of Example 6.4 in Section 6 of Kanat Abdukhalikov, Duy Ho,
San Ling, and Gyanendra K. Verma, *"Linear Complementary Pairs of Quasi-Cyclic and Quasi-Twisted
Codes"* (`arXiv:2504.15231v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_15231.example_qt_f5_len22`: length-`22`, dimension-`11` index-`2`
  $2$-quasi-twisted LCP over $\mathbb{F}_5$ (`ZMod 5`) with $d(C) = d(D^\perp) =
  d_{\mathrm{LCP}}(C, D) = 8 = d_{\mathrm{BKLC}}$.

## Source correspondence

* Section 6, Example 6.4 (L769–787): `example_qt_f5_len22`.
-/

public section

namespace Papers.arxiv_2504_15231

open Finset Polynomial TauCeti InformationTheory

local instance instFactPrimeFiveEx64 : Fact (Nat.Prime 5) := ⟨by decide⟩

private def GC0_64 : List (List F5) := mkMat F5.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 3, 4, 0, 0, 1, 1, 3, 1, 2],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 1, 4, 4, 3, 4, 2, 4, 4],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 4, 2, 3, 1, 2, 2, 3, 3],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 3, 4, 2, 4, 2, 4, 3, 4, 4],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 1, 2, 2, 0, 3, 3, 1, 2, 1],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 3, 0, 1, 2, 0, 4, 2, 4, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 3, 2, 3, 4, 2, 3, 2, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 3, 3, 0, 3, 4, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 3, 4, 0, 3, 2, 1, 2, 1, 1, 3],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 2, 2, 0, 0, 0, 3, 4, 4],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 4, 4, 0, 1, 3, 1, 3, 1, 3]]
private def PC0_64 : List (List F5) := mkMat F5.fromNat
  [[2, 4, 3, 1, 2, 4, 1, 4, 3, 4, 1], [4, 3, 1, 2, 4, 3, 3, 4, 0, 2, 1],
   [2, 2, 4, 3, 1, 2, 0, 2, 3, 2, 3], [4, 3, 1, 2, 4, 3, 1, 4, 0, 2, 1],
   [0, 0, 3, 1, 2, 4, 3, 2, 4, 2], [4, 3, 1, 2, 4, 3, 1, 2, 0, 2, 1],
   [4, 3, 1, 0, 0, 0, 4, 4, 0, 4, 1], [1, 2, 4, 3, 1, 2, 0, 4, 3, 3, 4],
   [3, 1, 2, 4, 1, 2, 3, 1, 3, 2, 2], [1, 2, 4, 3, 1, 2, 4, 4, 3, 1, 4],
   [1, 2, 4, 3, 1, 0, 2, 1, 0, 3, 4]]
private def QC0_64 : List (List F5) := mkMat F5.fromNat
  [[], [], [], [], [], [], [], [], [], [], []]
private def GC1_64 : List (List F5) := mkMat F5.fromNat
  [[2, 0, 3, 3, 3, 0, 2, 1, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 1, 0, 4, 1, 0, 2, 3, 4, 2, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 3, 4, 4, 3, 3, 2, 3, 2, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [3, 1, 1, 4, 0, 4, 4, 1, 2, 3, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [4, 3, 1, 2, 4, 4, 2, 1, 2, 3, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [1, 1, 4, 1, 3, 4, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 3, 0, 1, 0, 2, 4, 0, 3, 4, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 1, 1, 4, 1, 3, 4, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [1, 2, 3, 4, 0, 1, 1, 4, 4, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [3, 3, 3, 0, 2, 1, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [4, 2, 1, 0, 0, 4, 4, 2, 4, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def TC1_64 : List (List F5) := mkMat F5.fromNat
  [[2, 0, 3, 3, 3, 0, 2, 1, 2, 1, 2], [2, 1, 0, 4, 1, 0, 2, 3, 4, 2, 4],
   [4, 3, 4, 4, 3, 3, 2, 3, 2, 1, 2], [3, 1, 1, 4, 0, 4, 4, 1, 2, 3, 4],
   [4, 3, 1, 2, 4, 4, 2, 1, 2, 3, 2], [1, 1, 4, 1, 3, 4, 1, 4, 2, 0, 0],
   [0, 3, 0, 1, 0, 2, 4, 0, 3, 4, 3], [0, 0, 1, 1, 4, 1, 3, 4, 1, 4, 2],
   [1, 2, 3, 4, 0, 1, 1, 4, 4, 0, 3], [3, 3, 3, 0, 2, 1, 2, 1, 2, 1, 0],
   [4, 2, 1, 0, 0, 4, 4, 2, 4, 3, 2]]
private def GD_64 : List (List F5) := mkMat F5.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 3, 0, 3, 0, 4, 4, 4, 2],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 1, 2, 3, 2, 1, 3, 4, 4, 1],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 3, 4, 1, 1, 1, 4, 2, 1, 4],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 3, 3, 4, 0, 4, 1, 4, 1, 3, 1],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 4, 2, 3, 4, 1, 4, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 4, 1, 2, 2, 3, 4, 4, 2, 2],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 2, 2, 3, 2, 3, 4, 0, 1, 2, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 2, 1, 3, 4, 1, 2, 2],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 1, 2, 2, 3, 4, 3],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 4, 3, 3, 0, 3, 3, 1, 2, 4],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 1, 0, 2, 4, 1, 1, 1, 1, 1]]
private def PD_64 : List (List F5) := mkMat F5.fromNat
  [[1, 0, 0, 0, 0, 0, 1, 3, 3, 4, 4], [0, 0, 0, 0, 0, 0, 2, 2, 2, 3, 4],
   [0, 1, 0, 0, 0, 0, 4, 4, 1, 4, 1], [0, 0, 0, 0, 0, 0, 3, 4, 4, 4, 3],
   [0, 0, 1, 0, 0, 0, 2, 2, 2, 4, 4], [0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 2],
   [0, 0, 0, 1, 0, 0, 2, 3, 3, 0, 2], [0, 0, 0, 0, 0, 0, 3, 0, 1, 4, 2],
   [0, 0, 0, 0, 1, 0, 1, 0, 1, 2, 4], [0, 0, 0, 0, 0, 0, 3, 3, 0, 3, 2],
   [0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 1]]
private def QD_64 : List (List F5) := mkMat F5.fromNat
  [[], [], [], [], [], [], [], [], [], [], []]
private def HD0_64 : List (List F5) := mkMat F5.fromNat
  [[4, 1, 4, 1, 4, 4, 3, 0, 4, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 3, 1, 2, 3, 0, 3, 2, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 4, 2, 2, 3, 1, 3, 0, 0, 1, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 3, 1, 1, 3, 4, 2, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 2, 4, 0, 1, 3, 3, 3, 3, 2, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [2, 3, 4, 1, 3, 3, 2, 4, 4, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 4, 4, 4, 2, 2, 1, 2, 3, 2, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [1, 2, 1, 1, 1, 1, 0, 1, 3, 2, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [1, 1, 3, 4, 4, 1, 4, 4, 2, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [1, 1, 4, 2, 1, 3, 3, 3, 1, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [3, 4, 1, 4, 0, 3, 0, 3, 2, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def HD1_64 : List (List F5) := mkMat F5.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 2, 3, 2, 0, 4, 0, 4, 1, 3],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 2, 3, 3, 0, 1, 2, 1, 4],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 2, 4, 1, 0, 1, 4, 3, 4],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 2, 1, 1, 1, 1, 4, 1, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 1, 2, 2, 1, 3, 4, 0, 0, 4],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 3, 3, 4, 4, 2, 4, 1, 4, 3, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 0, 0, 1, 2, 4, 4, 2, 2],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 4, 0, 1, 0, 4, 3, 2, 3, 2, 2],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 1, 0, 4, 2, 1, 0, 1, 2, 2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 1, 4, 4, 0, 3, 1, 3, 2, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 1, 4, 1, 1, 2, 0, 1, 0, 3, 4]]
private def pivC0_64 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
private def pivC1_64 : List ℕ := [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
private def pivD_64 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
private def pivHD0_64 : List ℕ := [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
private def pivHD1_64 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
private def nonPivs0_64 : List ℕ := [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
private def nonPivs1_64 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
private def uC_64 : List F5 :=
  mkVec F5.fromNat [2, 3, 1, 1, 0, 3, 0, 2, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
private def cuC_64 : List F5 := mkVec F5.fromNat [2, 3, 1, 1, 0, 3, 0, 2, 0, 0, 0]
private def uD_64 : List F5 :=
  mkVec F5.fromNat [2, 0, 0, 1, 0, 1, 1, 2, 4, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0]

private lemma checkTriple0_64 :
    checkTripleRows F5.isNz F5.add F5.mul nzF5 5 (sliceCols .v0 nonPivs0_64 GC0_64) = true := by
  decide

private lemma checkTriple1_64 :
    checkTripleRows F5.isNz F5.add F5.mul nzF5 5 (sliceCols .v0 nonPivs1_64 GC1_64) = true := by
  decide

private lemma checkTripleHD0_64 :
    checkTripleRows F5.isNz F5.add F5.mul nzF5 5 (sliceCols .v0 nonPivs1_64 HD0_64) = true := by
  decide

private lemma checkTripleHD1_64 :
    checkTripleRows F5.isNz F5.add F5.mul nzF5 5 (sliceCols .v0 nonPivs0_64 HD1_64) = true := by
  decide

/-- **Example 6.4**: Over $\mathbb{F}_5$ (`ZMod 5`) with $m = 11$ and $\lambda = 2$, the index-2
$2$-quasi-twisted codes $C$ and $D$ of length $22$ generated by $(g_{11}, g_{12}), (0, g_{22})$ and
$(f_{11}, f_{12}), (0, f_{22})$ satisfy the upper-triangular normal-form conditions, form a linear
complementary pair of dimension $11$ each, and attain minimum Hamming distances $d(C) = 8$,
$d(D^\perp) = 8$, and optimal security parameter $d_{\mathrm{LCP}}(C, D) = 8$. -/
theorem example_qt_f5_len22 :
    let g₁₁ : (ZMod 5)[X] := X + 2
    let g₁₂ : (ZMod 5)[X] := X ^ 6 + 4 * X ^ 5 + 2 * X ^ 3 + 3 * X ^ 2 + X + 3
    let g₂₂ : (ZMod 5)[X] :=
      X ^ 10 + 3 * X ^ 9 + 4 * X ^ 8 + 2 * X ^ 7 + X ^ 6 + 3 * X ^ 5 + 4 * X ^ 4 + 2 * X ^ 3 +
        X ^ 2 + 3 * X + 4
    let f₁₁ : (ZMod 5)[X] := 1
    let f₁₂ : (ZMod 5)[X] :=
      X ^ 9 + 2 * X ^ 8 + X ^ 7 + 2 * X ^ 6 + 4 * X ^ 5 + 2 * X ^ 4 + X ^ 2 + 2 * X + 1
    let f₂₂ : (ZMod 5)[X] := X ^ 11 - 2
    let codeC := qtIndexTwoCode (ZMod 5) 11 2 g₁₁ g₁₂ g₂₂
    let codeD := qtIndexTwoCode (ZMod 5) 11 2 f₁₁ f₁₂ f₂₂
    IsQuasiTwistedCode (Units.mk0 (2 : ZMod 5) (by decide)) 2 codeC ∧
      IsQuasiTwistedCode (Units.mk0 (2 : ZMod 5) (by decide)) 2 codeD ∧
      IsIndexTwoQTNormalForm (X ^ 11 - C (2 : ZMod 5)) g₁₁ g₁₂ g₂₂ ∧
      IsIndexTwoQTNormalForm (X ^ 11 - C (2 : ZMod 5)) f₁₁ f₁₂ f₂₂ ∧
      IsCompl codeC codeD ∧
      Module.finrank (ZMod 5) codeC = 11 ∧
      Module.finrank (ZMod 5) codeD = 11 ∧
      Set.hammingMinDist (codeC : Set (Fin (11 * 2) → ZMod 5)) = 8 ∧
      Set.hammingMinDist (codeD.euclideanDual : Set (Fin (11 * 2) → ZMod 5)) = 8 ∧
      lcpSecurityParam codeC codeD = 8 := by
  intro g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ codeC codeD
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero (ZMod 5)[X] 5
  have hg_mul : g₁₁ * g₂₂ = X ^ 11 - C (2 : ZMod 5) := by
    dsimp only [g₁₁, g₂₂]; rw [C_ofNat]
    linear_combination (X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 + X ^ 7 + X ^ 6 + 2 * X ^ 5 +
      2 * X ^ 4 + X ^ 3 + X ^ 2 + 2 * X + 2) * h5
  have hf_mul : f₁₁ * f₂₂ = X ^ 11 - C (2 : ZMod 5) := by
    dsimp only [f₁₁, f₂₂]; rw [C_ofNat, one_mul]
  have hg₁₁_deg : g₁₁.natDegree = 1 := by dsimp [g₁₁]; compute_degree!
  have hg₁₂_deg : g₁₂.natDegree = 6 := by dsimp [g₁₂]; compute_degree!
  have hg₂₂_deg : g₂₂.natDegree = 10 := by dsimp [g₂₂]; compute_degree!
  have hf₁₁_deg : f₁₁.natDegree = 0 := by dsimp [f₁₁]; compute_degree!
  have hf₁₂_deg : f₁₂.natDegree = 9 := by dsimp [f₁₂]; compute_degree!
  have hf₂₂_deg : f₂₂.natDegree = 11 := by dsimp [f₂₂]; compute_degree!
  have hfg1 : polyGcd f₁₁ g₁₁ = 1 := polyGcd_eq_one_of_bezout 1 0 (by dsimp [f₁₁]; ring)
  have hg1 : polyGcd g₁₁ g₂₂ = 1 := polyGcd_eq_one_of_bezout
    (X ^ 9 + X ^ 8 + 2 * X ^ 7 + 3 * X ^ 6 + 3 * X ^ 4 + 3 * X ^ 3 + X ^ 2 + 4 * X) 4 (by
      dsimp only [g₁₁, g₂₂]
      linear_combination (X ^ 10 + 3 * X ^ 9 + 4 * X ^ 8 + 3 * X ^ 7 + 2 * X ^ 6 + 3 * X ^ 5 +
        5 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 4 * X + 3) * h5)
  have hf1 : polyGcd f₁₁ f₂₂ = 1 := polyGcd_eq_one_of_bezout 1 0 (by dsimp [f₁₁]; ring)
  have hIV : polyGcd (polyGcd g₂₂ f₂₂) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
    polyGcd3_eq_one_of_bezout
      (2 * X ^ 9 + X ^ 7 + 4 * X ^ 5 + X ^ 4 + 2 * X ^ 3 + X ^ 2 + 4 * X + 4) 0
      (3 * X ^ 9 + 2 * X ^ 8 + 3 * X ^ 7 + 4 * X ^ 6 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X) (by
        dsimp only [g₁₁, g₁₂, g₂₂, f₁₁, f₁₂, f₂₂]
        linear_combination (X ^ 19 + 4 * X ^ 18 + 7 * X ^ 17 + 9 * X ^ 16 + 14 * X ^ 15 +
          17 * X ^ 14 + 19 * X ^ 13 + 19 * X ^ 12 + 19 * X ^ 11 + 22 * X ^ 10 + 23 * X ^ 9 +
          22 * X ^ 8 + 19 * X ^ 7 + 11 * X ^ 6 + 13 * X ^ 5 + 10 * X ^ 4 + 6 * X ^ 3 +
          6 * X ^ 2 + 5 * X + 3) * h5)
  obtain ⟨hnf_g, hnf_f, hcompl⟩ := isCompl_qtIndexTwoCode_coprime_mul
    (by decide : ((11 : ℕ) : ZMod 5) ≠ 0) (by decide : (2 : ZMod 5) ≠ 0)
    (degree_lt_of_natDegree_lt (by omega) (by omega))
    (degree_lt_of_natDegree_lt (by omega) (by omega))
    hg_mul hf_mul (by dsimp [g₁₁]; monicity!) (by dsimp [g₂₂]; monicity!)
    (by dsimp [f₁₁]; monicity!) (by dsimp [f₂₂]; monicity!) hfg1 hg1 hf1 hIV
  have hdimC : Module.finrank (ZMod 5) codeC = 11 := by
    rw [finrank_qtIndexTwoCode_of_normalForm hnf_g, hg₁₁_deg, hg₂₂_deg]
  have hdimD : Module.finrank (ZMod 5) codeD = 11 := by
    rw [finrank_qtIndexTwoCode_of_normalForm hnf_f, hf₁₁_deg, hf₂₂_deg]
  have hdimDp : Module.finrank (ZMod 5) codeD.euclideanDual = 11 := by
    have h := Submodule.finrank_add_finrank_euclideanDual codeD
    rw [hdimD, Fintype.card_fin] at h; omega
  obtain ⟨hinj5, hsurj5, hnz5, hadd5, hmul5, hmem_nz5⟩ := F5_props
  have hGC0_row : ∀ r ∈ GC0_64, r.length = 22 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 22 GC0_64 = true) r hr)
  have hGD_row : ∀ r ∈ GD_64, r.length = 22 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 22 GD_64 = true) r hr)
  have hHD0_row : ∀ r ∈ HD0_64, r.length = 22 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 22 HD0_64 = true) r hr)
  have hHD1_row : ∀ r ∈ HD1_64, r.length = 22 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 22 HD1_64 = true) r hr)
  have hGC0_mem : ∀ r ∈ GC0_64, listVec .v0 F5.dec 22 r ∈ codeC :=
    mem_qtIndexTwoCode_of_qtRows (by decide : 0 < 11) .v0 F5.dec F5.add F5.mul .v2 2 rfl rfl
      hadd5 hmul5 [.v2, .v1] [.v3, .v1, .v3, .v2, .v0, .v4, .v1]
      [.v4, .v3, .v1, .v2, .v4, .v3, .v1, .v2, .v4, .v3, .v1]
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F5.dec_v2, F5.dec_v1, C_ofNat,
        map_one, mul_zero, add_zero, g₁₁]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F5.dec_v3, F5.dec_v1, F5.dec_v2,
        F5.dec_v0, F5.dec_v4, C_ofNat, map_zero, map_one, mul_zero, add_zero, g₁₂]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F5.dec_v4, F5.dec_v3, F5.dec_v1,
        F5.dec_v2, C_ofNat, map_one, mul_zero, add_zero, g₂₂]; ring⟩
      GC0_64 PC0_64 QC0_64 (by decide)
  have hGD_mem : ∀ r ∈ GD_64, listVec .v0 F5.dec 22 r ∈ codeD :=
    mem_qtIndexTwoCode_of_qtRows (by decide : 0 < 11) .v0 F5.dec F5.add F5.mul .v2 2 rfl rfl
      hadd5 hmul5 [.v1] [.v1, .v2, .v1, .v0, .v2, .v4, .v2, .v1, .v2, .v1] []
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F5.dec_v1, map_one, mul_zero, add_zero,
        f₁₁]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F5.dec_v1, F5.dec_v2, F5.dec_v0,
        F5.dec_v4, C_ofNat, map_zero, map_one, mul_zero, add_zero, f₁₂]; ring⟩
      ⟨-1, by simp [listToPoly_nil, C_ofNat, f₂₂]⟩
      GD_64 PD_64 QD_64 (by decide)
  have hGC1 := mem_of_checkLinCombRows 22 .v0 F5.dec F5.add F5.mul rfl hadd5 hmul5 GC0_64
    hGC0_row hGC0_mem GC1_64 TC1_64 (by decide)
  have hHD0_mem := mem_euclideanDual_of_checkOrthRows .v0 .v1 F5.dec F5.isNz F5.add F5.mul rfl rfl
    hnz5 hadd5 hmul5 hdimD GD_64 rfl hGD_row hGD_mem pivD_64 (by decide) HD0_64 hHD0_row (by decide)
  have hHD1_mem := mem_euclideanDual_of_checkOrthRows .v0 .v1 F5.dec F5.isNz F5.add F5.mul rfl rfl
    hnz5 hadd5 hmul5 hdimD GD_64 rfl hGD_row hGD_mem pivD_64 (by decide) HD1_64 hHD1_row (by decide)
  have huC_mem : listVec .v0 F5.dec 22 uC_64 ∈ codeC :=
    mem_of_listLinComb 22 .v0 F5.dec F5.add F5.mul rfl hadd5 hmul5 GC0_64 hGC0_row hGC0_mem
      cuC_64 uC_64 (by decide)
  have huD_mem : listVec .v0 F5.dec 22 uD_64 ∈ codeD.euclideanDual :=
    mem_euclideanDual_of_checkOrthRows .v0 .v1 F5.dec F5.isNz F5.add F5.mul rfl rfl hnz5 hadd5
      hmul5 hdimD GD_64 rfl hGD_row hGD_mem pivD_64 (by decide) [uD_64] (by decide) (by decide)
      uD_64 List.mem_cons_self
  have hdC : Set.hammingMinDist (codeC : Set (Fin (11 * 2) → ZMod 5)) = 8 :=
    hammingMinDist_twoDisjointTriple .v0 .v1 F5.dec F5.isNz F5.add F5.mul nzF5
      rfl rfl hinj5 hsurj5 hnz5 hadd5 hmul5 hmem_nz5 hdimC
      GC0_64 rfl hGC0_row hGC0_mem pivC0_64 nonPivs0_64 (by decide) (by decide)
      GC1_64 rfl (fun r hr ↦ (hGC1 r hr).1) (fun r hr ↦ (hGC1 r hr).2) pivC1_64 nonPivs1_64
      (by decide) (by decide) (by decide) uC_64 (by decide) huC_mem (by decide) (by decide)
      checkTriple0_64 (by decide) checkTriple1_64
  have hdD : Set.hammingMinDist (codeD.euclideanDual : Set (Fin (11 * 2) → ZMod 5)) = 8 :=
    hammingMinDist_twoDisjointTriple .v0 .v1 F5.dec F5.isNz F5.add F5.mul nzF5
      rfl rfl hinj5 hsurj5 hnz5 hadd5 hmul5 hmem_nz5 hdimDp
      HD0_64 rfl hHD0_row hHD0_mem pivHD0_64 nonPivs1_64 (by decide) (by decide)
      HD1_64 rfl hHD1_row hHD1_mem pivHD1_64 nonPivs0_64 (by decide) (by decide)
      (by decide) uD_64 (by decide) huD_mem (by decide) (by decide) checkTripleHD0_64 (by decide)
      checkTripleHD1_64
  refine ⟨isQuasiTwistedCode_qtIndexTwoCode (Units.mk0 (2 : ZMod 5) (by decide)) g₁₁ g₁₂ g₂₂,
    isQuasiTwistedCode_qtIndexTwoCode (Units.mk0 (2 : ZMod 5) (by decide)) f₁₁ f₁₂ f₂₂,
    hnf_g, hnf_f, hcompl, hdimC, hdimD, hdC, hdD, ?_⟩
  rw [lcpSecurityParam_def, hdC, hdD, min_self]

end Papers.arxiv_2504_15231
