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
# Quasi-Cyclic LCP Examples over $\mathbb{F}_5$ and $\mathbb{F}_3$ (`arXiv:2504.15231v2`, Sec. 6)

Formalization of Examples 6.1, 6.2, and 6.3 in Section 6 of Kanat
Abdukhalikov, Duy Ho, San Ling, and Gyanendra K. Verma, *"Linear Complementary Pairs of
Quasi-Cyclic and Quasi-Twisted Codes"* (`arXiv:2504.15231v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_15231.X_pow_eight_sub_one_zmod5_eq`: explicit irreducible-factor product for
  $x^8 - 1$ in $\mathbb{F}_5[x]$.
* `Papers.arxiv_2504_15231.example_qc_f5_len16`: length-`16`, dimension-`8` quinary quasi-cyclic
  LCP with $d(C) = d(D^\perp) = d_{\mathrm{LCP}}(C, D) = 7$.
* `Papers.arxiv_2504_15231.example_qc_f3_len8`: length-`8`, dimension-`4` ternary quasi-cyclic
  LCP with $d(C) = d(D^\perp) = d_{\mathrm{LCP}}(C, D) = 4$.
* `Papers.arxiv_2504_15231.example_qc_f3_len10`: length-`10`, dimension-`5` ternary quasi-cyclic
  LCP with $d(C) = d(D^\perp) = d_{\mathrm{LCP}}(C, D) = 5$.

## Source correspondence

* Section 6, Example 6.1 (L679–703): `X_pow_eight_sub_one_zmod5_eq`,
  `example_qc_f5_len16`.
* Section 6, Example 6.2 (L705–723): `example_qc_f3_len8`.
* Section 6, Example 6.3 (L726–744): `example_qc_f3_len10`.
-/

public section

namespace Papers.arxiv_2504_15231

open Finset Polynomial TauCeti InformationTheory

local instance instFactPrimeThreeExQC : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFiveExQC : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Example 6.1: Length-$16$, dimension-$8$ quinary quasi-cyclic LCP -/

/-- Explicit factorization $x^8 - 1 = (x+1)(x+2)(x+3)(x+4)(x^2+2)(x^2+3)$ in $\mathbb{F}_5[x]$
(Section 6, Example 6.1). -/
theorem X_pow_eight_sub_one_zmod5_eq :
    (X ^ 8 - 1 : (ZMod 5)[X]) =
      (X + 1) * (X + 2) * (X + 3) * (X + 4) * (X ^ 2 + 2) * (X ^ 2 + 3) := by
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero (ZMod 5)[X] 5
  linear_combination
    (-2 * X ^ 7 - 8 * X ^ 6 - 20 * X ^ 5 - 41 * X ^ 4 - 62 * X ^ 3 - 66 * X ^ 2 -
      60 * X - 29) * h5

private def GC0_61 : List (List F5) := mkMat F5.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 3, 4, 1, 2],
   [0, 1, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 2, 0, 3],
   [0, 0, 1, 0, 0, 0, 0, 0, 3, 1, 2, 3, 1, 2, 2, 1],
   [0, 0, 0, 1, 0, 0, 0, 0, 4, 4, 4, 4, 1, 0, 0, 3],
   [0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 4, 0, 1, 3, 4, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 4, 4, 1, 1, 4, 3, 1, 1],
   [0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 1, 3, 2, 4, 2, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 4, 3, 3, 0, 3, 3]]

private def PC0_61 : List (List F5) := mkMat F5.fromNat
  [[3, 1, 2, 4, 2, 1, 1], [0, 0, 0, 0, 1], [0, 3, 1, 2, 3, 2, 2], [0, 0, 0, 0, 2, 1],
   [0, 0, 3, 1, 3, 3, 4], [0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 3, 0, 3, 2], [0, 0, 0, 0, 0, 2, 3]]

private def QC0_61 : List (List F5) := mkMat F5.fromNat
  [[4], [], [4], [], [], [], [4], [1]]

private def GC1_61 : List (List F5) := mkMat F5.fromNat
  [[3, 0, 4, 0, 3, 4, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0],
   [2, 2, 1, 1, 0, 2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0],
   [3, 1, 2, 3, 1, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0],
   [4, 4, 4, 4, 1, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0],
   [2, 3, 4, 0, 1, 3, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [4, 4, 1, 1, 4, 3, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0],
   [3, 0, 1, 3, 2, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 3, 4, 3, 3, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 1]]

private def TC1_61 : List (List F5) := mkMat F5.fromNat
  [[3, 0, 4, 0, 3, 4, 1, 2], [2, 2, 1, 1, 0, 2, 0, 3], [3, 1, 2, 3, 1, 2, 2, 1],
   [4, 4, 4, 4, 1, 0, 0, 3], [2, 3, 4, 0, 1, 3, 4, 0], [4, 4, 1, 1, 4, 3, 1, 1],
   [3, 0, 1, 3, 2, 4, 2, 0], [0, 3, 4, 3, 3, 0, 3, 3]]

private def GD_61 : List (List F5) := mkMat F5.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 3, 4, 4, 3],
   [0, 1, 0, 0, 0, 0, 0, 0, 2, 2, 4, 4, 0, 2, 0, 2],
   [0, 0, 1, 0, 0, 0, 0, 0, 2, 4, 2, 3, 4, 3, 2, 1],
   [0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 4, 4, 4, 0, 0, 3],
   [0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 1, 0, 1, 3, 1, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 4, 4, 4, 4, 4, 3, 4, 4],
   [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 3, 3, 1, 2, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 4, 3, 2, 0, 3, 3]]

private def PD_61 : List (List F5) := mkMat F5.fromNat
  [[2, 1, 3, 4, 3, 1, 4], [0, 0, 0, 0, 4], [0, 2, 1, 3, 3, 3, 2], [0, 0, 0, 0, 2, 4],
   [0, 0, 2, 1, 2, 3, 1], [0, 0, 0, 0, 3, 2, 4], [0, 0, 0, 2, 0, 2, 2], [0, 0, 0, 0, 0, 3, 3]]

private def QD_61 : List (List F5) := mkMat F5.fromNat
  [[1], [], [4], [], [], [], [4], [1]]

private def HD0_61 : List (List F5) := mkMat F5.fromNat
  [[2, 3, 3, 4, 3, 1, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 3, 1, 4, 2, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0],
   [4, 1, 3, 1, 4, 1, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 1, 2, 1, 0, 1, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0],
   [2, 0, 1, 1, 4, 1, 2, 3, 0, 0, 0, 0, 1, 0, 0, 0],
   [1, 3, 2, 0, 2, 2, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [1, 0, 3, 0, 4, 1, 3, 2, 0, 0, 0, 0, 0, 0, 1, 0],
   [2, 3, 4, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1]]

private def HD1_61 : List (List F5) := mkMat F5.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 2, 3, 3, 4, 3, 1, 3, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1, 4, 2, 1, 0, 3],
   [0, 0, 1, 0, 0, 0, 0, 0, 4, 1, 3, 1, 4, 1, 4, 1],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1, 2, 2],
   [0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 1, 4, 1, 2, 3],
   [0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 2, 4, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 3, 0, 4, 1, 3, 2],
   [0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 2, 0, 1, 0, 2]]

private def pivC0_61 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
private def pivC1_61 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15]
private def pivD_61 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
private def pivHD0_61 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15]
private def pivHD1_61 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
private def uC_61 : List F5 := mkVec F5.fromNat [0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 4, 3, 3, 0, 3, 3]
private def cuC_61 : List F5 := mkVec F5.fromNat [0, 0, 0, 0, 0, 0, 0, 1]
private def uD_61 : List F5 := mkVec F5.fromNat [2, 3, 4, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1]

/-- **Example 6.1**: Over $\mathbb{F}_5$ (`ZMod 5`) with $m = 8$, the index-2 quasi-cyclic codes
$C$ and $D$ of length $16$ generated by $(g_{11}, g_{12}), (0, g_{22})$ and
$(f_{11}, f_{12}), (0, f_{22})$ form a linear complementary pair of dimension $8$ each, with
$d(C) = 7$, $d(D^\perp) = 7$, and $d_{\mathrm{LCP}}(C, D) = 7$. -/
theorem example_qc_f5_len16 :
    let g₁₁ : (ZMod 5)[X] := X + 2
    let g₁₂ : (ZMod 5)[X] := (X + 2) * (X ^ 3 + X ^ 2 + 1)
    let g₂₂ : (ZMod 5)[X] := (X + 1) * (X + 2) * (X + 4) * (X ^ 2 + 2) * (X ^ 2 + 3)
    let f₁₁ : (ZMod 5)[X] := X + 3
    let f₁₂ : (ZMod 5)[X] := (X + 3) * (4 * X ^ 3 + X ^ 2 + 1)
    let f₂₂ : (ZMod 5)[X] := (X + 1) * (X + 3) * (X + 4) * (X ^ 2 + 2) * (X ^ 2 + 3)
    let C := qcIndexTwoCode (ZMod 5) 8 g₁₁ g₁₂ g₂₂
    let D := qcIndexTwoCode (ZMod 5) 8 f₁₁ f₁₂ f₂₂
    IsQuasiCyclicCode 2 C ∧
      IsQuasiCyclicCode 2 D ∧
      IsQCIndexTwoNormalForm 8 g₁₁ g₁₂ g₂₂ ∧
      IsQCIndexTwoNormalForm 8 f₁₁ f₁₂ f₂₂ ∧
      IsCompl C D ∧
      Module.finrank (ZMod 5) C = 8 ∧
      Module.finrank (ZMod 5) D = 8 ∧
      Set.hammingMinDist (C : Set (Fin (8 * 2) → ZMod 5)) = 7 ∧
      Set.hammingMinDist (D.euclideanDual : Set (Fin (8 * 2) → ZMod 5)) = 7 ∧
      lcpSecurityParam C D = 7 := by
  intro g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ codeC codeD
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero (ZMod 5)[X] 5
  let g : (ZMod 5)[X] := X + 2
  let g₁₁' : (ZMod 5)[X] := 1
  let g₂₂' : (ZMod 5)[X] := X ^ 6 + 4 * X ^ 4 + X ^ 2 + 4
  let f : (ZMod 5)[X] := X + 3
  let f₁₁' : (ZMod 5)[X] := 1
  let f₂₂' : (ZMod 5)[X] := X ^ 6 + 4 * X ^ 4 + X ^ 2 + 4
  have hg₁₁_eq : g * g₁₁' = g₁₁ := by dsimp [g, g₁₁', g₁₁]; ring
  have hg₂₂_eq : g * g₂₂' = g₂₂ := by
    dsimp [g, g₂₂', g₂₂]
    linear_combination (-X ^ 6 - 3 * X ^ 5 - 7 * X ^ 4 - 15 * X ^ 3 - 16 * X ^ 2 -
      16 * X - 8) * h5
  have hf₁₁_eq : f * f₁₁' = f₁₁ := by dsimp [f, f₁₁', f₁₁]; ring
  have hf₂₂_eq : f * f₂₂' = f₂₂ := by
    dsimp [f, f₂₂', f₂₂]
    linear_combination (-X ^ 6 - 4 * X ^ 5 - 8 * X ^ 4 - 20 * X ^ 3 - 21 * X ^ 2 -
      22 * X - 12) * h5
  have hqg₁₁ : g₁₁ * (X ^ 7 + 3 * X ^ 6 + 4 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 3 * X ^ 2 +
      4 * X + 2) = X ^ 8 - 1 := by
    dsimp [g₁₁]; linear_combination (X ^ 7 + 2 * X ^ 6 + 2 * X ^ 5 + X ^ 4 + X ^ 3 +
      2 * X ^ 2 + 2 * X + 1) * h5
  have hqg₂₂ : g₂₂ * (X + 3) = X ^ 8 - 1 := by
    dsimp [g₂₂]; linear_combination (2 * X ^ 7 + 8 * X ^ 6 + 20 * X ^ 5 + 41 * X ^ 4 +
      62 * X ^ 3 + 66 * X ^ 2 + 60 * X + 29) * h5
  have hqgm : g₁₁ * g₂₂ * (X ^ 4 + 4 * X ^ 3 + 3 * X ^ 2 + X + 3) = (X ^ 8 - 1) * g₁₂ := by
    dsimp [g₁₁, g₂₂, g₁₂]
    linear_combination (2 * X ^ 11 + 14 * X ^ 10 + 48 * X ^ 9 + 119 * X ^ 8 + 237 * X ^ 7 +
      370 * X ^ 6 + 463 * X ^ 5 + 485 * X ^ 4 + 397 * X ^ 3 + 250 * X ^ 2 + 149 * X + 58) * h5
  have hqf₁₁ : f₁₁ * (X ^ 7 + 2 * X ^ 6 + 4 * X ^ 5 + 3 * X ^ 4 + X ^ 3 + 2 * X ^ 2 +
      4 * X + 3) = X ^ 8 - 1 := by
    dsimp [f₁₁]; linear_combination (X ^ 7 + 2 * X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + X ^ 3 +
      2 * X ^ 2 + 3 * X + 2) * h5
  have hqf₂₂ : f₂₂ * (X + 2) = X ^ 8 - 1 := by
    dsimp [f₂₂]; linear_combination (2 * X ^ 7 + 8 * X ^ 6 + 20 * X ^ 5 + 41 * X ^ 4 +
      62 * X ^ 3 + 66 * X ^ 2 + 60 * X + 29) * h5
  have hqfm : f₁₁ * f₂₂ * (4 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + X + 2) =
      (X ^ 8 - 1) * f₁₂ := by
    dsimp [f₁₁, f₂₂, f₁₂]
    linear_combination (7 * X ^ 11 + 47 * X ^ 10 + 142 * X ^ 9 + 326 * X ^ 8 + 598 * X ^ 7 +
      826 * X ^ 6 + 947 * X ^ 5 + 865 * X ^ 4 + 593 * X ^ 3 + 345 * X ^ 2 + 209 * X + 87) * h5
  have hnf_g : IsQCIndexTwoNormalForm 8 g₁₁ g₁₂ g₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses _ _ _ 4 7 hqg₁₁ hqg₂₂ hqgm
      (by dsimp [g₁₂]; compute_degree!) (by dsimp [g₂₂]; compute_degree!) (by decide)
  have hnf_f : IsQCIndexTwoNormalForm 8 f₁₁ f₁₂ f₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses _ _ _ 4 7 hqf₁₁ hqf₂₂ hqfm
      (by dsimp [f₁₂]; compute_degree!) (by dsimp [f₂₂]; compute_degree!) (by decide)
  have hI : polyGcd f₁₁ g₁₁ = 1 := polyGcd_eq_one_of_bezout 1 4 (by
    dsimp [f₁₁, g₁₁]; linear_combination (X + 2) * h5)
  have hg_cop : polyGcd g₁₁' g₂₂' = 1 := polyGcd_eq_one_of_bezout 1 0 (by dsimp [g₁₁']; ring)
  have hf_cop : polyGcd f₁₁' f₂₂' = 1 := polyGcd_eq_one_of_bezout 1 0 (by dsimp [f₁₁']; ring)
  have hprod_f : (f * f₁₁' * f₂₂') * g = X ^ 8 - 1 := by
    dsimp [f, f₁₁', f₂₂', g]
    linear_combination (X ^ 7 + 2 * X ^ 6 + 4 * X ^ 5 + 5 * X ^ 4 + X ^ 3 +
      2 * X ^ 2 + 4 * X + 5) * h5
  have hprod_g : (g * g₁₁' * g₂₂') * f = X ^ 8 - 1 := by
    dsimp [g, g₁₁', g₂₂', f]
    linear_combination (X ^ 7 + 2 * X ^ 6 + 4 * X ^ 5 + 5 * X ^ 4 + X ^ 3 +
      2 * X ^ 2 + 4 * X + 5) * h5
  have hIV : polyGcd (polyGcd g₂₂' f₂₂') (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
    polyGcd3_eq_one_of_bezout 0 (X ^ 4 + 4 * X ^ 2 + 4) (3 * X ^ 5 + X ^ 3 + 2 * X) (by
      dsimp [g₂₂', f₂₂', g₁₁, f₁₂, g₁₂, f₁₁]
      linear_combination (2 * X ^ 10 + 9 * X ^ 9 + 13 * X ^ 8 + 3 * X ^ 7 + 9 * X ^ 6 +
        6 * X ^ 5 + 12 * X ^ 4 + 4 * X ^ 2 + 3) * h5)
  have hcompl := isCompl_qcIndexTwoCode_of_witnesses (by decide : ((8 : ℕ) : ZMod 5) ≠ 0)
    ⟨_, hqg₁₁.symm⟩ ⟨_, hqg₂₂.symm⟩ ⟨_, hqgm.symm⟩ ⟨_, hqf₁₁.symm⟩ ⟨_, hqf₂₂.symm⟩ ⟨_, hqfm.symm⟩
    (by dsimp [g]; monicity!) (by dsimp [g₁₁']; monicity!) (by dsimp [g₂₂']; monicity!)
    (by dsimp [f]; monicity!) (by dsimp [f₁₁']; monicity!) (by dsimp [f₂₂']; monicity!)
    hg₁₁_eq hg₂₂_eq hf₁₁_eq hf₂₂_eq hI hg_cop hf_cop hprod_f hprod_g hIV
  have hdimC : Module.finrank (ZMod 5) codeC = 8 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_g,
      show g₁₁.natDegree = 1 by dsimp [g₁₁]; compute_degree!,
      show g₂₂.natDegree = 7 by dsimp [g₂₂]; compute_degree!]
  have hdimD : Module.finrank (ZMod 5) codeD = 8 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_f,
      show f₁₁.natDegree = 1 by dsimp [f₁₁]; compute_degree!,
      show f₂₂.natDegree = 7 by dsimp [f₂₂]; compute_degree!]
  have hdimDp : Module.finrank (ZMod 5) codeD.euclideanDual = 8 := by
    have h := Submodule.finrank_add_finrank_euclideanDual codeD
    rw [hdimD, Fintype.card_fin] at h; omega
  obtain ⟨hinj5, hsurj5, hnz5, hadd5, hmul5, hmem_nz5⟩ := F5_props
  have hGC0_row : ∀ r ∈ GC0_61, r.length = 16 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 16 GC0_61 = true) r hr)
  have hGD_row : ∀ r ∈ GD_61, r.length = 16 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 16 GD_61 = true) r hr)
  have hHD0_row : ∀ r ∈ HD0_61, r.length = 16 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 16 HD0_61 = true) r hr)
  have hHD1_row : ∀ r ∈ HD1_61, r.length = 16 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 16 HD1_61 = true) r hr)
  have hGC0_mem : ∀ r ∈ GC0_61, listVec .v0 F5.dec 16 r ∈ codeC :=
    mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 8) .v0 F5.dec F5.add F5.mul .v1 rfl rfl
      hadd5 hmul5 [.v2, .v1] [.v2, .v1, .v2, .v3, .v1] [.v3, .v4, .v2, .v1, .v3, .v4, .v2, .v1]
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F5.dec_v2, F5.dec_v1, C_ofNat,
        map_one, mul_zero, add_zero, g₁₁]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F5.dec_v2, F5.dec_v1, F5.dec_v3,
        C_ofNat, map_one, mul_zero, add_zero, g₁₂]; ring⟩
      ⟨0, by
        simp only [listToPoly_cons, listToPoly_nil, F5.dec_v3, F5.dec_v4, F5.dec_v2,
          F5.dec_v1, C_ofNat, map_one, mul_zero, add_zero, g₂₂]
        linear_combination (-X ^ 6 - 3 * X ^ 5 - 8 * X ^ 4 - 15 * X ^ 3 - 16 * X ^ 2 -
          16 * X - 9) * h5⟩
      GC0_61 PC0_61 QC0_61 (by decide)
  have hGD_mem : ∀ r ∈ GD_61, listVec .v0 F5.dec 16 r ∈ codeD :=
    mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 8) .v0 F5.dec F5.add F5.mul .v1 rfl rfl
      hadd5 hmul5 [.v3, .v1] [.v3, .v1, .v3, .v3, .v4] [.v2, .v4, .v3, .v1, .v2, .v4, .v3, .v1]
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F5.dec_v3, F5.dec_v1, C_ofNat,
        map_one, mul_zero, add_zero, f₁₁]; ring⟩
      ⟨0, by
        simp only [listToPoly_cons, listToPoly_nil, F5.dec_v3, F5.dec_v1, F5.dec_v4,
          C_ofNat, map_one, mul_zero, add_zero, f₁₂]
        linear_combination (-2 * X ^ 3) * h5⟩
      ⟨0, by
        simp only [listToPoly_cons, listToPoly_nil, F5.dec_v2, F5.dec_v4, F5.dec_v3,
          F5.dec_v1, C_ofNat, map_one, mul_zero, add_zero, f₂₂]
        linear_combination (-X ^ 6 - 4 * X ^ 5 - 10 * X ^ 4 - 20 * X ^ 3 - 21 * X ^ 2 -
          22 * X - 14) * h5⟩
      GD_61 PD_61 QD_61 (by decide)
  have hGC1 := mem_of_checkLinCombRows 16 .v0 F5.dec F5.add F5.mul rfl hadd5 hmul5 GC0_61
    hGC0_row hGC0_mem GC1_61 TC1_61 (by decide)
  have hHD0_mem := mem_euclideanDual_of_checkOrthRows .v0 .v1 F5.dec F5.isNz F5.add F5.mul rfl rfl
    hnz5 hadd5 hmul5 hdimD GD_61 rfl hGD_row hGD_mem pivD_61 (by decide) HD0_61 hHD0_row (by decide)
  have hHD1_mem := mem_euclideanDual_of_checkOrthRows .v0 .v1 F5.dec F5.isNz F5.add F5.mul rfl rfl
    hnz5 hadd5 hmul5 hdimD GD_61 rfl hGD_row hGD_mem pivD_61 (by decide) HD1_61 hHD1_row (by decide)
  have huC_mem : listVec .v0 F5.dec 16 uC_61 ∈ codeC :=
    mem_of_listLinComb 16 .v0 F5.dec F5.add F5.mul rfl hadd5 hmul5 GC0_61 hGC0_row hGC0_mem
      cuC_61 uC_61 (by decide)
  have huD_mem : listVec .v0 F5.dec 16 uD_61 ∈ codeD.euclideanDual :=
    mem_euclideanDual_of_checkOrthRows .v0 .v1 F5.dec F5.isNz F5.add F5.mul rfl rfl hnz5 hadd5
      hmul5 hdimD GD_61 rfl hGD_row hGD_mem pivD_61 (by decide) [uD_61] (by decide) (by decide)
      uD_61 List.mem_cons_self
  have hdC : Set.hammingMinDist (codeC : Set (Fin (8 * 2) → ZMod 5)) = 7 :=
    hammingMinDist_twoDisjointTriple_of_le_eight (w := 4) (by decide) (by decide) (by decide)
      .v0 .v1 F5.dec F5.isNz F5.add F5.mul nzF5 rfl rfl hinj5 hsurj5 hnz5 hadd5 hmul5 hmem_nz5
      hdimC GC0_61 rfl hGC0_row hGC0_mem pivC0_61 [8, 9, 10, 11, 12, 13, 14, 15] (by decide)
      (by decide) GC1_61 rfl (fun r hr ↦ (hGC1 r hr).1) (fun r hr ↦ (hGC1 r hr).2)
      pivC1_61 [0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide)
      (by decide) uC_61 (by decide) huC_mem (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hdD : Set.hammingMinDist (codeD.euclideanDual : Set (Fin (8 * 2) → ZMod 5)) = 7 :=
    hammingMinDist_twoDisjointTriple_of_le_eight (w := 4) (by decide) (by decide) (by decide)
      .v0 .v1 F5.dec F5.isNz F5.add F5.mul nzF5 rfl rfl hinj5 hsurj5 hnz5 hadd5 hmul5 hmem_nz5
      hdimDp HD1_61 rfl hHD1_row hHD1_mem pivHD1_61 [8, 9, 10, 11, 12, 13, 14, 15]
      (by decide) (by decide)
      HD0_61 rfl hHD0_row hHD0_mem pivHD0_61 [0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide)
      (by decide) uD_61 (by decide) huD_mem (by decide)
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨isQuasiCyclicCode_qcIndexTwoCode g₁₁ g₁₂ g₂₂,
    isQuasiCyclicCode_qcIndexTwoCode f₁₁ f₁₂ f₂₂, hnf_g, hnf_f, hcompl, hdimC, hdimD,
    hdC, hdD, ?_⟩
  rw [lcpSecurityParam_def, hdC, hdD, min_self]

/-! ### Example 6.2: Length-$8$, dimension-$4$ ternary quasi-cyclic LCP -/

private def GC0_62 : List (List F3) := mkMat F3.fromNat
  [[1, 0, 0, 0, 1, 2, 2, 1], [0, 1, 0, 0, 1, 1, 1, 1], [0, 0, 1, 0, 0, 1, 2, 2],
   [0, 0, 0, 1, 1, 0, 1, 2]]
private def PC0_62 : List (List F3) := mkMat F3.fromNat
  [[1, 2, 2], [0, 0, 1], [1, 0, 0, 2], [2, 1, 0, 1]]
private def QC0_62 : List (List F3) := mkMat F3.fromNat [[], [], [], []]
private def GD_62 : List (List F3) := mkMat F3.fromNat
  [[1, 0, 0, 0, 0, 2, 2, 1], [0, 1, 0, 0, 2, 2, 1, 1], [0, 0, 1, 0, 1, 0, 1, 2],
   [0, 0, 0, 1, 1, 2, 2, 0]]
private def PD_62 : List (List F3) := mkMat F3.fromNat
  [[2, 2, 2], [0, 0, 1], [2, 1, 0, 2], [1, 1, 0, 1]]
private def QD_62 : List (List F3) := mkMat F3.fromNat [[], [], [], []]
private def HD0_62 : List (List F3) := mkMat F3.fromNat
  [[0, 1, 2, 2, 1, 0, 0, 0], [1, 1, 0, 1, 0, 1, 0, 0], [1, 2, 2, 1, 0, 0, 1, 0],
   [2, 2, 1, 0, 0, 0, 0, 1]]
private def pivC0_62 : List ℕ := [0, 1, 2, 3]
private def pivD_62 : List ℕ := [0, 1, 2, 3]
private def pivHD0_62 : List ℕ := [4, 5, 6, 7]
private def uC_62 : List F3 := mkVec F3.fromNat [0, 0, 0, 1, 1, 0, 1, 2]
private def cuC_62 : List F3 := mkVec F3.fromNat [0, 0, 0, 1]
private def uD_62 : List F3 := mkVec F3.fromNat [2, 2, 1, 0, 0, 0, 0, 1]

/-- **Example 6.2**: Over $\mathbb{F}_3$ (`ZMod 3`) with $m = 4$, the index-2 ternary quasi-cyclic
codes $C$ and $D$ of length $8$ generated by $(x+1, x^2+x+1), (0, x^3+2x^2+x+2)$ and
$(x+2, x^2+x+2), (0, x^3+x^2+x+1)$ form a linear complementary pair of dimension $4$ each, with
$d(C) = 4$, $d(D^\perp) = 4$, and optimal security parameter $d_{\mathrm{LCP}}(C, D) = 4$. -/
theorem example_qc_f3_len8 :
    let g₁₁ : (ZMod 3)[X] := X + 1
    let g₁₂ : (ZMod 3)[X] := X ^ 2 + X + 1
    let g₂₂ : (ZMod 3)[X] := X ^ 3 + 2 * X ^ 2 + X + 2
    let f₁₁ : (ZMod 3)[X] := X + 2
    let f₁₂ : (ZMod 3)[X] := X ^ 2 + X + 2
    let f₂₂ : (ZMod 3)[X] := X ^ 3 + X ^ 2 + X + 1
    let C := qcIndexTwoCode (ZMod 3) 4 g₁₁ g₁₂ g₂₂
    let D := qcIndexTwoCode (ZMod 3) 4 f₁₁ f₁₂ f₂₂
    IsQuasiCyclicCode 2 C ∧
      IsQuasiCyclicCode 2 D ∧
      IsQCIndexTwoNormalForm 4 g₁₁ g₁₂ g₂₂ ∧
      IsQCIndexTwoNormalForm 4 f₁₁ f₁₂ f₂₂ ∧
      IsCompl C D ∧
      Module.finrank (ZMod 3) C = 4 ∧
      Module.finrank (ZMod 3) D = 4 ∧
      Set.hammingMinDist (C : Set (Fin (4 * 2) → ZMod 3)) = 4 ∧
      Set.hammingMinDist (D.euclideanDual : Set (Fin (4 * 2) → ZMod 3)) = 4 ∧
      lcpSecurityParam C D = 4 := by
  intro g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ codeC codeD
  have h3 : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero (ZMod 3)[X] 3
  have hg_mul : g₁₁ * g₂₂ = X ^ 4 - 1 := by
    dsimp [g₁₁, g₂₂]; linear_combination (X ^ 3 + X ^ 2 + X + 1) * h3
  have hf_mul : f₁₁ * f₂₂ = X ^ 4 - 1 := by
    dsimp [f₁₁, f₂₂]; linear_combination (X ^ 3 + X ^ 2 + X + 1) * h3
  have hg_qmul : g₁₁ * g₂₂ * g₁₂ = (X ^ 4 - 1) * g₁₂ := by rw [hg_mul]
  have hf_qmul : f₁₁ * f₂₂ * f₁₂ = (X ^ 4 - 1) * f₁₂ := by rw [hf_mul]
  have hnf_g : IsQCIndexTwoNormalForm 4 g₁₁ g₁₂ g₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses g₂₂ g₁₁ g₁₂ 2 3 hg_mul (mul_comm g₁₁ g₂₂ ▸ hg_mul)
      hg_qmul (by dsimp [g₁₂]; compute_degree!) (by dsimp [g₂₂]; compute_degree!) (by decide)
  have hnf_f : IsQCIndexTwoNormalForm 4 f₁₁ f₁₂ f₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses f₂₂ f₁₁ f₁₂ 2 3 hf_mul (mul_comm f₁₁ f₂₂ ▸ hf_mul)
      hf_qmul (by dsimp [f₁₂]; compute_degree!) (by dsimp [f₂₂]; compute_degree!) (by decide)
  have hI : polyGcd f₁₁ g₁₁ = 1 := polyGcd_eq_one_of_bezout 1 2 (by
    dsimp [f₁₁, g₁₁]; linear_combination (X + 1) * h3)
  have hg_cop : polyGcd g₁₁ g₂₂ = 1 := polyGcd_eq_one_of_bezout (X ^ 2 + X) 2 (by
    dsimp [g₁₁, g₂₂]; linear_combination (X ^ 3 + 2 * X ^ 2 + X + 1) * h3)
  have hf_cop : polyGcd f₁₁ f₂₂ = 1 := polyGcd_eq_one_of_bezout (2 * X ^ 2 + X) 1 (by
    dsimp [f₁₁, f₂₂]; linear_combination (X ^ 3 + 2 * X ^ 2 + X) * h3)
  have hIV : polyGcd (polyGcd g₂₂ f₂₂) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
    polyGcd3_eq_one_of_bezout 1 2 1 (by
      dsimp [g₁₁, g₁₂, g₂₂, f₁₁, f₁₂, f₂₂]
      linear_combination (X ^ 3 + X ^ 2 + X + 1) * h3)
  have hcompl := isCompl_qcIndexTwoCode_of_witnesses (by decide : ((4 : ℕ) : ZMod 3) ≠ 0)
    ⟨g₂₂, hg_mul.symm⟩ ⟨g₁₁, (mul_comm g₁₁ g₂₂ ▸ hg_mul).symm⟩ ⟨g₁₂, hg_qmul.symm⟩
    ⟨f₂₂, hf_mul.symm⟩ ⟨f₁₁, (mul_comm f₁₁ f₂₂ ▸ hf_mul).symm⟩ ⟨f₁₂, hf_qmul.symm⟩
    monic_one (by dsimp [g₁₁]; monicity!) (by dsimp [g₂₂]; monicity!)
    monic_one (by dsimp [f₁₁]; monicity!) (by dsimp [f₂₂]; monicity!)
    (one_mul _) (one_mul _) (one_mul _) (one_mul _) hI hg_cop hf_cop
    (by simpa [one_mul, mul_one] using hf_mul) (by simpa [one_mul, mul_one] using hg_mul) hIV
  have hdimC : Module.finrank (ZMod 3) codeC = 4 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_g,
      show g₁₁.natDegree = 1 by dsimp [g₁₁]; compute_degree!,
      show g₂₂.natDegree = 3 by dsimp [g₂₂]; compute_degree!]
  have hdimD : Module.finrank (ZMod 3) codeD = 4 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_f,
      show f₁₁.natDegree = 1 by dsimp [f₁₁]; compute_degree!,
      show f₂₂.natDegree = 3 by dsimp [f₂₂]; compute_degree!]
  have hdimDp : Module.finrank (ZMod 3) codeD.euclideanDual = 4 := by
    have h := Submodule.finrank_add_finrank_euclideanDual codeD
    rw [hdimD, Fintype.card_fin] at h; omega
  obtain ⟨hinj3, hsurj3, hnz3, hadd3, hmul3, hall3⟩ := F3_props
  have hGC0_row : ∀ r ∈ GC0_62, r.length = 8 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 8 GC0_62 = true) r hr)
  have hGD_row : ∀ r ∈ GD_62, r.length = 8 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 8 GD_62 = true) r hr)
  have hHD0_row : ∀ r ∈ HD0_62, r.length = 8 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 8 HD0_62 = true) r hr)
  have hGC0_mem : ∀ r ∈ GC0_62, listVec .v0 F3.dec 8 r ∈ codeC :=
    mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 4) .v0 F3.dec F3.add F3.mul .v1 rfl rfl
      hadd3 hmul3 [.v1, .v1] [.v1, .v1, .v1] [.v2, .v1, .v2, .v1]
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v1, map_one, mul_zero, add_zero, g₁₁]
          ring_nf; exact dvd_zero _)
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v1, map_one, mul_zero, add_zero, g₁₂]
          ring_nf; exact dvd_zero _)
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v2, F3.dec_v1, C_ofNat, map_one,
        mul_zero, add_zero, g₂₂]; ring_nf; exact dvd_zero _)
      GC0_62 PC0_62 QC0_62 (by decide)
  have hGD_mem : ∀ r ∈ GD_62, listVec .v0 F3.dec 8 r ∈ codeD :=
    mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 4) .v0 F3.dec F3.add F3.mul .v1 rfl rfl
      hadd3 hmul3 [.v2, .v1] [.v2, .v1, .v1] [.v1, .v1, .v1, .v1]
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v2, F3.dec_v1, C_ofNat, map_one,
        mul_zero, add_zero, f₁₁]; ring_nf; exact dvd_zero _)
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v2, F3.dec_v1, C_ofNat, map_one,
        mul_zero, add_zero, f₁₂]; ring_nf; exact dvd_zero _)
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v1, map_one, mul_zero, add_zero, f₂₂]
          ring_nf; exact dvd_zero _)
      GD_62 PD_62 QD_62 (by decide)
  have hHD0_mem := mem_euclideanDual_of_checkOrthRows .v0 .v1 F3.dec F3.isNz F3.add F3.mul rfl rfl
    hnz3 hadd3 hmul3 hdimD GD_62 rfl hGD_row hGD_mem pivD_62 (by decide) HD0_62 hHD0_row (by decide)
  have huC_mem : listVec .v0 F3.dec 8 uC_62 ∈ codeC :=
    mem_of_listLinComb 8 .v0 F3.dec F3.add F3.mul rfl hadd3 hmul3 GC0_62 hGC0_row hGC0_mem
      cuC_62 uC_62 (by decide)
  have huD_mem : listVec .v0 F3.dec 8 uD_62 ∈ codeD.euclideanDual :=
    mem_euclideanDual_of_checkOrthRows .v0 .v1 F3.dec F3.isNz F3.add F3.mul rfl rfl hnz3 hadd3
      hmul3 hdimD GD_62 rfl hGD_row hGD_mem pivD_62 (by decide) [uD_62] (by decide) (by decide)
      uD_62 List.mem_cons_self
  have hdC : Set.hammingMinDist (codeC : Set (Fin (4 * 2) → ZMod 3)) = 4 :=
    hammingMinDist_oneMatrix (by decide) .v0 .v1 F3.dec F3.isNz F3.add F3.mul allF3 rfl rfl
      hinj3 hsurj3 hnz3 hadd3 hmul3 hall3 hdimC GC0_62 rfl hGC0_row hGC0_mem pivC0_62 (by decide)
      uC_62 (by decide) huC_mem (by decide) (by decide)
  have hdD : Set.hammingMinDist (codeD.euclideanDual : Set (Fin (4 * 2) → ZMod 3)) = 4 :=
    hammingMinDist_oneMatrix (by decide) .v0 .v1 F3.dec F3.isNz F3.add F3.mul allF3 rfl rfl
      hinj3 hsurj3 hnz3 hadd3 hmul3 hall3 hdimDp HD0_62 rfl hHD0_row hHD0_mem pivHD0_62 (by decide)
      uD_62 (by decide) huD_mem (by decide) (by decide)
  refine ⟨isQuasiCyclicCode_qcIndexTwoCode g₁₁ g₁₂ g₂₂,
    isQuasiCyclicCode_qcIndexTwoCode f₁₁ f₁₂ f₂₂, hnf_g, hnf_f, hcompl, hdimC, hdimD,
    hdC, hdD, ?_⟩
  rw [lcpSecurityParam_def, hdC, hdD, min_self]

/-! ### Example 6.3: Length-$10$, dimension-$5$ ternary quasi-cyclic LCP -/

private def GC0_63 : List (List F3) := mkMat F3.fromNat
  [[1, 0, 0, 0, 0, 2, 1, 0, 1, 2], [0, 1, 0, 0, 0, 0, 2, 2, 1, 2],
   [0, 0, 1, 0, 0, 1, 1, 1, 1, 0], [0, 0, 0, 1, 0, 1, 1, 2, 2, 2],
   [0, 0, 0, 0, 1, 1, 2, 1, 0, 2]]
private def PC0_63 : List (List F3) := mkMat F3.fromNat
  [[1, 1, 1, 0, 2], [0, 0, 0, 1], [1, 0, 0, 2, 1], [2, 2, 2, 1, 2], [0, 0, 2]]
private def QC0_63 : List (List F3) := mkMat F3.fromNat [[], [], [], [], []]
private def GD_63 : List (List F3) := mkMat F3.fromNat
  [[1, 0, 0, 0, 0, 2, 1, 2, 0, 2], [0, 1, 0, 0, 0, 1, 1, 1, 1, 0],
   [0, 0, 1, 0, 0, 1, 1, 0, 2, 2], [0, 0, 0, 1, 0, 1, 2, 2, 1, 2],
   [0, 0, 0, 0, 1, 0, 2, 1, 2, 2]]
private def PD_63 : List (List F3) := mkMat F3.fromNat
  [[1, 0, 0, 1], [0, 0, 0, 1, 1], [0, 1, 0, 1, 2], [0, 0, 0, 2, 1], [0, 0, 1, 2, 2]]
private def QD_63 : List (List F3) := mkMat F3.fromNat [[], [], [], [], []]
private def HD0_63 : List (List F3) := mkMat F3.fromNat
  [[1, 2, 2, 2, 0, 1, 0, 0, 0, 0], [2, 2, 2, 1, 1, 0, 1, 0, 0, 0],
   [1, 2, 0, 1, 2, 0, 0, 1, 0, 0], [0, 2, 1, 2, 1, 0, 0, 0, 1, 0],
   [1, 0, 1, 1, 1, 0, 0, 0, 0, 1]]
private def pivC0_63 : List ℕ := [0, 1, 2, 3, 4]
private def pivD_63 : List ℕ := [0, 1, 2, 3, 4]
private def pivHD0_63 : List ℕ := [5, 6, 7, 8, 9]
private def uC_63 : List F3 := mkVec F3.fromNat [0, 0, 0, 0, 1, 1, 2, 1, 0, 2]
private def cuC_63 : List F3 := mkVec F3.fromNat [0, 0, 0, 0, 1]
private def uD_63 : List F3 := mkVec F3.fromNat [1, 0, 1, 1, 1, 0, 0, 0, 0, 1]

/-- **Example 6.3**: Over $\mathbb{F}_3$ (`ZMod 3`) with $m = 5$, the index-2 ternary quasi-cyclic
codes $C$ and $D$ of length $10$ generated by $(x+2, x^2+2x+2), (0, x^4+x^3+x^2+x+1)$ and
$(1, x^3+2x^2+2x+1), (0, x^5-1)$ form a linear complementary pair of dimension $5$ each, with
$d(C) = 5$, $d(D^\perp) = 5$, and optimal security parameter $d_{\mathrm{LCP}}(C, D) = 5$. -/
theorem example_qc_f3_len10 :
    let g₁₁ : (ZMod 3)[X] := X + 2
    let g₁₂ : (ZMod 3)[X] := X ^ 2 + 2 * X + 2
    let g₂₂ : (ZMod 3)[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
    let f₁₁ : (ZMod 3)[X] := 1
    let f₁₂ : (ZMod 3)[X] := X ^ 3 + 2 * X ^ 2 + 2 * X + 1
    let f₂₂ : (ZMod 3)[X] := X ^ 5 - 1
    let C := qcIndexTwoCode (ZMod 3) 5 g₁₁ g₁₂ g₂₂
    let D := qcIndexTwoCode (ZMod 3) 5 f₁₁ f₁₂ f₂₂
    IsQuasiCyclicCode 2 C ∧
      IsQuasiCyclicCode 2 D ∧
      IsQCIndexTwoNormalForm 5 g₁₁ g₁₂ g₂₂ ∧
      IsQCIndexTwoNormalForm 5 f₁₁ f₁₂ f₂₂ ∧
      IsCompl C D ∧
      Module.finrank (ZMod 3) C = 5 ∧
      Module.finrank (ZMod 3) D = 5 ∧
      Set.hammingMinDist (C : Set (Fin (5 * 2) → ZMod 3)) = 5 ∧
      Set.hammingMinDist (D.euclideanDual : Set (Fin (5 * 2) → ZMod 3)) = 5 ∧
      lcpSecurityParam C D = 5 := by
  intro g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ codeC codeD
  have h3 : (3 : (ZMod 3)[X]) = 0 := CharP.cast_eq_zero (ZMod 3)[X] 3
  have hg_mul : g₁₁ * g₂₂ = X ^ 5 - 1 := by
    dsimp [g₁₁, g₂₂]; linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * h3
  have hf_mul : f₁₁ * f₂₂ = X ^ 5 - 1 := by dsimp [f₁₁, f₂₂]; ring
  have hg_qmul : g₁₁ * g₂₂ * g₁₂ = (X ^ 5 - 1) * g₁₂ := by rw [hg_mul]
  have hf_qmul : f₁₁ * f₂₂ * f₁₂ = (X ^ 5 - 1) * f₁₂ := by rw [hf_mul]
  have hnf_g : IsQCIndexTwoNormalForm 5 g₁₁ g₁₂ g₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses g₂₂ g₁₁ g₁₂ 2 4 hg_mul (mul_comm g₁₁ g₂₂ ▸ hg_mul)
      hg_qmul (by dsimp [g₁₂]; compute_degree!) (by dsimp [g₂₂]; compute_degree!) (by decide)
  have hnf_f : IsQCIndexTwoNormalForm 5 f₁₁ f₁₂ f₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses f₂₂ f₁₁ f₁₂ 3 5 hf_mul (mul_comm f₁₁ f₂₂ ▸ hf_mul)
      hf_qmul (by dsimp [f₁₂]; compute_degree!) (by dsimp [f₂₂]; compute_degree!) (by decide)
  have hI : polyGcd f₁₁ g₁₁ = 1 := polyGcd_eq_one_of_bezout 1 0 (by dsimp [f₁₁]; ring)
  have hg_cop : polyGcd g₁₁ g₂₂ = 1 := polyGcd_eq_one_of_bezout (X ^ 3 + 2 * X ^ 2 + 1) 2 (by
    dsimp [g₁₁, g₂₂]; linear_combination (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 1) * h3)
  have hf_cop : polyGcd f₁₁ f₂₂ = 1 := polyGcd_eq_one_of_bezout 1 0 (by dsimp [f₁₁]; ring)
  have hIV : polyGcd (polyGcd g₂₂ f₂₂) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
    polyGcd3_eq_one_of_bezout (X ^ 3 + 2 * X ^ 2 + 2 * X + 1) 0
      (2 * X ^ 3 + X ^ 2 + 2 * X + 2) (by
        dsimp [g₁₁, g₁₂, g₂₂, f₁₁, f₁₂]
        linear_combination (X ^ 7 + 4 * X ^ 6 + 7 * X ^ 5 + 9 * X ^ 4 + 9 * X ^ 3 +
          7 * X ^ 2 + 3 * X) * h3)
  have hcompl := isCompl_qcIndexTwoCode_of_witnesses (by decide : ((5 : ℕ) : ZMod 3) ≠ 0)
    ⟨g₂₂, hg_mul.symm⟩ ⟨g₁₁, (mul_comm g₁₁ g₂₂ ▸ hg_mul).symm⟩ ⟨g₁₂, hg_qmul.symm⟩
    ⟨f₂₂, hf_mul.symm⟩ ⟨f₁₁, (mul_comm f₁₁ f₂₂ ▸ hf_mul).symm⟩ ⟨f₁₂, hf_qmul.symm⟩
    monic_one (by dsimp [g₁₁]; monicity!) (by dsimp [g₂₂]; monicity!)
    monic_one (by dsimp [f₁₁]; monicity!) (by dsimp [f₂₂]; monicity!)
    (one_mul _) (one_mul _) (one_mul _) (one_mul _) hI hg_cop hf_cop
    (by simpa [one_mul, mul_one] using hf_mul) (by simpa [one_mul, mul_one] using hg_mul) hIV
  have hdimC : Module.finrank (ZMod 3) codeC = 5 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_g,
      show g₁₁.natDegree = 1 by dsimp [g₁₁]; compute_degree!,
      show g₂₂.natDegree = 4 by dsimp [g₂₂]; compute_degree!]
  have hdimD : Module.finrank (ZMod 3) codeD = 5 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_f,
      show f₁₁.natDegree = 0 by dsimp [f₁₁]; compute_degree!,
      show f₂₂.natDegree = 5 by dsimp [f₂₂]; compute_degree!]
  have hdimDp : Module.finrank (ZMod 3) codeD.euclideanDual = 5 := by
    have h := Submodule.finrank_add_finrank_euclideanDual codeD
    rw [hdimD, Fintype.card_fin] at h; omega
  obtain ⟨hinj3, hsurj3, hnz3, hadd3, hmul3, hall3⟩ := F3_props
  have hGC0_row : ∀ r ∈ GC0_63, r.length = 10 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 10 GC0_63 = true) r hr)
  have hGD_row : ∀ r ∈ GD_63, r.length = 10 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 10 GD_63 = true) r hr)
  have hHD0_row : ∀ r ∈ HD0_63, r.length = 10 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp (by decide : checkRowsLen 10 HD0_63 = true) r hr)
  have hGC0_mem : ∀ r ∈ GC0_63, listVec .v0 F3.dec 10 r ∈ codeC :=
    mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 5) .v0 F3.dec F3.add F3.mul .v1 rfl rfl
      hadd3 hmul3 [.v2, .v1] [.v2, .v2, .v1] [.v1, .v1, .v1, .v1, .v1]
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v2, F3.dec_v1, C_ofNat, map_one,
        mul_zero, add_zero, g₁₁]; ring_nf; exact dvd_zero _)
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v2, F3.dec_v1, C_ofNat, map_one,
        mul_zero, add_zero, g₁₂]; ring_nf; exact dvd_zero _)
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v1, map_one, mul_zero, add_zero, g₂₂]
          ring_nf; exact dvd_zero _)
      GC0_63 PC0_63 QC0_63 (by decide)
  have hGD_mem : ∀ r ∈ GD_63, listVec .v0 F3.dec 10 r ∈ codeD :=
    mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 5) .v0 F3.dec F3.add F3.mul .v1 rfl rfl
      hadd3 hmul3 [.v1] [.v1, .v2, .v2, .v1] []
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v1, map_one, mul_zero, add_zero, f₁₁,
        sub_self, dvd_zero])
      (by simp only [listToPoly_cons, listToPoly_nil, F3.dec_v1, F3.dec_v2, C_ofNat, map_one,
        mul_zero, add_zero, f₁₂]; ring_nf; exact dvd_zero _)
      ⟨-1, by simp [f₂₂]⟩ GD_63 PD_63 QD_63 (by decide)
  have hHD0_mem := mem_euclideanDual_of_checkOrthRows .v0 .v1 F3.dec F3.isNz F3.add F3.mul rfl rfl
    hnz3 hadd3 hmul3 hdimD GD_63 rfl hGD_row hGD_mem pivD_63 (by decide) HD0_63 hHD0_row (by decide)
  have huC_mem : listVec .v0 F3.dec 10 uC_63 ∈ codeC :=
    mem_of_listLinComb 10 .v0 F3.dec F3.add F3.mul rfl hadd3 hmul3 GC0_63 hGC0_row hGC0_mem
      cuC_63 uC_63 (by decide)
  have huD_mem : listVec .v0 F3.dec 10 uD_63 ∈ codeD.euclideanDual :=
    mem_euclideanDual_of_checkOrthRows .v0 .v1 F3.dec F3.isNz F3.add F3.mul rfl rfl hnz3 hadd3
      hmul3 hdimD GD_63 rfl hGD_row hGD_mem pivD_63 (by decide) [uD_63] (by decide) (by decide)
      uD_63 List.mem_cons_self
  have hdC : Set.hammingMinDist (codeC : Set (Fin (5 * 2) → ZMod 3)) = 5 :=
    hammingMinDist_oneMatrix (by decide) .v0 .v1 F3.dec F3.isNz F3.add F3.mul allF3 rfl rfl
      hinj3 hsurj3 hnz3 hadd3 hmul3 hall3 hdimC GC0_63 rfl hGC0_row hGC0_mem pivC0_63 (by decide)
      uC_63 (by decide) huC_mem (by decide) (by decide)
  have hdD : Set.hammingMinDist (codeD.euclideanDual : Set (Fin (5 * 2) → ZMod 3)) = 5 :=
    hammingMinDist_oneMatrix (by decide) .v0 .v1 F3.dec F3.isNz F3.add F3.mul allF3 rfl rfl
      hinj3 hsurj3 hnz3 hadd3 hmul3 hall3 hdimDp HD0_63 rfl hHD0_row hHD0_mem pivHD0_63 (by decide)
      uD_63 (by decide) huD_mem (by decide) (by decide)
  refine ⟨isQuasiCyclicCode_qcIndexTwoCode g₁₁ g₁₂ g₂₂,
    isQuasiCyclicCode_qcIndexTwoCode f₁₁ f₁₂ f₂₂, hnf_g, hnf_f, hcompl, hdimC, hdimD,
    hdC, hdD, ?_⟩
  rw [lcpSecurityParam_def, hdC, hdD, min_self]

end Papers.arxiv_2504_15231
